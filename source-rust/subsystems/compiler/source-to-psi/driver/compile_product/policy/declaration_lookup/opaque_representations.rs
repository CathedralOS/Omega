// Support validator that checks Build-authored opaque representation choices for inertness and copyability, then retains only executed selections.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpaqueRepresentationCopyDisposition {
    CheckedSemanticCopy, // Both opaque type and carrier are `Unrestricted` and can be copied semantically.
    PlacementOnly, // Opaque type is linear/affine; carrier storage is placed without semantic copy.
}

use super::authored_requests::{SideTableAuthoredRequests, has_operation, refusal};
use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationRequest,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use language_core::{DataSupplyMode, Multiplicity};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::{DataMember, Item};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Opaque representation selected by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableOpaqueRepresentationSelection {
    pub opaque_symbol: SymbolId, // Stage 02 symbol of the `BoundaryOpaque` data declaration.
    pub witness: RepresentationWitness,
    pub copy: OpaqueRepresentationCopyDisposition, // Whether the opaque value permits semantic copy.
    pub source_span: source_text::SourceSpan,      // Build selection call span.
}

/// An exact named conformance and its checked carrier argument.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RepresentationWitness {
    pub conformance_symbol: SymbolId,
    pub trait_symbol: SymbolId,
    pub carrier_symbol: SymbolId,
    pub carrier_type_reference: TypeReferenceHandle,
}

pub(crate) fn is_representation_trait(
    syntax: &SyntaxTrees,
    files: &crate::source_inputs::SourceMap,
    schema: &syntax_trees::item::TraitDefinition,
) -> bool {
    use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};
    files
        .file_at(schema.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .and_then(source_symbol_table::source_symbols::recognize_bundled_core_file)
        .and_then(|file| CoreVocabularyCatalog::classify_bundled(file, schema.name.as_str(syntax)))
        == Some(CoreVocabulary::OpaqueRepresentation)
}

struct CarrierGraph<'syntax> {
    syntax: &'syntax SyntaxTrees,
    dense: &'syntax DenseSyntaxIndex,
    resolved: &'syntax ResolvedSideTable,
    declarations: Vec<Option<&'syntax Item>>, // Dense lookup indexed by `SymbolId::zero_based_index()`.
    product_data: super::RootNameIndex,
    product_conformances: super::RootNameIndex,
}

impl<'syntax> CarrierGraph<'syntax> {
    fn new(
        syntax: &'syntax SyntaxTrees,
        dense: &'syntax DenseSyntaxIndex,
        resolved: &'syntax ResolvedSideTable,
        sources: &crate::source_inputs::SourceMap,
    ) -> Self {
        let mut declarations = Vec::new();
        let mut product_data = super::RootNameIndex::new();
        let mut product_conformances = super::RootNameIndex::new();
        for &handle in syntax.root_item_handles() {
            let item = syntax.root_item(handle);
            if let Some(symbol) = resolved.item_symbol(dense, handle) {
                let index = symbol.zero_based_index();
                if index >= declarations.len() {
                    declarations.resize(index + 1, None);
                }
                declarations[index] = Some(item);
            }
            match item {
                Item::Data(data) => {
                    let span = data.name.source_span();
                    if sources.source_is_selected(span.source_id)
                        && sources.get(span.source_id).is_some_and(|file| {
                            file.dependency_scope == source_provenance::DependencyScope::Product
                        })
                    {
                        product_data.insert(data.name.as_str(syntax), handle);
                    }
                }
                Item::Conformance(witness) => {
                    if let Some(alias) = witness.alias.as_ref() {
                        let span = alias.source_span();
                        if sources.source_is_selected(span.source_id)
                            && sources.get(span.source_id).is_some_and(|file| {
                                file.dependency_scope == source_provenance::DependencyScope::Product
                            })
                        {
                            product_conformances.insert(alias.as_str(syntax), handle);
                        }
                    }
                }
                Item::Capability(_)
                | Item::Const(_)
                | Item::Domain(_)
                | Item::Machine(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Trait(_)
                | Item::TypeAlias(_)
                | Item::Use(_) => {}
            }
        }
        Self {
            syntax,
            dense,
            resolved,
            declarations,
            product_data,
            product_conformances,
        }
    }

    fn item(&self, symbol: SymbolId) -> Option<&'syntax Item> {
        self.declarations
            .get(symbol.zero_based_index())
            .copied()
            .flatten()
    }

    // A declaration contributes its own storage and the parameters actually
    // stored by its fields. Finish that shape before following arguments in
    // the caller. Layer<Layer<Word>> uses a finished shape twice, whereas a
    // field of type Layer<T> in Layer<T> re-enters an unfinished shape.
    fn storage(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<OpaqueRepresentationCopyDisposition> {
        struct Shape {
            parameters: Vec<(SymbolId, bool)>,
            complete: bool,
        }

        enum Work<'a> {
            Reference(Option<SymbolId>, TypeReferenceHandle),
            Apply(Option<SymbolId>, SymbolId, &'a [TypeReferenceHandle]),
            Finish(SymbolId),
        }

        let mut shapes = Vec::<(usize, Shape)>::new();
        let types = &self.syntax.type_references;
        let items = &self.syntax.items;
        let mut disposition = OpaqueRepresentationCopyDisposition::CheckedSemanticCopy;
        let mut pending = vec![Work::Reference(None, reference)];
        while let Some(task) = pending.pop() {
            match task {
                Work::Reference(owner, handle) => {
                    let arguments = match types.type_reference(handle) {
                        TypeReferenceNode::FixedArray { element_type, .. } => {
                            pending.push(Work::Reference(owner, *element_type));
                            continue;
                        }
                        TypeReferenceNode::Constrained { base_type, .. } => {
                            pending.push(Work::Reference(owner, *base_type));
                            continue;
                        }
                        TypeReferenceNode::Named(name)
                            if symbols::BuiltinTypeAtom::is_builtin_type_spelling(
                                name.as_str(self.syntax),
                            ) =>
                        {
                            continue;
                        }
                        TypeReferenceNode::Named(_) => &[][..],
                        TypeReferenceNode::Generic {
                            arguments,
                            lifetime_arguments,
                            ..
                        } if lifetime_arguments.is_empty() => {
                            types.type_reference_handles(*arguments)
                        }
                        _ => return None,
                    };
                    let symbol = self.resolved.type_symbol(self.dense, handle)?;
                    if let Some(scope) = owner
                        && let Some((_, used)) = shapes
                            .iter_mut()
                            .find(|(slot, _)| *slot == scope.zero_based_index())
                            .map(|(_, shape)| shape)?
                            .parameters
                            .iter_mut()
                            .find(|(parameter, _)| *parameter == symbol)
                    {
                        *used = true;
                        continue;
                    }
                    pending.push(Work::Apply(owner, symbol, arguments));
                }
                Work::Apply(owner, symbol, arguments) => {
                    let slot = symbol.zero_based_index();
                    if let Some((_, shape)) = shapes.iter().find(|(existing, _)| *existing == slot)
                    {
                        if !shape.complete || arguments.len() != shape.parameters.len() {
                            return None;
                        }
                        for ((_, used), &argument) in shape.parameters.iter().zip(arguments) {
                            if *used {
                                pending.push(Work::Reference(owner, argument));
                            }
                        }
                        continue;
                    }
                    let Item::Data(data) = self.item(symbol)? else {
                        return None;
                    };
                    let parameters = items.type_parameters(data.type_parameters);
                    if data.supply_mode != DataSupplyMode::CheckedShape
                        || data.access_policy.is_some()
                        || data.properties.multiplicity == Multiplicity::Linear
                        || parameters.len() != arguments.len()
                    {
                        return None;
                    }
                    if data.properties.multiplicity != Multiplicity::Unrestricted {
                        disposition = OpaqueRepresentationCopyDisposition::PlacementOnly;
                    }
                    let mut shape = Shape {
                        parameters: Vec::with_capacity(parameters.len()),
                        complete: false,
                    };
                    for parameter in parameters {
                        let formal = self
                            .resolved
                            .parameter_symbol(parameter.name.source_span())?;
                        shape.parameters.push((formal, false));
                    }
                    shapes.push((slot, shape));
                    pending.push(Work::Apply(owner, symbol, arguments));
                    pending.push(Work::Finish(symbol));
                    for member in items.data_members(data.members) {
                        match member {
                            DataMember::Field(field) => {
                                pending.push(Work::Reference(Some(symbol), field.type_reference))
                            }
                            DataMember::Variant(variant) => {
                                for field in items.data_payload_fields(variant.payload) {
                                    pending
                                        .push(Work::Reference(Some(symbol), field.type_reference));
                                }
                            }
                            DataMember::Retired(_) => {}
                        }
                    }
                }
                Work::Finish(symbol) => {
                    shapes
                        .iter_mut()
                        .find(|(slot, _)| *slot == symbol.zero_based_index())
                        .map(|(_, shape)| shape)?
                        .complete = true;
                }
            }
        }
        Some(disposition)
    }

    fn witness(
        &self,
        sources: &crate::source_inputs::SourceMap,
        operand: &crate::declaration_selection::ProductDeclarationOperand,
        opaque: SymbolId,
    ) -> Option<RepresentationWitness> {
        let scope = super::SideTableProductScope::new(
            sources,
            self.resolved,
            operand.source_span,
            &operand.path,
        );
        let syntax = self.syntax;
        let mut candidates = self
            .product_conformances
            .iter_named(scope.leaf_name())
            .filter_map(|handle| {
                let Item::Conformance(witness) = syntax.root_item(handle) else {
                    return None;
                };
                let alias = witness.alias.as_ref()?;
                let span = alias.source_span();
                scope
                    .contains(sources, alias.as_str(syntax), span, witness.is_public)
                    .then_some((handle, witness))
            });
        let (Some((conformance_handle, witness)), None) = (candidates.next(), candidates.next())
        else {
            return None;
        };
        let conformance_symbol = self.resolved.item_symbol(self.dense, conformance_handle)?;
        let (resolved_witness, schema_symbol) = self
            .resolved
            .static_conformance_argument(witness.trait_name.source_span())?;
        let Item::Trait(schema) = self.item(schema_symbol)? else {
            return None;
        };
        if resolved_witness != conformance_symbol
            || !is_representation_trait(syntax, sources, schema)
            || !witness.trait_lifetime_arguments.is_empty()
            || !witness.members.is_empty()
            || !witness.type_parameters.is_empty()
            || !witness.lifetime_parameters.is_empty()
        {
            return None;
        }
        let [subject, carrier] = syntax
            .type_references
            .type_reference_handles(witness.trait_arguments)
        else {
            return None;
        };
        if self.resolved.type_symbol(self.dense, *subject)? != opaque {
            return None;
        }
        let symbol = self.resolved.type_symbol(self.dense, *carrier)?;
        Some(RepresentationWitness {
            conformance_symbol,
            trait_symbol: schema_symbol,
            carrier_symbol: symbol,
            carrier_type_reference: *carrier,
        })
    }

    fn unique_product_data(
        &self,
        sources: &crate::source_inputs::SourceMap,
        occurrence: source_text::SourceSpan,
        path: &str,
    ) -> Option<(SymbolId, &'syntax syntax_trees::item::DataDefinition)> {
        let scope = super::SideTableProductScope::new(sources, self.resolved, occurrence, path);
        let syntax = self.syntax;
        let mut matches = self
            .product_data
            .iter_named(scope.leaf_name())
            .filter_map(|handle| {
                let Item::Data(data) = syntax.root_item(handle) else {
                    return None;
                };
                let name = data.name.as_str(syntax);
                let span = data.name.source_span();
                if !scope.contains(sources, name, span, data.is_public) {
                    return None;
                }
                let symbol = self.resolved.item_symbol(self.dense, handle)?;
                Some((symbol, data))
            });
        match (matches.next(), matches.next()) {
            (Some(found), None) => Some(found),
            _ => None,
        }
    }
}

/// Validates opaque representation choices over frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
pub fn collect_opaque_representations_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<Vec<SideTableOpaqueRepresentationSelection>, Vec<Diagnostic>> {
    if !has_operation(declared, executed, BuildOperation::RepresentationSelection) {
        return Ok(Vec::new());
    }
    let authored = SideTableAuthoredRequests::new_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        declared,
        BuildOperation::RepresentationSelection,
    )?;
    let graph = CarrierGraph::new(syntax, dense_index, resolved, sources);
    let validate_request = |request: &ProductDeclarationRequest| {
        request.validate_shape().map_err(|reason| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [opaque_operand, witness_operand] = request.operands.as_ref() else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "opaque representation selection needs opaque and conformance operands",
            ));
        };
        let Some((opaque_symbol, opaque_data)) =
            graph.unique_product_data(sources, opaque_operand.source_span, &opaque_operand.path)
        else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "opaque representation subject `{}` does not resolve to one visible Product data type",
                    opaque_operand.path
                ),
            ));
        };
        if opaque_data.supply_mode != DataSupplyMode::BoundaryOpaque {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "representation target `{}` is not an opaque data declaration",
                    opaque_operand.path
                ),
            ));
        }
        let Some(witness) = graph.witness(sources, witness_operand, opaque_symbol) else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "opaque representation `{}` must name one visible OpaqueRepresentation conformance for the selected opaque type",
                    witness_operand.path
                ),
            ));
        };
        let Some(storage) = graph.storage(witness.carrier_type_reference) else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "opaque type cannot contain fields with independent ownership or cleanup",
            ));
        };
        let copy = if opaque_data.properties.multiplicity == Multiplicity::Unrestricted {
            if storage != OpaqueRepresentationCopyDisposition::CheckedSemanticCopy {
                return Err(refusal(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    "copyable opaque type must have a structurally copyable underlying type",
                ));
            }
            OpaqueRepresentationCopyDisposition::CheckedSemanticCopy
        } else {
            OpaqueRepresentationCopyDisposition::PlacementOnly
        };
        Ok(SideTableOpaqueRepresentationSelection {
            opaque_symbol,
            witness,
            copy,
            source_span: request.source_span,
        })
    };
    // Validate even unexecuted declarations. An executed occurrence moves
    // the checked selection once, in execution order.
    let mut checked = Vec::with_capacity(authored.rows().len());
    for row in authored.rows() {
        checked.push(Some(validate_request(row.request)?));
    }
    let mut selections = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::RepresentationSelection)
    {
        if activation.is_none() {
            return Err(refusal(
                &event.request,
                DriverRefusalKind::BuildRequestActivationMissing,
                "opaque representation selection has no authoritative Build activation",
            ));
        }
        let index = authored.executed_index(event)?;
        if let Some(selection) = checked[index].take() {
            selections.push(selection);
        }
    }
    Ok(selections)
}

#[cfg(test)]
mod side_table_opaque_representation_tests {
    use super::*;
    use crate::declaration_selection::{ProductDeclarationOperand, ProductDeclarationRequest};
    use semantic_vocabulary::PackageKeyIdentity;
    use source_text::{SourceSpan, Span};
    use std::path::Path;

    #[test]
    fn bare_carriers_are_not_representation_witnesses() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg_a = PackageKeyIdentity::from_digest([0x81; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([0x82; 32]).unwrap();
        let build_id = files
            .add_checked_instance(
                Path::new("pkg_a/build.omg").to_path_buf(),
                "public machine build_entry() -> u32 { 0u32 }",
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let prod_a = files
            .add_checked_instance(
                Path::new("pkg_a/main.omg").to_path_buf(),
                "public boundary data Token;
public data LocalCarrier { bits: u64 }",
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let prod_b = files
            .add_checked_instance(
                Path::new("pkg_b/lib.omg").to_path_buf(),
                "data HiddenCarrier { bits: u64 }",
                "pkg_b".into(),
                Some(pkg_b),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;

        let parsed = crate::ParsedStageSources::parse(
            Arc::new(files.clone()),
            vec![build_id, prod_a, prod_b],
            vec![],
        )
        .unwrap();
        let syntax = Arc::unwrap_or_clone(parsed.syntax.trees);
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        let occ = SourceSpan::new(build_id, Span::new(15, 26));
        let activation = SymbolId::new(1).unwrap();
        let make_req = |opaque: &str, carrier: &str| {
            Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::RepresentationSelection,
                operands: vec![
                    ProductDeclarationOperand {
                        path: Box::from(opaque),
                        source_span: occ,
                        application: None,
                    },
                    ProductDeclarationOperand {
                        path: Box::from(carrier),
                        source_span: occ,
                        application: None,
                    },
                ]
                .into_boxed_slice(),
                source_span: occ,
            })
        };

        for path in ["LocalCarrier", "HiddenCarrier"] {
            let request = make_req("Token", path);
            let err = collect_opaque_representations_from_side_tables(
                &resolved.ast,
                &resolved.dense_index,
                &resolved.side_table,
                &files,
                Some(activation),
                std::slice::from_ref(&request),
                &[ExecutedProductSelection {
                    request: Arc::clone(&request),
                    test_group: None,
                    static_environment: None,
                    target: None,
                    selecting_machine: None,
                    composition: None,
                }],
            )
            .expect_err("a data declaration cannot stand in for a named conformance");
            assert!(
                err[0]
                    .message
                    .contains("must name one visible OpaqueRepresentation conformance")
            );
        }
    }
}
