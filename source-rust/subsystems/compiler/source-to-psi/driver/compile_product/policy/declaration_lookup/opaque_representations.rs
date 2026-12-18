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
use syntax_trees::item::{DataDefinition, DataMember, Item};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`OpaqueRepresentationSelection`] keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableOpaqueRepresentationSelection {
    pub opaque_symbol: SymbolId, // Stage 02 symbol of the `BoundaryOpaque` data declaration.
    pub carrier_symbol: SymbolId, // Stage 02 symbol of the inert underlying carrier data type.
    pub conformance_symbol: Option<SymbolId>, // Named `OpaqueRepresentation` conformance witness, if used.
    pub trait_symbol: Option<SymbolId>, // Bundled `OpaqueRepresentation` trait symbol when a witness was used.
    pub opaque_type_reference: Option<TypeReferenceHandle>, // Witness's first trait argument, if present.
    pub carrier_type_reference: Option<TypeReferenceHandle>, // Witness's second trait argument, if present.
    pub copy: OpaqueRepresentationCopyDisposition, // Whether the opaque value permits semantic copy.
    pub source_span: source_text::SourceSpan,      // Build selection call span.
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
}

impl<'syntax> CarrierGraph<'syntax> {
    fn new(
        syntax: &'syntax SyntaxTrees,
        dense: &'syntax DenseSyntaxIndex,
        resolved: &'syntax ResolvedSideTable,
    ) -> Self {
        let mut declarations = Vec::new();
        for &handle in syntax.root_item_handles() {
            if let Some(symbol) = resolved.item_symbol(dense, handle) {
                let index = symbol.zero_based_index();
                if index >= declarations.len() {
                    declarations.resize(index + 1, None);
                }
                declarations[index] = Some(syntax.root_item(handle));
            }
        }
        Self {
            syntax,
            dense,
            resolved,
            declarations,
        }
    }

    fn item(&self, symbol: SymbolId) -> Option<&'syntax Item> {
        self.declarations
            .get(symbol.zero_based_index())
            .copied()
            .flatten()
    }

    // Each argument refers to the enclosing application. Popping its frame
    // distinguishes e.g. Box<Box<Word>> from a recursive storage cycle.
    fn inert(
        &self,
        reference: TypeReferenceHandle,
        bindings: &[(SymbolId, TypeReferenceHandle, usize)],
        depth: usize,
    ) -> Option<()> {
        let remaining = depth.checked_sub(1)?;
        let types = &self.syntax.type_references;
        let arguments = match types.type_reference(reference) {
            TypeReferenceNode::FixedArray { element_type, .. } => {
                return self.inert(*element_type, bindings, remaining);
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                return self.inert(*base_type, bindings, remaining);
            }
            TypeReferenceNode::Named(name)
                if symbols::BuiltinTypeAtom::is_builtin_type_spelling(name.as_str(self.syntax)) =>
            {
                return Some(());
            }
            TypeReferenceNode::Named(_) => &[][..],
            TypeReferenceNode::Generic {
                arguments,
                lifetime_arguments,
                ..
            } if lifetime_arguments.is_empty() => types.type_reference_handles(*arguments),
            _ => return None,
        };
        let symbol = self.resolved.type_symbol(self.dense, reference)?;
        if let Some(&(_, argument, parent)) =
            bindings.iter().rev().find(|binding| binding.0 == symbol)
        {
            return self.inert(argument, &bindings[..parent], remaining);
        }
        let Item::Data(data) = self.item(symbol)? else {
            return None;
        };
        self.inert_data(data, arguments, bindings, remaining)
    }

    fn inert_data(
        &self,
        data: &DataDefinition,
        arguments: &[TypeReferenceHandle],
        bindings: &[(SymbolId, TypeReferenceHandle, usize)],
        remaining: usize,
    ) -> Option<()> {
        if data.supply_mode != DataSupplyMode::CheckedShape
            || data.cleanup_selection.is_some()
            || data.properties.multiplicity == Multiplicity::Linear
        {
            return None;
        }
        let items = &self.syntax.items;
        let parameters = items.type_parameters(data.type_parameters);
        if parameters.len() != arguments.len() {
            return None;
        }
        let mut frame = std::borrow::Cow::Borrowed(bindings);
        for (parameter, &argument) in parameters.iter().zip(arguments) {
            frame.to_mut().push((
                self.resolved
                    .parameter_symbol(parameter.name.source_span())?,
                argument,
                bindings.len(),
            ));
        }
        for member in items.data_members(data.members) {
            match member {
                DataMember::Field(field) => self.inert(field.type_reference, &frame, remaining)?,
                DataMember::Variant(variant) => {
                    for field in items.data_payload_fields(variant.payload) {
                        self.inert(field.type_reference, &frame, remaining)?;
                    }
                }
                DataMember::Retired(_) => {}
            }
        }
        Some(())
    }

    fn witness(
        &self,
        sources: &crate::source_inputs::SourceMap,
        operand: &crate::declaration_selection::ProductDeclarationOperand,
        opaque: SymbolId,
    ) -> Option<(
        SymbolId,
        SymbolId,
        SymbolId,
        &'syntax DataDefinition,
        TypeReferenceHandle,
        TypeReferenceHandle,
    )> {
        let scope = super::SideTableProductScope::new(
            sources,
            self.resolved,
            operand.source_span,
            &operand.path,
        );
        let syntax = self.syntax;
        let mut candidates = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let Item::Conformance(witness) = syntax.root_item(handle) else {
                    return None;
                };
                let alias = witness.alias.as_ref()?;
                let span = alias.source_span();
                (sources.source_is_selected(span.source_id)
                    && sources.get(span.source_id)?.dependency_scope
                        == source_provenance::DependencyScope::Product
                    && scope.contains(sources, alias.as_str(syntax), span, witness.is_public))
                .then_some((handle, witness))
            });
        let (Some((conformance_handle, witness)), None) = (candidates.next(), candidates.next())
        else {
            return None;
        };
        let conformance_symbol = self.resolved.item_symbol(self.dense, conformance_handle)?;
        let (_, schema_symbol) = self
            .resolved
            .static_conformance_argument(witness.trait_name.source_span())?;
        let Item::Trait(schema) = self.item(schema_symbol)? else {
            return None;
        };
        if !is_representation_trait(syntax, sources, schema)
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
        let Item::Data(data) = self.item(symbol)? else {
            return None;
        };
        Some((
            conformance_symbol,
            schema_symbol,
            symbol,
            data,
            *subject,
            *carrier,
        ))
    }
}

fn find_unique_product_data_in_syntax<'syntax>(
    syntax: &'syntax SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    occurrence: source_text::SourceSpan,
    path: &str,
) -> Option<(SymbolId, &'syntax syntax_trees::item::DataDefinition)> {
    let scope = super::SideTableProductScope::new(sources, resolved, occurrence, path);
    let mut matches = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Data(data) = syntax.root_item(handle) else {
                return None;
            };
            let name = data.name.as_str(syntax);
            let span = data.name.source_span();
            let file = sources.get(span.source_id)?;
            if !sources.source_is_selected(span.source_id)
                || file.dependency_scope != source_provenance::DependencyScope::Product
                || !scope.contains(sources, name, span, data.is_public)
            {
                return None;
            }
            let symbol = resolved.item_symbol(dense_index, handle)?;
            Some((symbol, data))
        });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Some(found),
        _ => None,
    }
}

/// Side-table counterpart of [`collect_opaque_representations`]: validates
/// opaque representation choices directly over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees` dependency.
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
    let graph = CarrierGraph::new(syntax, dense_index, resolved);
    let validate_request = |request: &ProductDeclarationRequest| {
        request.validate_shape().map_err(|reason| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [opaque_operand, carrier_operand] = request.operands.as_ref() else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "opaque representation selection needs opaque and carrier operands",
            ));
        };
        let Some((opaque_symbol, opaque_data)) = find_unique_product_data_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            opaque_operand.source_span,
            &opaque_operand.path,
        ) else {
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
        let witness = graph.witness(sources, carrier_operand, opaque_symbol);
        let Some((carrier_symbol, carrier_data)) = witness
            .map(|(_, _, symbol, data, _, _)| (symbol, data))
            .or_else(|| {
                find_unique_product_data_in_syntax(
                    syntax,
                    dense_index,
                    resolved,
                    sources,
                    carrier_operand.source_span,
                    &carrier_operand.path,
                )
            })
        else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "opaque representation carrier `{}` does not resolve to one visible Product data type",
                    carrier_operand.path
                ),
            ));
        };
        // Cap carrier inertness recursion at 128 levels so cyclic data graphs
        // fail closed instead of overflowing the stack.
        let inert = match witness {
            Some((_, _, _, _, _, reference)) => graph.inert(reference, &[], 128),
            None => graph.inert_data(carrier_data, &[], &[], 128),
        };
        if inert.is_none() {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "opaque type cannot contain fields with independent ownership or cleanup",
            ));
        }
        let copy = if opaque_data.properties.multiplicity == Multiplicity::Unrestricted {
            if carrier_data.properties.multiplicity != Multiplicity::Unrestricted {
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
            carrier_symbol,
            conformance_symbol: witness.map(|(conformance_symbol, ..)| conformance_symbol),
            trait_symbol: witness.map(|(_, trait_symbol, ..)| trait_symbol),
            opaque_type_reference: witness
                .map(|(_, _, _, _, opaque_reference, _)| opaque_reference),
            carrier_type_reference: witness
                .map(|(_, _, _, _, _, carrier_reference)| carrier_reference),
            copy,
            source_span: request.source_span,
        })
    };
    for row in authored.rows() {
        validate_request(row.request)?;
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
        let row = authored.lookup_executed(event)?;
        let selection = validate_request(row.request)?;
        if !selections.contains(&selection) {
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
    fn collect_opaque_representations_from_side_tables_validates_and_refuses_private_cross_package()
    {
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
                        path: opaque.to_owned(),
                        source_span: occ,
                        application: None,
                    },
                    ProductDeclarationOperand {
                        path: carrier.to_owned(),
                        source_span: occ,
                        application: None,
                    },
                ]
                .into_boxed_slice(),
                source_span: occ,
            })
        };

        // Positive: opaque + visible local carrier succeeds.
        let valid_req = make_req("Token", "LocalCarrier");
        let selected = collect_opaque_representations_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            std::slice::from_ref(&valid_req),
            &[ExecutedProductSelection {
                request: Arc::clone(&valid_req),
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine: None,
                composition: None,
            }],
        )
        .expect("valid opaque representation succeeds");
        assert_eq!(selected.len(), 1);

        // Negative twin: private cross-package carrier refused fail-closed.
        let hidden_req = make_req("Token", "HiddenCarrier");
        let err = collect_opaque_representations_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            std::slice::from_ref(&hidden_req),
            &[ExecutedProductSelection {
                request: Arc::clone(&hidden_req),
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine: None,
                composition: None,
            }],
        )
        .expect_err("private cross-package carrier must be refused");
        assert!(
            err[0]
                .message
                .contains("does not resolve to one visible Product data type")
        );
    }
}
