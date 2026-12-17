//! A Build choice names the storage of an opaque value. Check each authored
//! choice, then retain only the ones the authoritative Build actually executed.

#[cfg(feature = "legacy-typed-trees")]
use super::authored_requests::AuthoredRequests;
use super::authored_requests::{SideTableAuthoredRequests, has_operation, refusal};
use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationRequest, ProductOperandRole,
};
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
use crate::source_state::data::DataMember;
use crate::source_state::opaque_representations::{
    OpaqueRepresentationApplicationOrigin, OpaqueRepresentationCopyDisposition,
    OpaqueRepresentationLifecycleDisposition, OpaqueRepresentationSelection,
};
use crate::source_state::product_operand::ProductDeclarationLookup;
use crate::source_state::type_identity::ExactOwnerTypeIdentityRequest;
use crate::source_state::typed_trees::{
    ClosedConformanceApplication, ClosedConformanceApplicationCommitment,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use application_identity::conformance_identity::{
    ConformanceIdentityDescription, source_identity_commitments,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use language_core::core_vocabulary::CoreVocabulary;
use language_core::{DataSupplyMode, Multiplicity};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`OpaqueRepresentationSelection`] keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableOpaqueRepresentationSelection {
    pub opaque_symbol: SymbolId,
    pub carrier_symbol: SymbolId,
    pub copy: OpaqueRepresentationCopyDisposition,
    pub source_span: source_text::SourceSpan,
}

fn find_unique_product_data_in_syntax<'syntax>(
    syntax: &'syntax SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    occurrence: source_text::SourceSpan,
    path: &str,
) -> Option<(SymbolId, &'syntax syntax_trees::item::DataDefinition)> {
    let scope = super::SideTableProductScope::new(sources, occurrence, path);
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
    let validate_request = |request: &ProductDeclarationRequest| -> Result<
        SideTableOpaqueRepresentationSelection,
        Vec<Diagnostic>,
    > {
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
        let Some((carrier_symbol, carrier_data)) = find_unique_product_data_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            carrier_operand.source_span,
            &carrier_operand.path,
        ) else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "opaque representation carrier `{}` does not resolve to one visible Product data type",
                    carrier_operand.path
                ),
            ));
        };
        if carrier_data.supply_mode != DataSupplyMode::CheckedShape
            || carrier_data.cleanup_selection.is_some()
            || carrier_data.properties.multiplicity == Multiplicity::Linear
        {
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

struct CarrierChoice {
    opaque: SymbolHandle,
    carrier: SymbolHandle,
    carrier_type: TypeReferenceHandle,
    application: ClosedConformanceApplication,
    copy: OpaqueRepresentationCopyDisposition,
}

#[derive(Default)]
struct InertCarrierScratch {
    pending: Vec<(TypeReferenceHandle, bool)>,
    active: Vec<TypeReferenceHandle>,
    checked: Vec<TypeReferenceHandle>,
}

#[cfg(feature = "legacy-typed-trees")]
/// Every runtime field and every case can own storage, even if a particular
/// handler never inspects it. Independently owned cleanup cannot migrate
/// from the carrier to the opaque value.
fn inert_carrier(
    typed: &TypedTrees,
    root: TypeReferenceHandle,
    copy: OpaqueRepresentationCopyDisposition,
    scratch: &mut InertCarrierScratch,
) -> Result<(), &'static str> {
    scratch.pending.clear();
    scratch.active.clear();
    scratch.checked.clear();
    scratch.pending.push((root, false));
    while let Some((reference, leaving)) = scratch.pending.pop() {
        if leaving {
            scratch.active.pop();
            scratch.checked.push(reference);
            continue;
        }
        if scratch.checked.contains(&reference) {
            continue;
        }
        if !typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err("opaque type has an unresolved field type");
        }
        if scratch.active.contains(&reference) {
            return Err("opaque type cannot contain recursive by-value storage");
        }
        scratch.active.push(reference);
        scratch.pending.push((reference, true));
        match typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Unit => {}
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                for constraint in typed.type_reference_table.constraints(*constraints) {
                    use crate::source_state::types::TypeConstraintNode;
                    match constraint {
                        TypeConstraintNode::ArithmeticDomain(_) => {}
                        TypeConstraintNode::Domain(domain)
                            if typed.domain_definition(domain.symbol).is_some_and(
                                |definition| {
                                    definition.cleanup_selection.is_none()
                                        && definition.alias.is_none()
                                },
                            ) => {}
                        _ => {
                            return Err(
                                "opaque type field must have a plain lifecycle with no cleanup",
                            );
                        }
                    }
                }
                scratch.pending.push((*base_type, false));
            }
            TypeReferenceNode::FixedArray { element_type, .. }
                if typed.closed_fixed_array_length(reference).is_some() =>
            {
                scratch.pending.push((*element_type, false))
            }
            TypeReferenceNode::Named { .. }
                if typed.primitive_type_reference(reference).is_some() => {}
            TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                let data = typed
                    .closed_data_definition(reference)
                    .ok_or("opaque type requires concrete field types")?;
                if data.supply_mode != DataSupplyMode::CheckedShape
                    || data.cleanup_selection.is_some()
                    || data.properties.multiplicity == Multiplicity::Linear
                {
                    return Err(
                        "opaque type cannot contain fields with independent ownership or cleanup",
                    );
                }
                if copy == OpaqueRepresentationCopyDisposition::CheckedSemanticCopy
                    && data.properties.multiplicity != Multiplicity::Unrestricted
                {
                    return Err(
                        "copyable opaque type must have a structurally copyable underlying type",
                    );
                }
                for member in typed.data_members(data) {
                    match member {
                        DataMember::Field(field) if !field.relevance.is_erased() => {
                            scratch.pending.push((field.type_reference, false))
                        }
                        DataMember::Variant(case) => scratch.pending.extend(
                            typed
                                .data_payload_fields(case)
                                .iter()
                                .filter(|field| !field.relevance.is_erased())
                                .map(|field| (field.type_reference, false)),
                        ),
                        DataMember::Field(_) => {}
                    }
                }
            }
            _ => {
                return Err(
                    "opaque type requires fixed, plain storage in every runtime field and variant",
                );
            }
        }
    }
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
fn form(
    typed: &TypedTrees,
    declarations: &ProductDeclarationLookup<'_>,
    sources: &[(source_text::SourceId, [u8; 32])],
    request: &ProductDeclarationRequest,
    scratch: &mut InertCarrierScratch,
) -> Result<CarrierChoice, String> {
    request.validate_shape()?;
    let [subject, implementation] = request.operands.as_ref() else {
        return Err("opaque representation needs a datum and a named implementation".into());
    };
    if subject.application.is_some() || implementation.application.is_some() {
        return Err("opaque representation operand needs an unapplied declaration".into());
    }
    let opaque = declarations
        .resolve(&subject.path, subject.source_span, ProductOperandRole::Data)
        .and_then(|symbol| typed.data_definition_by_symbol(symbol))
        .ok_or_else(|| {
            format!(
                "opaque representation subject `{}` has no visible data declaration",
                subject.path
            )
        })?;
    if opaque.supply_mode != DataSupplyMode::BoundaryOpaque {
        return Err(format!(
            "selected subject `{}` is not boundary-opaque data",
            subject.path
        ));
    }
    let conformance = declarations
        .resolve(
            &implementation.path,
            implementation.source_span,
            ProductOperandRole::Representation,
        )
        .and_then(|symbol| typed.conformance_by_symbol(symbol))
        .ok_or_else(|| {
            format!(
                "opaque representation `{}` has no visible named implementation",
                implementation.path
            )
        })?;
    if typed.core_vocabulary(conformance.trait_symbol) != Some(CoreVocabulary::OpaqueRepresentation)
    {
        return Err(format!(
            "implementation `{}` must satisfy the bundled OpaqueRepresentation trait",
            implementation.path
        ));
    }
    if !conformance.type_parameters.is_empty()
        || !conformance.lifetime_parameters.is_empty()
        || !conformance.trait_lifetime_arguments.is_empty()
        || !conformance.rows.is_empty()
    {
        return Err("opaque representation needs a closed, memberless implementation".into());
    }
    let [opaque_type, carrier_type] = typed
        .type_reference_table
        .type_reference_handles(conformance.arguments)
    else {
        return Err("opaque representation needs exactly two trait arguments".into());
    };
    if !matches!(typed.type_reference_table.type_reference(*opaque_type), TypeReferenceNode::Named {symbol, ..} if *symbol == opaque.symbol)
        || !opaque.type_parameters.is_empty()
        || !opaque.lifetime_parameters.is_empty()
    {
        return Err(
            "opaque representation implementation represents a different or open datum".into(),
        );
    }
    let carrier = typed
        .closed_data_definition(*carrier_type)
        .ok_or("opaque type has no concrete underlying data type")?;
    let copy = if opaque.properties.multiplicity == Multiplicity::Unrestricted {
        OpaqueRepresentationCopyDisposition::CheckedSemanticCopy
    } else {
        OpaqueRepresentationCopyDisposition::PlacementOnly
    };
    inert_carrier(typed, *carrier_type, copy, scratch)?;
    let nominal = |symbol| {
        typed
            .exact_owner_nominal_identity(symbol, sources)
            .and_then(|id| typed.type_identity_text(id))
            .ok_or("opaque representation declaration has no exact source identity")
    };
    let trait_arguments = [*opaque_type, *carrier_type]
        .into_iter()
        .map(|type_reference| {
            typed
                .exact_owner_type_identity(ExactOwnerTypeIdentityRequest {
                    type_reference,
                    lifetime_scope: None,
                    binders: &[],
                    substitutions: &[],
                    exact_toolchain_sources: sources,
                })
                .and_then(|id| typed.type_identity_text(id))
                .ok_or("opaque representation has an unidentified trait argument")
        })
        .collect::<Result<Vec<_>, _>>()?;
    let bytes = ConformanceIdentityDescription {
        declaration: &nominal(conformance.symbol)?,
        trait_name: &nominal(conformance.trait_symbol)?,
        trait_arguments: &trait_arguments,
        ..Default::default()
    }
    .encoded_bytes();
    let (report_fingerprint, digest) = source_identity_commitments(&bytes);
    Ok(CarrierChoice {
        opaque: opaque.symbol,
        carrier: carrier.symbol,
        carrier_type: *carrier_type,
        copy,
        application: ClosedConformanceApplication {
            declaration: conformance.symbol,
            trait_definition: conformance.trait_symbol,
            trait_arguments,
            report_fingerprint,
            commitment: ClosedConformanceApplicationCommitment::from_digest(digest),
            identity_encoding: Arc::from(bytes),
            ..Default::default()
        },
    })
}

#[cfg(feature = "legacy-typed-trees")]
pub fn collect_opaque_representations(
    typed: &TypedTrees,
    activation: Option<SymbolHandle>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<Vec<OpaqueRepresentationSelection>, Vec<Diagnostic>> {
    let operation = BuildOperation::RepresentationSelection;
    if !has_operation(declared, executed, operation) {
        return Ok(Vec::new());
    }
    let authored = AuthoredRequests::new(typed, declared, operation)?;
    let declarations = ProductDeclarationLookup::new(
        typed,
        &[ProductOperandRole::Data, ProductOperandRole::Representation],
    );
    let sources = typed
        .symbols
        .toolchain_source_identities()
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid),
            ]
        })?;
    let mut carrier_scratch = InertCarrierScratch::default();
    let formations = authored
        .rows
        .iter()
        .map(|row| {
            form(
                typed,
                &declarations,
                sources,
                row.request,
                &mut carrier_scratch,
            )
            .map_err(|reason| {
                refusal(
                    row.request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    reason,
                )
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut selected = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == operation)
    {
        let (index, _, activation) = authored.execution(activation, event)?;
        if event.target.is_some() || event.composition.is_some() {
            return Err(refusal(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "opaque representation selection has an unexpected target or composition argument",
            ));
        }
        let choice = &formations[index];
        selected.push(OpaqueRepresentationSelection::from_validated_application(
            choice.opaque,
            choice.carrier,
            choice.carrier_type,
            choice.application.clone(),
            OpaqueRepresentationLifecycleDisposition::Inert,
            choice.copy,
            OpaqueRepresentationApplicationOrigin::NamedConformance,
            activation,
            typed
                .symbols
                .rejoin_product_occurrence(event.request.source_span),
        ));
    }
    selected.sort_unstable_by_key(|row| (row.opaque().arena_index(), row.opaque().generation()));
    for pair in selected.windows(2) {
        if pair[0].opaque() == pair[1].opaque() {
            return Err(vec![
                Diagnostic::error(format!(
                    "Build selected more than one representation for `{}`",
                    typed.symbols.name(pair[1].opaque())
                ))
                .with_refusal_kind(DriverRefusalKind::DuplicateOpaqueRepresentation)
                .with_source_span(pair[1].source_span()),
            ]);
        }
    }
    Ok(selected)
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests {
    use super::collect_opaque_representations;
    use crate::declaration_selection::{
        BuildOperation, ExecutedProductSelection, ProductDeclarationRequest,
    };
    use crate::source_state::TypedTrees;
    use std::sync::Arc;

    fn request(operation: BuildOperation) -> Arc<ProductDeclarationRequest> {
        Arc::new(ProductDeclarationRequest {
            source_span: source_text::SourceSpan::default(),
            operation,
            operands: Box::new([]),
        })
    }

    fn executed(request: Arc<ProductDeclarationRequest>) -> ExecutedProductSelection {
        ExecutedProductSelection {
            test_group: None,
            static_environment: None,
            target: None,
            request,
            selecting_machine: None,
            composition: None,
        }
    }

    // Preparation installs these choices without walking the Build requests
    // again, so a request with no authored occurrence or no Build activation
    // must be refused here, before it can become a choice.
    #[test]
    fn representation_requests_without_their_original_authority_are_refused() {
        use diagnostics::{DriverRefusalKind, RefusalKind};
        let selection = request(BuildOperation::RepresentationSelection);
        let declared = [Arc::clone(&selection)];
        let ran = [executed(selection)];
        for (declared, ran, expected) in [
            (
                &declared[..],
                &[][..],
                DriverRefusalKind::BuildRequestOccurrenceMissing,
            ),
            (
                &[][..],
                &ran[..],
                DriverRefusalKind::BuildRequestActivationMissing,
            ),
        ] {
            let refusal =
                collect_opaque_representations(&TypedTrees::default(), None, declared, ran)
                    .expect_err("representation request without authority must fail");
            assert_eq!(
                refusal[0].refusal_kind,
                Some(RefusalKind::Driver(expected)),
                "{refusal:?}"
            );
        }
    }

    #[test]
    fn a_build_that_selects_no_representation_owes_no_representation_choice() {
        let audit = request(BuildOperation::ServiceAudit);
        let selected = collect_opaque_representations(
            &TypedTrees::default(),
            Some(symbols::SymbolHandle::invalid()),
            &[Arc::clone(&audit)],
            &[executed(audit)],
        )
        .expect("a Build without a representation selection is admitted");
        assert!(selected.is_empty());
    }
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

        let occ = SourceSpan::new(build_id, Span::new(0, 6));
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
