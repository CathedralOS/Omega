// Executed-only Product admission for `Build::require_wire_compatibility`:
// validates root-Build authority, resolves the 4 nominal Product `data`
// operands `(Edge, Lineage, Local, Peer)` to unique visible Stage 02 symbols,
// encodes the closed 5-fact bitmask, and enforces the post-resolution
// soundness gate until Wave 17B directional evaluation lands.

use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationOperand, ProductDeclarationRequest,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::PackageKeyIdentity;
use semantic_vocabulary::source_selections::WireCompatibilityFact;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

pub const WIRE_FACT_READABLE: u8 = 1u8 << (WireCompatibilityFact::Readable as u8);
pub const WIRE_FACT_WRITABLE: u8 = 1u8 << (WireCompatibilityFact::Writable as u8);
pub const WIRE_FACT_PRESERVE_UNKNOWN: u8 = 1u8 << (WireCompatibilityFact::PreserveUnknown as u8);
pub const WIRE_FACT_CANONICAL: u8 = 1u8 << (WireCompatibilityFact::Canonical as u8);
pub const WIRE_FACT_COMPLETE_MIGRATION: u8 =
    1u8 << (WireCompatibilityFact::CompleteMigration as u8);
pub const WIRE_FACT_ALL_KNOWN: u8 = WIRE_FACT_READABLE
    | WIRE_FACT_WRITABLE
    | WIRE_FACT_PRESERVE_UNKNOWN
    | WIRE_FACT_CANONICAL
    | WIRE_FACT_COMPLETE_MIGRATION;

/// Resolved executed `Build::require_wire_compatibility` directional demand
/// keyed by Stage 02 [`SymbolId`]s and the closed 5-fact bitmask.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedWireCompatibilityDemand {
    pub edge_symbol: SymbolId,
    pub lineage_symbol: SymbolId,
    pub local_symbol: SymbolId,
    pub peer_symbol: SymbolId,
    pub demanded_facts_mask: u8,
    pub source_span: source_text::SourceSpan,
}

fn refuse(
    request: &ProductDeclarationRequest,
    kind: DriverRefusalKind,
    reason: impl Into<String>,
) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(kind)
            .with_source_span(request.source_span),
    ]
}

fn activation_package_identity(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: SymbolId,
) -> Option<PackageKeyIdentity> {
    for &handle in syntax.root_item_handles() {
        let Item::Machine(machine) = syntax.root_item(handle) else {
            continue;
        };
        if resolved.item_symbol(dense_index, handle) == Some(activation) {
            return sources
                .get(machine.name.source_span().source_id)
                .and_then(|file| file.package_identity);
        }
    }
    None
}

fn build_product_data_index(
    syntax: &SyntaxTrees,
    sources: &crate::source_inputs::SourceMap,
) -> super::super::declaration_lookup::RootNameIndex {
    let mut index = super::super::declaration_lookup::RootNameIndex::new();
    for &handle in syntax.root_item_handles() {
        if let Item::Data(definition) = syntax.root_item(handle) {
            let span = definition.name.source_span();
            if sources.source_is_selected(span.source_id)
                && sources.get(span.source_id).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                })
            {
                index.insert(definition.name.as_str(syntax), handle);
            }
        }
    }
    index
}

fn resolve_nominal_data_operand(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    data_index: &super::super::declaration_lookup::RootNameIndex,
    request: &ProductDeclarationRequest,
    operand: &ProductDeclarationOperand,
    role_label: &str,
) -> Result<SymbolId, Vec<Diagnostic>> {
    if operand.application.is_some() {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "wire compatibility {role_label} operand `{}` must name an unapplied Product `data` declaration",
                operand.path
            ),
        ));
    }
    let scope = super::super::declaration_lookup::SideTableProductScope::new(
        sources,
        resolved,
        operand.source_span,
        &operand.path,
    );
    let mut matches = data_index
        .iter_named(scope.leaf_name())
        .filter_map(|handle| {
            let Item::Data(definition) = syntax.root_item(handle) else {
                return None;
            };
            let name = definition.name.as_str(syntax);
            let span = definition.name.source_span();
            if !scope.contains(sources, name, span, definition.is_public) {
                return None;
            }
            resolved.item_symbol(dense_index, handle)
        });
    match (matches.next(), matches.next()) {
        (Some(symbol), None) => Ok(symbol),
        (Some(_), Some(_)) => Err(refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "wire compatibility {role_label} operand `{}` is ambiguous across visible Product `data` declarations",
                operand.path
            ),
        )),
        (None, _) => Err(refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "wire compatibility {role_label} operand `{}` must name one visible Product `data` declaration",
                operand.path
            ),
        )),
    }
}

fn verify_root_build_origin(
    sources: &crate::source_inputs::SourceMap,
    span: source_text::SourceSpan,
    effective_root_package: Option<PackageKeyIdentity>,
    request: &ProductDeclarationRequest,
) -> Result<(), Vec<Diagnostic>> {
    let origin_file = sources
        .get(span.source_id)
        .and_then(|original| sources.rejoined_source_id(original))
        .and_then(|rejoined| sources.get(rejoined));
    let Some(file) = origin_file else {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestAuthorInvalid,
            "wire compatibility demand must originate from a Build-scope source",
        ));
    };
    if file.dependency_scope != source_provenance::DependencyScope::Build {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestAuthorInvalid,
            "wire compatibility demand must originate from a Build-scope source",
        ));
    }
    if let Some(root_pkg) = effective_root_package
        && file.package_identity != Some(root_pkg)
    {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestAuthorInvalid,
            "wire compatibility demands may only be registered by the root Build, not a non-root dependency",
        ));
    }
    Ok(())
}

/// Resolves ONLY executed `BuildOperation::WireCompatibilityRequest`
/// selections; unexecuted declared calls demand nothing and produce an empty
/// slice.
pub(super) fn resolve_executed_wire_compatibility_demands(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    root_package: Option<PackageKeyIdentity>,
    executed: &[ExecutedProductSelection],
) -> Result<Box<[SideTableAdmittedWireCompatibilityDemand]>, Vec<Diagnostic>> {
    let mut demands: Vec<SideTableAdmittedWireCompatibilityDemand> = Vec::new();
    let mut data_index: Option<super::super::declaration_lookup::RootNameIndex> = None;
    let mut effective_root_cache: Option<Option<PackageKeyIdentity>> = None;

    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::WireCompatibilityRequest)
    {
        let Some(activation_symbol) = activation else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestActivationMissing,
                "wire compatibility demand has no authoritative Build activation",
            ));
        };
        if event.target.is_some() || event.composition.is_some() || event.test_group.is_some() {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "wire compatibility demand accepts no target, composition mode, or test group configuration",
            ));
        }

        let effective_root_package = *effective_root_cache.get_or_insert_with(|| {
            root_package.or_else(|| {
                activation_package_identity(
                    syntax,
                    dense_index,
                    resolved,
                    sources,
                    activation_symbol,
                )
            })
        });
        verify_root_build_origin(
            sources,
            event.request.source_span,
            effective_root_package,
            &event.request,
        )?;
        if let Some(selecting_span) = event.selecting_machine {
            verify_root_build_origin(
                sources,
                selecting_span,
                effective_root_package,
                &event.request,
            )?;
            let author = super::super::declaration_lookup::authored_requests::resolve_build_author_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                selecting_span,
            )
            .or_else(|| {
                super::super::declaration_lookup::authored_requests::resolve_build_author_in_syntax(
                    syntax,
                    dense_index,
                    resolved,
                    sources,
                    event.request.source_span,
                )
            });
            if author.is_none() {
                return Err(refuse(
                    &event.request,
                    DriverRefusalKind::BuildRequestAuthorInvalid,
                    "executed wire compatibility demand has no authoritative root Build author",
                ));
            }
        }

        event.request.validate_shape().map_err(|reason| {
            refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [edge_op, lineage_op, local_op, peer_op, fact_ops @ ..] =
            event.request.operands.as_ref()
        else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "wire compatibility demand requires 4 nominal `data` operands and at least 1 directional fact",
            ));
        };

        let mut demanded_facts_mask = 0u8;
        for fact_operand in fact_ops {
            let Some(fact) = WireCompatibilityFact::from_name(&fact_operand.path) else {
                return Err(refuse(
                    &event.request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    format!("unknown wire compatibility fact `{}`", fact_operand.path),
                ));
            };
            let bit = 1u8 << (fact as u8);
            if (demanded_facts_mask & bit) != 0 {
                return Err(refuse(
                    &event.request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    format!(
                        "wire compatibility fact `{}` is requested twice",
                        fact_operand.path
                    ),
                ));
            }
            demanded_facts_mask |= bit;
        }
        if demanded_facts_mask == 0 || (demanded_facts_mask & !WIRE_FACT_ALL_KNOWN) != 0 {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "wire compatibility demand requires at least one known directional fact",
            ));
        }

        let index = data_index.get_or_insert_with(|| build_product_data_index(syntax, sources));
        let edge_symbol = resolve_nominal_data_operand(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            &event.request,
            edge_op,
            "edge",
        )?;
        let lineage_symbol = resolve_nominal_data_operand(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            &event.request,
            lineage_op,
            "lineage",
        )?;
        let local_symbol = resolve_nominal_data_operand(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            &event.request,
            local_op,
            "local schema",
        )?;
        let peer_symbol = resolve_nominal_data_operand(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            &event.request,
            peer_op,
            "peer schema",
        )?;

        let admitted = SideTableAdmittedWireCompatibilityDemand {
            edge_symbol,
            lineage_symbol,
            local_symbol,
            peer_symbol,
            demanded_facts_mask,
            source_span: event.request.source_span,
        };
        if !demands.iter().any(|existing| {
            existing.edge_symbol == admitted.edge_symbol
                && existing.lineage_symbol == admitted.lineage_symbol
                && existing.local_symbol == admitted.local_symbol
                && existing.peer_symbol == admitted.peer_symbol
                && existing.demanded_facts_mask == admitted.demanded_facts_mask
        }) {
            demands.push(admitted);
        }
    }

    Ok(demands.into_boxed_slice())
}

/// Post-resolution soundness gate: never allow an executed directional wire
/// compatibility demand to silently succeed before Wave 17B evaluation lands.
pub(crate) fn enforce_wire_compatibility_demands(
    demands: &[SideTableAdmittedWireCompatibilityDemand],
) -> Result<(), Vec<Diagnostic>> {
    if let Some(first) = demands.first() {
        return Err(vec![
            Diagnostic::error("wire compatibility directional evaluation pending Wave 17B")
                .with_refusal_kind(DriverRefusalKind::UnsupportedBuildOperation)
                .with_source_span(first.source_span),
        ]);
    }
    Ok(())
}
