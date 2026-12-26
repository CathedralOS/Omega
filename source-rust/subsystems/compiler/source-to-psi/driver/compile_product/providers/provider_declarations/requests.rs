// Joins executed Build provider selections to their authored source requests over frozen syntax and resolved side-tables.

use super::record::{SideTableProviderSelection, resolve_provider_operand_in_syntax};
use crate::compile_product::declaration_lookup::authored_requests::{
    SideTableAuthoredRequests, refusal,
};
use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::ExecutedProductSelection;
use crate::declaration_selection::ProductDeclarationRequest;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Joins executed Build provider selections to their authored requests and
/// resolves slot and provider operands over frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
pub fn collect_product_provider_selections_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    names: crate::compile_product::ProductNames<'_>,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    operation: BuildOperation,
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    let sources = names.sources;
    if !declared
        .iter()
        .any(|request| request.operation == operation)
        && !executed
            .iter()
            .any(|event| event.request.operation == operation)
    {
        return Ok(Vec::new());
    }
    let authored = SideTableAuthoredRequests::new_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        declared,
        operation,
    )?;
    let resolve_request =
        |request: &ProductDeclarationRequest,
         target: Option<semantic_vocabulary::source_selections::ProductTarget>,
         composition_mode: semantic_vocabulary::source_selections::CompositionMode|
         -> Result<SideTableProviderSelection, Vec<Diagnostic>> {
            request.validate_shape().map_err(|reason| {
                refusal(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    reason,
                )
            })?;
            let [subject_operand, provider_operand] = request.operands.as_ref() else {
                return Err(refusal(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    "provider selection requires one subject and one provider operand",
                ));
            };
            let Some(subject) = resolve_provider_operand_in_syntax(
                syntax,
                dense_index,
                resolved,
                names,
                subject_operand,
                true,
            )?
            else {
                return Err(refusal(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    format!(
                        "cannot select provider subject `{}` here; it must name one visible boundary trait",
                        subject_operand.path
                    ),
                ));
            };
            let Some(provider) = resolve_provider_operand_in_syntax(
                syntax,
                dense_index,
                resolved,
                names,
                provider_operand,
                false,
            )?
            else {
                return Err(refusal(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    format!(
                        "cannot select provider operand `{}` here; it must name one visible provider declaration",
                        provider_operand.path
                    ),
                ));
            };
            Ok(SideTableProviderSelection {
                subject,
                provider,
                target,
                composition_mode,
                source_span: request.source_span,
            })
        };
    // Validate every authored request upfront so malformed declarations fail
    // closed even when a Build branch did not execute them.
    for row in authored.rows() {
        resolve_request(
            row.request,
            None,
            semantic_vocabulary::source_selections::CompositionMode::Fused,
        )?;
    }
    let mut selections = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == operation)
    {
        if activation.is_none() {
            return Err(refusal(
                &event.request,
                DriverRefusalKind::BuildRequestActivationMissing,
                "provider selection has no authoritative Build activation",
            ));
        }
        let row = authored.lookup_executed(event)?;
        let selection = resolve_request(
            row.request,
            event.target,
            event
                .composition
                .unwrap_or(semantic_vocabulary::source_selections::CompositionMode::Fused),
        )?;
        let slot_app = selection.subject.application.clone();
        let prov_app = selection.provider.application.clone();
        let selection = super::form_provider_selection_from_side_tables(
            super::SideTableProviderScope {
                syntax,
                dense_index,
                resolved,
                sources,
                scope: source_provenance::DependencyScope::Product,
                scope_index: None,
            },
            selection.subject,
            slot_app.as_deref(),
            selection.provider,
            prov_app.as_deref(),
            super::ProviderSelectionContext {
                target: selection.target,
                composition_mode: selection.composition_mode,
                source_span: selection.source_span,
            },
        )
        .map_err(|diagnostic| vec![diagnostic])?
        .selection;
        if !selections.contains(&selection) {
            selections.push(selection);
        }
    }
    Ok(selections)
}
