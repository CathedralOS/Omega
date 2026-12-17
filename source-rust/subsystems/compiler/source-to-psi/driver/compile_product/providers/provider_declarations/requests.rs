//! Join completed Build choices to the source requests that authorized them.
//! Targets and composition come from execution; source supplies the exact slot,
//! provider, and lexical author. Nothing here executes or accepts a provider body.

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

/// Side-table counterpart of [`collect_product_provider_selections`]: joins
/// executed Build provider selections to their authored requests and resolves
/// slot/provider operands directly over frozen `SyntaxTrees` + `ResolvedSideTable`
/// + `SourceMap`, with zero `TypedTrees` dependency.
#[allow(clippy::too_many_arguments)]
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
    let resolve_request = |request: &ProductDeclarationRequest,
                           target: Option<
        semantic_vocabulary::source_selections::ProductTarget,
    >|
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
        ) else {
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
        ) else {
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
            source_span: request.source_span,
        })
    };
    for row in authored.rows() {
        resolve_request(row.request, None)?;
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
        let selection = resolve_request(row.request, event.target)?;
        if !selections.contains(&selection) {
            selections.push(selection);
        }
    }
    Ok(selections)
}
