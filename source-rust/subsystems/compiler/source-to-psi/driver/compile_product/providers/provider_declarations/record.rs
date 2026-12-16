//! Resolve the record chosen by Build against the selected slot application.

use super::{ProviderPlanningContext, ProviderSelectionIdentity, identity};
use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationRequest, ProductOperandRole,
};
use crate::source_state::TypedTrees;
use crate::source_state::product_operand::ProductDeclarationLookup;
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::source_selections::ProductTarget;
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`ProviderSelectionIdentity`] keyed by Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableProviderSelectionIdentity {
    pub symbol: SymbolId,
    pub path: String,
}

/// Side-table counterpart of `ProviderSelection` keyed by Stage 02 [`SymbolId`]s,
/// decoupled from `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableProviderSelection {
    pub subject: SideTableProviderSelectionIdentity,
    pub provider: SideTableProviderSelectionIdentity,
    pub target: Option<ProductTarget>,
    pub source_span: source_text::SourceSpan,
}

/// Resolve a provider slot (boundary trait) or provider implementation
/// (conformance / data / machine) directly from frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`, without `TypedTrees`.
pub(crate) fn resolve_provider_operand_in_syntax(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    path: &str,
    is_subject: bool,
) -> Option<SideTableProviderSelectionIdentity> {
    let tail_name = path.rsplit("::").next().unwrap_or(path);
    let mut matches = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let symbol = resolved.item_symbol(dense_index, handle)?;
            let span = match syntax.root_item(handle) {
                Item::Trait(definition)
                    if is_subject
                        && definition.is_boundary
                        && definition.name.as_str(syntax) == tail_name =>
                {
                    definition.name.source_span()
                }
                Item::Conformance(conformance) if !is_subject => {
                    let alias = conformance
                        .alias
                        .as_ref()
                        .filter(|alias| alias.as_str(syntax) == tail_name)?;
                    alias.source_span()
                }
                Item::Data(data) if !is_subject && data.name.as_str(syntax) == tail_name => {
                    data.name.source_span()
                }
                Item::Machine(machine)
                    if !is_subject && machine.name.as_str(syntax) == tail_name =>
                {
                    machine.name.source_span()
                }
                _ => return None,
            };
            let file = sources.get(span.source_id)?;
            if !sources.source_is_selected(span.source_id)
                || file.dependency_scope != source_provenance::DependencyScope::Product
            {
                return None;
            }
            Some(SideTableProviderSelectionIdentity {
                symbol,
                path: path.to_owned(),
            })
        });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Some(found),
        _ => None,
    }
}

/// Evaluate any computed operation-record constants referenced as Build
/// providers and materialize each evaluated record as its checked conformance.
pub(crate) fn evaluate_computed_provider_constants(
    typed: &mut TypedTrees,
    scope: source_provenance::DependencyScope,
    candidates: &[SymbolHandle],
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
) -> Result<(), Vec<Diagnostic>> {
    let mut pending = Vec::new();
    for &candidate in candidates {
        if let Some(terminal) = typed.pending_computed_record_constant(candidate)
            && !pending.contains(&terminal)
        {
            pending.push(terminal);
        }
    }
    if pending.is_empty() {
        return Ok(());
    }
    let to_evaluate = pending
        .iter()
        .copied()
        .filter(|&symbol| {
            typed
                .const_declaration_by_symbol(symbol)
                .is_some_and(|constant| constant.evaluated_value.is_none())
        })
        .collect::<Vec<_>>();
    if !to_evaluate.is_empty() {
        let mut timings = crate::CompileTimings::default();
        crate::compile_time_invocations::evaluate_demanded_values_with_timings(
            typed,
            &crate::compile_time_invocations::ValueDemand {
                deferred_subject_machines: None,
                compilation: lowered_source_publication::Compilation {
                    declaration_metadata: &[],
                    entries: &[],
                    subjects: &[],
                    purpose: scope,
                    selected: &to_evaluate,
                    bindings: &[],
                    calling: None,
                    providers: None,
                    supplies: &[],
                },
                layout_scopes: &[],
                constant_providers: Default::default(),
                authority: None,
                source_consent: None,
            },
            accounting,
            &mut timings,
        )?;
    }
    for symbol in pending {
        typed
            .materialize_evaluated_record_conformance(symbol)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid),
                ]
            })?;
    }
    Ok(())
}

/// Collect and evaluate any computed provider constants named by `declared` or
/// `executed` Build requests of `operation`.
pub(crate) fn evaluate_provider_request_constants(
    typed: &mut TypedTrees,
    scope: source_provenance::DependencyScope,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    operation: BuildOperation,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
) -> Result<(), Vec<Diagnostic>> {
    let mut requests = declared
        .iter()
        .map(Arc::as_ref)
        .chain(executed.iter().map(|event| event.request.as_ref()))
        .filter(|request| request.operation == operation)
        .peekable();
    if requests.peek().is_none() {
        return Ok(());
    }
    let candidates = {
        let declarations = ProductDeclarationLookup::new(typed, &[ProductOperandRole::Provider]);
        let mut candidates = Vec::new();
        for request in requests {
            let Some(operand) = request.operands.get(1) else {
                continue;
            };
            if let Some(symbol) = declarations.resolve(
                &operand.path,
                operand.source_span,
                ProductOperandRole::Provider,
            ) && typed.const_declaration_by_symbol(symbol).is_some()
                && !candidates.contains(&symbol)
            {
                candidates.push(symbol);
            }
        }
        candidates
    };
    evaluate_computed_provider_constants(typed, scope, &candidates, accounting)
}

pub(super) fn for_slot(
    context: ProviderPlanningContext<'_>,
    slot: &ProviderSelectionIdentity,
    provider: ProviderSelectionIdentity,
) -> Result<(ProviderSelectionIdentity, Vec<SymbolHandle>), Diagnostic> {
    let typed = context.typed;
    let (provider, record_constants) =
        if typed.const_declaration_by_symbol(provider.symbol).is_some() {
            if provider.applied || provider.application.is_valid() {
                return Err(
                    Diagnostic::error("a provider constant takes no static arguments")
                        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid),
                );
            }
            let record = typed
                .named_record_selection(provider.symbol)
                .map_err(|reason| {
                    Diagnostic::error(format!("provider `{}`: {reason}", provider.authored_path))
                        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid)
                })?;
            let implementation = record.implementation().ok_or_else(|| {
                Diagnostic::error(format!(
                    "provider `{}` selects a boundary-slot view rather than a named implementation",
                    provider.authored_path
                ))
                .with_refusal_kind(DriverRefusalKind::ProviderNotNamedImplementation)
            })?;
            if !context.contains(implementation)
                || record
                    .constants
                    .iter()
                    .any(|&constant| !context.contains(constant))
            {
                return Err(Diagnostic::error(
                    "a provider value reaches outside its planning context",
                )
                .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
            }
            (
                identity(context, implementation, &provider.authored_path),
                record.constants,
            )
        } else {
            (provider, Vec::new())
        };
    // provider_selection.md, "Generic selected requirements": "Keep
    // concrete generic arguments in the closure keys rather than collapsing
    // `Stage<1>` and `Stage<2>` to one trait or provider declaration." A
    // provider chosen for `Stage<1>` must therefore satisfy `Stage<1>`
    // itself, not only the trait `Stage`.
    if let Some(selected) = &slot.application_identity {
        let satisfied = satisfied_application(typed, &provider);
        if satisfied.as_ref().is_none_or(|(declaration, application)| {
            *declaration != slot.symbol || application != selected
        }) {
            return Err(Diagnostic::error(format!(
                "provider `{}` does not satisfy the selected application of `{}`: it satisfies `{}` and the choice selects `{selected}`",
                provider.authored_path,
                slot.authored_path,
                satisfied.map_or_else(|| "no complete application".to_owned(), |(_, text)| text),
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderApplicationMismatch));
        }
    }
    Ok((provider, record_constants))
}

/// The application of its trait a provider satisfies: the one typed
/// preparation retained for an applied provider, the declared one for a
/// provider with no parameters of its own.
fn satisfied_application(
    typed: &crate::source_state::TypedTrees,
    provider: &ProviderSelectionIdentity,
) -> Option<(symbols::SymbolHandle, String)> {
    let scope = if provider.applied {
        typed
            .product_operand_applications
            .get(super::source_application(provider.application))
            .scope
            .scope(typed)?
    } else {
        crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
            typed,
            typed.conformance_by_symbol(provider.symbol)?,
        )?
    };
    let identity = scope.portable_application_identity(typed)?;
    Some((
        scope.declaration.symbol,
        typed.type_identity_text(identity)?,
    ))
}
