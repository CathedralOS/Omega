//! Resolve the record chosen by Build against the selected slot application.

use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationRequest,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::source_selections::ProductTarget;
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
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
    names: crate::compile_product::ProductNames<'_>,
    operand: &crate::declaration_selection::ProductDeclarationOperand,
    is_subject: bool,
) -> Option<SideTableProviderSelectionIdentity> {
    let (source, name) = names
        .resolve(operand.source_span.source_id, &operand.path)
        .ok()?;
    let mut found = resolve_provider(
        syntax,
        dense_index,
        resolved,
        names.sources,
        source_provenance::DependencyScope::Product,
        name,
        is_subject,
        source,
    )?;
    found.path.clone_from(&operand.path);
    Some(found)
}

/// Scope-parameterized side-table operand lookup over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`.
pub(crate) fn resolve_provider_operand_in_scope(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    path: &str,
    is_subject: bool,
) -> Option<SideTableProviderSelectionIdentity> {
    resolve_provider(
        syntax,
        dense_index,
        resolved,
        sources,
        scope,
        path,
        is_subject,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn resolve_provider(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    path: &str,
    is_subject: bool,
    target: Option<source_text::SourceId>,
) -> Option<SideTableProviderSelectionIdentity> {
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
                        && definition.name.as_str(syntax) == path =>
                {
                    definition.name.source_span()
                }
                Item::Machine(machine)
                    if is_subject
                        && (machine.boundary || machine.bodyless)
                        && machine.name.as_str(syntax) == path =>
                {
                    machine.name.source_span()
                }
                Item::Conformance(conformance) if !is_subject => {
                    let alias = conformance
                        .alias
                        .as_ref()
                        .filter(|alias| alias.as_str(syntax) == path)?;
                    alias.source_span()
                }
                Item::Const(constant)
                    if !is_subject && constant.declaration.name.as_str(syntax) == path =>
                {
                    constant.declaration.name.source_span()
                }
                Item::Data(data) if !is_subject && data.name.as_str(syntax) == path => {
                    data.name.source_span()
                }
                Item::Machine(machine) if !is_subject && machine.name.as_str(syntax) == path => {
                    machine.name.source_span()
                }
                _ => return None,
            };
            let file = sources.get(span.source_id)?;
            if target.is_some_and(|source| source != span.source_id)
                || !sources.source_is_selected(span.source_id)
                || file.dependency_scope != scope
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

/// Find the root item handle and source span for `symbol` within `scope`.
pub(crate) fn item_in_scope(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    symbol: SymbolId,
) -> Option<(syntax_trees::item::ItemHandle, source_text::SourceSpan)> {
    for &handle in syntax.root_item_handles() {
        if resolved.item_symbol(dense_index, handle) != Some(symbol) {
            continue;
        }
        let span = match syntax.root_item(handle) {
            Item::Trait(definition) => definition.name.source_span(),
            Item::Conformance(conformance) => conformance.alias.as_ref().map_or_else(
                || conformance.trait_name.source_span(),
                |alias| alias.source_span(),
            ),
            Item::Machine(machine) => machine.name.source_span(),
            Item::Data(data) => data.name.source_span(),
            Item::Const(constant) => constant.declaration.name.source_span(),
            Item::TypeAlias(alias) => alias.name.source_span(),
            Item::Domain(domain) => domain.name.source_span(),
            Item::Capability(capability) => capability.name.source_span(),
            Item::Proposition(proposition) => proposition.name.source_span(),
            Item::Measure(_) | Item::Package(_) | Item::Use(_) => return None,
        };
        let file = sources.get(span.source_id)?;
        if sources.source_is_selected(span.source_id) && file.dependency_scope == scope {
            return Some((handle, span));
        }
    }
    None
}

/// Side-table counterpart of [`evaluate_provider_request_constants`]: collects
/// every `Item::Const` provider operand referenced by `declared` or `executed`
/// Build requests of `operation` within `scope`, refusing applied provider
/// constants fail-closed.
#[allow(dead_code)]
pub(crate) fn collect_provider_request_constants_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    operation: BuildOperation,
) -> Result<Vec<SymbolId>, Vec<Diagnostic>> {
    let mut constants = Vec::new();
    for request in declared
        .iter()
        .map(Arc::as_ref)
        .chain(executed.iter().map(|event| event.request.as_ref()))
        .filter(|request| request.operation == operation)
    {
        let Some(provider_operand) = request.operands.get(1) else {
            continue;
        };
        let Some(found) = resolve_provider_operand_in_scope(
            syntax,
            dense_index,
            resolved,
            sources,
            scope,
            &provider_operand.path,
            false,
        ) else {
            continue;
        };
        let Some((handle, _)) =
            item_in_scope(syntax, dense_index, resolved, sources, scope, found.symbol)
        else {
            continue;
        };
        if matches!(syntax.root_item(handle), Item::Const(_)) {
            if provider_operand.application.is_some() {
                return Err(vec![
                    Diagnostic::error("a provider constant takes no static arguments")
                        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid)
                        .with_source_span(provider_operand.source_span),
                ]);
            }
            if !constants.contains(&found.symbol) {
                constants.push(found.symbol);
            }
        }
    }
    Ok(constants)
}

/// Side-table counterpart of [`for_slot`]: verifies that `provider` resolves to
/// a named conformance in `scope` (never a `data` declaration, and never a
/// `const` carrying static arguments) and returns its conformance item handle.
#[allow(dead_code)]
pub(super) fn validate_provider_for_slot_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    provider: &SideTableProviderSelectionIdentity,
    provider_is_applied: bool,
) -> Result<syntax_trees::item::ItemHandle, Diagnostic> {
    let Some((handle, _)) = item_in_scope(
        syntax,
        dense_index,
        resolved,
        sources,
        scope,
        provider.symbol,
    ) else {
        return Err(Diagnostic::error(format!(
            "provider selection `{}` is outside the {:?} planning context",
            provider.path, scope
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    };
    match syntax.root_item(handle) {
        Item::Conformance(conformance) if conformance.alias.is_some() => Ok(handle),
        Item::Const(_) => {
            if provider_is_applied {
                Err(
                    Diagnostic::error("a provider constant takes no static arguments")
                        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid),
                )
            } else {
                Err(Diagnostic::error(format!(
                    "provider `{}` requires compile-time record evaluation before selection",
                    provider.path
                ))
                .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid))
            }
        }
        _ => Err(Diagnostic::error(format!(
            "provider selection `{}` is not a static operation record from a named implementation; a data type is not a provider value",
            provider.path
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderNotNamedImplementation)),
    }
}
