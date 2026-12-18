// Support harvester that reads authored `Type::provider_defaults` machines directly from frozen `SyntaxTrees` + `ResolvedSideTable`.
use crate::compile_product::provider_declarations::{
    SideTableProviderSelection, form_provider_selection_from_side_tables,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::source_selections::CompositionMode;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::Item;
use syntax_trees::statement::StatementNode;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`TargetProviderDefaults`] keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableTargetProviderDefaults {
    pub target: Option<String>, // Optional target qualifier; `None` applies across targets.
    pub machines: Vec<SymbolId>, // Stage 02 symbols of the `provider_defaults` machines harvested into this row.
    pub selections: Vec<SideTableProviderSelection>, // Validated default provider bindings from those machines.
}

/// Side-table counterpart of [`retain_provider_defaults`]: harvests every
/// `Type::provider_defaults` machine in `scope` directly over frozen
/// `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
pub fn retain_provider_defaults_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
) -> Result<Vec<SideTableTargetProviderDefaults>, Vec<Diagnostic>> {
    let mut rows: Vec<SideTableTargetProviderDefaults> = Vec::new();
    for &handle in syntax.root_item_handles() {
        let Item::Machine(machine) = syntax.root_item(handle) else {
            continue;
        };
        let machine_name = machine.name.as_str(syntax);
        let is_provider_defaults =
            machine.attached_data.is_some() && machine_name == "provider_defaults";
        if !is_provider_defaults {
            continue;
        }
        let machine_span = machine.name.source_span();
        let Some(file) = sources.get(machine_span.source_id) else {
            continue;
        };
        if !sources.source_is_selected(machine_span.source_id) || file.dependency_scope != scope {
            continue;
        }
        let Some(machine_symbol) = resolved.item_symbol(dense_index, handle) else {
            continue;
        };
        let selections =
            harvest_side_table_defaults(syntax, dense_index, resolved, sources, scope, machine)?;
        let target: Option<String> = None;
        match rows.iter_mut().find(|row| row.target == target) {
            Some(row) => {
                row.machines.push(machine_symbol);
                row.selections.extend(selections);
            }
            None => rows.push(SideTableTargetProviderDefaults {
                target,
                machines: vec![machine_symbol],
                selections,
            }),
        }
    }
    rows.sort_by(|left, right| left.target.cmp(&right.target));
    Ok(rows)
}

fn harvest_side_table_defaults(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    machine: &syntax_trees::item::Machine,
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    let machine_name = machine.name.as_str(syntax);
    let machine_span = machine.name.source_span();
    let refuse = |what: &str, source_span: source_text::SourceSpan| {
        vec![
            Diagnostic::error(format!(
                "no product route yet: source provider defaults: `{machine_name}` {what}"
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderDefaultInvalid)
            .with_source_span(source_span),
        ]
    };
    let mut selections: Vec<SideTableProviderSelection> = Vec::new();
    for &state_handle in syntax.items.state_handles(machine.states) {
        let state = syntax.items.state(state_handle);
        for &statement_handle in syntax.items.statements(state.statements) {
            let (call_expr_handle, call) = match syntax.statements.statement(statement_handle) {
                StatementNode::Call(call) => (call.expression, call.call(syntax)),
                StatementNode::Expression(expression) => {
                    let ExpressionNode::Call(call) = syntax.expressions.expression(*expression)
                    else {
                        return Err(refuse(
                            "holds a statement that is not a `select_provider` call",
                            syntax.expressions.source_span(*expression),
                        ));
                    };
                    (*expression, call.as_ref())
                }
                _ => {
                    return Err(refuse(
                        "holds a statement that is not a `select_provider` call",
                        machine_span,
                    ));
                }
            };
            let call_span = syntax.expressions.source_span(call_expr_handle);
            // `select_provider` inside `provider_defaults` is a compiler
            // directive, not a user-defined machine call; if Stage 02 resolved
            // the callee to a user symbol, refuse it.
            let call_resolved = resolved
                .expression_symbol(dense_index, call_expr_handle)
                .is_some();
            if call.target.as_str(syntax) != "select_provider" || call_resolved {
                return Err(refuse(
                    "holds a statement that is not a `select_provider` call",
                    call_span,
                ));
            }
            let [slot_arg, provider_arg] = call.machine_arguments.as_ref() else {
                return Err(refuse(
                    "selects a provider without exactly a slot and a provider",
                    call_span,
                ));
            };
            if syntax.expressions.expression_handles(call.arguments).len() != 1 {
                return Err(refuse(
                    "selects a provider with an explicit composition mode",
                    call_span,
                ));
            }
            if slot_arg.application.is_some() || provider_arg.application.is_some() {
                return Err(refuse(
                    "selects a slot or provider applied to static arguments",
                    call_span,
                ));
            }
            let slot_path = slot_arg
                .selected_name(syntax)
                .map(|ident| ident.as_str(syntax).to_owned())
                .unwrap_or_default();
            let provider_path = provider_arg
                .selected_name(syntax)
                .map(|ident| ident.as_str(syntax).to_owned())
                .unwrap_or_default();
            let slot = crate::compile_product::provider_declarations::resolve_provider_operand_in_scope(
                syntax,
                dense_index,
                resolved,
                sources,
                scope,
                &slot_path,
                true,
            )
            .ok_or_else(|| {
                refuse(
                    &format!(
                        "subject `{slot_path}` does not resolve to an exact boundary trait or requirement visible here"
                    ),
                    call_span,
                )
            })?;
            let provider = crate::compile_product::provider_declarations::resolve_provider_operand_in_scope(
                syntax,
                dense_index,
                resolved,
                sources,
                scope,
                &provider_path,
                false,
            )
            .ok_or_else(|| {
                refuse(
                    &format!(
                        "provider `{provider_path}` does not resolve to an exact declaration visible here"
                    ),
                    call_span,
                )
            })?;
            let formed = form_provider_selection_from_side_tables(
                syntax,
                dense_index,
                resolved,
                sources,
                scope,
                slot,
                None,
                provider,
                None,
                None,
                CompositionMode::Fused,
                call_span,
            )
            .map_err(|diagnostic| vec![diagnostic.with_source_span(call_span)])?;
            if let Some(existing) = selections
                .iter()
                .find(|existing| existing.subject.symbol == formed.selection.subject.symbol)
                && existing.provider.symbol != formed.selection.provider.symbol
            {
                return Err(vec![
                    Diagnostic::error(format!(
                        "build selects two provider types for slot `{}`: `{}` and `{}`",
                        formed.selection.subject.path,
                        existing.provider.path,
                        formed.selection.provider.path,
                    ))
                    .with_refusal_kind(DriverRefusalKind::ConflictingProviders)
                    .with_source_span(call_span),
                ]);
            }
            selections.push(formed.selection);
        }
    }
    Ok(selections)
}
