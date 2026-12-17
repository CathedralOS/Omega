//! Read provider default declarations while their exact typed source is available.
use crate::compile_product::provider_declarations::{
    SideTableProviderSelection, form_provider_selection_from_side_tables,
};
use crate::source_state::provider_declarations::ProviderPlanningContext;
use diagnostics::{Diagnostic, DriverRefusalKind};
use provider_choice_inputs::{ProviderSelection, TargetProviderDefaults};
use semantic_vocabulary::source_selections::CompositionMode;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::expression::ExpressionNode;
use syntax_trees::item::Item;
use syntax_trees::statement::StatementNode;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`TargetProviderDefaults`] keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableTargetProviderDefaults {
    pub target: Option<String>,
    pub machines: Vec<SymbolId>,
    pub selections: Vec<SideTableProviderSelection>,
}

/// Side-table counterpart of [`retain_provider_defaults`]: harvests every
/// `Type::provider_defaults` machine in `scope` directly over frozen
/// `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
#[allow(dead_code)]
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
        let is_provider_defaults = (machine.attached_data.is_some()
            && machine_name == "provider_defaults")
            || machine_name.ends_with("::provider_defaults");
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

/// "The selected target package supplies ordinary named default provider
/// implementations" (`wiki/spec/build/provider_selection.md`,
/// "Declaration and choice"). A package declares them in a machine named
/// `Type::provider_defaults`, whose body is a list of
/// `Type::select_provider::<Slot, Provider>(defaults)` calls. Each call
/// becomes one selection, read from the typed trees: this is source
/// policy, not code the Product runs. Machines of one target share a
/// row, and rows come out ordered by target.
#[cfg(feature = "legacy-typed-trees")]
pub fn retain_provider_defaults(
    context: ProviderPlanningContext<'_>,
) -> Result<Vec<TargetProviderDefaults>, Vec<Diagnostic>> {
    let mut rows: Vec<TargetProviderDefaults> = Vec::new();
    for machine in context.typed.machines().iter().filter(|machine| {
        machine.purpose == crate::source_state::machine::MachinePurpose::ProviderDefaults
            && context.contains(machine.symbol)
    }) {
        let target: Option<String> = None;
        let selections = defaults::harvest(context, machine)?;
        match rows.iter_mut().find(|row| row.target == target) {
            Some(row) => {
                row.machines.push(machine.symbol);
                row.selections.extend(selections);
            }
            None => rows.push(TargetProviderDefaults {
                target,
                machines: vec![machine.symbol],
                selections,
            }),
        }
    }
    rows.sort_by(|left, right| left.target.cmp(&right.target));
    Ok(rows)
}

/// Reads the selections one `provider_defaults` machine declares.
///
/// Every statement must form a selection. Report an explicit composition
/// mode or an applied slot or provider at its authored occurrence.
#[cfg(feature = "legacy-typed-trees")]
mod defaults {
    use super::{CompositionMode, ProviderPlanningContext, ProviderSelection};
    use crate::compile_product::provider_declarations::{form, identity};
    use crate::source_state::expression::{ExpressionNode, StaticMachineArgument};
    use crate::source_state::machine::Machine;
    use crate::source_state::product_operand::{ProductOperandKind, resolve_product_operand};
    use crate::source_state::statement::StatementNode;
    use crate::source_symbols::JoinedPath;
    use diagnostics::{Diagnostic, DriverRefusalKind};

    /// One `select_provider` call as its statement holds it.
    struct Call<'typed> {
        target: &'typed str,
        resolved: bool,
        arguments: &'typed [StaticMachineArgument],
        values: usize,
        source_span: source_text::SourceSpan,
    }

    pub(super) fn harvest(
        context: ProviderPlanningContext<'_>,
        machine: &Machine,
    ) -> Result<Vec<ProviderSelection>, Vec<Diagnostic>> {
        let typed = context.typed;
        let name = machine.name.as_str();
        let refuse = |what: &str, source_span: source_text::SourceSpan| {
            vec![
                Diagnostic::error(format!(
                    "no product route yet: source provider defaults: `{name}` {what}"
                ))
                .with_refusal_kind(DriverRefusalKind::ProviderDefaultInvalid)
                .with_source_span(source_span),
            ]
        };
        let mut selections: Vec<ProviderSelection> = Vec::new();
        for state in typed.machine_states(machine) {
            for statement in typed.statement_table.statements(state.statement_nodes) {
                let call = match statement {
                    StatementNode::Call(call) => Call {
                        target: call.target.as_str(),
                        resolved: call.target_symbol.is_valid(),
                        arguments: &call.machine_arguments,
                        values: typed
                            .statement_table
                            .expression_handles(call.arguments)
                            .len(),
                        source_span: call.source_span,
                    },
                    StatementNode::Expression(expression)
                    | StatementNode::Evaluate { expression, .. } => {
                        let source_span = typed.expression_table.source_span(*expression);
                        match typed.expression_table.expression(*expression) {
                            ExpressionNode::Call(call) => Call {
                                target: call.target.as_str(),
                                resolved: call.target_symbol.is_valid(),
                                arguments: &call.machine_arguments,
                                values: typed
                                    .expression_table
                                    .expression_handles(call.arguments)
                                    .len(),
                                source_span,
                            },
                            _ => {
                                return Err(refuse(
                                    "holds a statement that is not a `select_provider` call",
                                    source_span,
                                ));
                            }
                        }
                    }
                    _ => {
                        return Err(refuse(
                            "holds a statement that is not a `select_provider` call",
                            typed
                                .symbols
                                .symbol_source_span(machine.symbol)
                                .unwrap_or_default(),
                        ));
                    }
                };
                // Typing leaves the selection intrinsic unresolved; a
                // call that resolved to a machine is an ordinary call.
                if call.target != "select_provider" || call.resolved {
                    return Err(refuse(
                        "holds a statement that is not a `select_provider` call",
                        call.source_span,
                    ));
                }
                let [slot, provider] = call.arguments else {
                    return Err(refuse(
                        "selects a provider without exactly a slot and a provider",
                        call.source_span,
                    ));
                };
                // The one value argument is the defaults value itself. A
                // second one is an explicit `CompositionMode`.
                if call.values != 1 {
                    return Err(refuse(
                        "selects a provider with an explicit composition mode",
                        call.source_span,
                    ));
                }
                if slot.application.is_some() || provider.application.is_some() {
                    return Err(refuse(
                        "selects a slot or provider applied to static arguments",
                        call.source_span,
                    ));
                }
                let origin =
                    crate::compile_product::declaration_lookup::capture_build_selection_origin(
                        &typed.symbols,
                        machine.symbol,
                        machine.symbol,
                        call.source_span,
                        None,
                    )
                    .map_err(|reason| refuse(reason, call.source_span))?;
                let slot_symbol = resolve_product_operand(
                    typed,
                    slot,
                    call.source_span,
                    ProductOperandKind::BoundarySubject,
                )
                .ok_or_else(|| refuse(&format!(
                    "subject `{}` does not resolve to an exact boundary trait or requirement visible here",
                    slot.path.joined_path(),
                ), call.source_span))?;
                let provider_symbol = resolve_product_operand(
                    typed,
                    provider,
                    call.source_span,
                    ProductOperandKind::Provider,
                )
                .ok_or_else(|| {
                    refuse(
                        &format!(
                            "provider `{}` does not resolve to an exact declaration visible here",
                            provider.path.joined_path(),
                        ),
                        call.source_span,
                    )
                })?;
                let slot = identity(context, slot_symbol, &slot.path.joined_path());
                let provider = identity(context, provider_symbol, &provider.path.joined_path());
                let selection = form(
                    context,
                    slot,
                    provider,
                    origin,
                    None,
                    CompositionMode::Fused,
                )
                .map_err(|diagnostic| vec![diagnostic.with_source_span(call.source_span)])?;
                if let Some(existing) = selections
                    .iter()
                    .find(|existing| existing.subject.same_declaration_as(&selection.subject))
                    && existing.provider_type.symbol != selection.provider_type.symbol
                {
                    return Err(vec![
                        Diagnostic::error(format!(
                            "build selects two provider types for slot `{}`: `{}` and `{}`",
                            selection.subject.canonical_path(),
                            existing.provider_type.canonical_path,
                            selection.provider_type.canonical_path,
                        ))
                        .with_refusal_kind(DriverRefusalKind::ConflictingProviders)
                        .with_source_span(call.source_span),
                    ]);
                }
                selections.push(selection);
            }
        }
        Ok(selections)
    }
}
