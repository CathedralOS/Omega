use crate::source_symbols::SymbolTable;
use arena::Arena;
use symbols::{SymbolHandle, SymbolKind};

use crate::resolution::names::expressions::{
    assign_expression_span_symbols, assign_statement_expression_symbols,
};
use crate::resolution::names::paths::resolve_lexical_members;
use crate::resolution::names::scopes::MachineScope;

pub(in crate::resolution::names) fn assign_transition_target_symbols(
    machine: &MachineScope<'_>,
    parameters: &[crate::source_resolved::signature::StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut crate::source_resolved::expression::ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    statement_path_members: &mut Arena<crate::source_resolved::name::DiagnosticName>,
    target: &mut crate::source_resolved::statement::TransitionTarget,
    symbols: &SymbolTable,
) {
    let crate::source_resolved::statement::TransitionTarget::Named(named) = target else {
        if let crate::source_resolved::statement::TransitionTarget::Value(expression) = target {
            assign_statement_expression_symbols(
                symbols,
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                *expression,
            );
        }
        return;
    };

    assign_statement_expression_symbols(
        symbols,
        machine,
        parameters,
        state_symbol,
        expression_table,
        child_type_references,
        named.callee,
    );
    if crate::source_resolved::callable_values::callee_uses_value_binding(
        symbols,
        expression_table,
        named.callee,
    ) && let Some(member) = statement_path_members.span_or_empty(named.path).last()
    {
        let expression =
            terminal_call_expression(expression_table, named, member, Default::default());
        *target = crate::source_resolved::statement::TransitionTarget::Value(expression);
        assign_statement_expression_symbols(
            symbols,
            machine,
            parameters,
            state_symbol,
            expression_table,
            child_type_references,
            expression,
        );
        return;
    }

    named.receiver_symbol = SymbolHandle::invalid();
    named.head_symbol = SymbolHandle::invalid();
    named.symbol = SymbolHandle::invalid();
    assign_expression_span_symbols(
        symbols,
        machine,
        parameters,
        state_symbol,
        expression_table,
        child_type_references,
        named.arguments,
    );

    let path = statement_path_members.span_or_empty(named.path);
    let target_name = path.last().cloned();
    named.unresolved_name = if let Some((target, receiver)) = path.split_last() {
        crate::resolution::names::expressions::unresolved_call_name(
            symbols, machine, parameters, receiver, target,
        )
    } else {
        Default::default()
    };

    if path.len() == 1
        && let Some(target_name) = target_name.as_ref()
    {
        let target_symbol = super::calls::resolve_call_target_symbol(
            machine,
            parameters,
            false,
            SymbolHandle::invalid(),
            target_name,
            child_type_references,
            symbols,
        );
        if target_symbol.is_valid() {
            let invocation = terminal_call_target(symbols, target_symbol);
            named.head_symbol = invocation;
            named.symbol = invocation;
            return;
        }
    }

    let (head_symbol, symbol) = resolve_lexical_members(symbols, machine, parameters, path);
    named.head_symbol = head_symbol;
    if path.len() >= 2 {
        let (receiver_head, receiver) =
            resolve_lexical_members(symbols, machine, parameters, &path[..path.len() - 1]);
        named.head_symbol = receiver_head;
        named.receiver_symbol = receiver;
        if super::static_namespaces::normalize_terminal_namespace(
            symbols,
            machine.type_parameters,
            statement_path_members,
            named,
        ) {
            return;
        }
        if let Some(leaf) = target_name.as_ref() {
            if named.receiver_symbol.is_valid()
                && symbols.get(named.receiver_symbol).kind == symbols::SymbolKind::Conformance
                && let [prefix, _] = statement_path_members.span_or_empty(named.path)
            {
                // A named implementation selects a public requirement and its map.
                // Keep the ordinary call expression so preparation captures that map
                // and invocation checks the same contract as in any value.
                use crate::source_resolved::expression::{ExpressionNode, TableNamePath};
                let mut members = Default::default();
                expression_table.push_name_path_member(&mut members, prefix.clone());
                let member_symbols = expression_table.reserve_name_path_member_symbols(1);
                expression_table.set_name_path_member_symbol_at_offset(
                    member_symbols,
                    0,
                    named.receiver_symbol,
                );
                let selected = expression_table.insert(ExpressionNode::Name(TableNamePath::new(
                    members,
                    member_symbols,
                    named.head_symbol,
                    named.receiver_symbol,
                )));
                expression_table.set_source_span(selected, prefix.source_span());
                let expression = terminal_call_expression(expression_table, named, leaf, selected);
                *target = crate::source_resolved::statement::TransitionTarget::Value(expression);
                assign_statement_expression_symbols(
                    symbols,
                    machine,
                    parameters,
                    state_symbol,
                    expression_table,
                    child_type_references,
                    expression,
                );
                return;
            }
            let selected = super::calls::resolve_call_target_symbol(
                machine,
                parameters,
                true,
                named.receiver_symbol,
                leaf,
                child_type_references,
                symbols,
            );
            if selected.is_valid() {
                named.symbol = terminal_call_target(symbols, selected);
                return;
            }
        }
    }
    let body_coordinate = symbols.get(symbol).kind == SymbolKind::State
        && symbols.get(symbols.get(symbol).parent).kind == SymbolKind::Machine;
    if symbol.is_valid() && !body_coordinate {
        named.symbol = symbol;
        return;
    }
    if body_coordinate && named.head_symbol == symbol {
        named.head_symbol = SymbolHandle::invalid();
    }
}

/// Stored callable and named implementation invocations forward their
/// results from a transition arm through the ordinary call representation.
fn terminal_call_expression(
    expressions: &mut crate::source_resolved::expression::ExpressionTable,
    named: &mut crate::source_resolved::statement::NamedTransitionTarget,
    name: &crate::source_resolved::name::DiagnosticName,
    receiver: crate::source_resolved::expression::ExpressionHandle,
) -> crate::source_resolved::expression::ExpressionHandle {
    use crate::source_resolved::expression::{ExpressionNode, TableCallExpression};

    let expression = expressions.insert(ExpressionNode::Call(TableCallExpression {
        callee: named.callee,
        target_is_static: true,
        authored_call_binding: None,
        receiver,
        target_symbol: SymbolHandle::invalid(),
        callback_result_relation: SymbolHandle::invalid(),
        target: name.clone(),
        requirement_application: Default::default(),
        machine_arguments: Box::default(),
        arguments: named.arguments,
        evidence_arguments: std::mem::take(&mut named.storage.evidence_arguments),
        operational_acknowledgement: named.operational_acknowledgement,
    }));
    expressions.set_source_span(expression, named.source_span);
    if let Some(exposure) = expressions.authored_expression_exposure(named.callee) {
        expressions.set_authored_expression_exposure(expression, exposure);
        if receiver.is_valid() {
            expressions.set_authored_expression_exposure(receiver, exposure);
        }
    }
    if let Some(partition) = expressions.compiler_selection_partition(named.callee) {
        expressions.set_compiler_selection_partition(expression, partition);
        if receiver.is_valid() {
            expressions.set_compiler_selection_partition(receiver, partition);
        }
    }
    expression
}

/*
    Callable entry coordinates supply a signature, while the owning machine
    supplies invocation identity. This does not make a body name source-visible.
*/
pub(in crate::resolution::names) fn terminal_call_target(
    symbols: &SymbolTable,
    target: SymbolHandle,
) -> SymbolHandle {
    if symbols.get(target).kind == SymbolKind::State
        && symbols.get(symbols.get(target).parent).kind == SymbolKind::Machine
    {
        symbols.get(target).parent
    } else {
        target
    }
}
