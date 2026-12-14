use crate::source_symbols::SymbolTable;
use arena::RetainedArena as Arena;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::expressions::{
    assign_expression_span_symbols, assign_statement_expression_symbols,
};
use crate::names::paths::resolve_lexical_members;
use crate::names::scopes::MachineScope;

pub(in crate::names) fn assign_transition_target_symbols(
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
        let expression = terminal_call_expression(expression_table, named, member);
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
    debug_assert_eq!(
        path.len(),
        1,
        "stage 01 names a transition successor only by a bare machine name"
    );
    let target_name = path.last();
    named.unresolved_name = if let Some((target, receiver)) = path.split_last() {
        crate::names::expressions::unresolved_call_name(
            symbols,
            machine,
            parameters,
            receiver,
            SymbolHandle::invalid(),
            target,
        )
    } else {
        Default::default()
    };

    if let Some(target_name) = target_name {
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

/// Stored callable invocations forward their results from a transition arm
/// through the ordinary call representation.
fn terminal_call_expression(
    expressions: &mut crate::source_resolved::expression::ExpressionTable,
    named: &mut crate::source_resolved::statement::NamedTransitionTarget,
    name: &crate::source_resolved::name::DiagnosticName,
) -> crate::source_resolved::expression::ExpressionHandle {
    use crate::source_resolved::expression::{ExpressionNode, TableCallExpression};

    let expression = expressions.insert(ExpressionNode::Call(Box::new(TableCallExpression {
        callee: named.callee,
        target_is_static: true,
        authored_call_binding: None,
        receiver: Default::default(),
        target_symbol: SymbolHandle::invalid(),
        callback_result_relation: SymbolHandle::invalid(),
        target: name.clone(),
        requirement_application: Default::default(),
        lifetime_arguments: Box::default(),
        machine_arguments: Box::default(),
        arguments: named.arguments,
        evidence_arguments: std::mem::take(&mut named.storage.evidence_arguments),
        operational_acknowledgement: named.operational_acknowledgement,
    })));
    expressions.set_source_span(expression, named.source_span);
    if let Some(exposure) = expressions.authored_expression_exposure(named.callee) {
        expressions.set_authored_expression_exposure(expression, exposure);
    }
    if let Some(partition) = expressions.compiler_selection_partition(named.callee) {
        expressions.set_compiler_selection_partition(expression, partition);
    }
    expression
}

/*
    Callable entry coordinates supply a signature, while the owning machine
    supplies invocation identity. This does not make a body name source-visible.
*/
pub(in crate::names) fn terminal_call_target(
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
