#[path = "lowerer/lowerer.rs"]
pub(crate) mod lowerer;
pub(crate) mod member_binding;

pub(crate) use member_binding::declared_receiver_method_target;

use crate::source_resolved as resolved;
use crate::source_state as typed;
use diagnostics::Diagnostic;

pub(crate) fn lower_expression_handle_from_table_with_symbol_substitution(
    program: Option<&resolved::SymbolResolvedTrees>,
    source: &resolved::expression::ExpressionTable,
    target: &mut typed::TypedTrees,
    expression: resolved::expression::ExpressionHandle,
    symbol_substitution: Option<(symbols::SymbolHandle, typed::expression::ExpressionHandle)>,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    lowerer::ExpressionTableLowerer::new(program, source, target, symbol_substitution)
        .lower(expression)
}

pub(crate) fn lower_scoped_expression(
    program: &resolved::SymbolResolvedTrees,
    source: &resolved::expression::ExpressionTable,
    target: &mut typed::TypedTrees,
    expression: resolved::expression::ExpressionHandle,
    source_owner: symbols::SymbolHandle,
    admits_policy_operators: bool,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    lowerer::ExpressionTableLowerer::new(Some(program), source, target, None)
        .with_source_owner(source_owner)
        .admitting_policy_operators(admits_policy_operators)
        .lower(expression)
}

pub(crate) fn lower_expression_handle_from_table_in_fact_position(
    program: &resolved::SymbolResolvedTrees,
    source: &resolved::expression::ExpressionTable,
    target: &mut typed::TypedTrees,
    expression: resolved::expression::ExpressionHandle,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    lowerer::ExpressionTableLowerer::new(Some(program), source, target, None)
        .in_fact_position()
        .lower(expression)
}

pub(crate) fn lower_scoped_fact_expression(
    program: &resolved::SymbolResolvedTrees,
    source: &resolved::expression::ExpressionTable,
    target: &mut typed::TypedTrees,
    expression: resolved::expression::ExpressionHandle,
    admits_policy_operators: bool,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    lowerer::ExpressionTableLowerer::new(Some(program), source, target, None)
        .in_fact_position()
        .admitting_policy_operators(admits_policy_operators)
        .lower(expression)
}
