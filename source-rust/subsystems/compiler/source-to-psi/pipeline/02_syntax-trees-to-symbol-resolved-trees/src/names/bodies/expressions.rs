/*
    Symbol assignment inside expression tables: `references` resolves names,
    cases, receivers and calls against the lexical value frontier, and
    `traversal` walks every expression a statement, signature or contract owns.
*/

/// Resolution may visit an arm again after it has added a membership test.
pub(in crate::resolution::names) fn leading_domain_membership(
    table: &crate::source_resolved::expression::ExpressionTable,
    mut condition: crate::source_resolved::expression::ExpressionHandle,
    domain: symbols::SymbolHandle,
) -> Option<&crate::source_resolved::expression::TableMembershipExpression> {
    use crate::source_resolved::expression::{BinaryOperator, ExpressionNode};
    while table.expression_is_valid(condition) {
        match table.expression(condition) {
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And => {
                condition = binary.left;
            }
            ExpressionNode::Membership(test) if test.domain_symbol == domain => return Some(test),
            _ => break,
        }
    }
    None
}

mod references;
mod traversal;

pub(in crate::resolution::names) use references::{
    NameRole, assign_member_symbol, assign_membership_symbol, assign_name_symbol,
    assign_struct_literal_symbols, lexical_value_head, normalize_qualified_case_value,
    retain_unresolved_call, unresolved_call_name,
};
pub(in crate::resolution::names) use traversal::{
    assign_expression_span_symbols, assign_expression_table_symbols,
    assign_expression_with_declaration_references, assign_pattern_head_symbols,
    assign_statement_expression_symbols, assign_static_arguments_type_symbols,
};

#[cfg(test)]
mod case_pattern_tests;
