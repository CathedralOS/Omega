use crate::source_resolved::expression::ExpressionNode;
use symbols::SymbolHandle;

pub(in crate::names) fn stamp_receiver_path_symbols_in_table(
    expression_table: &mut crate::source_resolved::expression::ExpressionTable,
    mut expression: crate::source_resolved::expression::ExpressionHandle,
    head_symbol: SymbolHandle,
    mut symbol: SymbolHandle,
) {
    loop {
        match expression_table.expression(expression) {
            ExpressionNode::Name(path) => {
                if (path.head_symbol != head_symbol || path.symbol != symbol)
                    && let ExpressionNode::Name(path) = expression_table.expression_mut(expression)
                {
                    path.head_symbol = head_symbol;
                    path.symbol = symbol;
                }
                return;
            }
            ExpressionNode::Indexed(indexed) => {
                expression = indexed.collection;
                symbol = head_symbol;
            }
            ExpressionNode::Member(member) => {
                expression = member.receiver;
                symbol = head_symbol;
            }
            ExpressionNode::Borrow(inner) => {
                expression = inner.target;
            }
            _ => return,
        }
    }
}
