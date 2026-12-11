use crate::source_state::domain::index_argument_is_closed_with_substitutions;
use crate::source_state::expression::UnaryOperator;
use crate::source_state::{
    TypedTrees,
    expression::{BinaryOperator, ExpressionHandle, ExpressionNode},
    types::TypeReferenceHandle,
};

impl TypedTrees {
    pub fn static_type_predicate_operands(
        &self,
        expression: ExpressionHandle,
    ) -> Option<(TypeReferenceHandle, TypeReferenceHandle, bool)> {
        let ExpressionNode::Binary(binary) = self.expression_table.expression(expression) else {
            return None;
        };
        if !matches!(
            binary.operator,
            BinaryOperator::Equal | BinaryOperator::NotEqual
        ) {
            return None;
        }
        let ExpressionNode::TypeExpression(left) = self.expression_table.expression(binary.left)
        else {
            return None;
        };
        let ExpressionNode::TypeExpression(right) = self.expression_table.expression(binary.right)
        else {
            return None;
        };
        Some((*left, *right, binary.operator == BinaryOperator::NotEqual))
    }

    pub fn applied_static_type_predicate_value(
        &self,
        expression: ExpressionHandle,
        substitutions: &[(symbols::SymbolHandle, TypeReferenceHandle)],
    ) -> Option<bool> {
        if let Some((left, right, negate)) = self.static_type_predicate_operands(expression) {
            if !index_argument_is_closed_with_substitutions(self, left, substitutions) {
                return None;
            }
            if left == right {
                return Some(!negate);
            }
            if !index_argument_is_closed_with_substitutions(self, right, substitutions) {
                return None;
            }
            let identity = |reference| {
                self.type_identity(crate::source_state::type_identity::TypeIdentityRequest {
                    substitutions,
                    ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(reference)
                })
            };
            return Some((identity(left) == identity(right)) != negate);
        }
        match self.expression_table.expression(expression) {
            ExpressionNode::Boolean(value) => Some(*value),
            ExpressionNode::Binary(binary)
                if matches!(binary.operator, BinaryOperator::And | BinaryOperator::Or) =>
            {
                let left = self.applied_static_type_predicate_value(binary.left, substitutions)?;
                let right =
                    self.applied_static_type_predicate_value(binary.right, substitutions)?;
                Some(if binary.operator == BinaryOperator::And {
                    left && right
                } else {
                    left || right
                })
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => self
                .applied_static_type_predicate_value(unary.operand, substitutions)
                .map(|value| !value),
            _ => None,
        }
    }
}
