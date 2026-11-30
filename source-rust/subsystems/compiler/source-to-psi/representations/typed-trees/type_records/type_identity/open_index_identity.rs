use crate::source_state::expression::BinaryOperator;
use application_identity::type_identity::vocabulary::IndexForm;

pub(crate) fn index_binary_operator_name(operator: BinaryOperator) -> IndexForm {
    match operator {
        BinaryOperator::Add => IndexForm::Add,
        BinaryOperator::And => IndexForm::And,
        BinaryOperator::BitwiseAnd => IndexForm::BitwiseAnd,
        BinaryOperator::BitwiseOr => IndexForm::BitwiseOr,
        BinaryOperator::BitwiseXor => IndexForm::BitwiseXor,
        BinaryOperator::Divide => IndexForm::Divide,
        BinaryOperator::Equal => IndexForm::Equal,
        BinaryOperator::Greater => IndexForm::Greater,
        BinaryOperator::GreaterOrEqual => IndexForm::GreaterOrEqual,
        BinaryOperator::Less => IndexForm::Less,
        BinaryOperator::LessOrEqual => IndexForm::LessOrEqual,
        BinaryOperator::Modulo => IndexForm::Modulo,
        BinaryOperator::Multiply => IndexForm::Multiply,
        BinaryOperator::NotEqual => IndexForm::NotEqual,
        BinaryOperator::Or => IndexForm::Or,
        BinaryOperator::ShiftLeft => IndexForm::ShiftLeft,
        BinaryOperator::ShiftRight => IndexForm::ShiftRight,
        BinaryOperator::Subtract => IndexForm::Subtract,
        BinaryOperator::CaseMembership => IndexForm::CaseMembership,
    }
}
