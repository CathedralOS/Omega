//! Binary/unary operators and match/block/pattern IR nodes for typed
//! expressions.

use super::ExpressionHandle;
use crate::source_state::name::Identifier;
use arena::{Handle, HandleSpan};
use source_text::SourceSpan;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BinaryOperator {
    Add,
    And,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    Divide,
    Equal,
    Greater,
    GreaterOrEqual,
    Less,
    LessOrEqual,
    Modulo,
    Multiply,
    NotEqual,
    Or,
    ShiftLeft,
    ShiftRight,
    Subtract,
    CaseMembership,
}

impl BinaryOperator {
    pub fn is_arithmetic(self) -> bool {
        matches!(
            self,
            BinaryOperator::Add
                | BinaryOperator::Subtract
                | BinaryOperator::Multiply
                | BinaryOperator::Divide
                | BinaryOperator::Modulo
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
        )
    }

    pub fn is_shift(self) -> bool {
        matches!(self, Self::ShiftLeft | Self::ShiftRight)
    }

    /// Choose the policy of an unsuffixed core signature once the exact
    /// operand carriers and absence of other domains have been checked.
    pub fn core_integer_policy(
        self,
        left: numerics::arithmetic::ArithmeticDomain,
        right: numerics::arithmetic::ArithmeticDomain,
    ) -> Option<numerics::arithmetic::ArithmeticDomain> {
        self.scalar_operation()?.selected_policy(left, right)
    }

    pub fn scalar_operation(self) -> Option<numerics::intrinsics::ScalarBinaryOperation> {
        use numerics::intrinsics::ScalarBinaryOperation as Operation;
        Some(match self {
            Self::Add => Operation::Add,
            Self::Subtract => Operation::Subtract,
            Self::Multiply => Operation::Multiply,
            Self::Divide => Operation::Divide,
            Self::Modulo => Operation::Remainder,
            Self::ShiftLeft => Operation::ShiftLeft,
            Self::ShiftRight => Operation::ShiftRight,
            Self::BitwiseAnd => Operation::BitwiseAnd,
            Self::BitwiseOr => Operation::BitwiseOr,
            Self::BitwiseXor => Operation::BitwiseXor,
            Self::Equal => Operation::Equal,
            Self::NotEqual => Operation::NotEqual,
            Self::Less => Operation::Less,
            Self::LessOrEqual => Operation::LessOrEqual,
            Self::Greater => Operation::Greater,
            Self::GreaterOrEqual => Operation::GreaterOrEqual,
            Self::And | Self::Or | Self::CaseMembership => return None,
        })
    }

    pub fn is_comparison(self) -> bool {
        matches!(
            self,
            BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
        )
    }

    pub fn evaluate_comparison<T: Ord>(self, left: &T, right: &T) -> Option<bool> {
        Some(match self {
            BinaryOperator::Equal => left == right,
            BinaryOperator::NotEqual => left != right,
            BinaryOperator::Less => left < right,
            BinaryOperator::LessOrEqual => left <= right,
            BinaryOperator::Greater => left > right,
            BinaryOperator::GreaterOrEqual => left >= right,
            _ => return None,
        })
    }

    pub fn mirrored(self) -> BinaryOperator {
        match self {
            BinaryOperator::Less => BinaryOperator::Greater,
            BinaryOperator::LessOrEqual => BinaryOperator::GreaterOrEqual,
            BinaryOperator::Greater => BinaryOperator::Less,
            BinaryOperator::GreaterOrEqual => BinaryOperator::LessOrEqual,
            other => other,
        }
    }

    pub fn complement(self) -> Option<BinaryOperator> {
        match self {
            BinaryOperator::Equal => Some(BinaryOperator::NotEqual),
            BinaryOperator::NotEqual => Some(BinaryOperator::Equal),
            BinaryOperator::Less => Some(BinaryOperator::GreaterOrEqual),
            BinaryOperator::LessOrEqual => Some(BinaryOperator::Greater),
            BinaryOperator::Greater => Some(BinaryOperator::LessOrEqual),
            BinaryOperator::GreaterOrEqual => Some(BinaryOperator::Less),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum UnaryOperator {
    BitwiseNot,
    LogicalNot,
    Dereference,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableMatchExpression {
    pub subjects: HandleSpan<Handle<CompletedValueCapture>>,
    pub arms: HandleSpan<TableMatchArm>,
}

/// A block-valued dispatch arm: its statements run in order in the
/// block's own scope, then `tail` supplies the arm's value, whose type is
/// the block's. A block without a tail has the Unit value. The statements
/// are ordinary typed body statements in the body statement table.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableBlockExpression {
    pub statements: HandleSpan<crate::source_state::statement::StatementNode>,
    pub tail: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct CompletedValueCapture {
    pub subject: ExpressionHandle,
    pub owner: ValueCaptureOwner,
    pub definition: ExpressionHandle,
    pub value_anchor: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum ValueCaptureOwner {
    #[default]
    Match,
    ExpressionArgument {
        call: ExpressionHandle,
        position: u32,
    },
    StatementArgument {
        call: crate::source_state::statement::StatementHandle,
        position: u32,
    },
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableSavedSubject {
    pub component: language_core::PatternComponent,
    pub capture: Handle<CompletedValueCapture>,
    pub pattern_head: ExpressionHandle,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableMatchArm {
    pub patterns: HandleSpan<MatchPattern>,
    pub guard: ExpressionHandle,
    pub value: ExpressionHandle,
    pub source_span: SourceSpan,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
/// A component tests one captured subject. The row owns its guard.
pub enum MatchPattern {
    Value(ExpressionHandle),
    Destructure(TableDestructurePattern),
    #[default]
    Wildcard,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableDestructurePattern {
    pub application_type: crate::source_state::types::TypeReferenceHandle,
    pub head: ExpressionHandle,
    pub fields: HandleSpan<TableMatchField>,
    pub has_rest: bool,
    pub guard: ExpressionHandle,
    pub condition: ExpressionHandle,
    pub proof_selectors: HandleSpan<crate::source_state::statement::OutcomeProofSelector>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TableMatchField {
    pub component: language_core::PatternComponent,
    pub member: Identifier,
    pub field_symbol: SymbolHandle,
    pub action: MatchFieldAction,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum MatchFieldAction {
    Bind(Identifier),
    Equal(ExpressionHandle),
    #[default]
    Waive,
}
