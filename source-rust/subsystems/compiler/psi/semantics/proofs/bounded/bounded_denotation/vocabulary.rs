// Vocabulary enums, table-driven CoreLaw specifications, and scalar/affine matching helpers for bounded denotation.

use super::*;

// ============================================================================
// Vocabulary enums, table-driven CoreLaw specifications, and scalar helpers
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum BinaryOp {
    Add,
    Sub,
    Mul,
}

impl BinaryOp {
    pub(super) const fn slot(self) -> usize {
        self as usize
    }
    pub(super) fn eval_big(self, left: &BigInt, right: &BigInt) -> BigInt {
        match self {
            Self::Add => left.add(right),
            Self::Sub => left.sub(right),
            Self::Mul => left.mul(right),
        }
    }
    pub(super) fn eval_i128(self, left: i128, right: i128) -> Option<i128> {
        match self {
            Self::Add => left.checked_add(right),
            Self::Sub => left.checked_sub(right),
            Self::Mul => left.checked_mul(right),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum NumeralCtor {
    Double,
    Odd,
    Negate,
}

impl NumeralCtor {
    pub(super) const fn slot(self) -> usize {
        self as usize
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum UnaryOp {
    BitwiseNot,
    Widen(IntegerType),
    ExactCast(IntegerType),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum ArithPolicy {
    Exact,
    Wrapping,
    Saturating,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum ArithKind {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum BitwiseOp {
    And,
    Or,
    Xor,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum ShiftOp {
    WrapShl,
    WrapShr,
    ExactShl,
    ExactShr,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum RelOp {
    Eq,
    Lt,
    Le,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum IntegerOperation {
    TypedValue(IntegerType),
    #[cfg(test)]
    TypedEqual(IntegerType),
    MathematicalValue(IntegerType),
    Unary(UnaryOp, IntegerType),
    Bitwise(BitwiseOp, IntegerType),
    Shift(ShiftOp, IntegerType, IntegerType),
    Arith(ArithPolicy, ArithKind, IntegerType),
    #[cfg(test)]
    MathQuot,
}

impl IntegerOperation {
    pub(super) const fn arity(self) -> usize {
        if matches!(
            self,
            Self::Unary(..) | Self::TypedValue(_) | Self::MathematicalValue(_)
        ) {
            1
        } else {
            2
        }
    }

    pub(super) fn from_scalar_term(
        term: &ScalarTerm,
    ) -> Option<(Self, &ScalarTerm, Option<&ScalarTerm>)> {
        use {
            ArithKind as K, ArithPolicy as P, BitwiseOp as B, ScalarTerm as S, ShiftOp as Sh,
            UnaryOp as U,
        };
        Some(match term {
            S::IntegerBitwiseNot {
                scalar_type: target_ty,
                operand: operand_term,
            } => (Self::Unary(U::BitwiseNot, *target_ty), operand_term, None),
            S::IntegerWiden {
                source_type: source_ty,
                target_type: target_ty,
                operand: operand_term,
            } => (
                Self::Unary(U::Widen(*target_ty), *source_ty),
                operand_term,
                None,
            ),
            S::IntegerExactCast {
                source_type: source_ty,
                target_type: target_ty,
                operand: operand_term,
            } => (
                Self::Unary(U::ExactCast(*target_ty), *source_ty),
                operand_term,
                None,
            ),
            S::IntegerBitwiseAnd {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Bitwise(B::And, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::IntegerBitwiseOr {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Bitwise(B::Or, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::IntegerBitwiseXor {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Bitwise(B::Xor, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::WrappingIntegerShiftLeft {
                value_type: value_ty,
                count_type: count_ty,
                value: left_term,
                count: right_term,
            } => (
                Self::Shift(Sh::WrapShl, *value_ty, *count_ty),
                left_term,
                Some(right_term),
            ),
            S::WrappingIntegerShiftRight {
                value_type: value_ty,
                count_type: count_ty,
                value: left_term,
                count: right_term,
            } => (
                Self::Shift(Sh::WrapShr, *value_ty, *count_ty),
                left_term,
                Some(right_term),
            ),
            S::ExactIntegerShiftLeft {
                value_type: value_ty,
                count_type: count_ty,
                value: left_term,
                count: right_term,
            } => (
                Self::Shift(Sh::ExactShl, *value_ty, *count_ty),
                left_term,
                Some(right_term),
            ),
            S::ExactIntegerShiftRight {
                value_type: value_ty,
                count_type: count_ty,
                value: left_term,
                count: right_term,
            } => (
                Self::Shift(Sh::ExactShr, *value_ty, *count_ty),
                left_term,
                Some(right_term),
            ),
            S::ExactIntegerDivide {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Exact, K::Div, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::ExactIntegerRemainder {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Exact, K::Rem, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::WrappingIntegerAdd {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Wrapping, K::Add, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::WrappingIntegerSubtract {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Wrapping, K::Sub, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::WrappingIntegerMultiply {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Wrapping, K::Mul, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::WrappingIntegerDivide {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Wrapping, K::Div, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::WrappingIntegerRemainder {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Wrapping, K::Rem, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::SaturatingIntegerAdd {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Saturating, K::Add, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::SaturatingIntegerSubtract {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Saturating, K::Sub, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::SaturatingIntegerMultiply {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Saturating, K::Mul, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::SaturatingIntegerDivide {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Saturating, K::Div, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::SaturatingIntegerRemainder {
                scalar_type: target_ty,
                left: left_term,
                right: right_term,
            } => (
                Self::Arith(P::Saturating, K::Rem, *target_ty),
                left_term,
                Some(right_term),
            ),
            S::DeclarationApplication { .. }
            | S::Application { .. }
            | S::StructuralRead { .. }
            | S::IeeeFloatLiteral(_)
            | S::Value { .. }
            | S::BooleanField { .. }
            | S::IntegerField { .. }
            | S::IeeeFloatField { .. }
            | S::ViewExtent { .. }
            | S::Boolean(_)
            | S::BooleanNot { .. }
            | S::BooleanEqual { .. }
            | S::IntegerEqual { .. }
            | S::IntegerLessThan { .. }
            | S::IntegerLessOrEqual { .. }
            | S::ExactIntegerAdd { .. }
            | S::ExactIntegerSubtract { .. }
            | S::ExactIntegerMultiply { .. }
            | S::Integer { .. }
            | S::ByteSequencePredicate { .. }
            | S::WideInteger { .. }
            | S::IeeeFloatBits { .. } => return None,
        })
    }
}

/// Unified table of all bounded arithmetic, order, numeral, division, cast, and
/// case-split laws elaborated into the mathematical core signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum CoreLaw {
    IntegerValueRoundTrip(IntegerType),
    #[cfg(test)]
    IntegerComparison {
        ty: IntegerType,
        comparison_first: bool,
    },
    EqToLe,
    LtToLe,
    LeTrans,
    LtTrans,
    LtLeTrans,
    LeLtTrans,
    LtSubstLeft,
    LtSubstRight,
    LeSubstLeft,
    LeSubstRight,
    LtIrrefl,
    DoubleZero,
    NegateZero,
    EvenBeforeOdd,
    OddBeforeNextEven,
    NegateOrder,
    AddMonotone,
    AddCancelSub,
    AddMonotoneBoth,
    AddZeroRight,
    AddZeroLeft,
    SubZero,
    SubAntitone,
    SubSelfZero,
    SubLeAntitone,
    SubCancelAddLeft,
    SubCancelAddRight,
    SubMonotoneAntitone,
    MulDistributeAdd,
    MulMonotonePos,
    MulAntitoneNeg,
    #[cfg(test)]
    DivBound {
        ty: IntegerType,
        lower: bool,
        positive: bool,
    },
    AddRightInv,
    SubRightInv,
    QuotBound {
        ty: IntegerType,
        upper: bool,
        positive: bool,
    },
    LeAntisym,
    DivisorCaseSplit,
    CastId(IntegerOperation),
    ExactOperationId(IntegerOperation),
}

/// Variable numbers count from the outermost integer binder.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum LawExpression {
    Variable(u8),
    Zero,
    Literal(i8),
    Numeral(NumeralCtor, &'static LawExpression),
    Binary(BinaryOp, &'static LawExpression, &'static LawExpression),
    Quotient(&'static LawExpression, &'static LawExpression),
}

/// Premises precede the conclusion in each declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct LawAtom(
    pub(super) RelOp,
    pub(super) LawExpression,
    pub(super) LawExpression,
);

use LawExpression::{Binary, Literal, Numeral, Quotient, Variable, Zero};

pub(super) const CORE_LAW_FORMULAS: [(CoreLaw, u8, &[LawAtom]); 33] = [
    (
        CoreLaw::EqToLe,
        2,
        &[
            LawAtom(RelOp::Eq, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
        ],
    ),
    (
        CoreLaw::LtToLe,
        2,
        &[
            LawAtom(RelOp::Lt, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
        ],
    ),
    (
        CoreLaw::LeTrans,
        3,
        &[
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(1), Variable(2)),
            LawAtom(RelOp::Le, Variable(0), Variable(2)),
        ],
    ),
    (
        CoreLaw::LtTrans,
        3,
        &[
            LawAtom(RelOp::Lt, Variable(0), Variable(1)),
            LawAtom(RelOp::Lt, Variable(1), Variable(2)),
            LawAtom(RelOp::Lt, Variable(0), Variable(2)),
        ],
    ),
    (
        CoreLaw::LtLeTrans,
        3,
        &[
            LawAtom(RelOp::Lt, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(1), Variable(2)),
            LawAtom(RelOp::Lt, Variable(0), Variable(2)),
        ],
    ),
    (
        CoreLaw::LeLtTrans,
        3,
        &[
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
            LawAtom(RelOp::Lt, Variable(1), Variable(2)),
            LawAtom(RelOp::Lt, Variable(0), Variable(2)),
        ],
    ),
    (
        CoreLaw::LtSubstLeft,
        3,
        &[
            LawAtom(RelOp::Eq, Variable(0), Variable(1)),
            LawAtom(RelOp::Lt, Variable(0), Variable(2)),
            LawAtom(RelOp::Lt, Variable(1), Variable(2)),
        ],
    ),
    (
        CoreLaw::LtSubstRight,
        3,
        &[
            LawAtom(RelOp::Eq, Variable(1), Variable(2)),
            LawAtom(RelOp::Lt, Variable(0), Variable(1)),
            LawAtom(RelOp::Lt, Variable(0), Variable(2)),
        ],
    ),
    (
        CoreLaw::LeSubstLeft,
        3,
        &[
            LawAtom(RelOp::Eq, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(0), Variable(2)),
            LawAtom(RelOp::Le, Variable(1), Variable(2)),
        ],
    ),
    (
        CoreLaw::LeSubstRight,
        3,
        &[
            LawAtom(RelOp::Eq, Variable(1), Variable(2)),
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(0), Variable(2)),
        ],
    ),
    (
        CoreLaw::DoubleZero,
        0,
        &[LawAtom(
            RelOp::Eq,
            Numeral(NumeralCtor::Double, &Zero),
            Zero,
        )],
    ),
    (
        CoreLaw::NegateZero,
        0,
        &[LawAtom(
            RelOp::Eq,
            Numeral(NumeralCtor::Negate, &Zero),
            Zero,
        )],
    ),
    (
        CoreLaw::EvenBeforeOdd,
        1,
        &[LawAtom(
            RelOp::Lt,
            Numeral(NumeralCtor::Double, &Variable(0)),
            Numeral(NumeralCtor::Odd, &Variable(0)),
        )],
    ),
    (
        CoreLaw::OddBeforeNextEven,
        2,
        &[
            LawAtom(RelOp::Lt, Variable(0), Variable(1)),
            LawAtom(
                RelOp::Lt,
                Numeral(NumeralCtor::Odd, &Variable(0)),
                Numeral(NumeralCtor::Double, &Variable(1)),
            ),
        ],
    ),
    (
        CoreLaw::NegateOrder,
        2,
        &[
            LawAtom(RelOp::Lt, Variable(0), Variable(1)),
            LawAtom(
                RelOp::Lt,
                Numeral(NumeralCtor::Negate, &Variable(1)),
                Numeral(NumeralCtor::Negate, &Variable(0)),
            ),
        ],
    ),
    (
        CoreLaw::AddMonotone,
        3,
        &[
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Add, &Variable(0), &Variable(2)),
                Binary(BinaryOp::Add, &Variable(1), &Variable(2)),
            ),
        ],
    ),
    (
        CoreLaw::AddMonotoneBoth,
        4,
        &[
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(2), Variable(3)),
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Add, &Variable(0), &Variable(2)),
                Binary(BinaryOp::Add, &Variable(1), &Variable(3)),
            ),
        ],
    ),
    (
        CoreLaw::AddCancelSub,
        2,
        &[LawAtom(
            RelOp::Eq,
            Binary(
                BinaryOp::Add,
                &Binary(BinaryOp::Sub, &Variable(0), &Variable(1)),
                &Variable(1),
            ),
            Variable(0),
        )],
    ),
    (
        CoreLaw::AddZeroLeft,
        1,
        &[LawAtom(
            RelOp::Eq,
            Binary(BinaryOp::Add, &Literal(0), &Variable(0)),
            Variable(0),
        )],
    ),
    (
        CoreLaw::AddZeroRight,
        1,
        &[LawAtom(
            RelOp::Eq,
            Binary(BinaryOp::Add, &Variable(0), &Literal(0)),
            Variable(0),
        )],
    ),
    (
        CoreLaw::SubSelfZero,
        1,
        &[LawAtom(
            RelOp::Eq,
            Binary(BinaryOp::Sub, &Variable(0), &Variable(0)),
            Literal(0),
        )],
    ),
    (
        CoreLaw::SubZero,
        1,
        &[LawAtom(
            RelOp::Eq,
            Binary(BinaryOp::Sub, &Variable(0), &Literal(0)),
            Variable(0),
        )],
    ),
    (
        CoreLaw::SubAntitone,
        3,
        &[
            LawAtom(RelOp::Lt, Variable(1), Variable(2)),
            LawAtom(
                RelOp::Lt,
                Binary(BinaryOp::Sub, &Variable(0), &Variable(2)),
                Binary(BinaryOp::Sub, &Variable(0), &Variable(1)),
            ),
        ],
    ),
    (
        CoreLaw::SubLeAntitone,
        3,
        &[
            LawAtom(RelOp::Le, Variable(1), Variable(2)),
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Sub, &Variable(0), &Variable(2)),
                Binary(BinaryOp::Sub, &Variable(0), &Variable(1)),
            ),
        ],
    ),
    (
        CoreLaw::SubMonotoneAntitone,
        4,
        &[
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(3), Variable(2)),
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Sub, &Variable(0), &Variable(2)),
                Binary(BinaryOp::Sub, &Variable(1), &Variable(3)),
            ),
        ],
    ),
    (
        CoreLaw::SubCancelAddLeft,
        3,
        &[
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Add, &Variable(0), &Variable(2)),
                Variable(1),
            ),
            LawAtom(
                RelOp::Le,
                Variable(0),
                Binary(BinaryOp::Sub, &Variable(1), &Variable(2)),
            ),
        ],
    ),
    (
        CoreLaw::SubCancelAddRight,
        3,
        &[
            LawAtom(
                RelOp::Le,
                Variable(1),
                Binary(BinaryOp::Add, &Variable(0), &Variable(2)),
            ),
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Sub, &Variable(1), &Variable(2)),
                Variable(0),
            ),
        ],
    ),
    (
        CoreLaw::MulDistributeAdd,
        3,
        &[LawAtom(
            RelOp::Eq,
            Binary(
                BinaryOp::Mul,
                &Variable(0),
                &Binary(BinaryOp::Add, &Variable(1), &Variable(2)),
            ),
            Binary(
                BinaryOp::Add,
                &Binary(BinaryOp::Mul, &Variable(0), &Variable(1)),
                &Binary(BinaryOp::Mul, &Variable(0), &Variable(2)),
            ),
        )],
    ),
    (
        CoreLaw::MulMonotonePos,
        3,
        &[
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Literal(1), Variable(2)),
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Mul, &Variable(0), &Variable(2)),
                Binary(BinaryOp::Mul, &Variable(1), &Variable(2)),
            ),
        ],
    ),
    (
        CoreLaw::MulAntitoneNeg,
        3,
        &[
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(2), Literal(-1)),
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Mul, &Variable(1), &Variable(2)),
                Binary(BinaryOp::Mul, &Variable(0), &Variable(2)),
            ),
        ],
    ),
    (
        CoreLaw::AddRightInv,
        3,
        &[
            LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Add, &Variable(0), &Variable(1)),
                Variable(2),
            ),
            LawAtom(
                RelOp::Eq,
                Variable(0),
                Binary(BinaryOp::Sub, &Variable(2), &Variable(1)),
            ),
        ],
    ),
    (
        CoreLaw::SubRightInv,
        3,
        &[
            LawAtom(
                RelOp::Eq,
                Binary(BinaryOp::Sub, &Variable(0), &Variable(1)),
                Variable(2),
            ),
            LawAtom(
                RelOp::Eq,
                Variable(0),
                Binary(BinaryOp::Add, &Variable(2), &Variable(1)),
            ),
        ],
    ),
    (
        CoreLaw::LeAntisym,
        2,
        &[
            LawAtom(RelOp::Le, Variable(0), Variable(1)),
            LawAtom(RelOp::Le, Variable(1), Variable(0)),
            LawAtom(RelOp::Eq, Variable(0), Variable(1)),
        ],
    ),
];

#[cfg(test)]
pub(super) const DIV_BOUND_FORMULAS: [[&[LawAtom]; 2]; 2] = [
    [
        &[
            LawAtom(RelOp::Le, Literal(0), Variable(0)),
            LawAtom(RelOp::Le, Variable(1), Literal(-1)),
            LawAtom(
                RelOp::Le,
                Binary(
                    BinaryOp::Mul,
                    &Quotient(&Variable(0), &Variable(1)),
                    &Variable(1),
                ),
                Variable(0),
            ),
        ],
        &[
            LawAtom(RelOp::Le, Literal(0), Variable(0)),
            LawAtom(RelOp::Le, Literal(1), Variable(1)),
            LawAtom(
                RelOp::Le,
                Binary(
                    BinaryOp::Mul,
                    &Quotient(&Variable(0), &Variable(1)),
                    &Variable(1),
                ),
                Variable(0),
            ),
        ],
    ],
    [
        &[
            LawAtom(RelOp::Le, Variable(0), Literal(0)),
            LawAtom(RelOp::Le, Variable(1), Literal(-1)),
            LawAtom(
                RelOp::Le,
                Variable(0),
                Binary(
                    BinaryOp::Mul,
                    &Quotient(&Variable(0), &Variable(1)),
                    &Variable(1),
                ),
            ),
        ],
        &[
            LawAtom(RelOp::Le, Variable(0), Literal(0)),
            LawAtom(RelOp::Le, Literal(1), Variable(1)),
            LawAtom(
                RelOp::Le,
                Variable(0),
                Binary(
                    BinaryOp::Mul,
                    &Quotient(&Variable(0), &Variable(1)),
                    &Variable(1),
                ),
            ),
        ],
    ],
];

pub(super) const QUOT_BOUND_FORMULAS: [[&[LawAtom]; 2]; 2] = [
    [
        &[
            LawAtom(RelOp::Le, Variable(0), Literal(-1)),
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Mul, &Variable(2), &Variable(0)),
                Variable(1),
            ),
            LawAtom(RelOp::Le, Quotient(&Variable(1), &Variable(0)), Variable(2)),
        ],
        &[
            LawAtom(RelOp::Le, Literal(1), Variable(0)),
            LawAtom(
                RelOp::Le,
                Variable(1),
                Binary(BinaryOp::Mul, &Variable(2), &Variable(0)),
            ),
            LawAtom(RelOp::Le, Quotient(&Variable(1), &Variable(0)), Variable(2)),
        ],
    ],
    [
        &[
            LawAtom(RelOp::Le, Variable(0), Literal(-1)),
            LawAtom(
                RelOp::Le,
                Variable(1),
                Binary(BinaryOp::Mul, &Variable(2), &Variable(0)),
            ),
            LawAtom(RelOp::Le, Variable(2), Quotient(&Variable(1), &Variable(0))),
        ],
        &[
            LawAtom(RelOp::Le, Literal(1), Variable(0)),
            LawAtom(
                RelOp::Le,
                Binary(BinaryOp::Mul, &Variable(2), &Variable(0)),
                Variable(1),
            ),
            LawAtom(RelOp::Le, Variable(2), Quotient(&Variable(1), &Variable(0))),
        ],
    ],
];

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum MathTermKey {
    Closed(BigInt),
    Open(IntegerMathTerm),
}

#[derive(Debug, Clone, Copy)]
pub(super) enum IntegerRelation {
    Equality { left: TermHandle, right: TermHandle },
    LessThan { left: TermHandle, right: TermHandle },
    LessOrEqual { left: TermHandle, right: TermHandle },
}

pub(super) fn round_trip_endpoints(
    value_type: IntegerType,
) -> Result<[Option<BigInt>; 2], BoundedDenotationError> {
    if value_type.is_address()
        || matches!(
            value_type.width(),
            Some(semantic_vocabulary::IntegerWidth::Parameter(_))
        )
    {
        return Err(BoundedDenotationError::Unsupported(
            "unresolved computational integer bounds",
        ));
    }
    Ok([value_type.minimum_big(), value_type.maximum_big()])
}

pub(super) fn magnitude_bits(value: &BigInt) -> impl Iterator<Item = bool> + '_ {
    (0..value.bit_length())
        .rev()
        .map(|bit| value.magnitude_words()[bit / 64] & (1u64 << (bit % 64)) != 0)
}

pub(super) fn fixed_magnitude(value: &BigInt) -> Option<(bool, u128)> {
    if value.bit_length() > u128::BITS as usize {
        return None;
    }
    let words = value.magnitude_words();
    let low_word = words.first().copied().unwrap_or(0);
    let high_word = words.get(1).copied().unwrap_or(0);
    Some((
        value.is_negative(),
        (u128::from(high_word) << 64) | u128::from(low_word),
    ))
}

pub(super) fn integer_value_of(value: &BigInt) -> Option<IntegerValue> {
    let (neg, mag) = fixed_magnitude(value)?;
    Some(if neg && mag != 0 {
        IntegerValue::Signed(if mag == 1_u128 << 127 {
            i128::MIN
        } else {
            i128::try_from(mag).ok()?.checked_neg()?
        })
    } else {
        IntegerValue::Unsigned(mag)
    })
}

pub(super) fn integer_parts(value: IntegerValue) -> (bool, u128) {
    match value {
        IntegerValue::Signed(raw_value) => (raw_value < 0, raw_value.unsigned_abs()),
        IntegerValue::Unsigned(raw_value) => (false, raw_value),
    }
}

pub(super) fn math_literal_value(literal: IntegerMathLiteral) -> Option<IntegerValue> {
    if literal.negative() {
        if literal.magnitude() == (i128::MAX as u128) + 1 {
            Some(IntegerValue::Signed(i128::MIN))
        } else {
            i128::try_from(literal.magnitude())
                .ok()
                .map(|magnitude| IntegerValue::Signed(-magnitude))
        }
    } else {
        Some(IntegerValue::Unsigned(literal.magnitude()))
    }
}

pub(super) fn unbounded_integer(value: IntegerValue) -> BigInt {
    match value {
        IntegerValue::Signed(raw_value) => BigInt::from_i128(raw_value),
        IntegerValue::Unsigned(raw_value) => BigInt::from_u128(raw_value),
    }
}

pub(super) fn signed_literal(term: &ScalarTerm, ity: IntegerType) -> Option<i128> {
    match term.integer_value()? {
        (actual_ty, IntegerValue::Signed(raw_value)) if actual_ty == ity => Some(raw_value),
        _ => None,
    }
}

pub(super) fn propositions_match(left_prop: &Proposition, right_prop: &Proposition) -> bool {
    propositions_match_under_integer_math_normalization(left_prop, right_prop)
}

pub(super) fn math_less_or_equal_sides(
    conclusion: &Proposition,
    is_target: fn(&IntegerMathTerm) -> bool,
) -> Option<(bool, &IntegerMathTerm, &IntegerMathTerm)> {
    match conclusion {
        Proposition::IntegerMathLessOrEqual(bound_term, target_term) if is_target(target_term) => {
            Some((true, bound_term, target_term))
        }
        Proposition::IntegerMathLessOrEqual(target_term, bound_term) if is_target(target_term) => {
            Some((false, bound_term, target_term))
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

pub(super) fn affine_equality_for<'a>(
    defs: &'a [(Proposition, TermHandle)],
    subject: &ScalarTerm,
) -> Option<(&'a ScalarTerm, TermHandle, &'a Proposition)> {
    defs.iter().find_map(|(prop, ev)| {
        let (left_term, right_term) = prop.as_equal()?;
        if left_term == subject {
            Some((right_term, *ev, prop))
        } else if right_term == subject {
            Some((left_term, *ev, prop))
        } else {
            None
        }
    })
}

pub(super) fn affine_witness_root_expression<'a>(
    witness: &'a IntegerAffineWitness,
    defs: &'a [(Proposition, TermHandle)],
) -> Option<(&'a ScalarTerm, Option<(TermHandle, &'a Proposition)>)> {
    if witness.definition_axioms.is_empty() && witness.literal_axioms.is_empty() {
        Some((&witness.root, None))
    } else if witness.definition_axioms.len() == 1 {
        let (expr, ev, prop) = affine_equality_for(defs, &witness.root)?;
        Some((expr, Some((ev, prop))))
    } else {
        None
    }
}

pub(super) fn affine_root_premise(
    witness: &IntegerAffineWitness,
    lower: bool,
    left: &ScalarTerm,
) -> Proposition {
    if lower {
        Proposition::LessOrEqual(witness.root.clone(), left.clone())
    } else {
        Proposition::LessOrEqual(left.clone(), witness.root.clone())
    }
}

pub(super) fn affine_carrier_endpoint_equality<'a>(
    integer_type: IntegerType,
    lower: bool,
    endpoint: &'a ScalarTerm,
    premises: &'a [(Proposition, TermHandle)],
) -> Option<(Option<(TermHandle, &'a Proposition)>, ScalarTerm)> {
    let endpoint_value = if lower {
        integer_type.minimum_value()
    } else {
        integer_type.maximum_value()
    }?;
    if endpoint.integer_value() == Some((integer_type, endpoint_value)) {
        let endpoint_literal = ScalarTerm::integer(integer_type, endpoint_value)
            .expect("carrier endpoint is representable");
        return Some((None, endpoint_literal));
    }
    let (other_endpoint, equality_proof, equality_proposition) =
        affine_equality_for(premises, endpoint)?;
    let endpoint_literal = ScalarTerm::integer(integer_type, endpoint_value)
        .expect("carrier endpoint is representable");
    (other_endpoint == &endpoint_literal).then_some((
        Some((equality_proof, equality_proposition)),
        endpoint_literal,
    ))
}

pub(super) fn eval_closed_math(
    term: &IntegerMathTerm,
) -> Result<Option<BigInt>, BoundedDenotationError> {
    ClosedIntegerEvaluator::default()
        .evaluate_closed(term)
        .map_err(|error| {
            BoundedDenotationError::ProofEvidence(ProofError::PrimitiveJudgment(
                KernelError::ClosedIntegerEvaluation(error),
            ))
        })
}

// ============================================================================
// Iterative logical syntax table & proposition denotation
// ============================================================================
