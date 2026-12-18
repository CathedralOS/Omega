// Support module for `numerics`: maps each `(IntegerPolicyPrimitive, ArithmeticDomain)`
// pair to its result law, static formation conditions, runtime trap predicates, and shift law.

use crate::arithmetic::ArithmeticDomain;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntegerPolicyPrimitive {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    ShiftLeft,
    ShiftRight,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntegerResultLaw {
    Mathematical,
    WrapToCarrier,
    ClampToCarrier,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntegerFormationCondition {
    NonZeroDivisor,
    ShiftCountWithinWidth,
    ResultRepresentable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntegerTrapPredicate {
    ResultOutsideCarrier,
    ZeroDivisor,
    SignedMinimumDividedByNegativeOne,
    ShiftCountOutOfRange,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ShiftCountLaw {
    NotApplicable,
    MustBeWithinWidth,
    EuclideanModuloWidth,
    TrapsWhenOutOfRange,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerPolicyBridge {
    pub result_law: IntegerResultLaw, // Mathematical, wrap, or clamp semantics for the result value.
    pub formation_conditions: &'static [IntegerFormationCondition], // Static proof obligations required before execution (empty for `Trapping`).
    pub trap_predicates: &'static [IntegerTrapPredicate], // Runtime trap checks enforced under `Trapping` (empty for non-trapping policies).
    pub shift_count_law: ShiftCountLaw, // How shift counts are constrained, reduced, or trapped.
}

const REPRESENTABLE: &[IntegerFormationCondition] =
    &[IntegerFormationCondition::ResultRepresentable];
const NONZERO_DIVISOR: &[IntegerFormationCondition] = &[IntegerFormationCondition::NonZeroDivisor];
const EXACT_DIVIDE: &[IntegerFormationCondition] = &[
    IntegerFormationCondition::NonZeroDivisor,
    IntegerFormationCondition::ResultRepresentable,
];
const SHIFT_COUNT: &[IntegerFormationCondition] =
    &[IntegerFormationCondition::ShiftCountWithinWidth];
const EXACT_SHIFT: &[IntegerFormationCondition] = &[
    IntegerFormationCondition::ShiftCountWithinWidth,
    IntegerFormationCondition::ResultRepresentable,
];
const TRAP_OVERFLOW: &[IntegerTrapPredicate] = &[IntegerTrapPredicate::ResultOutsideCarrier];
const TRAP_DIVIDE: &[IntegerTrapPredicate] = &[
    IntegerTrapPredicate::ZeroDivisor,
    IntegerTrapPredicate::SignedMinimumDividedByNegativeOne,
];
const TRAP_SHIFT: &[IntegerTrapPredicate] = &[
    IntegerTrapPredicate::ShiftCountOutOfRange,
    IntegerTrapPredicate::ResultOutsideCarrier,
];

pub const fn integer_policy_bridge(
    primitive: IntegerPolicyPrimitive,
    policy: ArithmeticDomain,
) -> IntegerPolicyBridge {
    let result_law = match policy {
        ArithmeticDomain::Exact | ArithmeticDomain::Trapping => IntegerResultLaw::Mathematical,
        ArithmeticDomain::Wrapping => IntegerResultLaw::WrapToCarrier,
        ArithmeticDomain::Saturating => IntegerResultLaw::ClampToCarrier,
    };
    let formation_conditions = match (primitive, policy) {
        (IntegerPolicyPrimitive::Add, ArithmeticDomain::Exact)
        | (IntegerPolicyPrimitive::Subtract, ArithmeticDomain::Exact)
        | (IntegerPolicyPrimitive::Multiply, ArithmeticDomain::Exact) => REPRESENTABLE,
        (
            IntegerPolicyPrimitive::Divide | IntegerPolicyPrimitive::Remainder,
            ArithmeticDomain::Exact,
        ) => EXACT_DIVIDE,
        (
            IntegerPolicyPrimitive::Divide | IntegerPolicyPrimitive::Remainder,
            ArithmeticDomain::Wrapping | ArithmeticDomain::Saturating,
        ) => NONZERO_DIVISOR,
        (IntegerPolicyPrimitive::ShiftLeft, ArithmeticDomain::Exact) => EXACT_SHIFT,
        (IntegerPolicyPrimitive::ShiftLeft, ArithmeticDomain::Saturating) => SHIFT_COUNT,
        (
            IntegerPolicyPrimitive::ShiftRight,
            ArithmeticDomain::Exact | ArithmeticDomain::Saturating,
        ) => SHIFT_COUNT,
        _ => &[],
    };
    let trap_predicates = match (primitive, policy) {
        (
            IntegerPolicyPrimitive::Add
            | IntegerPolicyPrimitive::Subtract
            | IntegerPolicyPrimitive::Multiply,
            ArithmeticDomain::Trapping,
        ) => TRAP_OVERFLOW,
        (
            IntegerPolicyPrimitive::Divide | IntegerPolicyPrimitive::Remainder,
            ArithmeticDomain::Trapping,
        ) => TRAP_DIVIDE,
        (IntegerPolicyPrimitive::ShiftLeft, ArithmeticDomain::Trapping) => TRAP_SHIFT,
        (IntegerPolicyPrimitive::ShiftRight, ArithmeticDomain::Trapping) => {
            &[IntegerTrapPredicate::ShiftCountOutOfRange]
        }
        _ => &[],
    };
    let shift_count_law = match (primitive, policy) {
        (
            IntegerPolicyPrimitive::ShiftLeft | IntegerPolicyPrimitive::ShiftRight,
            ArithmeticDomain::Exact | ArithmeticDomain::Saturating,
        ) => ShiftCountLaw::MustBeWithinWidth,
        (
            IntegerPolicyPrimitive::ShiftLeft | IntegerPolicyPrimitive::ShiftRight,
            ArithmeticDomain::Wrapping,
        ) => ShiftCountLaw::EuclideanModuloWidth,
        (
            IntegerPolicyPrimitive::ShiftLeft | IntegerPolicyPrimitive::ShiftRight,
            ArithmeticDomain::Trapping,
        ) => ShiftCountLaw::TrapsWhenOutOfRange,
        _ => ShiftCountLaw::NotApplicable,
    };
    IntegerPolicyBridge {
        result_law,
        formation_conditions,
        trap_predicates,
        shift_count_law,
    }
}

#[cfg(test)]
mod tests;
