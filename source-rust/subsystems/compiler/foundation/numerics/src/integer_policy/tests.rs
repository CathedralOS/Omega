// Support test module for `numerics::integer_policy`: verifies result laws,
// formation conditions, trap predicates, and shift-count rules across all four policies.

use super::{
    ArithmeticDomain, EXACT_DIVIDE, EXACT_SHIFT, IntegerPolicyBridge, IntegerPolicyPrimitive,
    IntegerResultLaw, IntegerTrapPredicate, NONZERO_DIVISOR, SHIFT_COUNT, ShiftCountLaw,
    TRAP_DIVIDE, TRAP_OVERFLOW, TRAP_SHIFT, integer_policy_bridge,
};

#[test]
fn arithmetic_policies_publish_distinct_result_laws() {
    let primitive = IntegerPolicyPrimitive::Add;
    assert_eq!(
        integer_policy_bridge(primitive, ArithmeticDomain::Exact).result_law,
        IntegerResultLaw::Mathematical
    );
    assert_eq!(
        integer_policy_bridge(primitive, ArithmeticDomain::Wrapping).result_law,
        IntegerResultLaw::WrapToCarrier
    );
    assert_eq!(
        integer_policy_bridge(primitive, ArithmeticDomain::Saturating).result_law,
        IntegerResultLaw::ClampToCarrier
    );
    assert_eq!(
        integer_policy_bridge(primitive, ArithmeticDomain::Trapping).result_law,
        IntegerResultLaw::Mathematical
    );
}

#[test]
fn division_and_remainder_keep_definedness_and_traps_policy_specific() {
    for primitive in [
        IntegerPolicyPrimitive::Divide,
        IntegerPolicyPrimitive::Remainder,
    ] {
        assert_eq!(
            integer_policy_bridge(primitive, ArithmeticDomain::Exact).formation_conditions,
            EXACT_DIVIDE,
        );
        for policy in [ArithmeticDomain::Wrapping, ArithmeticDomain::Saturating] {
            assert_eq!(
                integer_policy_bridge(primitive, policy).formation_conditions,
                NONZERO_DIVISOR
            );
        }
        let trapping = integer_policy_bridge(primitive, ArithmeticDomain::Trapping);
        assert!(trapping.formation_conditions.is_empty());
        assert_eq!(trapping.trap_predicates, TRAP_DIVIDE);
        assert_ne!(trapping.trap_predicates, TRAP_OVERFLOW);
    }
}

#[test]
fn shift_count_policy_matches_the_settled_catalog() {
    let primitive = IntegerPolicyPrimitive::ShiftLeft;
    assert_eq!(
        integer_policy_bridge(primitive, ArithmeticDomain::Exact),
        IntegerPolicyBridge {
            result_law: IntegerResultLaw::Mathematical,
            formation_conditions: EXACT_SHIFT,
            trap_predicates: &[],
            shift_count_law: ShiftCountLaw::MustBeWithinWidth,
        }
    );
    assert_eq!(
        integer_policy_bridge(primitive, ArithmeticDomain::Wrapping).shift_count_law,
        ShiftCountLaw::EuclideanModuloWidth
    );
    assert_eq!(
        integer_policy_bridge(primitive, ArithmeticDomain::Saturating).formation_conditions,
        SHIFT_COUNT
    );
    assert_eq!(
        integer_policy_bridge(primitive, ArithmeticDomain::Trapping).trap_predicates,
        TRAP_SHIFT
    );

    let right = IntegerPolicyPrimitive::ShiftRight;
    assert_eq!(
        integer_policy_bridge(right, ArithmeticDomain::Exact).formation_conditions,
        SHIFT_COUNT
    );
    assert_eq!(
        integer_policy_bridge(right, ArithmeticDomain::Wrapping).shift_count_law,
        ShiftCountLaw::EuclideanModuloWidth
    );
    assert_eq!(
        integer_policy_bridge(right, ArithmeticDomain::Trapping).trap_predicates,
        &[IntegerTrapPredicate::ShiftCountOutOfRange]
    );
}
