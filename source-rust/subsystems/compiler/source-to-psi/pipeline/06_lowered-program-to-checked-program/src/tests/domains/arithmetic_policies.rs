// Integers whose type carries the `Wrapping` or `Saturating` policy.
//
//     machine mix(hash: u32 in Wrapping, byte: u32 in Wrapping) -> u32 in Wrapping {
//         hash * byte + byte
//     }
//
// The policy chooses the operation: an add, subtract or multiply under either
// policy is total and owes nothing, a divide or remainder still owes its
// divisor, and what the operation returns is the wrapped or clamped value,
// which is not the mathematical result. Each obligation and each result
// equation here comes from Terminal semantics for the operation the lowering
// named; these tests pin that a policy operation is never judged as the Exact
// one, in either direction.

use crate::lowering::Policy;
use crate::tests::mutable_formals::unsafe_operations;
use crate::tests::references::{Lending, accepted, lower_lending, named, unit};
use crate::tests::*;
use terminal_psi::OperationKind;

fn qualified(policy: Policy) -> ValueType {
    ValueType::Scalar(
        u32_type(),
        crate::lowering::Qualification::of_policy(policy),
    )
}

fn plain() -> ValueType {
    u32_type().into()
}

fn of(kind: ExpressionKind, result: ValueType) -> Expression {
    Expression {
        call_context: None,
        kind,
        result: Some(result),
        source: nowhere(),
    }
}

/// `left <operation> right`, whose result has type `result`.
fn operate(
    operation: Strict,
    left: Expression,
    right: Expression,
    result: ValueType,
) -> Expression {
    of(
        ExpressionKind::Strict {
            operation,
            policy: result.policy(),
            left: Box::new(left),
            right: Box::new(right),
        },
        result,
    )
}

/// `operand as <target>`, a cast that changes only the policy.
fn requalified(operand: Expression, target: ValueType) -> Expression {
    of(ExpressionKind::Requalify(Box::new(operand)), target)
}

/// `f(a: T, b: T) { a <operation> b; }` with both formals and the result of
/// type `operand`.
fn binary(operation: Strict, operand: ValueType, requires: Vec<Proposition>) -> Lending {
    Lending {
        requires,
        ..unit(
            vec![operand, operand],
            vec![Statement::discard(operate(
                operation,
                named(0, operand),
                named(1, operand),
                operand,
            ))],
        )
    }
}

fn operations(elaboration: &crate::lowering::Elaboration) -> Vec<&OperationKind> {
    elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| &machine.blocks)
        .flat_map(|block| &block.operations)
        .map(|operation| &operation.kind)
        .collect()
}

#[test]
fn an_add_under_a_policy_is_total_and_the_exact_add_is_not() {
    for (policy, operation) in [
        (Policy::Wrapping, Strict::Add),
        (Policy::Wrapping, Strict::Subtract),
        (Policy::Wrapping, Strict::Multiply),
        (Policy::Saturating, Strict::Add),
        (Policy::Saturating, Strict::Subtract),
        (Policy::Saturating, Strict::Multiply),
    ] {
        let closure = accepted(vec![binary(operation, qualified(policy), Vec::new())]);
        let kinds = operations(&closure.elaboration);
        assert_eq!(kinds.len(), 1, "{policy:?} {operation:?}");
        assert!(
            matches!(
                (policy, kinds[0]),
                (
                    Policy::Wrapping,
                    OperationKind::WrappingIntegerAdd { .. }
                        | OperationKind::WrappingIntegerSubtract { .. }
                        | OperationKind::WrappingIntegerMultiply { .. }
                ) | (
                    Policy::Saturating,
                    OperationKind::SaturatingIntegerAdd { .. }
                        | OperationKind::SaturatingIntegerSubtract { .. }
                        | OperationKind::SaturatingIntegerMultiply { .. }
                )
            ),
            "{policy:?} {operation:?}: {:?}",
            kinds[0]
        );
        // The same operands under no policy: the Exact operation, which
        // owes that its result fits and has nothing to prove it from.
        let exact = binary(operation, plain(), Vec::new());
        assert_eq!(
            unsafe_operations(judge(lower_lending(vec![exact])).unwrap()),
            1,
            "{operation:?}"
        );
    }
}

#[test]
fn a_policy_result_uses_an_explicit_membership_edge() {
    use terminal_semantics::scalar_qualifications::{ScalarQualificationError, validate};

    for (policy, other_policy) in [
        (Policy::Wrapping, Policy::Saturating),
        (Policy::Saturating, Policy::Wrapping),
    ] {
        let result_type = qualified(policy);
        for carried in 0..2 {
            let mut parameters = vec![plain(), plain(), qualified(other_policy)];
            parameters[carried] = result_type;
            let add = operate(
                Strict::Add,
                named(0, parameters[0]),
                named(1, parameters[1]),
                result_type,
            );
            let mut closure = accepted(vec![unit(parameters, vec![Statement::discard(add)])]);
            let module = &mut closure.elaboration.module;
            let machine = &module.machines[0];
            let matching = machine.parameters[carried].qualifications;
            let unqualified = machine.parameters[1 - carried].qualifications;
            let other = machine.parameters[2].qualifications;
            let result = machine
                .operations()
                .next()
                .unwrap()
                .result
                .scalar_ref()
                .unwrap();
            assert!(!matching.is_empty());
            assert!(unqualified.is_empty());
            assert_ne!(matching, other);
            assert!(result.qualifications.is_empty());
            let primitive = result.id;
            let edge = module
                .types
                .scalar_qualifications
                .coercions
                .iter()
                .find(|edge| edge.machine == machine.id && edge.source == primitive)
                .expect("core operator results use an ordinary qualification change");
            let established = terminal_semantics::scalar_qualifications::values(machine)
                .find(|value| value.id == edge.destination)
                .unwrap();
            assert_eq!(established.qualifications, matching);
            assert!(validate(module).is_ok());

            // A primitive cannot mint either the selected policy or another
            // one directly. Membership belongs to the checked same-value edge.
            for forged in [matching, other] {
                for operation in module.machines[0]
                    .blocks
                    .iter_mut()
                    .flat_map(|block| &mut block.operations)
                {
                    if let terminal_psi::OperationResult::Scalar(result) = &mut operation.result
                        && result.id == primitive
                    {
                        result.qualifications = forged;
                    }
                }
                assert!(matches!(
                    validate(module),
                    Err(ScalarQualificationError::MalformedMachine {
                        detail: "ordinary scalar operation cannot establish a declared domain",
                        ..
                    })
                ));
            }
        }
    }
}

#[test]
fn a_policy_does_not_supply_a_divisor() {
    // "An overflow policy does not invent a result for undefined operands
    // such as an integer zero divisor": `a / b` and `a % b` owe `b != 0`
    // under either policy, and `requires b >= 1` pays it.
    for policy in [Policy::Wrapping, Policy::Saturating] {
        for operation in [Strict::Divide, Strict::Remainder] {
            let unbounded = binary(operation, qualified(policy), Vec::new());
            assert_eq!(
                unsafe_operations(judge(lower_lending(vec![unbounded])).unwrap()),
                1,
                "{policy:?} {operation:?}"
            );
            accepted(vec![binary(
                operation,
                qualified(policy),
                vec![at_least(2, 1)],
            )]);
        }
    }
}

/// `f(a: u32, b: u32) requires a >= 2^31, b >= 2^31 { 1 / <sum>; }`, where
/// `<sum>` is `a + b` under `policy` cast back to `u32`.
fn divided_by_a_sum(policy: Policy) -> Lending {
    let half = 1u128 << 31;
    let sum = requalified(
        operate(
            Strict::Add,
            requalified(named(0, plain()), qualified(policy)),
            requalified(named(1, plain()), qualified(policy)),
            qualified(policy),
        ),
        plain(),
    );
    Lending {
        requires: vec![at_least(1, half), at_least(2, half)],
        ..unit(
            vec![plain(), plain()],
            vec![Statement::discard(operate(
                Strict::Divide,
                unsigned(1),
                sum,
                plain(),
            ))],
        )
    }
}

#[test]
fn a_wrapped_sum_is_not_the_mathematical_sum() {
    // With both operands at least 2^31 the mathematical sum is at least
    // 2^32 and so nonzero, but the wrapped sum is `a + b - 2^32`, which is
    // zero for `a = b = 2^31`. The division by it must not be discharged: a
    // checker that read the Wrapping add as the Exact one would accept a
    // division by zero.
    //
    // The verdict is `Incomplete`, not `Rejected`. The goal is that the
    // divisor is nonzero, and the divisor is defined only by a Wrapping
    // add, an operation the integer rules have no bound for
    // (`prove::has_rules_for`). A goal that depends on such a value is one
    // the route cannot decide either way, so it reports a missing verdict
    // and not a defect in the program.
    let wrapped = divided_by_a_sum(Policy::Wrapping);
    let undecided = match judge(lower_lending(vec![wrapped])).unwrap() {
        RouteVerdict::Incomplete(undecided) => undecided,
        verdict => panic!("the division must be left undecided: {verdict:?}"),
    };
    assert!(
        matches!(
            undecided.as_slice(),
            [UnprovedObligation {
                kind: ObligationKind::OperationSafety { .. },
                cause: UnprovedCause::NoRuleForGoalForm,
                ..
            }]
        ),
        "{undecided:?}"
    );
    // The casts compute nothing: the operations are the literal, the add
    // and the divide.
    let elaboration = lower_lending(vec![divided_by_a_sum(Policy::Wrapping)]).unwrap();
    let kinds = operations(&elaboration);
    assert!(
        matches!(
            kinds.as_slice(),
            [
                OperationKind::IntegerConstant { .. },
                OperationKind::WrappingIntegerAdd { .. },
                OperationKind::ExactIntegerDivide { .. }
            ]
        ),
        "{kinds:?}"
    );
}

#[test]
fn a_saturating_shift_must_prove_its_count_even_if_the_shifted_bits_can_be_reduced() {
    // Saturation covers the result, and the original count still needs its
    // width check. Wrapping uses the total reducing primitive directly.
    let shift = |policy| {
        unit(
            vec![qualified(policy), plain()],
            vec![Statement::discard(operate(
                Strict::ShiftLeft,
                named(0, qualified(policy)),
                named(1, plain()),
                qualified(policy),
            ))],
        )
    };
    let closure = accepted(vec![shift(Policy::Wrapping)]);
    assert!(matches!(
        operations(&closure.elaboration).as_slice(),
        [OperationKind::WrappingIntegerShiftLeft { .. }]
    ));
    let saturated = lower_lending(vec![shift(Policy::Saturating)]).unwrap();
    let kinds = operations(&saturated);
    assert!(
        kinds
            .iter()
            .any(|kind| matches!(kind, OperationKind::ExactIntegerShiftRight { .. }))
    );
    let unproved = match judge(Ok(saturated)).unwrap() {
        RouteVerdict::Incomplete(unproved) | RouteVerdict::Rejected { unproved, .. } => unproved,
        verdict => panic!("the count requires a proof: {verdict:?}"),
    };
    assert!(
        unproved
            .iter()
            .any(|obligation| matches!(obligation.kind, ObligationKind::OperationSafety { .. }))
    );
}
