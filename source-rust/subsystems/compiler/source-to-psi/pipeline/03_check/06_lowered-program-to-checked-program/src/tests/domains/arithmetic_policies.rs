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
    // zero for `a = b = 2^31`. The concrete input `a = b = 2^31` refutes the
    // divisor obligation, so the checker rejects it with `NoDerivation`.
    let wrapped = divided_by_a_sum(Policy::Wrapping);
    let rejected = match judge(lower_lending(vec![wrapped])).unwrap() {
        RouteVerdict::Rejected { unproved, .. } => unproved,
        verdict => panic!("the division by zero must be rejected: {verdict:?}"),
    };
    assert!(
        matches!(
            rejected.as_slice(),
            [UnprovedObligation {
                kind: ObligationKind::OperationSafety { .. },
                cause: UnprovedCause::NoDerivation,
                ..
            }]
        ),
        "{rejected:?}"
    );
    // By contrast, the saturating sum clamps to `u32::MAX` (never zero), so
    // the division is proved safe.
    accepted(vec![divided_by_a_sum(Policy::Saturating)]);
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

#[test]
fn references_and_loans_of_policy_qualified_integers_check_and_run() {
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };

    let positive = r#"
use {omega}/language/core/numeric/numeric_policy.omg;

data Counter {
    count: u32 in |numeric_policy|::Wrapping;
}
machine read_wrapping(v: @u32 in |numeric_policy|::Wrapping) -> u32 in |numeric_policy|::Wrapping {
    $v + (1u32 as + |numeric_policy|::Wrapping)
}
machine bump_wrapping(v: @mutable u32 in |numeric_policy|::Wrapping) {
    $v = $v + (2u32 as + |numeric_policy|::Wrapping);
}
machine init_saturating(v: @write u8 in |numeric_policy|::Saturating) {
    $v = (250u8 as + |numeric_policy|::Saturating) + (20u8 as + |numeric_policy|::Saturating);
}
machine main() -> u32 {
    mutable x: u32 in |numeric_policy|::Wrapping = 4294967295u32 as + |numeric_policy|::Wrapping;
    bump_wrapping(@mutable x);
    let y: u32 in |numeric_policy|::Wrapping = read_wrapping(@x);
    mutable box: Counter = Counter { count: 4294967294u32 as + |numeric_policy|::Wrapping };
    bump_wrapping(@mutable box.count);
    mutable z: u8 in |numeric_policy|::Saturating;
    init_saturating(@write z);
    let y_plain: u32 = y as - |numeric_policy|::Wrapping;
    let c_plain: u32 = box.count as - |numeric_policy|::Wrapping;
    let z_plain: u8 = z as - |numeric_policy|::Saturating;
    (y_plain +% c_plain) +% (z_plain as u32)
}
"#;
    let typed = crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(positive),
        &[],
        &[],
    )
    .unwrap();
    let entry = crate::tests::build_purpose::symbol(typed.trees(), "main");
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::tests::build_purpose::roster(
            &[entry],
            &[None],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("policy-qualified integer loans must lower");
    let verdicts = crate::judge_compilation(prepared.program);
    assert!(
        !verdicts.is_empty()
            && verdicts
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "expected acceptance, got {verdicts:?}"
    );
    let Ok(RouteVerdict::Accepted(accepted)) = &verdicts[0] else {
        unreachable!();
    };
    let publication = accepted.publish_invocation().unwrap();
    let program = TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let actual = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    // x: 0xffff_ffff +% 2 = 1; y: 1 +% 1 = 2; box.count: 0xffff_fffe +% 2 = 0; z: 255 -> 2 + 0 + 255 = 257.
    assert!(
        matches!(
            actual,
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::Integer {
                    value: semantic_vocabulary::IntegerValue::Unsigned(257),
                    ..
                }
            ))
        ),
        "expected 257, got {actual:?}"
    );

    for (label, negative) in [
        (
            "plain lender for wrapping reference",
            r#"
use {omega}/language/core/numeric/numeric_policy.omg;
machine bump_wrapping(v: @mutable u32 in |numeric_policy|::Wrapping) {
    $v = $v + (1u32 as + |numeric_policy|::Wrapping);
}
machine main() {
    mutable x: u32 = 0u32;
    bump_wrapping(@mutable x);
}
"#,
        ),
        (
            "wrapping lender for plain reference",
            r#"
use {omega}/language/core/numeric/numeric_policy.omg;
machine bump_plain(v: @mutable u32) {
    $v = 1u32;
}
machine main() {
    mutable x: u32 in |numeric_policy|::Wrapping = 0u32 as + |numeric_policy|::Wrapping;
    bump_plain(@mutable x);
}
"#,
        ),
        (
            "wrapping lender for saturating reference",
            r#"
use {omega}/language/core/numeric/numeric_policy.omg;
machine bump_sat(v: @mutable u32 in |numeric_policy|::Saturating) {
    $v = $v + (1u32 as + |numeric_policy|::Saturating);
}
machine main() {
    mutable x: u32 in |numeric_policy|::Wrapping = 0u32 as + |numeric_policy|::Wrapping;
    bump_sat(@mutable x);
}
"#,
        ),
        (
            "immutable wrapping local lent mutably",
            r#"
use {omega}/language/core/numeric/numeric_policy.omg;
machine bump_wrapping(v: @mutable u32 in |numeric_policy|::Wrapping) {
    $v = $v + (1u32 as + |numeric_policy|::Wrapping);
}
machine main() {
    let x: u32 in |numeric_policy|::Wrapping = 0u32 as + |numeric_policy|::Wrapping;
    bump_wrapping(@mutable x);
}
"#,
        ),
        (
            "plain record field lent to wrapping reference",
            r#"
use {omega}/language/core/numeric/numeric_policy.omg;
data PlainCounter { count: u32; }
machine bump_wrapping(v: @mutable u32 in |numeric_policy|::Wrapping) {
    $v = $v + (1u32 as + |numeric_policy|::Wrapping);
}
machine main() {
    mutable c: PlainCounter = PlainCounter { count: 0u32 };
    bump_wrapping(@mutable c.count);
}
"#,
        ),
    ] {
        match crate::tests::boundary_calls::try_typed(negative) {
            Err(diagnostic) => assert!(!diagnostic.message.is_empty(), "{label}"),
            Ok(typed) => {
                let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
                let entry = crate::tests::build_purpose::symbol(prepared.trees(), "main");
                let refusal =
                    crate::lowering::elaborate_closure(prepared.trees(), entry).expect_err(label);
                assert_eq!(
                    refusal.reason,
                    RefusalReason::Violation,
                    "{label}: {refusal:?}"
                );
            }
        }
    }
}

#[test]
fn arithmetic_cancellation_modes_parity_and_semantic_refusal() {
    let judge_source = |source: &str| -> RouteVerdict {
        let typed = crate::prepare_fixture(crate::tests::build_purpose::frontier_with_core(
            source,
            "machine builder() {}",
            source_provenance::DependencyScope::Product,
            &[],
        ));
        let entry = crate::tests::build_purpose::symbol(typed.trees(), "main");
        let mut verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
                crate::tests::build_purpose::roster(
                    &[entry],
                    &[Some(crate::tests::build_purpose::package())],
                    source_provenance::DependencyScope::Product,
                ),
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("fixture must lower")
            .program,
        );
        verdicts
            .remove(0)
            .expect("route verdict should not be a compilation refusal")
    };

    for (label, positive) in [
        (
            "guarded saturating subtract-then-add equality and order",
            r#"
machine main(value: u64, amount: u64) -> u64
    requires amount <= value
    ensures result == value, result <= value
    reaches none
{
    (value -| amount) +| amount
}
"#,
        ),
        (
            "guarded saturating add-then-subtract equality",
            r#"
machine main(value: u8, amount: u8) -> u8
    requires value <= 255u8 - amount
    ensures result == value
    reaches none
{
    (value +| amount) -| amount
}
"#,
        ),
        (
            "exact cancellation under non-overflowing bounds",
            r#"
machine main(value: u64, amount: u64) -> u64
    requires value <= 100, amount <= value
    ensures result == value
    reaches none
{
    amount + (value - amount)
}
"#,
        ),
        (
            "wrapping subtract-then-add cancellation",
            r#"
machine main(value: u64, amount: u64) -> u64
    ensures result == value
    reaches none
{
    (value -% amount) +% amount
}
"#,
        ),
        (
            "exact-inner addition under wrapping subtraction",
            r#"
machine main(value: u64, amount: u64) -> u64
    requires value <= 100, amount <= 100
    ensures result == value
    reaches none
{
    (value + amount) -% amount
}
"#,
        ),
    ] {
        match judge_source(positive) {
            RouteVerdict::Accepted(_) => {}
            other => panic!("{label} must be accepted, got {other:?}"),
        }
    }

    for (label, negative) in [
        (
            "unguarded saturating subtract-then-add equality",
            r#"
machine main(value: u64, amount: u64) -> u64
    ensures result == value
    reaches none
{
    (value -| amount) +| amount
}
"#,
        ),
        (
            "unguarded saturating subtract-then-add order",
            r#"
machine main(value: u64, amount: u64) -> u64
    ensures result <= value
    reaches none
{
    (value -| amount) +| amount
}
"#,
        ),
        (
            "mixed saturating-then-wrapping",
            r#"
machine main(value: u64, amount: u64) -> u64
    ensures result == value
    reaches none
{
    (value -| amount) +% amount
}
"#,
        ),
        (
            "mixed wrapping-then-saturating",
            r#"
machine main(value: u64, amount: u64) -> u64
    ensures result == value
    reaches none
{
    (value -% amount) +| amount
}
"#,
        ),
        (
            "unguarded u8 saturating add-then-subtract overflow",
            r#"
machine main(value: u8, amount: u8) -> u8
    ensures result == value
    reaches none
{
    (value +| amount) -| amount
}
"#,
        ),
        (
            "saturating vs wrapping comparison call",
            r#"
machine equal(left: u64, right: u64) requires left == right reaches none {}
machine main(value: u64, amount: u64) reaches none {
    equal(value -| amount, value -% amount);
}
"#,
        ),
    ] {
        match judge_source(negative) {
            RouteVerdict::Rejected { unproved, .. } => {
                assert!(
                    !unproved.is_empty()
                        && unproved.iter().all(|obligation| matches!(
                            obligation.cause,
                            UnprovedCause::NoDerivation
                        )),
                    "{label} must fail with NoDerivation (exit 1), got {unproved:?}"
                );
            }
            other => panic!("{label} must be rejected with NoDerivation, got {other:?}"),
        }
    }
}
