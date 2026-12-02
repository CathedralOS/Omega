// Which unproved goals are `Incomplete` rather than `Reject` (`prove::reach`):
// one that depends on a value an operation outside the integer rules
// defines, in the same machine or behind an inferred input or result, and
// never one that fails on operations the rules bound exactly.

use crate::tests::*;

fn incomplete(elaboration: crate::lowering::Elaboration) -> Vec<UnprovedObligation> {
    match judge(Ok(elaboration)).unwrap() {
        RouteVerdict::Incomplete(unproved) => {
            assert!(
                unproved
                    .iter()
                    .all(|row| row.cause == UnprovedCause::NoRuleForGoalForm),
                "{unproved:?}"
            );
            unproved
        }
        verdict => panic!("the route must leave the program undecided: {verdict:?}"),
    }
}

fn no_derivation(elaboration: crate::lowering::Elaboration) -> Vec<UnprovedObligation> {
    match judge(Ok(elaboration)).unwrap() {
        RouteVerdict::Rejected { unproved, .. } => {
            assert!(
                unproved
                    .iter()
                    .any(|row| row.cause == UnprovedCause::NoDerivation),
                "{unproved:?}"
            );
            unproved
        }
        verdict => panic!("the program must be rejected: {verdict:?}"),
    }
}

fn private(
    machines: Vec<Machine>,
    inputs: &[u64],
    results: &[u64],
) -> crate::lowering::Elaboration {
    let mut elaboration = lower(machines).unwrap();
    elaboration.private_inputs = inputs.iter().copied().map(id).collect();
    elaboration.local_results = results.iter().copied().map(id).collect();
    elaboration
}

/// `limit - (value <operation> operand)` for `value` in `59..=59`.
fn headroom_of(limit: u128, operation: Strict, operand: Expression) -> Machine {
    Machine {
        requires: vec![at_most(1, 59), at_least(1, 59)],
        ..machine(
            vec![u32_type(), u32_type()],
            vec![returns(strict(
                Strict::Subtract,
                unsigned(limit),
                strict(operation, slot(0, u32_type()), operand),
            ))],
        )
    }
}

#[test]
fn a_goal_on_an_exclusive_or_is_incomplete() {
    // `value ^ 15` with `value` in 48..=63 stays in 48..=63, so the
    // subtraction is safe, and no rule bounds an exclusive or.
    let ranged = Machine {
        requires: vec![at_most(1, 63), at_least(1, 48)],
        ..headroom_of(63, Strict::BitwiseXor, unsigned(15))
    };
    let unproved = incomplete(lower(vec![ranged]).unwrap());
    assert!(unproved.iter().all(|row| safety(&row.kind)));
}

#[test]
fn an_exclusive_or_of_an_operand_fixed_by_its_bounds_is_evaluated() {
    // `59 <= value <= 59` lands `value` on 59, and the kernel evaluates the
    // closed `59 ^ 15` as 52 (`wiki/spec/proofs/contracts.md`, "Range
    // propagation": "the tightest literal bounds order reasoning gives it").
    let fixed = lower(vec![headroom_of(63, Strict::BitwiseXor, unsigned(15))]).unwrap();
    assert!(matches!(
        judge(Ok(fixed)).unwrap(),
        RouteVerdict::Accepted(_)
    ));
}

#[test]
fn a_goal_on_a_quotient_by_a_value_is_incomplete_and_by_a_literal_rejects() {
    // 29 - 59 / d with d in 2..=3 is safe, and the rules know only that the
    // quotient is at most its dividend: they do not use what is known of `d`.
    let mut by_value = headroom_of(29, Strict::Divide, slot(1, u32_type()));
    by_value.requires = vec![
        at_most(1, 59),
        at_most(2, 3),
        at_least(1, 59),
        at_least(2, 2),
    ];
    incomplete(lower(vec![by_value]).unwrap());
    // 2 - 59 / 2 underflows, and the rules bound a quotient by a literal
    // exactly: the failure is the program's.
    let underflow = Machine {
        requires: vec![at_most(1, 59), at_least(1, 59)],
        ..machine(
            vec![u32_type()],
            vec![returns(strict(
                Strict::Subtract,
                unsigned(2),
                strict(Strict::Divide, slot(0, u32_type()), unsigned(2)),
            ))],
        )
    };
    no_derivation(lower(vec![underflow]).unwrap());
}

#[test]
fn a_goal_that_fails_on_exact_operations_alone_still_rejects() {
    // 58 - (value + 0) with value == 59: add and subtract are reached.
    let unproved = no_derivation(
        lower(vec![Machine {
            requires: vec![at_most(1, 59), at_least(1, 59)],
            ..machine(
                vec![u32_type()],
                vec![returns(strict(
                    Strict::Subtract,
                    unsigned(58),
                    strict(Strict::Add, slot(0, u32_type()), unsigned(0)),
                ))],
            )
        }])
        .unwrap(),
    );
    assert!(
        unproved
            .iter()
            .all(|row| row.cause == UnprovedCause::NoDerivation)
    );
}

/// Returns `value ^ 15`, with no contract.
fn mixed() -> Machine {
    machine(
        vec![u32_type()],
        vec![returns(strict(
            Strict::BitwiseXor,
            slot(0, u32_type()),
            unsigned(15),
        ))],
    )
}

fn subtracts_call(callee: u64) -> Machine {
    machine(
        vec![u32_type()],
        vec![returns(strict(
            Strict::Subtract,
            unsigned(63),
            call(callee, vec![slot(0, u32_type())]),
        ))],
    )
}

#[test]
fn an_unreached_result_of_a_private_helper_is_unreached_in_its_caller() {
    incomplete(private(vec![subtracts_call(2), mixed()], &[], &[2]));
    // A helper that is not a private subject body is known by its written
    // contract alone, and the caller needs more than it states.
    no_derivation(private(vec![subtracts_call(2), mixed()], &[], &[]));
}

#[test]
fn an_unreached_actual_is_unreached_in_the_helper_that_infers_its_input() {
    // The entry passes `value ^ 15` to a helper with no written input.
    let entry = machine(
        vec![u32_type()],
        vec![returns(call(
            2,
            vec![strict(
                Strict::BitwiseXor,
                slot(0, u32_type()),
                unsigned(15),
            )],
        ))],
    );
    let helper = || {
        machine(
            vec![u32_type()],
            vec![returns(strict(
                Strict::Subtract,
                unsigned(63),
                slot(0, u32_type()),
            ))],
        )
    };
    let unproved = incomplete(private(vec![entry, helper()], &[2], &[]));
    assert!(unproved.iter().all(|row| row.machine == id(2)));
    // With a reached actual the same helper is rejected: nothing bounds it.
    let forward = machine(
        vec![u32_type()],
        vec![returns(call(2, vec![slot(0, u32_type())]))],
    );
    no_derivation(private(vec![forward, helper()], &[2], &[]));
}

#[test]
fn a_private_helper_returning_a_landed_non_contiguous_mask_reaches_its_verdict() {
    let helper = || Machine {
        requires: vec![at_least(1, 466), at_most(1, 466)],
        ..machine(
            vec![u32_type()],
            vec![returns(strict(
                Strict::BitwiseAnd,
                slot(0, u32_type()),
                unsigned(256),
            ))],
        )
    };
    let caller = |limit: u128| {
        machine(
            vec![],
            vec![returns(strict(
                Strict::Subtract,
                unsigned(limit),
                call(2, vec![unsigned(466)]),
            ))],
        )
    };
    // 466 & 256 == 256: 256 - 256 is safe; 255 - 256 underflows with NoDerivation.
    assert!(matches!(
        judge(Ok(private(vec![caller(256), helper()], &[2], &[2]))).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    let unproved = no_derivation(private(vec![caller(255), helper()], &[2], &[2]));
    assert!(unproved.iter().all(|row| safety(&row.kind)));
}

#[test]
fn a_private_helper_returning_a_landed_remainder_by_value_reaches_its_verdict() {
    let helper = || Machine {
        requires: vec![
            at_least(1, 499),
            at_most(1, 499),
            at_least(2, 200),
            at_most(2, 200),
        ],
        ..machine(
            vec![u32_type(), u32_type()],
            vec![returns(strict(
                Strict::Remainder,
                slot(0, u32_type()),
                slot(1, u32_type()),
            ))],
        )
    };
    let caller = |subtrahend: u128| {
        machine(
            vec![],
            vec![returns(strict(
                Strict::Subtract,
                call(2, vec![unsigned(499), unsigned(200)]),
                unsigned(subtrahend),
            ))],
        )
    };
    // 499 % 200 == 99: 99 - 99 is safe; 99 - 100 underflows with NoDerivation.
    assert!(matches!(
        judge(Ok(private(vec![caller(99), helper()], &[2], &[2]))).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    let unproved = no_derivation(private(vec![caller(100), helper()], &[2], &[2]));
    assert!(unproved.iter().all(|row| safety(&row.kind)));
}

#[test]
fn a_private_helper_returning_a_landed_xor_reaches_its_verdict() {
    let helper = || Machine {
        requires: vec![at_least(1, 59), at_most(1, 59)],
        ..machine(
            vec![u32_type()],
            vec![returns(strict(
                Strict::BitwiseXor,
                slot(0, u32_type()),
                unsigned(15),
            ))],
        )
    };
    let caller = |limit: u128| {
        machine(
            vec![],
            vec![returns(strict(
                Strict::Subtract,
                unsigned(limit),
                call(2, vec![unsigned(59)]),
            ))],
        )
    };
    // 59 ^ 15 == 52: 52 - 52 is safe; 51 - 52 underflows with NoDerivation.
    assert!(matches!(
        judge(Ok(private(vec![caller(52), helper()], &[2], &[2]))).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    let unproved = no_derivation(private(vec![caller(51), helper()], &[2], &[2]));
    assert!(unproved.iter().all(|row| safety(&row.kind)));
}

#[test]
fn a_match_join_helper_landed_by_entry_inputs_clears_pass_one_unreached() {
    use crate::tests::build_purpose::judge_build;

    let program = |limit: u64| {
        format!(
            r#"
machine choose(val: u64, flag: bool) -> u64
ensures result <= 256u64
{{
    match flag {{
        true -> val & 256u64,
        false -> val & 127u64,
    }}
}}

machine exercise(val: u64, flag: bool) -> u64 {{
    let masked: u64 = choose(val, flag);
    let diff: u64 = {limit}u64 - masked;
    diff
}}

machine build_entry() {{
    let _diff: u64 = exercise(466u64, true);
}}
"#
        )
    };
    // 466 & 256 == 256: 256 - masked is safe; 255 - masked must reject with
    // NoDerivation rather than staying Incomplete from pass 1 before entry_inputs.
    assert!(matches!(
        judge_build(&program(256)).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    match judge_build(&program(255)).unwrap() {
        RouteVerdict::Rejected { unproved, .. } => {
            assert!(
                unproved
                    .iter()
                    .any(|row| row.cause == UnprovedCause::NoDerivation && safety(&row.kind)),
                "{unproved:?}"
            );
        }
        verdict => panic!("expected rejection with NoDerivation, got {verdict:?}"),
    }
}
