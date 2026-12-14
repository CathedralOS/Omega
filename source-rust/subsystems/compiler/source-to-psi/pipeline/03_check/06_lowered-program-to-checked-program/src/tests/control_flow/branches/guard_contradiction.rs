// A guard that cannot be taken, where the facts that rule it out relate two
// values and no literal: after `requires low <= high`, the arm of
// `high < low` is unreachable, so the arithmetic on it owes nothing.
//
// The prover closes it without a kernel rule of its own: the arm knows
// `c == true` for the guard's value `c`, and `c == false` denotes
// `low <= high`, which is known, so `true == false` follows and the kernel's
// denotation calls that `Falsehood`. This checks that step against arithmetic
// on every pair of 8-bit values; `ranges` runs it on programs
// (`an_order_between_two_values_rules_out_the_guard_that_contradicts_it`).

use proof_admission::{PrimitiveJudgment, check_value_equality_denotation, decide_primitive};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ValueId};

use crate::tests::*;

#[test]
fn a_guard_and_its_negation_agree_with_arithmetic_on_every_pair_of_small_values() {
    const CONDITION: u64 = 1;
    const LOW: u64 = 2;
    const HIGH: u64 = 3;
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let integer = IntegerType::new(sign, 8).unwrap();
        let scalar = ScalarType::Integer(integer);
        let context = PropositionContext::from_value_types([
            (ValueId::new(CONDITION).unwrap(), ScalarType::Boolean),
            (ValueId::new(LOW).unwrap(), scalar),
            (ValueId::new(HIGH).unwrap(), scalar),
        ])
        .unwrap();
        let condition = ScalarTerm::value(id(CONDITION), ScalarType::Boolean);
        let is = |value| Proposition::Equal(condition.clone(), ScalarTerm::Boolean(value));
        // `c == (high < low)`, the guard's result equation.
        let defined = |high: &ScalarTerm, low: &ScalarTerm| {
            Proposition::Equal(
                condition.clone(),
                ScalarTerm::IntegerLessThan {
                    scalar_type: integer,
                    left: Box::new(high.clone()),
                    right: Box::new(low.clone()),
                },
            )
        };
        let denotes = |goal: &Proposition, definition: &Proposition| {
            check_value_equality_denotation(&context, goal, [definition]).unwrap()
        };

        // Over values: the taken guard is the strict order, and its negation
        // is exactly the opposite non-strict order. This is the one step the
        // prover's contradiction rests on.
        let (low, high) = (formal(LOW, scalar), formal(HIGH, scalar));
        let definition = defined(&high, &low);
        assert_eq!(
            denotes(&is(true), &definition),
            Proposition::LessThan(high.clone(), low.clone())
        );
        assert_eq!(
            denotes(&is(false), &definition),
            Proposition::LessOrEqual(low.clone(), high.clone())
        );

        // Over every pair of values of the type: those two orders, decided by
        // the kernel on literals, are what the machine computes, and exactly
        // one of them holds. So `low <= high` and a taken `high < low` never
        // hold together, for either sign, including both ends of the range.
        let (minimum, maximum): (i128, i128) = match sign {
            IntegerSign::Signed => (i128::from(i8::MIN), i128::from(i8::MAX)),
            IntegerSign::Unsigned => (0, i128::from(u8::MAX)),
        };
        let literal = |number: i128| {
            ScalarTerm::integer(integer, IntegerValue::for_sign(sign, number).unwrap()).unwrap()
        };
        let holds = |proposition: &Proposition| {
            decide_primitive(
                &context,
                proposition,
                PrimitiveJudgment::ClosedIntegerRelation,
            )
            .is_ok()
        };
        let truth = |holds: bool| {
            if holds {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            }
        };
        let mut pairs = 0u32;
        for low_number in minimum..=maximum {
            for high_number in minimum..=maximum {
                let (low, high) = (literal(low_number), literal(high_number));
                let taken = high_number < low_number;
                let known = low_number <= high_number;
                assert_ne!(taken, known, "{sign:?} low {low_number} high {high_number}");
                assert_eq!(
                    holds(&Proposition::LessThan(high.clone(), low.clone())),
                    taken
                );
                assert_eq!(
                    holds(&Proposition::LessOrEqual(low.clone(), high.clone())),
                    known
                );
                let definition = defined(&high, &low);
                assert_eq!(denotes(&is(true), &definition), truth(taken));
                assert_eq!(denotes(&is(false), &definition), truth(known));
                pairs += 1;
            }
        }
        assert_eq!(pairs, 256 * 256);
    }
}

/// callee(a) crashes Trap when a == 0 { when a == 0 -> crash Trap; return a }
/// caller() { return callee(<argument>) }, publishing no route: the call may
/// stay only when its own argument disproves the callee's guard.
fn calls_with(argument: u128) -> (crate::lowering::Elaboration, Discharge) {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    let signature = |parameters: Vec<ValueType>, crashes| Signature {
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        operational: Default::default(),
        parameters,
        erased: Vec::new(),
        borrowed: Vec::new(),
        result: Some(u32_type().into()),
        requires: Vec::new(),
        ensures: Vec::new(),
        reaches: crate::lowering::Ceiling::Inferred,
        invokes: crate::lowering::Ceiling::Inferred,
        crashes: CrashCeiling::Authored(crashes),
        termination: Termination::Silent,
        ranking: None,
    };
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(call(2, vec![unsigned(argument)]))],
    });
    signatures.push(signature(Vec::new(), Vec::new()));
    let zero = || {
        expression(
            ExpressionKind::Strict {
                operation: Strict::Equal,
                policy: None,
                left: Box::new(slot(0, u32_type())),
                right: Box::new(unsigned(0)),
            },
            Some(ScalarType::Boolean),
        )
    };
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![u32_type().into()],
        statements: vec![
            Statement::Arm {
                guard: ArmGuard::When(zero()),
                target: Target::Crash(semantic_vocabulary::CrashCause::Trap),
                source: nowhere(),
            },
            returns(slot(0, u32_type())),
        ],
    });
    signatures.push(signature(
        vec![u32_type().into()],
        vec![terminal_psi::CrashRouteBucket {
            cause: semantic_vocabulary::CrashCause::Trap,
            alternatives: vec![terminal_psi::CrashRouteGuard::Predicate(
                terminal_psi::CrashPredicateTerm::new(Proposition::Equal(
                    formal(1, u32_type()),
                    bound(u32_type(), IntegerValue::Unsigned(0)),
                )),
            )],
        }],
    ));
    let mut elaboration =
        crate::lowering::lower_bodies(id(1), &bodies, &signatures, &IdTable::default()).unwrap();
    let result = discharge(&mut elaboration, &mut Default::default()).unwrap();
    (elaboration, result)
}

#[test]
fn a_literal_argument_disproves_an_equality_crash_guard() {
    let coverage = |kind: &ObligationKind| matches!(kind, ObligationKind::CrashCoverage { .. });
    let (elaboration, result) = calls_with(3);
    let [(obligation, verdict)] = verdicts(&elaboration, &result, 1, coverage)[..] else {
        panic!("one call site")
    };
    assert_kernel_accepted(&elaboration, 1, obligation, proof_evidence(verdict));
    // The twin passes zero: the guard holds and nothing covers the crash.
    let (elaboration, result) = calls_with(0);
    assert_unproved(verdicts(&elaboration, &result, 1, coverage)[0].1);
}

/// The arm the guard leaves can only be ruled out through a closed term:
/// `diff` is `63 - (100 & 63)`, which has a value, but no literal. The
/// refutation must reach the kernel stated between plain literals, which is
/// the only form its denotation calls `Falsehood`; stated over the closed
/// term itself the kernel refused the proof evidence
/// (`RuleConclusionMismatch("predicate denotation")`) and the program, which
/// is correct, could not be checked.
#[test]
fn a_contradiction_through_a_closed_term_reaches_the_kernel_at_literals() {
    const SOURCE: &str = include_str!(
        "../../../../../../../../../../../samples/spec/language/wrapping_integer_arithmetic/local/main.omg"
    );
    let source = format!("{SOURCE}\nmachine build_entry() crashes? Trap {{ main(); }}\n");
    let verdict = crate::tests::build_purpose::judge_build(&source).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

/// Closed arithmetic is not a literal in bounded predicate denotation. The
/// contradiction proof evidence must retain checked conversions at both ends.
#[test]
fn a_closed_arithmetic_disequality_has_a_kernel_checked_contradiction() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let literal = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();
    let add = |left, right| ScalarTerm::ExactIntegerAdd {
        scalar_type: integer,
        left: Box::new(left),
        right: Box::new(right),
    };
    let sum = add(add(literal(7), literal(5)), literal(3));
    let context = PropositionContext::from_value_types(std::iter::empty()).unwrap();
    let values = IdTable::default();
    for endpoint in [15, 16] {
        let mut activity = crate::ProofSearchActivity::default();
        let assumptions = [Proposition::Disjunction(vec![
            Proposition::LessThan(sum.clone(), literal(endpoint)),
            Proposition::LessThan(literal(endpoint), sum.clone()),
        ])];
        let goal = Proposition::Falsehood;
        let proof = crate::prove::Prover::new(&context, &assumptions, &[], &values, &mut activity)
            .prove(&goal);
        if endpoint == 15 {
            proof_admission::check_proof_evidence(
                &context,
                &goal,
                &assumptions,
                &[],
                &proof.unwrap(),
            )
            .unwrap();
        } else {
            assert!(
                proof.is_err(),
                "the unequal endpoint is a consistent arrival"
            );
        }
    }
}

fn judge_closure(source: &str) -> Result<RouteVerdict, Refusal> {
    let typed = crate::tests::boundary_calls::try_typed(source).expect("source types cleanly");
    let entry = crate::tests::boundary_calls::entry(&typed);
    match crate::lowering::elaborate_closure(&typed, entry) {
        Ok(elaboration) => Ok(judge(Ok(elaboration)).expect("valid lowered program")),
        Err(refusal) => Err(refusal),
    }
}

/// A separate `if` row guard on a sum case arm in `transition` establishes its
/// predicate for the arm body and requires a fallback for values where the
/// guard is false.
#[test]
fn sum_case_arm_separate_guards_prove_body_facts_and_require_fallback() {
    let valid = "
        data Maybe [copy] {
            case Some(value: u32);
            case None;
        }
        machine entry(x: Maybe) -> u32 {
            transition x {
                Maybe::Some { value } if value > 0u32 -> 10u32 / value,
                _ -> 0u32,
            }
        }
    ";
    let verdict = judge_closure(valid).expect("guarded case arm elaborates");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Positive with both field-value test AND separate row guard.
    let valid_combined = "
        data PairCase [copy] {
            case Pair(tag: u32, denom: u32);
            case Empty;
        }
        machine entry(x: PairCase) -> u32 {
            transition x {
                PairCase::Pair { tag: 1u32, denom } if denom > 0u32 -> 10u32 / denom,
                _ -> 0u32,
            }
        }
    ";
    let verdict = judge_closure(valid_combined).expect("field test + row guard elaborates");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Negative twin 1: guard does not rule out zero denominator.
    let weak_guard = "
        data Maybe [copy] {
            case Some(value: u32);
            case None;
        }
        machine entry(x: Maybe) -> u32 {
            transition x {
                Maybe::Some { value } if value < 10u32 -> 10u32 / value,
                _ -> 0u32,
            }
        }
    ";
    match judge_closure(weak_guard).expect("weak guard elaborates") {
        RouteVerdict::Rejected { unproved, .. } => assert!(
            unproved
                .iter()
                .any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. })),
            "{unproved:?}"
        ),
        other => panic!("weak case-arm guard must fail OperationSafety: {other:?}"),
    }

    // Negative twin 2: guarded case arm with no fallback for the false branch.
    let missing_fallback = "
        data Maybe [copy] {
            case Some(value: u32);
            case None;
        }
        machine entry(x: Maybe) -> u32 {
            transition x {
                Maybe::Some { value } if value > 0u32 -> 10u32 / value,
                Maybe::None -> 0u32,
            }
        }
    ";
    let err = crate::tests::boundary_calls::try_typed(missing_fallback)
        .expect_err("guarded case arm without fallback must reject");
    assert!(err.message.contains("not exhaustive"), "{err:?}");
}

/// `crash Trap;` inside a sum case arm lowers to `Terminator::Crash` with a
/// `CrashCoverage` obligation: accepted when covered by `crashes? Trap` or a
/// matching conditional route, and rejected when uncovered.
#[test]
fn sum_case_arm_crashes_enforce_crash_coverage_contracts() {
    let valid_unconditional = "
        data Maybe [copy] {
            case Some(value: u32);
            case None;
        }
        machine entry(x: Maybe) -> u32 crashes? Trap {
            transition x {
                Maybe::Some { value } -> value,
                Maybe::None -> { crash Trap; },
            }
        }
    ";
    let verdict = judge_closure(valid_unconditional).expect("covered case-arm crash elaborates");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let missing_route = "
        data Maybe [copy] {
            case Some(value: u32);
            case None;
        }
        machine entry(x: Maybe) -> u32 {
            transition x {
                Maybe::Some { value } -> value,
                Maybe::None -> { crash Trap; },
            }
        }
    ";
    match judge_closure(missing_route).expect("uncovered case-arm crash elaborates") {
        RouteVerdict::Rejected { unproved, .. } => assert!(
            unproved
                .iter()
                .any(|row| matches!(row.kind, ObligationKind::CrashCoverage { .. })),
            "{unproved:?}"
        ),
        other => panic!("uncovered case-arm crash must fail CrashCoverage: {other:?}"),
    }

    let valid_conditional = "
        data Maybe [copy] {
            case Some(value: u32);
            case None;
        }
        machine entry(x: Maybe, fail: bool) -> u32 crashes? Trap fail == true {
            transition x {
                Maybe::Some { value } if fail -> { crash Trap; },
                Maybe::Some { value } -> value,
                Maybe::None -> 0u32,
            }
        }
    ";
    let verdict =
        judge_closure(valid_conditional).expect("conditionally covered case-arm crash elaborates");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let wrong_conditional = "
        data Maybe [copy] {
            case Some(value: u32);
            case None;
        }
        machine entry(x: Maybe, fail: bool) -> u32 crashes? Trap fail == false {
            transition x {
                Maybe::Some { value } if fail -> { crash Trap; },
                Maybe::Some { value } -> value,
                Maybe::None -> 0u32,
            }
        }
    ";
    match judge_closure(wrong_conditional).expect("mismatched conditional crash elaborates") {
        RouteVerdict::Rejected { unproved, .. } => assert!(
            unproved
                .iter()
                .any(|row| matches!(row.kind, ObligationKind::CrashCoverage { .. })),
            "{unproved:?}"
        ),
        other => panic!("mismatched conditional case-arm crash must fail CrashCoverage: {other:?}"),
    }
}

/// Uninitialized domain-qualified scalar locals (`let x: u32 in D;`) construct
/// zero and prove `D`'s predicate on `0`: accepted for `self >= 0`, rejected
/// for `self > 0`.
#[test]
fn domain_qualified_zero_locals_check_zero_membership() {
    let valid = "
        domain u32::NonNegative requires self >= 0u32;
        machine entry() -> u32 in NonNegative {
            let x: u32 in NonNegative;
            x
        }
    ";
    let verdict = judge_closure(valid).expect("NonNegative zero local elaborates");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let invalid = "
        domain u32::Positive requires self > 0u32;
        machine entry() -> u32 in Positive {
            let x: u32 in Positive;
            x
        }
    ";
    let verdict = judge_closure(invalid).expect("Positive zero local elaborates");
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "zero must not satisfy Positive: {verdict:?}"
    );
}

#[test]
fn wrapping_shift_boolean_match_exhaustiveness() {
    let valid = "
        machine entry(sum: i64, extra: u64) -> u32
        requires extra <= 8u64 terminates? reaches none {
            let shift: i64 = (20u64 + extra) as i64;
            let half: i64 = 1i64 <<% (shift -% 1i64);
            let rounded: i64 = (sum +% half) >>% shift;
            match rounded <= 0i64 {
                true -> 0u32,
                false -> match rounded >= 65535i64 {
                    true -> 65535u32,
                    false -> (rounded & 65535i64) as u32,
                },
            }
        }
    ";
    let verdict = judge_closure(valid).expect("wrapping shift boolean match elaborates");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Negative twin: repeating `true ->` leaves `false` uncovered and must still be rejected.
    let missing_false = "
        machine entry(sum: i64, extra: u64) -> u32
        requires extra <= 8u64 terminates? reaches none {
            let shift: i64 = (20u64 + extra) as i64;
            let half: i64 = 1i64 <<% (shift -% 1i64);
            let rounded: i64 = (sum +% half) >>% shift;
            match rounded <= 0i64 {
                true -> 0u32,
                true -> 1u32,
            }
        }
    ";
    let verdict = judge_closure(missing_false).expect("negative twin elaborates");
    assert!(
        matches!(
            verdict,
            RouteVerdict::Incomplete(_) | RouteVerdict::Rejected { .. }
        ),
        "duplicate true arm must still fail exhaustiveness: {verdict:?}"
    );
}
