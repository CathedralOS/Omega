// Support for `premise_order`: unit tests covering difference-constraint paths,
// positive-cycle contradictions, carrier-bound refutations, and validated counterexamples.

use super::{IntegerMathTerm as Term, ProofNode, Proposition, Prover};
use crate::ProofSearchActivity;
use arena::IdTable;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, PropositionContext, ScalarType, ValueId,
};
use terminal_check_tables::values::{ValueOrigin, ValueRow};

fn subject(position: u16) -> Term {
    Term::MathValue {
        value: ValueId::new(u64::from(position)).unwrap(),
        source_type: IntegerType::new(IntegerSign::Unsigned, position * 8).unwrap(),
    }
}

fn add(term: Term, offset: u128) -> Term {
    Term::Add(
        Box::new(term),
        Box::new(Term::literal(IntegerValue::Unsigned(offset))),
    )
}

fn accepted(facts: &[Proposition], goal: &Proposition) -> bool {
    admits(facts, goal, |prover| prover.premise_order(goal))
}

fn admits(
    facts: &[Proposition],
    goal: &Proposition,
    search: impl FnOnce(&Prover<'_>) -> Option<ProofNode>,
) -> bool {
    let values = IdTable::from_rows((1..=4).map(|position| {
        let Term::MathValue { value, source_type } = subject(position) else {
            unreachable!()
        };
        (
            value,
            ValueRow {
                scalar_type: ScalarType::Integer(source_type),
                origin: ValueOrigin::MachineParameter {
                    position: u32::from(position - 1),
                },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, facts, &[], &values, &mut activity);
    let Some(proof) = search(&prover) else {
        return false;
    };
    proof_admission::accept_proof_evidence(&context, goal, facts, &[], &proof).unwrap();
    true
}

#[test]
fn a_stronger_route_reopens_an_already_reached_subject() {
    use Proposition::{IntegerMathLessOrEqual as le, IntegerMathLessThan as lt};
    let (a, b, c, d) = (subject(1), subject(2), subject(3), subject(4));
    let facts = [
        le(a.clone(), c.clone()),
        lt(a.clone(), b.clone()),
        lt(b, c.clone()),
        le(c, d.clone()),
    ];
    assert!(accepted(&facts, &le(add(a.clone(), 2), d.clone())));
    assert!(!accepted(&facts, &lt(add(a, 2), d)));
}

#[test]
fn only_a_positive_cycle_proves_an_unreachable_order() {
    use Proposition::{IntegerMathLessOrEqual as le, IntegerMathLessThan as lt};
    let (a, b, c) = (subject(1), subject(2), subject(3));
    let goal = lt(a.clone(), c);
    let forward = le(add(a.clone(), 2), b.clone());
    assert!(accepted(
        &[forward.clone(), le(b.clone(), add(a.clone(), 1))],
        &goal
    ));
    assert!(!accepted(&[forward, le(b, add(a, 2))], &goal));
}

#[test]
fn incompatible_literal_bounds_prove_an_unrelated_order() {
    use Proposition::{
        IntegerMathEqual as eq, IntegerMathLessOrEqual as le, IntegerMathLessThan as lt,
    };
    let (a, b) = (subject(1), subject(2));
    let limit = Term::literal(IntegerValue::Unsigned(7));
    let goal = lt(subject(3), subject(4));
    let by_contradiction = |prover: &Prover<'_>| prover.inconsistent_orders(&goal);
    let facts = |bound| {
        [
            eq(limit.clone(), a.clone()),
            le(a.clone(), b.clone()),
            bound,
        ]
    };
    assert!(admits(
        &facts(lt(b.clone(), limit.clone())),
        &goal,
        by_contradiction
    ));
    assert!(!admits(
        &facts(le(b.clone(), limit.clone())),
        &goal,
        by_contradiction
    ));
}

#[test]
fn reverse_equality_and_path_sums_larger_than_a_literal_replay() {
    use Proposition::{IntegerMathEqual as eq, IntegerMathLessOrEqual as le};
    let (a, b, c) = (subject(1), subject(2), subject(3));
    let facts = [
        eq(b.clone(), add(a.clone(), u128::MAX)),
        le(add(b, 1), c.clone()),
    ];
    assert!(accepted(&facts, &le(add(add(a, u128::MAX), 1), c)));
}

#[test]
fn only_a_positive_cycle_proves_an_order_between_unrelated_subjects() {
    use Proposition::{
        IntegerMathEqual as eq, IntegerMathLessOrEqual as le, IntegerMathLessThan as lt,
    };
    let (a, b) = (subject(1), subject(2));
    let goal = lt(subject(3), subject(4));
    // The only positive edge comes from reading the equality backwards.
    let equality = eq(b.clone(), add(a.clone(), 2));
    let contradictory = [equality.clone(), le(b.clone(), add(a.clone(), 1))];
    let consistent = [equality, le(b, add(a, 2))];
    let cycle = |prover: &Prover<'_>| prover.inconsistent_orders(&goal);
    assert!(admits(&contradictory, &goal, cycle));
    assert!(!admits(&consistent, &goal, cycle));
}

#[test]
fn carrier_bounds_refute_only_paths_outside_the_type() {
    use Proposition::{IntegerMathLessOrEqual as le, IntegerMathLessThan as lt};
    let byte = subject(1);
    let zero = Term::literal(IntegerValue::Unsigned(0));
    let limit = Term::literal(IntegerValue::Unsigned(255));
    let goal = lt(subject(2), subject(3));
    let contradiction = |prover: &Prover<'_>| prover.inconsistent_orders(&goal);
    for (left, right) in [(limit, byte.clone()), (byte, zero)] {
        assert!(admits(
            &[lt(left.clone(), right.clone())],
            &goal,
            contradiction
        ));
        assert!(!admits(&[le(left, right)], &goal, contradiction));
    }
}

fn integer_parameters(
    count: u64,
    value_type: IntegerType,
) -> (IdTable<ValueId, ValueRow>, PropositionContext) {
    let values = IdTable::from_rows((1..=count).map(|position| {
        (
            ValueId::new(position).unwrap(),
            ValueRow {
                scalar_type: ScalarType::Integer(value_type),
                origin: ValueOrigin::MachineParameter {
                    position: (position - 1) as u32,
                },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    (values, context)
}

#[test]
fn a_long_nondecreasing_chain_has_an_all_equal_counterexample_to_strict_order() {
    let count = 514;
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
    let (values, context) = integer_parameters(count, integer_type);
    let var = |id| {
        semantic_vocabulary::ScalarTerm::value(
            ValueId::new(id).unwrap(),
            ScalarType::Integer(integer_type),
        )
    };
    let mut facts = Vec::new();
    for left in 1..count {
        for right in left + 1..=(left + 8).min(count) {
            facts.push(Proposition::LessOrEqual(var(left), var(right)));
        }
    }
    let mut activity = ProofSearchActivity::with_mode(crate::AutomaticDischargeMode::FloorOnly);
    let prover = Prover::new(&context, &facts, &[], &values, &mut activity);
    let goal = Proposition::LessThan(var(1), var(count));
    let example = prover
        .order_counterexample(&goal)
        .expect("equal values satisfy every premise");
    assert_eq!(example.assignments.len(), count as usize);
    let first = &example.assignments[0].1;
    assert!(example.assignments.iter().all(|(_, value)| value == first));
}

#[test]
fn weighted_order_counterexamples_still_satisfy_the_unprojected_premises() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
    let (values, context) = integer_parameters(2, integer_type);
    let variable = |id| Term::MathValue {
        value: ValueId::new(id).unwrap(),
        source_type: integer_type,
    };
    let literal = |n| Term::literal(IntegerValue::Unsigned(n));
    let product = Term::Multiply(Box::new(literal(3)), Box::new(variable(2)));
    let total = Term::Add(Box::new(product), Box::new(variable(1)));
    let le = Proposition::IntegerMathLessOrEqual;
    let goal = le(total.clone(), literal(15));
    let find = |limit, goal: &Proposition| {
        let facts = [
            le(literal(2), variable(2)),
            le(total.clone(), literal(limit)),
        ];
        let mut activity = ProofSearchActivity::default();
        Prover::new(&context, &facts, &[], &values, &mut activity).order_counterexample(goal)
    };
    // With y = 2, x = 10 violates the goal. The weighted premise permits
    // that model at 16 and excludes it at 15.
    let witness = find(16, &goal).expect("x + 3*y can reach 16");
    assert_eq!(witness.assignments.len(), 2);
    assert!(find(15, &goal).is_none());

    // The scaled sum may also be on the right of a strict comparison.
    let strict = Proposition::IntegerMathLessThan(literal(6), total.clone());
    assert!(find(15, &strict).is_some(), "x = 0, y = 2 gives equality");
}

#[test]
fn weighted_counterexample_keeps_a_large_coefficient_on_the_right() {
    let carrier = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
    let (values, context) = integer_parameters(1, carrier);
    let count = Term::MathValue {
        value: ValueId::new(1).unwrap(),
        source_type: carrier,
    };
    let literal = |value| Term::literal(IntegerValue::Unsigned(value));
    let facts = [Proposition::IntegerMathLessOrEqual(
        literal(2),
        count.clone(),
    )];
    let scaled = Term::Multiply(Box::new(count), Box::new(literal(1 << 31)));
    let total = add(scaled, 0);
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &facts, &[], &values, &mut activity);
    // At the least feasible count, equality refutes only the strict goal.
    let strict = Proposition::IntegerMathLessThan(literal(1 << 32), total.clone());
    let weak = Proposition::IntegerMathLessOrEqual(literal(1 << 32), total);
    assert!(prover.order_counterexample(&strict).is_some());
    assert!(prover.order_counterexample(&weak).is_none());
}

#[test]
fn sixty_four_step_chain_replays_under_floor_only() {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let count = 65u64;
    let (values, context) = integer_parameters(count, u64_ty);
    let var = |position: u64| {
        semantic_vocabulary::ScalarTerm::value(
            ValueId::new(position).unwrap(),
            ScalarType::Integer(u64_ty),
        )
    };
    let facts: Vec<Proposition> = (1..count)
        .map(|i| Proposition::LessOrEqual(var(i), var(i + 1)))
        .collect();
    let goal = Proposition::LessOrEqual(var(1), var(count));
    let mut activity = ProofSearchActivity::with_mode(crate::AutomaticDischargeMode::FloorOnly);
    let mut prover = Prover::new(&context, &facts, &[], &values, &mut activity);
    let proof = prover
        .prove(&goal)
        .expect("64-step chain is inside the required automatic floor");
    proof_admission::accept_proof_evidence(&context, &goal, &facts, &[], &proof).unwrap();
}

#[test]
fn order_counterexample_refutes_missing_link_and_strict_gap_but_skips_halves() {
    use bignum::BigInt;
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let (values, context) = integer_parameters(4, u64_ty);
    let v = |id: u64| {
        semantic_vocabulary::ScalarTerm::value(
            ValueId::new(id).unwrap(),
            ScalarType::Integer(u64_ty),
        )
    };
    let mv = |id: u64| Term::MathValue {
        value: ValueId::new(id).unwrap(),
        source_type: u64_ty,
    };
    let find = |cx: &super::OrderCounterexample, id: u64| -> BigInt {
        cx.assignments
            .iter()
            .find(|(subject, _)| {
                *subject == super::CounterexampleSubject::Value(ValueId::new(id).unwrap())
            })
            .expect("value assigned")
            .1
            .clone()
    };

    // Missing middle link: a < b, c < d, goal a < d.
    let facts = [
        Proposition::LessThan(v(1), v(2)),
        Proposition::LessThan(v(3), v(4)),
    ];
    let goal = Proposition::LessThan(v(1), v(4));
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &facts, &[], &values, &mut activity);
    let cx = prover
        .order_counterexample(&goal)
        .expect("missing middle link has a counterexample");
    assert!(find(&cx, 1) < find(&cx, 2));
    assert!(find(&cx, 3) < find(&cx, 4));
    assert!(!(find(&cx, 1) < find(&cx, 4)));

    // Strict bound where only non-strict is proved: a <= b, goal a < b.
    let facts = [Proposition::LessOrEqual(v(1), v(2))];
    let goal = Proposition::LessThan(v(1), v(2));
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &facts, &[], &values, &mut activity);
    let cx = prover
        .order_counterexample(&goal)
        .expect("strict gap has a counterexample");
    assert_eq!(find(&cx, 1), find(&cx, 2));

    // The non-strict bound holds, but equality still refutes the strict conjunct.
    let bounds = vec![facts[0].clone(), goal.clone()];
    let cx = prover
        .order_counterexample(&Proposition::Conjunction(bounds.clone()))
        .expect("one failed bound refutes a conjunction");
    assert_eq!(find(&cx, 1), find(&cx, 2));
    assert!(
        prover
            .order_counterexample(&Proposition::Disjunction(bounds))
            .is_none(),
        "the non-strict alternative holds for every allowed input"
    );

    // `halves`: 2 * i <= n && n <= 2 * j implies i <= j, so no counterexample exists.
    let two = Term::literal(IntegerValue::Unsigned(2));
    let facts = [
        Proposition::IntegerMathLessOrEqual(
            Term::Multiply(Box::new(two.clone()), Box::new(mv(1))),
            mv(3),
        ),
        Proposition::IntegerMathLessOrEqual(mv(3), Term::Multiply(Box::new(two), Box::new(mv(2)))),
    ];
    let goal = Proposition::LessOrEqual(v(1), v(2));
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &facts, &[], &values, &mut activity);
    assert!(
        prover.order_counterexample(&goal).is_none(),
        "halves must not receive a false counterexample"
    );

    // Twice an integer cannot be one, even when the exit guarantee names other values.
    let facts = [Proposition::IntegerMathEqual(
        Term::literal(IntegerValue::Unsigned(1)),
        Term::Multiply(
            Box::new(Term::literal(IntegerValue::Unsigned(2))),
            Box::new(mv(3)),
        ),
    )];
    let goal = Proposition::LessThan(v(1), v(2));
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&context, &facts, &[], &values, &mut activity);
    assert!(prover.order_counterexample(&goal).is_none());

    // A match-join disjunction over an open Boolean discriminant still yields a
    // validated counterexample when an arm violates the required bound, and none
    // when every arm satisfies it.
    let mut join_rows: Vec<(ValueId, ValueRow)> = (1..=2)
        .map(|position| {
            (
                ValueId::new(position).unwrap(),
                ValueRow {
                    scalar_type: ScalarType::Integer(u64_ty),
                    origin: ValueOrigin::MachineParameter {
                        position: (position - 1) as u32,
                    },
                    rigid: None,
                },
            )
        })
        .collect();
    join_rows.push((
        ValueId::new(3).unwrap(),
        ValueRow {
            scalar_type: ScalarType::Boolean,
            origin: ValueOrigin::MachineParameter { position: 2 },
            rigid: None,
        },
    ));
    let join_values = IdTable::from_rows(join_rows).unwrap();
    let join_context = PropositionContext::from_value_types(
        join_values.iter().map(|(id, row)| (id, row.scalar_type)),
    )
    .unwrap();
    let m = v(1);
    let joined = v(2);
    let flag =
        semantic_vocabulary::ScalarTerm::value(ValueId::new(3).unwrap(), ScalarType::Boolean);
    let lit = |n: u128| {
        semantic_vocabulary::ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(n)).unwrap()
    };
    let join_disjunction = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), semantic_vocabulary::ScalarTerm::Boolean(true)),
            Proposition::Equal(joined.clone(), m.clone()),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag, semantic_vocabulary::ScalarTerm::Boolean(false)),
            Proposition::Equal(joined.clone(), m.clone()),
        ]),
    ]);
    let bad_facts = [
        Proposition::LessOrEqual(lit(40), m.clone()),
        Proposition::LessOrEqual(m.clone(), lit(64)),
        join_disjunction.clone(),
    ];
    let goal = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(lit(40), joined.clone()),
        Proposition::LessOrEqual(joined.clone(), lit(63)),
    ]);
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&join_context, &bad_facts, &[], &join_values, &mut activity);
    let cx = prover
        .order_counterexample(&goal)
        .expect("open-discriminant match join reports counterexample 64");
    assert_eq!(find(&cx, 2), BigInt::from_u64(64));

    let good_facts = [
        Proposition::LessOrEqual(lit(40), m.clone()),
        Proposition::LessOrEqual(m, lit(63)),
        join_disjunction,
    ];
    let mut activity = ProofSearchActivity::default();
    let prover = Prover::new(&join_context, &good_facts, &[], &join_values, &mut activity);
    assert!(
        prover.order_counterexample(&goal).is_none(),
        "valid match-join bound has no counterexample"
    );
}

#[test]
fn cancel_addend_proves_in_default_mode_and_refuses_under_floor_only() {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(u64_ty);
    let values = IdTable::from_rows((1..=4).map(|position| {
        (
            ValueId::new(position).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter {
                    position: (position - 1) as u32,
                },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let var = |position: u64| {
        semantic_vocabulary::ScalarTerm::value(ValueId::new(position).unwrap(), scalar_type)
    };
    let lit = |value: u128| {
        semantic_vocabulary::ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(value)).unwrap()
    };
    let sum = semantic_vocabulary::ScalarTerm::exact_integer_add(u64_ty, var(1), var(2)).unwrap();
    let diff =
        semantic_vocabulary::ScalarTerm::exact_integer_subtract(u64_ty, var(3), var(2)).unwrap();
    let assumptions = [
        Proposition::LessOrEqual(var(1), lit(1000)),
        Proposition::LessOrEqual(var(2), lit(1000)),
    ];
    let axioms = [
        Proposition::Equal(var(3), sum),
        Proposition::Equal(var(4), diff),
    ];
    let goal = Proposition::Equal(var(4), var(1));

    let mut default_activity = ProofSearchActivity::default();
    let mut default_prover = Prover::new(
        &context,
        &assumptions,
        &axioms,
        &values,
        &mut default_activity,
    );
    let proof = default_prover
        .prove(&goal)
        .expect("default mode proves (a + b) - b == a");
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof).unwrap();

    let mut floor_activity =
        ProofSearchActivity::with_mode(crate::AutomaticDischargeMode::FloorOnly);
    let mut floor_prover = Prover::new(
        &context,
        &assumptions,
        &axioms,
        &values,
        &mut floor_activity,
    );
    assert!(
        floor_prover.prove(&goal).is_err(),
        "general linear cancellation (a + b) - b == a is beyond the required automatic floor"
    );
}
