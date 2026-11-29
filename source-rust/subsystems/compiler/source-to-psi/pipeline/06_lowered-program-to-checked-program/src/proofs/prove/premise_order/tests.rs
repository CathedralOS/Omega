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
    proof_admission::accept_certificate(&context, goal, facts, &[], &proof).unwrap();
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
