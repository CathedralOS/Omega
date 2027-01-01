// Support for `prove`: unit and regression tests for step/case budgets,
// exact/bound fact indexes, IEEE floats, compound/linear arithmetic, and splits.

use super::*;
use arena::IdTable;
use semantic_vocabulary::{IntegerSign, OperationId};
use terminal_check_tables::values::{ValueOrigin, ValueRow};

fn value_row(scalar_type: ScalarType, origin: ValueOrigin) -> ValueRow {
    ValueRow {
        scalar_type,
        origin,
        rigid: None,
    }
}

fn parameter_row(scalar_type: ScalarType, position: u32) -> ValueRow {
    value_row(scalar_type, ValueOrigin::MachineParameter { position })
}

fn operation_row(scalar_type: ScalarType, operation: u64) -> ValueRow {
    value_row(
        scalar_type,
        ValueOrigin::Operation(OperationId::new(operation).unwrap()),
    )
}

fn parameter_values(
    scalar_type: ScalarType,
    positions: impl Iterator<Item = u32>,
) -> IdTable<ValueId, ValueRow> {
    IdTable::from_rows(positions.map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            parameter_row(scalar_type, position),
        )
    }))
    .unwrap()
}

fn proof_context(values: &IdTable<ValueId, ValueRow>) -> PropositionContext {
    PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
        .unwrap()
}

fn unsigned_integer_type(bit_width: u16) -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, bit_width).unwrap()
}

fn signed_integer_type(bit_width: u16) -> IntegerType {
    IntegerType::new(IntegerSign::Signed, bit_width).unwrap()
}

fn unsigned_literal(integer_type: IntegerType, value: u128) -> ScalarTerm {
    ScalarTerm::integer(integer_type, IntegerValue::Unsigned(value)).unwrap()
}

fn signed_literal(integer_type: IntegerType, value: i128) -> ScalarTerm {
    ScalarTerm::integer(integer_type, IntegerValue::Signed(value)).unwrap()
}

fn implication_proposition(premise: Proposition, conclusion: Proposition) -> Proposition {
    Proposition::Implication {
        premise: Box::new(premise),
        conclusion: Box::new(conclusion),
    }
}

pub(super) fn parameter_fixture(
    scalar_type: ScalarType,
    count: u32,
) -> (IdTable<ValueId, ValueRow>, PropositionContext) {
    let values = parameter_values(scalar_type, 0..count);
    let context = proof_context(&values);
    (values, context)
}

fn parameter_terms<const COUNT: usize>(
    scalar_type: ScalarType,
) -> (
    IdTable<ValueId, ValueRow>,
    PropositionContext,
    [ScalarTerm; COUNT],
) {
    let mut values = IdTable::default();
    let terms = std::array::from_fn(|position| {
        let identifier = values.push(parameter_row(scalar_type, position as u32));
        ScalarTerm::value(identifier, scalar_type)
    });
    let context = proof_context(&values);
    (values, context, terms)
}

fn admit_proof(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof: &ProofNode,
) -> proof_admission::ProofEvidenceAcceptance {
    proof_admission::accept_proof_evidence(context, goal, assumptions, axioms, proof).unwrap()
}

fn prove_and_admit_with_activity(
    context: &PropositionContext,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    values: &IdTable<ValueId, ValueRow>,
    activity: &mut ProofSearchActivity,
    goal: &Proposition,
) -> (ProofNode, proof_admission::ProofEvidenceAcceptance) {
    let proof = Prover::new(context, assumptions, axioms, values, activity)
        .prove(goal)
        .unwrap_or_else(|error| panic!("failed to prove {goal:?}: {error:?}"));
    let acceptance = admit_proof(context, goal, assumptions, axioms, &proof);
    (proof, acceptance)
}

fn prove_and_admit(
    context: &PropositionContext,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    values: &IdTable<ValueId, ValueRow>,
    goal: &Proposition,
) -> (ProofNode, proof_admission::ProofEvidenceAcceptance) {
    let mut activity = ProofSearchActivity::default();
    prove_and_admit_with_activity(context, assumptions, axioms, values, &mut activity, goal)
}

fn assert_unproved_with_activity(
    context: &PropositionContext,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    values: &IdTable<ValueId, ValueRow>,
    activity: &mut ProofSearchActivity,
    goal: &Proposition,
) {
    assert!(
        Prover::new(context, assumptions, axioms, values, activity)
            .prove(goal)
            .is_err(),
        "unexpectedly proved {goal:?}"
    );
}

fn assert_unproved(
    context: &PropositionContext,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    values: &IdTable<ValueId, ValueRow>,
    goal: &Proposition,
) {
    let mut activity = ProofSearchActivity::default();
    assert_unproved_with_activity(context, assumptions, axioms, values, &mut activity, goal);
}

#[test]
fn zero_xor_proves_operand_equality_with_checked_evidence() {
    for integer in [
        unsigned_integer_type(64),
        signed_integer_type(8),
        unsigned_integer_type(129),
    ] {
        let (values, context, [left, right, delta]) = parameter_terms(ScalarType::Integer(integer));
        let zero = match integer.sign() {
            IntegerSign::Unsigned => unsigned_literal(integer, 0),
            IntegerSign::Signed => signed_literal(integer, 0),
        };
        let difference =
            ScalarTerm::integer_bitwise_xor(integer, right.clone(), left.clone()).unwrap();
        let definition = Proposition::Equal(delta.clone(), difference);
        let same = Proposition::Equal(left.clone(), right.clone());
        let empty = Proposition::Equal(delta.clone(), zero.clone());
        let forward = implication_proposition(empty.clone(), same.clone());
        let backward = implication_proposition(same.clone(), empty.clone());
        let equivalence = Proposition::Conjunction(vec![forward.clone(), backward]);
        let (_, evidence) = prove_and_admit(
            &context,
            &[],
            std::slice::from_ref(&definition),
            &values,
            &equivalence,
        );
        assert_eq!(evidence.semantic_axioms.len(), 1);
        assert!(evidence.assumptions.is_empty());
        assert!(
            evidence
                .rules
                .contains(&proof_admission::AcceptedProofRule::ValueEqualityTransport)
        );
        assert_unproved(&context, &[], &[], &values, &forward);
        let masked = ScalarTerm::integer_bitwise_and(integer, left.clone(), right.clone()).unwrap();
        let wrong_definition = Proposition::Equal(delta.clone(), masked);
        assert_unproved(&context, &[], &[wrong_definition], &values, &forward);
        let reversed = implication_proposition(Proposition::Equal(zero, delta), same);
        prove_and_admit(&context, &[definition], &[], &values, &reversed);
    }
}

// A later machine must keep the reduced proof limit after an earlier goal
// exhausted the shared allowance, including across another result batch.
#[test]
fn result_searches_carry_the_spent_proof_allowance_forward_once() {
    let mut activity = ProofSearchActivity::default();
    let mut exhausted = activity.continuation();
    exhausted.exhausted_steps = EXHAUSTED_SCOPE_ALLOWANCE;
    activity.record_continuation_work(&mut exhausted);
    assert!(activity.finish_continuation(exhausted));

    let context = PropositionContext::default();
    let values = IdTable::<ValueId, ValueRow>::default();
    let mut next = activity.continuation();
    let mut prover = Prover::new(&context, &[], &[], &values, &mut next);
    prover.prove(&Proposition::Truth).unwrap();
    assert_eq!(prover.step_limit() as usize, EXHAUSTED_SCOPE_STEP_BUDGET);
    activity.record_continuation_work(&mut next);
    assert!(!activity.finish_continuation(next));
    assert_eq!(activity.exhausted_steps, EXHAUSTED_SCOPE_ALLOWANCE);
}

// A client forwards a known lower bound to a callee whose contract has
// alternating conjunctions and disjunctions. Both sides of the former
// 128-frame cutoff must produce a proof evidence record on an ordinary worker stack.
#[test]
fn nested_contract_goals_use_their_counted_steps() {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let integer = signed_integer_type(64);
            let scalar_type = ScalarType::Integer(integer);
            let level = ValueId::new(1).unwrap();
            let values = IdTable::from_rows([(level, parameter_row(scalar_type, 0))]).unwrap();
            let context = PropositionContext::from_value_types([(level, scalar_type)]).unwrap();
            let term = ScalarTerm::value(level, scalar_type);
            let literal = |n| signed_literal(integer, n);
            let at_least = |n| Proposition::LessOrEqual(literal(n), term.clone());
            for pairs in [63, 64] {
                let known = [at_least(pairs)];
                let mut goal = known[0].clone();
                for n in (0..pairs).rev() {
                    goal = Proposition::Conjunction(vec![
                        at_least(n),
                        Proposition::Disjunction(vec![
                            Proposition::LessThan(term.clone(), literal(-(n + 1))),
                            goal,
                        ]),
                    ]);
                }
                let mut activity = ProofSearchActivity::default();
                let mut prover = Prover::new(&context, &known, &[], &values, &mut activity);
                let proof = prover.prove(&goal).unwrap();
                assert!(!prover.steps_exhausted());
                assert!(prover.remaining_steps < PROOF_STEP_BUDGET);
                assert!(prover.remaining_steps > 0);
                admit_proof(&context, &goal, &known, &[], &proof);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

// A branch shares its parent's remaining allowance. The last counted step
// can prove a goal; starting one more goal publishes exhaustion.
#[test]
fn a_branch_exhausts_its_steps_only_after_spending_the_last_one() {
    let context = PropositionContext::default();
    let values = IdTable::<ValueId, ValueRow>::default();
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &[], &[], &values, &mut activity);
    prover.branch = true;
    prover.remaining_steps = 1;
    prover.prove(&Proposition::Truth).unwrap();
    assert_eq!(prover.remaining_steps, 0);
    assert!(!prover.steps_exhausted());
    assert!(matches!(
        prover.prove(&Proposition::Truth),
        Err(STEPS_EXHAUSTED)
    ));
    assert!(prover.steps_exhausted());
}

mod exact_fact_index {
    use super::*;

    struct CollidingHasher;

    impl std::hash::Hasher for CollidingHasher {
        fn finish(&self) -> u64 {
            0
        }

        fn write(&mut self, _: &[u8]) {}
    }

    impl BuildHasher for CollidingHasher {
        type Hasher = Self;

        fn build_hasher(&self) -> Self {
            Self
        }
    }

    struct NoTermHash;

    impl BuildHasher for NoTermHash {
        type Hasher = CollidingHasher;

        fn build_hasher(&self) -> Self::Hasher {
            panic!("recursive terms must keep the exact fallback path")
        }
    }

    fn integer() -> IntegerType {
        unsigned_integer_type(64)
    }

    fn literal(n: u128) -> ScalarTerm {
        ScalarTerm::integer(integer(), IntegerValue::Unsigned(n)).unwrap()
    }

    fn value(id: u64) -> ScalarTerm {
        ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(integer()))
    }

    fn inputs() -> IdTable<ValueId, ValueRow> {
        parameter_values(ScalarType::Integer(integer()), 0..2)
    }

    #[test]
    fn implication_lookup_distinguishes_an_exact_trigger_from_a_reversed_negation() {
        let values = inputs();
        let context = proof_context(&values);
        let condition = Proposition::Equal(value(1), literal(9));
        let reversed = Proposition::Equal(literal(9), value(1));
        let other = Proposition::Equal(value(2), literal(9));
        let unrelated = Proposition::Equal(value(1), literal(8));
        let assumptions = [
            implication_proposition(condition.clone(), Proposition::Falsehood),
            implication_proposition(other.clone(), Proposition::LessThan(value(1), literal(2))),
        ];
        let known = crate::known::Known::new(&context, &assumptions, &[], &values);
        let facts = &known.facts;
        let index = ExactFacts::new(facts);
        assert!(index.has_negation(facts, &condition));
        assert!(index.has_negation(facts, &reversed));
        assert!(!index.has_implication_premise(facts, &reversed));
        assert!(index.has_implication_premise(facts, &condition));
        assert!(index.has_implication_premise(facts, &other));
        let collisions = ExactFacts::with_hasher(facts, CollidingHasher);
        assert!(collisions.has_negation(facts, &reversed));
        assert!(!collisions.has_negation(facts, &other));
        assert!(!collisions.has_implication_premise(facts, &unrelated));
        assert!(!collisions.has_negation(facts, &unrelated));
    }

    #[test]
    fn collisions_keep_exact_equality_first_ordinal_and_missing_goals() {
        let values = inputs();
        let context = proof_context(&values);
        let first = Proposition::LessOrEqual(value(1), literal(7));
        let second = Proposition::LessOrEqual(value(2), literal(9));
        let missing = Proposition::LessOrEqual(value(1), literal(8));
        let assumptions = [
            first.clone(),
            second.clone(),
            first.clone(),
            Proposition::Falsehood,
        ];
        let axioms = [first.clone()];
        let known = crate::known::Known::new(&context, &assumptions, &axioms, &values);
        let index = ExactFacts::with_hasher(&known.facts, CollidingHasher);
        let mut activity = ProofSearchActivity::default();
        assert_eq!(index.find(&known.facts, &first, &mut activity), Some(0));
        assert_eq!(index.find(&known.facts, &second, &mut activity), Some(1));
        assert_eq!(index.find(&known.facts, &missing, &mut activity), None);
        assert!(activity.exact_fact_work.miss_comparisons >= known.facts.len());
    }

    #[test]
    fn an_exact_goal_precedes_falsehood_and_keeps_its_earliest_proof() {
        let values = inputs();
        let context = proof_context(&values);
        let goal = Proposition::LessOrEqual(value(1), literal(7));
        let assumptions = [Proposition::Falsehood, goal.clone(), goal.clone()];
        let axioms = [goal.clone()];
        let mut activity = ProofSearchActivity::default();
        let proof = Prover::new(&context, &assumptions, &axioms, &values, &mut activity)
            .prove(&goal)
            .unwrap();
        let expected = node(goal.clone(), ProofRule::Assumption { index: 1 });
        assert_eq!(format!("{proof:?}"), format!("{expected:?}"));
        let accepted = admit_proof(&context, &goal, &assumptions, &axioms, &proof);
        assert_eq!(
            accepted
                .assumptions
                .iter()
                .map(|used| used.index)
                .collect::<Vec<_>>(),
            [1]
        );
        assert!(accepted.semantic_axioms.is_empty());
    }

    #[test]
    fn a_mixed_integer_bound_can_discharge_its_exact_carrier_bound() {
        let id = ValueId::new(1).unwrap();
        let signed = signed_integer_type(32);
        let scalar = ScalarType::Integer(signed);
        let values = IdTable::from_rows([(id, parameter_row(scalar, 0))]).unwrap();
        let context = proof_context(&values);
        let index = ScalarTerm::value(id, scalar);
        let fixed_limit = signed_literal(signed, 12);
        let goal = Proposition::LessThan(index.clone(), fixed_limit);
        let mathematical = |limit| {
            Proposition::IntegerMathLessThan(
                IntegerMathTerm::embed(index.clone()).unwrap(),
                IntegerMathTerm::embed(literal(limit)).unwrap(),
            )
        };
        let bound = mathematical(12);
        for source in [
            bound.clone(),
            Proposition::Conjunction(vec![Proposition::Truth, bound]),
        ] {
            let premises = [source];
            let mut activity = ProofSearchActivity::default();
            prove_and_admit_with_activity(&context, &premises, &[], &values, &mut activity, &goal);
        }
        for limit in [13, u128::from(u64::MAX)] {
            let premises = [mathematical(limit)];
            assert_unproved(&context, &premises, &[], &values, &goal);
        }
    }

    #[test]
    fn falsehood_remains_available_but_no_answer_crosses_premise_contexts() {
        let values = inputs();
        let context = proof_context(&values);
        let goal = Proposition::LessOrEqual(value(1), literal(7));
        let assumptions = [Proposition::Falsehood];
        let mut activity = ProofSearchActivity::default();
        prove_and_admit_with_activity(&context, &assumptions, &[], &values, &mut activity, &goal);
        assert_unproved_with_activity(&context, &[], &[], &values, &mut activity, &goal);
    }

    #[test]
    fn transport_after_normalization_uses_only_the_new_goals_definitions() {
        let values = inputs();
        let context = proof_context(&values);
        let assumptions = [Proposition::LessOrEqual(value(1), literal(9))];
        let axioms = [
            Proposition::Equal(value(1), literal(7)),
            Proposition::Equal(value(2), literal(8)),
        ];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
        for index in [1, 0, 1] {
            let goal = &axioms[index];
            let proof = prover.by_transport(goal).unwrap();
            let accepted = admit_proof(&context, goal, &assumptions, &axioms, &proof);
            assert!(accepted.assumptions.is_empty());
            assert_eq!(accepted.semantic_axioms.len(), 1);
            assert_eq!(accepted.semantic_axioms[0].index, index);
        }
        let wrong = Proposition::Equal(value(2), literal(7));
        assert!(prover.by_transport(&wrong).is_none());
    }

    #[test]
    fn transport_truth_keeps_priority_over_a_truth_fact() {
        let values = inputs();
        let context = proof_context(&values);
        let goal = Proposition::Equal(value(1), literal(7));
        let assumptions = [goal.clone(), Proposition::Truth];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        let proof = prover.by_transport(&goal).unwrap();
        let ProofRule::ValueEqualityTransport { premise, .. } = &proof.rule else {
            panic!("the exact equality must be carried by its existing transport rule");
        };
        assert!(matches!(
            premise.rule,
            ProofRule::Primitive(PrimitiveJudgment::Truth)
        ));
        let accepted = admit_proof(&context, &goal, &assumptions, &[], &proof);
        assert_eq!(
            accepted
                .assumptions
                .iter()
                .map(|used| used.index)
                .collect::<Vec<_>>(),
            [0]
        );
    }

    #[test]
    fn recursive_terms_and_deep_logical_facts_use_exact_fallback_without_hashing() {
        let values = inputs();
        let context = proof_context(&values);
        let mut logical = Proposition::Truth;
        for _ in 0..512 {
            logical = Proposition::Disjunction(vec![logical]);
        }
        let mathematical = Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::Add(
                Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(2))),
            ),
            IntegerMathTerm::literal(IntegerValue::Unsigned(4)),
        );
        let scalar = Proposition::LessOrEqual(
            ScalarTerm::exact_integer_add(integer(), value(1), literal(1)).unwrap(),
            literal(9),
        );
        let assumptions = [logical, mathematical, scalar];
        let known = crate::known::Known::new(&context, &assumptions, &[], &values);
        let index = ExactFacts::with_hasher(&known.facts, NoTermHash);
        let mut activity = ProofSearchActivity::default();
        for goal in &assumptions {
            assert!(!exact_fact_hash_eligible(goal));
            assert_eq!(
                index.find(&known.facts, goal, &mut activity),
                known
                    .facts
                    .iter()
                    .position(|fact| fact.proposition() == goal)
            );
        }
        assert_eq!(activity.exact_fact_work.fallback_lookups, 3);
    }
}

mod bound_fact_index {
    use super::*;
    use semantic_vocabulary::PlaceId;

    fn integer() -> IntegerType {
        unsigned_integer_type(64)
    }

    fn literal(n: u128) -> ScalarTerm {
        ScalarTerm::integer(integer(), IntegerValue::Unsigned(n)).unwrap()
    }

    fn value(id: ValueId) -> ScalarTerm {
        ScalarTerm::value(id, ScalarType::Integer(integer()))
    }

    fn inputs(first: u64, count: usize) -> IdTable<ValueId, ValueRow> {
        IdTable::from_rows((0..count).map(|position| {
            (
                ValueId::new(first + u64::try_from(position).unwrap()).unwrap(),
                parameter_row(
                    ScalarType::Integer(integer()),
                    u32::try_from(position).unwrap(),
                ),
            )
        }))
        .unwrap()
    }

    #[test]
    fn ordinals_merge_partial_visits_once_in_the_original_order() {
        let values = inputs(31, 3);
        let subject = values.identity_at(0).unwrap();
        let other = values.identity_at(1).unwrap();
        let third = values.identity_at(2).unwrap();
        let opaque = ScalarTerm::ViewExtent {
            root: PlaceId::new(1).unwrap(),
            path: Vec::new(),
            scalar_type: integer(),
        };
        let assumptions = [
            Proposition::LessOrEqual(value(other), literal(7)),
            Proposition::LessOrEqual(value(subject), literal(5)),
            Proposition::Equal(
                ScalarTerm::exact_integer_add(integer(), value(subject), value(subject)).unwrap(),
                value(third),
            ),
            Proposition::IntegerMathLessOrEqual(
                IntegerMathTerm::embed(value(subject)).unwrap(),
                IntegerMathTerm::literal(IntegerValue::Unsigned(9)),
            ),
            Proposition::Equal(value(subject), opaque.clone()),
            Proposition::Equal(value(other), opaque),
        ];
        let context = proof_context(&values);
        let mut activity = ProofSearchActivity::default();
        let prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        // This checks candidate coverage, not admission of the opaque terms.
        // Preparation also retains the embedding equalities of the three
        // scalar equalities. They are candidates with their own ordinals.
        assert_eq!(prover.facts.len(), 9);
        for (derived, original) in [(6, 2), (7, 4), (8, 5)] {
            let Proposition::Equal(left, right) = &assumptions[original] else {
                unreachable!();
            };
            assert_eq!(
                prover.facts[derived].proposition(),
                &sorted_math_equal(
                    IntegerMathTerm::embed(left.clone()).unwrap(),
                    IntegerMathTerm::embed(right.clone()).unwrap(),
                )
            );
        }
        assert_eq!(prover.bound_facts().fallback, [4, 5, 7, 8]);
        let candidates = |id| {
            let mut cursor = BoundFactCursor::default();
            std::iter::from_fn(|| prover.bound_facts().next(id, &mut cursor)).collect::<Vec<_>>()
        };
        assert_eq!(candidates(subject), [1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!(candidates(other), [0, 4, 5, 7, 8]);
        assert_eq!(candidates(third), [2, 4, 5, 6, 7, 8]);
    }

    #[test]
    fn mathematical_address_images_keep_the_declared_carrier() {
        let address = IntegerType::supported_address_representation();
        let id = ValueId::new(41).unwrap();
        let count = ValueId::new(42).unwrap();
        let values = IdTable::from_rows([
            (id, parameter_row(ScalarType::Integer(address), 0)),
            (count, parameter_row(ScalarType::Integer(integer()), 1)),
        ])
        .unwrap();
        let context = proof_context(&values);
        let subject = IntegerMathTerm::MathValue {
            source_type: address,
            value: id,
        };
        let mut activity = ProofSearchActivity::with_mode(crate::AutomaticDischargeMode::FloorOnly);
        let mut prover = Prover::new(&context, &[], &[], &values, &mut activity);
        for direction in [Direction::Lower, Direction::Upper] {
            let proof = prover.arithmetic_image(&subject, direction).unwrap();
            admit_proof(&context, &proof.conclusion, &[], &[], &proof);
        }
        let count = IntegerMathTerm::MathValue {
            source_type: integer(),
            value: count,
        };
        let sum = IntegerMathTerm::Add(Box::new(subject.clone()), Box::new(count));
        let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
        for (start, end) in [
            (zero.clone(), subject.clone()),
            (zero, sum.clone()),
            (subject.clone(), sum),
        ] {
            let order = Proposition::IntegerMathLessOrEqual(start, end);
            let proof = prover
                .prove(&order)
                .unwrap_or_else(|reason| panic!("{order:?}: {reason}"));
            admit_proof(&context, &order, &[], &[], &proof);
        }
        let decreasing = IntegerMathTerm::Add(
            Box::new(subject.clone()),
            Box::new(IntegerMathTerm::literal(IntegerValue::Signed(-1))),
        );
        assert!(
            prover
                .prove(&Proposition::IntegerMathLessOrEqual(
                    subject.clone(),
                    decreasing
                ))
                .is_err()
        );
        // A count at the same width supplies no evidence for an address, and
        // the address's carrier does not imply a narrower arbitrary limit.
        let wrong = IntegerMathTerm::MathValue {
            source_type: integer(),
            value: id,
        };
        assert!(prover.arithmetic_image(&wrong, Direction::Lower).is_err());
        assert!(
            prover
                .prove(&Proposition::IntegerMathLessOrEqual(
                    subject,
                    IntegerMathTerm::literal(IntegerValue::Unsigned(7)),
                ))
                .is_err()
        );
    }

    #[test]
    fn mathematical_sum_bounds_follow_a_smaller_count_without_changing_carriers() {
        let address = IntegerType::supported_address_representation();
        let ids = [41, 42, 43, 44, 45].map(|raw| ValueId::new(raw).unwrap());
        let values = IdTable::from_rows(ids.into_iter().enumerate().map(|(position, id)| {
            (
                id,
                parameter_row(
                    ScalarType::Integer(if position == 0 || position == 3 {
                        address
                    } else {
                        integer()
                    }),
                    position as u32,
                ),
            )
        }))
        .unwrap();
        let context = proof_context(&values);
        let math = |position| IntegerMathTerm::MathValue {
            source_type: if position == 0 || position == 3 {
                address
            } else {
                integer()
            },
            value: ids[position],
        };
        let add = |a, b| IntegerMathTerm::Add(Box::new(a), Box::new(b));
        let bound = add(
            IntegerMathTerm::carrier_maximum(address).unwrap(),
            IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
        );
        let whole = add(math(0), math(1));
        let requested = add(math(0), math(2));
        let goal = Proposition::IntegerMathLessOrEqual(
            requested.clone(),
            IntegerMathTerm::carrier_maximum(address).unwrap(),
        );
        let mut observed_cases = Vec::new();
        for (strict_extent, strict_count, accepted) in [
            (false, true, true),
            (true, false, true),
            (false, false, false),
        ] {
            let extent = if strict_extent {
                Proposition::IntegerMathLessThan(whole.clone(), bound.clone())
            } else {
                Proposition::IntegerMathLessOrEqual(whole.clone(), bound.clone())
            };
            let count = if strict_count {
                Proposition::LessThan(value(ids[2]), value(ids[1]))
            } else {
                Proposition::LessOrEqual(value(ids[2]), value(ids[1]))
            };
            let assumptions = [extent, count];
            let mut activity = ProofSearchActivity::default();
            let observed =
                Prover::new(&context, &assumptions, &[], &values, &mut activity).prove(&goal);
            observed_cases.push((strict_extent, strict_count, accepted, assumptions, observed));
        }
        for (strict_extent, strict_count, accepted, assumptions, observed) in observed_cases {
            assert_eq!(
                observed.is_ok(),
                accepted,
                "strict extent={strict_extent}, strict count={strict_count}: {observed:?}"
            );
            if let Ok(proof) = observed {
                admit_proof(&context, &goal, &assumptions, &[], &proof);
            }
        }
        let assumptions = [
            Proposition::IntegerMathLessOrEqual(whole.clone(), bound.clone()),
            Proposition::LessThan(value(ids[2]), value(ids[4])),
        ];
        let alias_base = ScalarTerm::value(ids[3], ScalarType::Integer(address));
        let original_base = ScalarTerm::value(ids[0], ScalarType::Integer(address));
        let axioms = [
            Proposition::Equal(alias_base, original_base),
            Proposition::Equal(value(ids[4]), value(ids[1])),
        ];
        let alias_sum = add(
            IntegerMathTerm::MathValue {
                source_type: address,
                value: ids[3],
            },
            math(2),
        );
        let alias_goal = Proposition::IntegerMathLessOrEqual(
            alias_sum,
            IntegerMathTerm::carrier_maximum(address).unwrap(),
        );
        let mut activity = ProofSearchActivity::default();
        assert_unproved_with_activity(
            &context,
            &assumptions,
            &[],
            &values,
            &mut activity,
            &alias_goal,
        );
        prove_and_admit_with_activity(
            &context,
            &assumptions,
            &axioms,
            &values,
            &mut activity,
            &alias_goal,
        );
    }

    #[test]
    fn scalar_compound_and_mathematical_bounds_keep_their_evidence() {
        let values = inputs(41, 1);
        let id = values.identity_at(0).unwrap();
        let subject = value(id);
        let context = proof_context(&values);
        let math_subject = IntegerMathTerm::embed(subject.clone()).unwrap();
        let cases = [
            (
                Proposition::LessOrEqual(literal(3), subject.clone()),
                Direction::Lower,
                3,
            ),
            (
                Proposition::LessThan(subject.clone(), literal(10)),
                Direction::Upper,
                9,
            ),
            (
                Proposition::Equal(literal(7), subject.clone()),
                Direction::Upper,
                7,
            ),
            (
                Proposition::IntegerMathLessOrEqual(
                    math_subject.clone(),
                    IntegerMathTerm::literal(IntegerValue::Unsigned(9)),
                ),
                Direction::Upper,
                9,
            ),
            (
                sorted_math_equal(
                    math_subject,
                    IntegerMathTerm::literal(IntegerValue::Unsigned(7)),
                ),
                Direction::Upper,
                7,
            ),
            (
                Proposition::LessOrEqual(
                    ScalarTerm::exact_integer_add(integer(), subject, literal(2)).unwrap(),
                    literal(10),
                ),
                Direction::Upper,
                8,
            ),
        ];
        for (assumption, direction, expected) in cases {
            let assumptions = [assumption];
            let mut activity = ProofSearchActivity::default();
            let bound = Prover::new(&context, &assumptions, &[], &values, &mut activity)
                .bound(id, direction)
                .unwrap();
            assert_eq!(
                bound.literal.compact(),
                Some(IntegerValue::Unsigned(expected))
            );
            admit_proof(
                &context,
                &bound.proof.conclusion,
                &assumptions,
                &[],
                &bound.proof,
            );
        }
    }

    #[test]
    fn tied_bounds_keep_the_first_proof_evidence_and_original_premise_ordinal() {
        let values = inputs(11, 2);
        let subject = values.identity_at(0).unwrap();
        let other = values.identity_at(1).unwrap();
        let context = proof_context(&values);
        let assumptions = [
            Proposition::LessOrEqual(value(other), literal(7)),
            Proposition::LessThan(value(subject), literal(10)),
            Proposition::LessOrEqual(value(subject), literal(9)),
        ];
        let mut activity = ProofSearchActivity::default();
        let bound = Prover::new(&context, &assumptions, &[], &values, &mut activity)
            .bound(subject, Direction::Upper)
            .unwrap();
        let expected = node(
            assumptions[2].clone(),
            ProofRule::IntegerOrderDiscreteness {
                relation: Arc::new(node(
                    assumptions[1].clone(),
                    ProofRule::Assumption { index: 1 },
                )),
            },
        );
        assert_eq!(bound.proof, expected);
        assert_eq!(activity.literal_bound_fact_nodes, 1);
        admit_proof(
            &context,
            &expected.conclusion,
            &assumptions,
            &[],
            &bound.proof,
        );

        // A strict comparison can improve a bound with the same written number.
        let raw_tie = [
            Proposition::LessOrEqual(value(subject), literal(10)),
            Proposition::LessThan(value(subject), literal(10)),
        ];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &raw_tie, &[], &values, &mut activity);
        let bound = prover.bound(subject, Direction::Upper).unwrap();
        assert_eq!(bound.literal.compact(), Some(IntegerValue::Unsigned(9)));
        assert_eq!(prover.activity.literal_bound_fact_nodes, 2);
        let goal = Proposition::LessOrEqual(value(subject), literal(9));
        let expected = node(
            goal.clone(),
            ProofRule::IntegerOrderDiscreteness {
                relation: Arc::new(node(raw_tie[1].clone(), ProofRule::Assumption { index: 1 })),
            },
        );
        assert_eq!(bound.proof, expected);
        admit_proof(&context, &goal, &raw_tie, &[], &bound.proof);
        assert!(
            prover
                .prove(&Proposition::LessOrEqual(value(subject), literal(8)))
                .is_err()
        );
    }

    #[test]
    fn unrelated_bounds_still_supply_their_actual_contradiction() {
        let values = inputs(51, 2);
        let subject = values.identity_at(0).unwrap();
        let other = values.identity_at(1).unwrap();
        let context = proof_context(&values);
        let assumptions = [
            Proposition::LessOrEqual(value(other), literal(3)),
            Proposition::LessOrEqual(literal(4), value(other)),
        ];
        let goal = Proposition::LessThan(value(subject), literal(0));
        let (_, accepted) = prove_and_admit(&context, &assumptions, &[], &values, &goal);
        let mut cited: Vec<_> = accepted.assumptions.iter().map(|used| used.index).collect();
        cited.sort_unstable();
        assert_eq!(cited, [0, 1]);
        for removed in [0, 1] {
            let remaining = [assumptions[1 - removed].clone()];
            assert_unproved(&context, &remaining, &[], &values, &goal);
        }
    }

    #[test]
    fn case_branches_share_only_premises_with_the_same_substitutions() {
        let values = inputs(21, 3);
        let context = proof_context(&values);
        let subject = value(values.identity_at(0).unwrap());
        let input = value(values.identity_at(1).unwrap());
        let alias = value(values.identity_at(2).unwrap());
        let axioms = [Proposition::Equal(alias.clone(), input.clone())];
        let mut assumptions: Vec<_> = (1..=64)
            .map(|n| Proposition::LessOrEqual(alias.clone(), literal(n)))
            .collect();
        let goal = Proposition::LessOrEqual(subject.clone(), literal(5));
        assumptions.push(Proposition::Disjunction(vec![
            Proposition::LessOrEqual(subject, literal(3)),
            goal.clone(),
        ]));
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
        let initial_checks = prover.activity.normalization_checks;
        let proof = prover.split(&goal).unwrap();
        admit_proof(&context, &goal, &assumptions, &axioms, &proof);
        assert!(activity.normalization_checks <= initial_checks + 2);

        // Both choices satisfy the outer assumptions. Only input == 0
        // justifies alias == 0, so the split must leave the goal unproved.
        let equality = |n| Proposition::Equal(input.clone(), literal(n));
        *assumptions.last_mut().unwrap() = Proposition::Disjunction(vec![equality(0), equality(1)]);
        let goal = Proposition::Equal(alias, literal(0));
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
        assert!(prover.split(&goal).is_none());
    }

    #[test]
    fn a_branch_that_defines_an_alias_input_matches_fresh_preparation() {
        use crate::known::{BranchPreparation, Known};

        let values = inputs(21, 2);
        let context = proof_context(&values);
        let input = value(values.identity_at(0).unwrap());
        let alias = value(values.identity_at(1).unwrap());
        let axioms = [Proposition::Equal(alias.clone(), input.clone())];
        let assumptions = [
            Proposition::LessOrEqual(alias, literal(5)),
            Proposition::Conjunction(vec![
                Proposition::Equal(input, literal(1)),
                Proposition::Truth,
            ]),
        ];
        let mut root = BranchPreparation::new(None);
        let parent = Known::prepare(
            &context,
            assumptions[..1].iter(),
            &axioms,
            &values,
            Some(&mut root),
        );
        // Flattening the new conjunction also moves the axiom's fact position.
        let mut branch = BranchPreparation::new(Some((
            &parent.facts,
            &root.prepared,
            parent.definitions.family(),
        )));
        let child = Known::prepare(
            &context,
            assumptions.iter(),
            &axioms,
            &values,
            Some(&mut branch),
        );
        let fresh = Known::new(&context, &assumptions, &axioms, &values);
        assert_eq!(child.facts.len(), fresh.facts.len());
        for (actual, expected) in child.facts.iter().zip(&fresh.facts) {
            assert_eq!(actual.proof(&child.facts), expected.proof(&fresh.facts));
        }
    }

    #[test]
    fn each_split_uses_its_own_complete_context() {
        let values = inputs(21, 2);
        let subject = values.identity_at(0).unwrap();
        let other = values.identity_at(1).unwrap();
        let context = proof_context(&values);
        let goal = Proposition::LessOrEqual(value(subject), literal(5));
        for (second, succeeds) in [(subject, true), (other, false)] {
            let assumptions = [Proposition::Disjunction(vec![
                Proposition::LessOrEqual(value(subject), literal(3)),
                Proposition::LessOrEqual(value(second), literal(5)),
            ])];
            let mut activity = ProofSearchActivity::default();
            let result =
                Prover::new(&context, &assumptions, &[], &values, &mut activity).prove(&goal);
            assert_eq!(result.is_ok(), succeeds);
            if let Ok(proof) = result {
                admit_proof(&context, &goal, &assumptions, &[], &proof);
            }
        }
    }

    #[test]
    fn a_bound_does_not_scan_unrelated_literal_premises() {
        for count in [8, 128] {
            let values = inputs(61, count + 1);
            let subject = values.identity_at(0).unwrap();
            let context = proof_context(&values);
            let mut assumptions: Vec<_> = values
                .keys()
                .skip(1)
                .map(|id| Proposition::LessOrEqual(value(id), literal(100)))
                .collect();
            assumptions.push(Proposition::LessOrEqual(value(subject), literal(9)));
            let mut activity = ProofSearchActivity::default();
            let bound = Prover::new(&context, &assumptions, &[], &values, &mut activity)
                .bound(subject, Direction::Upper)
                .unwrap();
            assert_eq!(bound.literal.compact(), Some(IntegerValue::Unsigned(9)));
            admit_proof(
                &context,
                &bound.proof.conclusion,
                &assumptions,
                &[],
                &bound.proof,
            );
            assert_eq!(activity.bound_value_searches, 1);
            assert!(activity.bound_fact_visits <= 4);
        }
    }
}

#[test]
fn failed_opposite_searches_leave_candidate_fact_proofs_unbuilt() {
    let integer = signed_integer_type(32);
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let value = values.push(parameter_row(scalar, 0));
    let condition = values.push(parameter_row(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        1,
    ));
    let value = ScalarTerm::value(value, scalar);
    let literal = signed_literal(integer, 3);
    let candidates = [
        Proposition::LessOrEqual(value.clone(), literal.clone()),
        Proposition::Equal(value, literal),
        Proposition::Equal(
            ScalarTerm::value(
                condition,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        ),
    ];
    let context = proof_context(&values);
    let mut constructed = Vec::new();
    for candidate in candidates {
        let assumptions = [candidate];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        let before = prover.activity.refutation_fact_nodes;
        assert!(prover.prove(&Proposition::Falsehood).is_err());
        constructed.push(prover.activity.refutation_fact_nodes - before);
        assert_eq!(
            prover.remaining_case_combinations,
            CASE_COMBINATION_BUDGET - 1
        );
    }
    // Check every refusal before comparing the candidate trees. Proofs
    // constructed inside the opposite search are separate work.
    assert_eq!(constructed, [0, 0, 0]);
}

#[test]
fn symbolic_ieee_bounds_exclude_their_exact_crash_complements() {
    use semantic_vocabulary::{IeeeFloatComparisonKind as Kind, IeeeFloatFormat, IeeeFloatValue};
    let mut activity = ProofSearchActivity::default();
    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        let scalar = ScalarType::IeeeFloat(format);
        let mut values = IdTable::default();
        let id = values.push(parameter_row(scalar, 0));
        let value = ScalarTerm::value(id, scalar);
        let zero = ScalarTerm::IeeeFloatLiteral(match format {
            IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(0),
            IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(0),
        });
        let one = ScalarTerm::IeeeFloatLiteral(match format {
            IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(0x3f80_0000),
            IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(0x3ff0_0000_0000_0000),
        });
        let relation = |kind, left, right| Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        };
        let assumptions = [
            relation(Kind::Equal, value.clone(), value.clone()),
            relation(Kind::LessOrEqual, zero.clone(), value.clone()),
            relation(Kind::LessThan, value.clone(), one.clone()),
        ];
        let failures = [
            relation(Kind::NotEqual, value.clone(), value.clone()),
            relation(Kind::LessThan, value.clone(), zero.clone()),
            relation(Kind::LessOrEqual, one, value.clone()),
        ];
        let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
        for (index, failure) in failures.iter().enumerate() {
            let goal = implication_proposition(failure.clone(), Proposition::Falsehood);
            // Equality alone is the Eq/Ne premise; the bounds are separate
            // cases, since their positive order already excludes NaN.
            let selected = if index == 0 {
                &assumptions[..1]
            } else {
                &assumptions[..]
            };
            let (_, accepted) = prove_and_admit_with_activity(
                &context,
                selected,
                &[],
                &values,
                &mut activity,
                &goal,
            );
            assert!(accepted.semantic_axioms.is_empty());
            assert!(accepted.assumptions.iter().any(|used| used.index == index));
            let mut missing = selected.to_vec();
            missing.remove(index);
            assert_unproved_with_activity(&context, &missing, &[], &values, &mut activity, &goal);
        }
        // An exact logical complement can refute its matching predicate,
        // but does not establish the reversed positive order for NaN.
        let unordered_lower = relation(Kind::NotLessThan, value.clone(), zero.clone());
        let goal = implication_proposition(
            relation(Kind::LessThan, value.clone(), zero.clone()),
            Proposition::Falsehood,
        );
        prove_and_admit_with_activity(
            &context,
            std::slice::from_ref(&unordered_lower),
            &[],
            &values,
            &mut activity,
            &goal,
        );
        // Neither false edge can be reversed into a positive ordered bound.
        // An unordered operand can satisfy either negated comparison.
        for (negative, reverse) in [
            (unordered_lower, Kind::LessOrEqual),
            (
                relation(Kind::NotLessOrEqual, value.clone(), zero.clone()),
                Kind::LessThan,
            ),
        ] {
            assert!(
                Prover::new(&context, &[negative], &[], &values, &mut activity)
                    .prove(&relation(reverse, zero.clone(), value.clone()))
                    .is_err()
            );
        }
    }
}

#[test]
fn float_result_meanings_decide_ieee_comparisons() {
    use numerics::float_semantics::{
        FloatSemanticOperation,
        FloatSemanticValueKind::{Format, Meaning},
    };
    use semantic_vocabulary::{
        ClauseIdentity,
        IeeeFloatComparisonKind::{Equal, NotEqual},
        IeeeFloatFormat, IeeeFloatValue,
    };

    let divide = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "divide",
        &[Format, Meaning, Meaning],
        Meaning,
    )
    .unwrap()
    .contract_identity();
    for (format, zero, one) in [
        (
            IeeeFloatFormat::Binary32,
            IeeeFloatValue::Binary32(0),
            IeeeFloatValue::Binary32(0x3f800000),
        ),
        (
            IeeeFloatFormat::Binary64,
            IeeeFloatValue::Binary64(0),
            IeeeFloatValue::Binary64(0x3ff0000000000000),
        ),
    ] {
        let scalar = ScalarType::IeeeFloat(format);
        let mut values = IdTable::default();
        let id = values.push(operation_row(scalar, 1));
        let x = ScalarTerm::value(id, scalar);
        let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
        for (denominator, expected) in [(zero, NotEqual), (one, Equal)] {
            let facts = [Proposition::DeclarationIdentity(
                ClauseIdentity::float_result_equation(
                    x.clone(),
                    divide,
                    format,
                    [
                        ScalarTerm::IeeeFloatLiteral(zero),
                        ScalarTerm::IeeeFloatLiteral(denominator),
                    ],
                )
                .unwrap(),
            )];
            let tested = |kind| Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left: x.clone(),
                right: x.clone(),
            };
            let opposite = tested(expected.negated());
            let excludes_opposite =
                implication_proposition(opposite.clone(), Proposition::Falsehood);
            for goal in [tested(expected), excludes_opposite] {
                prove_and_admit(&context, &[], &facts, &values, &goal);
            }
            assert_unproved(&context, &[], &facts, &values, &opposite);
        }
    }
}

#[test]
fn false_ieee_assumptions_use_checked_contradiction_with_the_actual_equation() {
    use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue};
    let mut activity = ProofSearchActivity::default();
    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        let scalar = ScalarType::IeeeFloat(format);
        let mut values = IdTable::default();
        let value = values.push(operation_row(scalar, 1));
        let value = ScalarTerm::value(value, scalar);
        let [zero, quarter, nan] = match format {
            IeeeFloatFormat::Binary32 => {
                [0, 0x3e80_0000, 0x7fc0_0042].map(IeeeFloatValue::Binary32)
            }
            IeeeFloatFormat::Binary64 => {
                [0, 0x3fd0_0000_0000_0000, 0x7ff8_0000_0000_0042].map(IeeeFloatValue::Binary64)
            }
        }
        .map(ScalarTerm::IeeeFloatLiteral);
        let comparison = |kind, left, right| Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        };
        let unordered = comparison(
            IeeeFloatComparisonKind::NotEqual,
            value.clone(),
            value.clone(),
        );
        let invalid = Proposition::Disjunction(vec![
            unordered.clone(),
            comparison(IeeeFloatComparisonKind::LessThan, value.clone(), zero),
        ]);
        let excludes_invalid = implication_proposition(invalid, Proposition::Falsehood);
        let context = proof_context(&values);
        for (literal, excludes) in [(quarter, true), (nan, false)] {
            let axioms = [Proposition::Equal(value.clone(), literal)];
            let result = Prover::new(&context, &[], &axioms, &values, &mut activity)
                .prove(&excludes_invalid);
            assert_eq!(result.is_ok(), excludes);
            if let Ok(proof) = result {
                let accepted = admit_proof(&context, &excludes_invalid, &[], &axioms, &proof);
                assert!(accepted.assumptions.is_empty());
                assert_eq!(accepted.semantic_axioms.len(), 1);
                assert_eq!(accepted.semantic_axioms[0].index, 0);
            }
            let assumptions = [Proposition::Truth, unordered.clone()];
            let result = Prover::new(&context, &assumptions, &axioms, &values, &mut activity)
                .prove(&Proposition::Falsehood);
            assert_eq!(result.is_ok(), excludes);
            if let Ok(proof) = result {
                let accepted = admit_proof(
                    &context,
                    &Proposition::Falsehood,
                    &assumptions,
                    &axioms,
                    &proof,
                );
                assert_eq!(accepted.assumptions.len(), 1);
                assert_eq!(accepted.assumptions[0].index, 1);
                assert_eq!(accepted.semantic_axioms.len(), 1);
                assert_eq!(accepted.semantic_axioms[0].index, 0);
            }
        }
    }
}

#[test]
fn a_later_named_result_can_bound_the_same_expression_more_tightly() {
    let mut activity = ProofSearchActivity::default();
    let integer = unsigned_integer_type(32);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [dividend, divisor, first, second] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::MachineParameter { position: 1 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
        ValueOrigin::Operation(OperationId::new(2).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(value_row(scalar_type, origin));
        ScalarTerm::value(id, scalar_type)
    });
    let expression =
        ScalarTerm::exact_integer_remainder(integer, dividend, divisor.clone()).unwrap();
    let zero = ScalarTerm::integer(integer, integer.zero()).unwrap();
    let endpoint = IntegerValue::Unsigned(100);
    let limit = ScalarTerm::integer(integer, endpoint).unwrap();
    let assumptions = [
        Proposition::LessThan(zero, divisor),
        Proposition::LessOrEqual(second.clone(), limit.clone()),
    ];
    let axioms = [
        Proposition::Equal(first, expression.clone()),
        Proposition::Equal(second, expression.clone()),
    ];

    let context = proof_context(&values);
    let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
    let side = prover
        .comparison_side(&expression, Direction::Upper)
        .unwrap();
    assert_eq!(side.literal.compact(), Some(endpoint));
    let proof = prover
        .comparison_proof(&expression, Direction::Upper, side)
        .unwrap();
    let goal = Proposition::LessOrEqual(expression, limit);
    admit_proof(&context, &goal, &assumptions, &axioms, &proof.unwrap());
}

#[test]
fn an_unfolded_expression_keeps_its_known_range() {
    let integer = signed_integer_type(32);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let input = values.push(parameter_row(scalar_type, 0));
    let context = PropositionContext::from_value_types([(input, scalar_type)]).unwrap();
    let literal = |n| signed_literal(integer, n);
    let tens = ScalarTerm::saturating_integer_divide(
        integer,
        ScalarTerm::value(input, scalar_type),
        literal(10),
    )
    .unwrap();
    let digit = ScalarTerm::saturating_integer_add(integer, tens, literal(48)).unwrap();
    let lower = |n| Proposition::LessOrEqual(literal(n), digit.clone());
    let upper = |n| Proposition::LessOrEqual(digit.clone(), literal(n));
    let assumptions = [lower(48), upper(57)];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    for goal in [lower(47), upper(58)] {
        let proof = prover.prove(&goal).unwrap();
        admit_proof(&context, &goal, &assumptions, &[], &proof);
    }
    for goal in [lower(49), upper(56)] {
        assert!(prover.prove(&goal).is_err());
    }
}

#[test]
fn wrapping_product_bounds_stop_at_the_first_overflowing_input() {
    let integer = signed_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [input, result] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(value_row(scalar_type, origin));
        ScalarTerm::value(id, scalar_type)
    });
    let context = proof_context(&values);
    let literal = |n| signed_literal(integer, n);
    let product =
        ScalarTerm::wrapping_integer_multiply(integer, literal(3), input.clone()).unwrap();
    let axioms = [Proposition::Equal(result.clone(), product)];
    for upper in [42, 43] {
        let assumptions = [
            Proposition::LessOrEqual(literal(0), input.clone()),
            Proposition::LessOrEqual(input.clone(), literal(upper)),
        ];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
        let lower = Proposition::LessOrEqual(literal(0), result.clone());
        if upper == 43 {
            assert!(prover.prove(&lower).is_err(), "3 * 43 wraps to -127");
            continue;
        }
        for goal in [
            lower,
            Proposition::LessOrEqual(result.clone(), literal(126)),
        ] {
            let proof = prover.prove(&goal).unwrap();
            admit_proof(&context, &goal, &assumptions, &axioms, &proof);
        }
    }
}

#[test]
fn wrapping_decimal_division_and_remainder_propagate_checked_bounds() {
    let integer = signed_integer_type(32);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [input, result] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(value_row(scalar_type, origin));
        ScalarTerm::value(id, scalar_type)
    });
    let literal = |n| signed_literal(integer, n);
    let context = proof_context(&values);
    let quotient =
        ScalarTerm::wrapping_integer_divide(integer, input.clone(), literal(10)).unwrap();
    let remainder =
        ScalarTerm::wrapping_integer_remainder(integer, input.clone(), literal(10)).unwrap();
    for (expression, goal, lower_bound, provable) in [
        (
            quotient.clone(),
            Proposition::LessThan(literal(0), result.clone()),
            10,
            true,
        ),
        (
            quotient,
            Proposition::LessThan(literal(0), result.clone()),
            9,
            false,
        ),
        (
            remainder.clone(),
            Proposition::LessOrEqual(literal(0), result.clone()),
            0,
            true,
        ),
        (
            remainder,
            Proposition::LessOrEqual(literal(0), result.clone()),
            -1,
            false,
        ),
    ] {
        let assumptions = [Proposition::LessOrEqual(
            literal(lower_bound),
            input.clone(),
        )];
        let axioms = [Proposition::Equal(result.clone(), expression)];
        let mut activity = ProofSearchActivity::default();
        let proof =
            Prover::new(&context, &assumptions, &axioms, &values, &mut activity).prove(&goal);
        assert_eq!(proof.is_ok(), provable);
        if let Ok(proof) = proof {
            admit_proof(&context, &goal, &assumptions, &axioms, &proof);
        }
    }
}

#[test]
fn policy_translation_maps_bounds_only_with_the_required_headroom() {
    let mut activity = ProofSearchActivity::default();
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [input, result] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(value_row(scalar_type, origin));
        ScalarTerm::value(id, scalar_type)
    });
    let literal = |n| unsigned_literal(integer, n);
    let context = proof_context(&values);
    let add = ScalarTerm::wrapping_integer_add(integer, input.clone(), literal(2)).unwrap();
    let subtract =
        ScalarTerm::wrapping_integer_subtract(integer, input.clone(), literal(2)).unwrap();
    for (expression, guard, dependent_bound, ordinary_bound) in [
        (
            add,
            Proposition::LessOrEqual(input.clone(), literal(9)),
            Proposition::LessOrEqual(literal(2), result.clone()),
            Proposition::LessThan(result.clone(), literal(12)),
        ),
        (
            subtract,
            Proposition::LessOrEqual(literal(2), input.clone()),
            Proposition::LessOrEqual(result.clone(), literal(253)),
            Proposition::LessOrEqual(literal(0), result.clone()),
        ),
    ] {
        let axioms = [Proposition::Equal(result.clone(), expression)];
        let assumptions = [guard];
        let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
        for goal in [&dependent_bound, &ordinary_bound] {
            let proof = prover.prove(goal).unwrap();
            admit_proof(&context, goal, &assumptions, &axioms, &proof);
        }
        assert_unproved_with_activity(
            &context,
            &[],
            &axioms,
            &values,
            &mut activity,
            &dependent_bound,
        );
    }
}

#[test]
fn wrapping_headroom_reuses_a_completed_bound_without_assuming_its_goal() {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [input, result] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(value_row(scalar_type, origin));
        ScalarTerm::value(id, scalar_type)
    });
    let context = proof_context(&values);
    let literal = |n| unsigned_literal(integer, n);
    let axioms = [Proposition::Equal(
        result.clone(),
        ScalarTerm::wrapping_integer_add(integer, input.clone(), literal(2)).unwrap(),
    )];
    // Searching this relation reaches the result's wrapping definition while
    // the input bound is unfinished. The later direct endpoint is already a
    // complete proof and must remain available to that headroom query.
    let assumptions = [
        Proposition::LessOrEqual(input.clone(), result.clone()),
        Proposition::LessOrEqual(input.clone(), literal(9)),
    ];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
    let ScalarTerm::Value { id, .. } = input else {
        unreachable!()
    };
    let bound = prover.bound(id, Direction::Upper).unwrap();
    assert_eq!(bound.literal.compact(), Some(IntegerValue::Unsigned(9)));
    admit_proof(
        &context,
        &bound.proof.conclusion,
        &assumptions,
        &axioms,
        &bound.proof,
    );
    let goal = Proposition::LessOrEqual(literal(2), result.clone());
    let proof = prover.prove(&goal).unwrap();
    admit_proof(&context, &goal, &assumptions, &axioms, &proof);
    assert!(prover.activity.in_progress_bound_reuses > 0);

    // With no headroom premise, 254 + 2 wraps to 0. A pending attempt to
    // bound that same operand must never serve as evidence for its own guard.
    assert_unproved_with_activity(&context, &[], &axioms, &values, &mut activity, &goal);
    // A headroom proof may genuinely require both alternatives. Keep that
    // search, and refuse it when one actual alternative permits wrapping.
    for (alternative, valid) in [
        (
            Proposition::Equal(ScalarTerm::value(id, scalar_type), literal(5)),
            true,
        ),
        (
            Proposition::Equal(ScalarTerm::value(id, scalar_type), literal(254)),
            false,
        ),
    ] {
        let assumptions = [Proposition::Disjunction(vec![
            Proposition::Equal(ScalarTerm::value(id, scalar_type), literal(3)),
            alternative,
        ])];
        let proof =
            Prover::new(&context, &assumptions, &axioms, &values, &mut activity).prove(&goal);
        if valid {
            let proof = proof.unwrap();
            admit_proof(&context, &goal, &assumptions, &axioms, &proof);
        } else {
            assert!(proof.is_err(), "254 + 2 may produce zero");
        }
    }
}

#[test]
fn only_a_proved_nonzero_difference_refutes_a_wrapping_result() {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut parameter = |position| {
        ScalarTerm::value(
            values.push(parameter_row(scalar_type, position)),
            scalar_type,
        )
    };
    let input = parameter(0);
    let result = parameter(1);
    let literal = |n| unsigned_literal(integer, n);
    let add = |left, right| ScalarTerm::WrappingIntegerAdd {
        scalar_type: integer,
        left: Box::new(left),
        right: Box::new(right),
    };
    let assumptions = [Proposition::Equal(
        result.clone(),
        add(input.clone(), literal(7)),
    )];
    let context = proof_context(&values);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    for (comparison, refused) in [
        (add(input.clone(), literal(9)), true),
        (add(add(input.clone(), literal(6)), literal(1)), false),
        // The difference at zero is nonzero, but the two sides agree at 7.
        (add(input.clone(), input), false),
    ] {
        assert_eq!(
            prover.proves_modular_offset(&Proposition::Equal(result.clone(), comparison)),
            refused
        );
    }
}

#[test]
fn input_counterexamples_need_a_defined_result_and_all_the_input_bounds() {
    let integer = signed_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut add_value = |origin| values.push(value_row(scalar_type, origin));
    let input = add_value(ValueOrigin::MachineParameter { position: 0 });
    let result = add_value(ValueOrigin::Operation(OperationId::new(1).unwrap()));
    let term = |id| ScalarTerm::value(id, scalar_type);
    let literal = |n| signed_literal(integer, n);
    let assumptions = [
        Proposition::LessOrEqual(literal(8), term(input)),
        Proposition::LessOrEqual(term(input), literal(64)),
    ];
    let axioms = [Proposition::Equal(
        term(result),
        ScalarTerm::IntegerBitwiseOr {
            scalar_type: integer,
            left: Box::new(term(input)),
            right: Box::new(literal(32)),
        },
    )];
    let context = proof_context(&values);
    let mut activity = ProofSearchActivity::default();
    let too_small = Proposition::LessOrEqual(term(result), literal(63));
    let prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
    assert!(prover.has_input_counterexample(&too_small, &[]));
    assert!(!prover.has_input_counterexample(&too_small, &[input]));
    assert!(
        !prover.has_input_counterexample(&Proposition::LessOrEqual(term(result), literal(96)), &[])
    );
    let prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert!(!prover.has_input_counterexample(&too_small, &[]));
}

#[test]
fn scalar_counterexamples_check_every_premise_and_semantic_axiom() {
    let integer = signed_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let input = ScalarTerm::value(values.push(parameter_row(scalar_type, 0)), scalar_type);
    let literal = |n| signed_literal(integer, n);
    let excluded = |key| {
        Proposition::Disjunction(vec![
            Proposition::LessThan(input.clone(), literal(key)),
            Proposition::LessThan(literal(key), input.clone()),
        ])
    };
    let context = proof_context(&values);
    let assumptions = [excluded(3), excluded(7)];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));
    assert!(prover.prove(&Proposition::Falsehood).is_err());
    assert_eq!(
        prover.remaining_case_combinations,
        CASE_COMBINATION_BUDGET - 1
    );

    let conflicting = [Proposition::Equal(input, literal(3))];
    let mut prover = Prover::new(&context, &assumptions, &conflicting, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    let proof = prover.prove(&Proposition::Falsehood).unwrap();
    admit_proof(
        &context,
        &Proposition::Falsehood,
        &assumptions,
        &conflicting,
        &proof,
    );

    let unknown = [Proposition::Equal(
        ScalarTerm::ViewExtent {
            root: semantic_vocabulary::PlaceId::new(1).unwrap(),
            path: Vec::new(),
            scalar_type: integer,
        },
        literal(1),
    )];
    let prover = Prover::new(&context, &assumptions, &unknown, &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
}

#[test]
fn relaxed_variable_order_and_mixed_corner_counterexamples_stop_falsehood_splits() {
    let integer = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut param =
        |pos: u32| ScalarTerm::value(values.push(parameter_row(scalar_type, pos)), scalar_type);
    let start = param(0);
    let len = param(1);
    let source_length = param(2);
    let literal = |n: u128| unsigned_literal(integer, n);
    let excluded = |v: &ScalarTerm, k: u128| {
        Proposition::Disjunction(vec![
            Proposition::LessThan(v.clone(), literal(k)),
            Proposition::LessThan(literal(k), v.clone()),
        ])
    };
    let context = proof_context(&values);

    // Positive: `len != 0, 1, 2, 3`, `start <= src_len`, `len <= src_len - start`
    // (as in compiler_snapshot match wildcards). Neither all-min (`0, 4, 0`) nor
    // all-max (`MAX, MAX, MAX`) satisfies `len <= src_len - start`, yet variable
    // relaxation / mixed interior flip finds a concrete witness without splitting.
    let diff =
        ScalarTerm::exact_integer_subtract(integer, source_length.clone(), start.clone()).unwrap();
    let assumptions = [
        excluded(&len, 0),
        excluded(&len, 1),
        excluded(&len, 2),
        excluded(&len, 3),
        Proposition::LessOrEqual(start.clone(), source_length.clone()),
        Proposition::LessOrEqual(len.clone(), diff),
    ];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));
    assert!(prover.prove(&Proposition::Falsehood).is_err());
    assert_eq!(
        prover.remaining_case_combinations,
        CASE_COMBINATION_BUDGET - 1
    );

    // Negative twin: adding `src_len <= 3` makes `len >= 4 && len <= src_len - start`
    // contradictory; counterexample search must return false and prove Falsehood.
    let mut contradictory = assumptions.to_vec();
    contradictory.push(Proposition::LessOrEqual(source_length, literal(3)));
    let mut prover = Prover::new(&context, &contradictory, &[], &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    let proof = prover.prove(&Proposition::Falsehood).unwrap();
    admit_proof(
        &context,
        &Proposition::Falsehood,
        &contradictory,
        &[],
        &proof,
    );
}

#[test]
fn a_taken_equality_can_supply_a_counterexample_between_both_extrema() {
    let integer = unsigned_integer_type(8);
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let input = ScalarTerm::value(values.push(parameter_row(scalar, 0)), scalar);
    let guard = ScalarTerm::value(
        values.push(operation_row(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            1,
        )),
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let literal = |n| unsigned_literal(integer, n);
    let axioms = [Proposition::Equal(
        guard.clone(),
        ScalarTerm::IntegerEqual {
            scalar_type: integer,
            left: Box::new(input.clone()),
            right: Box::new(literal(40)),
        },
    )];
    let exclusion = |n| {
        Proposition::Disjunction(vec![
            Proposition::LessThan(input.clone(), literal(n)),
            Proposition::LessThan(literal(n), input.clone()),
        ])
    };
    let context = proof_context(&values);
    for (excluded, consistent) in [(39, true), (40, false)] {
        let assumptions = [
            exclusion(excluded),
            Proposition::Equal(guard.clone(), ScalarTerm::Boolean(true)),
        ];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
        assert_eq!(
            prover.has_scalar_counterexample(&Proposition::Falsehood),
            consistent
        );
        let proof = prover.prove(&Proposition::Falsehood);
        if consistent {
            assert!(proof.is_err());
            assert_eq!(
                prover.remaining_case_combinations,
                CASE_COMBINATION_BUDGET - 1
            );
        } else {
            admit_proof(
                &context,
                &Proposition::Falsehood,
                &assumptions,
                &axioms,
                &proof.unwrap(),
            );
        }
    }
}

/// A sum's case names hold exactly one case (`case_name_premises`). An arm
/// that excludes one case leaves the others possible: the counterexample
/// chooses one of them, and the refutation stops before any case split. When
/// facts exclude every case, there is no counterexample and the split refutes.
#[test]
fn a_counterexample_chooses_one_case_of_each_sum() {
    let values = IdTable::from_rows((1..=3).map(|raw| {
        (
            ValueId::new(raw).unwrap(),
            parameter_row(
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                u32::try_from(raw - 1).unwrap(),
            ),
        )
    }))
    .unwrap();
    let name = |raw| {
        ScalarTerm::value(
            ValueId::new(raw).unwrap(),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    };
    let holds = |raw, value| Proposition::Equal(name(raw), ScalarTerm::Boolean(value));
    let mut names = vec![Proposition::Disjunction(vec![
        holds(1, true),
        holds(2, true),
        holds(3, true),
    ])];
    for chosen in 1..=3 {
        names.push(implication_proposition(
            holds(chosen, true),
            Proposition::Conjunction(
                (1..=3)
                    .filter(|other| *other != chosen)
                    .map(|other| holds(other, false))
                    .collect(),
            ),
        ));
    }
    let context = proof_context(&values);
    let mut possible = names.clone();
    possible.push(holds(1, false));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &possible, &[], &values, &mut activity);
    assert!(prover.has_scalar_counterexample(&Proposition::Falsehood));
    assert!(prover.prove(&Proposition::Falsehood).is_err());
    assert_eq!(
        prover.remaining_case_combinations,
        CASE_COMBINATION_BUDGET - 1
    );

    let mut impossible = names;
    impossible.extend((1..=3).map(|raw| holds(raw, false)));
    let mut prover = Prover::new(&context, &impossible, &[], &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    let proof = prover.prove(&Proposition::Falsehood).unwrap();
    admit_proof(&context, &Proposition::Falsehood, &impossible, &[], &proof);
}

#[test]
fn sibling_disjunctions_in_one_premise_remain_separate_cuts() {
    let integer = unsigned_integer_type(64);
    let scalar = ScalarType::Integer(integer);
    let values = IdTable::from_rows((1..=2).map(|raw| {
        (
            ValueId::new(raw).unwrap(),
            parameter_row(scalar, u32::try_from(raw - 1).unwrap()),
        )
    }))
    .unwrap();
    let context = proof_context(&values);
    let terms: Vec<_> = values
        .keys()
        .map(|id| ScalarTerm::value(id, scalar))
        .collect();
    let cuts: Vec<_> = terms
        .iter()
        .map(|term| {
            Proposition::Disjunction(
                [1, 2]
                    .into_iter()
                    .map(|limit| {
                        Proposition::LessOrEqual(term.clone(), unsigned_literal(integer, limit))
                    })
                    .collect(),
            )
        })
        .collect();
    let goal = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::embed(terms[0].clone()).unwrap()),
            Box::new(IntegerMathTerm::embed(terms[1].clone()).unwrap()),
        ),
        IntegerMathTerm::literal(IntegerValue::Unsigned(4)),
    );
    let assumptions = [Proposition::Conjunction(cuts.clone())];
    prove_and_admit(&context, &assumptions, &[], &values, &goal);
    for omitted in 0..cuts.len() {
        let assumptions = [cuts[1 - omitted].clone()];
        assert_unproved(&context, &assumptions, &[], &values, &goal);
    }
}

// A machine that lends a large array through its joins has a value for every
// element at every join: system's Windows removal walk has about 66,000. One
// proof context names a few of them. Each prepared context, the root and every
// case branch, used to fill rows over the whole namespace, so checking system for
// four targets reached 48.7 GB. Rows follow the named values.
#[test]
fn each_case_branch_allocates_rows_only_for_the_values_it_names() {
    const NAMESPACE: usize = 200_000;
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let values = IdTable::from_rows((0..NAMESPACE).map(|position| {
        (
            ValueId::new(1 + u64::try_from(position).unwrap()).unwrap(),
            parameter_row(scalar_type, u32::try_from(position).unwrap()),
        )
    }))
    .unwrap();
    let id = values.identity_at(NAMESPACE - 1).unwrap();
    let input = ScalarTerm::value(id, scalar_type);
    let literal = |n| unsigned_literal(integer, n);
    let goal = Proposition::LessOrEqual(input.clone(), literal(255));
    let cut = Proposition::Disjunction(vec![
        Proposition::LessThan(input.clone(), literal(10)),
        Proposition::LessOrEqual(literal(20), input),
    ]);
    let context = PropositionContext::from_value_types([(id, scalar_type)]).unwrap();
    let assumptions = [cut];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    prover.remaining_case_combinations = 1;
    let proof = prover.split(&goal).unwrap();
    admit_proof(&context, &goal, &assumptions, &[], &proof);
    assert_eq!(prover.activity.started, 3, "the root and both branches");
    assert!(
        prover.activity.value_rows <= 3 * 4,
        "{} rows for {} contexts naming one value",
        prover.activity.value_rows,
        prover.activity.started
    );
}

#[test]
fn case_search_does_not_materialize_exhausted_or_active_cuts() {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let id = values.push(parameter_row(scalar_type, 0));
    let input = ScalarTerm::value(id, scalar_type);
    let literal = |n| unsigned_literal(integer, n);
    let goal = Proposition::LessOrEqual(input.clone(), literal(255));
    let cut = Proposition::Disjunction(vec![
        Proposition::LessThan(input.clone(), literal(10)),
        Proposition::LessOrEqual(literal(20), input),
    ]);
    let context = PropositionContext::from_value_types([(id, scalar_type)]).unwrap();
    let assumptions = [cut.clone()];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    prover.remaining_case_combinations = 1;
    let proof = prover.split(&goal).unwrap();
    assert_eq!(prover.remaining_case_combinations, 0);
    admit_proof(&context, &goal, &assumptions, &[], &proof);
    assert_eq!(prover.activity.disjunction_materializations, 1);
    assert_eq!(prover.activity.started, 3);

    let mut activity = ProofSearchActivity::default();
    let mut exhausted = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    exhausted.remaining_case_combinations = 0;
    assert!(exhausted.split(&goal).is_none());
    assert!(exhausted.case_combinations_exhausted);
    assert_eq!(exhausted.activity.disjunction_materializations, 0);
    assert_eq!(exhausted.activity.started, 1);

    let mut activity = ProofSearchActivity::default();
    let mut active = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    active.active_cuts.push(ActiveCut {
        proposition: cut.clone(),
        origin: None,
    });
    assert!(active.split(&goal).is_none());
    assert_eq!(active.activity.disjunction_materializations, 0);
    assert_eq!(active.activity.started, 1);
    let unknown = Proposition::Equal(ScalarTerm::value(id, scalar_type), literal(7));
    assert!(active.prove_under(&Proposition::Truth, &unknown).is_err());
    assert!(
        active
            .prove_under(&Proposition::Truth, &Proposition::Truth)
            .is_ok()
    );
    assert!(matches!(active.active_cuts.as_slice(), [only] if only.proposition == cut));
    assert_eq!(
        active.remaining_case_combinations,
        CASE_COMBINATION_BUDGET - 1
    );

    let mut activity = ProofSearchActivity::default();
    let mut failed = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert!(failed.split(&unknown).is_none());
    assert!(failed.active_cuts.is_empty());
    // A failed cut gives back what it took: only a proof evidence's case tree
    // spends combinations.
    assert_eq!(
        failed.remaining_case_combinations,
        CASE_COMBINATION_BUDGET - 1
    );
    failed.remaining_case_combinations = 1;
    assert!(failed.split(&unknown).is_none());
    assert_eq!(failed.remaining_case_combinations, 1);
    assert!(!failed.case_combinations_exhausted);
    assert!(failed.active_cuts.is_empty());
    assert_eq!(failed.activity.disjunction_materializations, 0);

    let mut cut = cut;
    let Proposition::Disjunction(parts) = &mut cut else {
        unreachable!("the test premise is a disjunction");
    };
    let parts = std::mem::take(parts);
    let mut values = values.clone();
    let flag = values.push(operation_row(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        1,
    ));
    let context = proof_context(&values);
    let definition = Proposition::Equal(
        ScalarTerm::value(
            flag,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        ScalarTerm::Boolean(true),
    );
    let wrapped = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![parts[0].clone(), definition.clone()]),
        parts[1].clone(),
    ]);
    let assumptions = [wrapped.clone()];
    let axioms = [definition];
    let mut activity = ProofSearchActivity::default();
    let mut active = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
    assert!(active.facts.iter().any(|fact| {
        matches!(fact.proposition(), Proposition::Disjunction(_)) && fact.proposition() != &wrapped
    }));
    let original = active
        .facts
        .iter()
        .find(|fact| fact.proposition() == &wrapped)
        .unwrap();
    active.active_cuts.push(ActiveCut {
        proposition: wrapped,
        origin: original.disjunction_origin(&active.facts),
    });
    let goal = Proposition::LessOrEqual(ScalarTerm::value(id, scalar_type), literal(255));
    assert!(active.split(&goal).is_none());
    assert_eq!(
        active.remaining_case_combinations,
        CASE_COMBINATION_BUDGET - 1
    );
    assert_eq!(active.activity.disjunction_materializations, 0);
}

#[test]
fn remaining_capacity_bounds_the_exact_sum_and_its_use() {
    let mut activity = ProofSearchActivity::default();
    let integer = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [position, count, length, capacity, next] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::MachineParameter { position: 1 },
        ValueOrigin::MachineParameter { position: 2 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
        ValueOrigin::Operation(OperationId::new(2).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(value_row(scalar_type, origin));
        ScalarTerm::value(id, scalar_type)
    });
    let context = proof_context(&values);
    let remaining =
        ScalarTerm::exact_integer_subtract(integer, length.clone(), position.clone()).unwrap();
    let sum = ScalarTerm::exact_integer_add(integer, position.clone(), count.clone()).unwrap();
    let sum_fits = Proposition::IntegerMathLessOrEqual(
        lift_exact_integer_order(&Proposition::LessOrEqual(sum.clone(), sum.clone()))
            .and_then(|mut goal| match &mut goal {
                Proposition::IntegerMathLessOrEqual(term, _) => Some(std::mem::replace(
                    term,
                    IntegerMathTerm::literal(semantic_vocabulary::IntegerValue::Unsigned(0)),
                )),
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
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
            })
            .unwrap(),
        IntegerMathTerm::literal(integer.maximum_value().unwrap()),
    );
    let capacity_equation = Proposition::Equal(capacity.clone(), remaining);
    let next_equation = Proposition::Equal(next.clone(), sum);
    let assumptions = [
        Proposition::LessOrEqual(position, length.clone()),
        Proposition::LessOrEqual(count.clone(), capacity.clone()),
    ];
    let arithmetic_axioms = [capacity_equation.clone()];
    let evaluated_axioms = [capacity_equation, next_equation];
    let next_in_bounds = Proposition::LessOrEqual(next, length);
    for (goal, axioms) in [
        (&sum_fits, arithmetic_axioms.as_slice()),
        (&next_in_bounds, evaluated_axioms.as_slice()),
    ] {
        prove_and_admit_with_activity(&context, &assumptions, axioms, &values, &mut activity, goal);
        let reversed = [
            assumptions[0].clone(),
            Proposition::LessOrEqual(capacity.clone(), count.clone()),
        ];
        assert_unproved_with_activity(&context, &reversed, axioms, &values, &mut activity, goal);
    }
}

#[test]
fn strict_index_inside_remaining_capacity() {
    let mut activity = ProofSearchActivity::default();
    let integer = unsigned_integer_type(64);
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [start, count, index] = [0, 1, 2].map(|position| {
        let id = values.push(parameter_row(scalar, position));
        ScalarTerm::value(id, scalar)
    });
    let limit = unsigned_literal(integer, 8184);
    let remaining =
        ScalarTerm::exact_integer_subtract(integer, limit.clone(), start.clone()).unwrap();
    let sum = ScalarTerm::exact_integer_add(integer, start, index.clone()).unwrap();
    let goal = Proposition::LessThan(sum, limit);
    let context = proof_context(&values);
    let capacity = Proposition::LessOrEqual(count.clone(), remaining);
    let strict = [
        capacity.clone(),
        Proposition::LessThan(index.clone(), count.clone()),
    ];
    prove_and_admit_with_activity(&context, &strict, &[], &values, &mut activity, &goal);
    let inclusive = [capacity, Proposition::LessOrEqual(index, count)];
    assert_unproved_with_activity(&context, &inclusive, &[], &values, &mut activity, &goal);
}

#[test]
fn ieee_order_search_uses_only_connected_ordered_premises() {
    use semantic_vocabulary::{IeeeFloatComparisonKind as Kind, IeeeFloatFormat, IeeeFloatValue};
    let mut activity = ProofSearchActivity::default();
    let format = IeeeFloatFormat::Binary64;
    let scalar = ScalarType::IeeeFloat(format);
    let mut values = IdTable::default();
    let id = values.push(parameter_row(scalar, 0));
    let value = ScalarTerm::value(id, scalar);
    let literal = |bits| ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(bits));
    let relation = |kind, left, right| Proposition::ScalarIeeeFloatComparison {
        kind,
        format,
        left,
        right,
    };
    let premise = relation(
        Kind::LessOrEqual,
        value.clone(),
        literal(0x3fd0_0000_0000_0000),
    );
    let goal = relation(
        Kind::LessOrEqual,
        value.clone(),
        literal(0x3fe0_0000_0000_0000),
    );
    let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
    let assumptions = [premise.clone()];
    prove_and_admit_with_activity(&context, &assumptions, &[], &values, &mut activity, &goal);
    assert_unproved_with_activity(&context, &[], &[], &values, &mut activity, &goal);
    let complement = relation(
        Kind::NotLessThan,
        literal(0x3fd0_0000_0000_0000),
        value.clone(),
    );
    assert_unproved_with_activity(&context, &[complement], &[], &values, &mut activity, &goal);
    let nan_bound = relation(
        Kind::LessOrEqual,
        value.clone(),
        literal(0x7ff8_0000_0000_0042),
    );
    assert_unproved_with_activity(&context, &[nan_bound], &[], &values, &mut activity, &goal);
    let negative_zero = literal(0x8000_0000_0000_0000);
    let zero_bound = relation(Kind::LessOrEqual, value.clone(), literal(0));
    let zero_goal = relation(Kind::LessOrEqual, value, negative_zero);
    let assumptions = [zero_bound];
    prove_and_admit_with_activity(
        &context,
        &assumptions,
        &[],
        &values,
        &mut activity,
        &zero_goal,
    );
}

#[test]
fn ieee_equality_chains_through_signed_zeros_and_refutes_its_complement() {
    // `value == -0.0` and the kernel's closed `-0.0 == 0.0` chain to
    // `value == 0.0`, which refutes the premise `value != 0.0`. An order
    // premise pair carries no equality on, and a NaN literal equals nothing.
    use semantic_vocabulary::{IeeeFloatComparisonKind as Kind, IeeeFloatFormat, IeeeFloatValue};
    let mut activity = ProofSearchActivity::default();
    let format = IeeeFloatFormat::Binary32;
    let scalar = ScalarType::IeeeFloat(format);
    let mut values = IdTable::default();
    let id = values.push(parameter_row(scalar, 0));
    let value = ScalarTerm::value(id, scalar);
    let literal = |bits| ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(bits));
    let relation = |kind, left, right| Proposition::ScalarIeeeFloatComparison {
        kind,
        format,
        left,
        right,
    };
    let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
    let negative_zero = literal(0x8000_0000);
    let zero = literal(0);
    let assumptions = [relation(Kind::Equal, negative_zero.clone(), value.clone())];
    let equal = relation(Kind::Equal, zero.clone(), value.clone());
    prove_and_admit_with_activity(&context, &assumptions, &[], &values, &mut activity, &equal);
    let refuted = implication_proposition(
        relation(Kind::NotEqual, zero.clone(), value.clone()),
        Proposition::Falsehood,
    );
    prove_and_admit_with_activity(
        &context,
        &assumptions,
        &[],
        &values,
        &mut activity,
        &refuted,
    );
    let ordered = [
        relation(Kind::LessOrEqual, value.clone(), zero.clone()),
        relation(Kind::LessOrEqual, zero.clone(), value.clone()),
    ];
    assert_unproved_with_activity(&context, &ordered, &[], &values, &mut activity, &equal);
    let nan = literal(0x7fc0_0000);
    let through_nan = [relation(Kind::Equal, nan.clone(), value.clone())];
    assert!(
        Prover::new(&context, &through_nan, &[], &values, &mut activity)
            .prove(&relation(Kind::Equal, nan, value))
            .is_ok(),
        "the premise itself"
    );
    assert!(
        Prover::new(&context, &[], &[], &values, &mut activity)
            .prove(&relation(
                Kind::Equal,
                literal(0x7fc0_0000),
                literal(0x7fc0_0000)
            ))
            .is_err()
    );
}

#[test]
fn ieee_literal_and_copy_equations_reach_the_closed_kernel_judgment() {
    use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue};
    let mut activity = ProofSearchActivity::default();
    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        let scalar = ScalarType::IeeeFloat(format);
        let mut values = IdTable::default();
        let [value, copied] = [1, 2].map(|raw| {
            let id = values.push(operation_row(scalar, raw));
            ScalarTerm::value(id, scalar)
        });
        let [zero, quarter, half, nan] = match format {
            IeeeFloatFormat::Binary32 => {
                [0, 0x3e80_0000, 0x3f00_0000, 0x7fc0_0042].map(IeeeFloatValue::Binary32)
            }
            IeeeFloatFormat::Binary64 => [
                0,
                0x3fd0_0000_0000_0000,
                0x3fe0_0000_0000_0000,
                0x7ff8_0000_0000_0042,
            ]
            .map(IeeeFloatValue::Binary64),
        }
        .map(ScalarTerm::IeeeFloatLiteral);
        let relation = |left, right| Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::LessOrEqual,
            format,
            left,
            right,
        };
        let goal = Proposition::Conjunction(vec![
            relation(zero, copied.clone()),
            relation(copied.clone(), half),
        ]);
        let context = proof_context(&values);
        for (literal, expected) in [(quarter, true), (nan, false)] {
            let axioms = [
                Proposition::Equal(value.clone(), literal),
                Proposition::Equal(copied.clone(), value.clone()),
            ];
            let result = Prover::new(&context, &[], &axioms, &values, &mut activity).prove(&goal);
            assert_eq!(result.is_ok(), expected);
            if let Ok(proof) = result {
                let accepted = admit_proof(&context, &goal, &[], &axioms, &proof);
                assert_eq!(accepted.semantic_axioms.len(), 2);
            }
        }
    }
}

#[test]
fn range_endpoint_survives_a_guard_on_the_unfolded_definition() {
    let narrow = unsigned_integer_type(32);
    let wide = unsigned_integer_type(64);
    let mut values = IdTable::default();
    let [read, other, alias, member] =
        [(0, narrow), (1, narrow), (2, narrow), (3, wide)].map(|(position, ty)| {
            let scalar_type = ScalarType::Integer(ty);
            values.push(parameter_row(scalar_type, position))
        });
    let context = proof_context(&values);
    let term = |id| ScalarTerm::value(id, ScalarType::Integer(narrow));
    let widen = |id| ScalarTerm::integer_widen(narrow, wide, term(id)).unwrap();
    let value = ScalarTerm::value(member, ScalarType::Integer(wide));
    let literal = |n| unsigned_literal(wide, n);
    for guarded in [read, other] {
        let axioms = [
            Proposition::Equal(term(alias), term(read)),
            Proposition::Equal(value.clone(), widen(alias)),
        ];
        let premises = [
            Proposition::LessThan(literal(0), widen(guarded)),
            Proposition::LessOrEqual(widen(guarded), literal(18432)),
        ];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &premises, &axioms, &values, &mut activity);
        for (direction, endpoint) in [(Direction::Lower, 1), (Direction::Upper, 18432)] {
            let bound = prover.bound(member, direction).unwrap();
            let goal = Prover::oriented(&value, literal(endpoint), direction);
            if guarded == read {
                assert_eq!(bound.proof.conclusion, goal);
                admit_proof(&context, &goal, &premises, &axioms, &bound.proof);
            } else {
                assert_ne!(bound.proof.conclusion, goal);
                assert!(prover.prove(&goal).is_err());
            }
        }
    }
}

#[test]
fn a_strict_comparison_proves_the_same_order_on_widened_results() {
    let narrow = unsigned_integer_type(32);
    let wide = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(narrow);
    let mut values = IdTable::default();
    let [left, right] = [0, 1].map(|position| {
        let id = values.push(parameter_row(scalar_type, position));
        ScalarTerm::integer_widen(narrow, wide, ScalarTerm::value(id, scalar_type)).unwrap()
    });
    let context = proof_context(&values);
    let guard = Proposition::LessThan(left.clone(), right.clone());
    let goal = Proposition::LessOrEqual(left.clone(), right.clone());
    let premises = [guard];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &premises, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    admit_proof(&context, &goal, &premises, &[], &proof);
    assert!(
        prover
            .prove(&Proposition::LessOrEqual(right, left))
            .is_err()
    );
}

#[test]
fn compound_exact_orders_prove_value_relations_and_reject_unsound_variants() {
    use proof_admission::MathematicalCoreDecision;
    let mut activity = ProofSearchActivity::default();

    let u64_type = unsigned_integer_type(64);
    let u64_scalar = ScalarType::Integer(u64_type);
    let (values, context, [index, offset, length]) = parameter_terms(u64_scalar);
    let lit = |n| unsigned_literal(u64_type, n);
    let add = |a: &ScalarTerm, b: &ScalarTerm| {
        ScalarTerm::exact_integer_add(u64_type, a.clone(), b.clone()).unwrap()
    };
    let sub = |a: &ScalarTerm, b: &ScalarTerm| {
        ScalarTerm::exact_integer_subtract(u64_type, a.clone(), b.clone()).unwrap()
    };

    let index_below_length = Proposition::LessThan(index.clone(), length.clone());
    let offset_below_length = Proposition::LessThan(offset.clone(), length.clone());
    let one = lit(1);
    for (assumption, goal) in [
        (
            Proposition::LessThan(add(&index, &one), length.clone()),
            &index_below_length,
        ),
        (
            Proposition::LessThan(add(&one, &index), length.clone()),
            &index_below_length,
        ),
        (
            Proposition::LessOrEqual(add(&add(&index, &one), &one), length.clone()),
            &index_below_length,
        ),
        (
            Proposition::LessThan(add(&index, &offset), length.clone()),
            &index_below_length,
        ),
        (
            Proposition::LessThan(add(&index, &offset), length.clone()),
            &offset_below_length,
        ),
        (
            Proposition::Equal(add(&index, &one), length.clone()),
            &index_below_length,
        ),
        (
            Proposition::LessOrEqual(index.clone(), sub(&length, &one)),
            &index_below_length,
        ),
        (
            Proposition::LessThan(index.clone(), sub(&length, &offset)),
            &index_below_length,
        ),
        (
            Proposition::LessOrEqual(add(&index, &one), sub(&length, &one)),
            &index_below_length,
        ),
    ] {
        let assumptions = [assumption];
        let (_, accepted) = prove_and_admit_with_activity(
            &context,
            &assumptions,
            &[],
            &values,
            &mut activity,
            goal,
        );
        assert!(
            matches!(
                accepted.mathematical_core,
                MathematicalCoreDecision::Judged(_)
            ),
            "{:?}",
            accepted.mathematical_core
        );
    }

    // Insufficient headroom, wrapping arithmetic, and saturating arithmetic must fail closed.
    let wrapping_plus_one =
        ScalarTerm::wrapping_integer_add(u64_type, index.clone(), one.clone()).unwrap();
    let saturating_plus_one =
        ScalarTerm::saturating_integer_add(u64_type, index.clone(), one.clone()).unwrap();
    for (assumption, invalid_goal) in [
        (
            Proposition::LessThan(index.clone(), length.clone()),
            Proposition::LessThan(add(&index, &one), length.clone()),
        ),
        (
            Proposition::LessOrEqual(add(&index, &one), length.clone()),
            Proposition::LessThan(add(&index, &one), length.clone()),
        ),
        (
            Proposition::LessThan(wrapping_plus_one, length.clone()),
            index_below_length.clone(),
        ),
        (
            Proposition::LessThan(saturating_plus_one, length.clone()),
            index_below_length,
        ),
    ] {
        let assumptions = [assumption];
        assert!(
            Prover::new(&context, &assumptions, &[], &values, &mut activity)
                .prove(&invalid_goal)
                .is_err(),
            "unexpectedly proved {assumptions:?} |- {invalid_goal:?}"
        );
    }

    // Signed offsets may be negative unless proved `>= 0` or `> 0`.
    let i64_type = signed_integer_type(64);
    let i64_scalar = ScalarType::Integer(i64_type);
    let (signed_values, signed_context, [a, d, b]) = parameter_terms(i64_scalar);
    let signed_zero = signed_literal(i64_type, 0);
    let signed_sum = ScalarTerm::exact_integer_add(i64_type, a.clone(), d.clone()).unwrap();
    let signed_diff = ScalarTerm::exact_integer_subtract(i64_type, b.clone(), d.clone()).unwrap();
    let signed_goal = Proposition::LessOrEqual(a.clone(), b.clone());
    let signed_strict_goal = Proposition::LessThan(a.clone(), b.clone());
    for unguarded in [
        Proposition::LessThan(signed_sum.clone(), b.clone()),
        Proposition::LessOrEqual(a, signed_diff),
    ] {
        assert_unproved_with_activity(
            &signed_context,
            &[unguarded],
            &[],
            &signed_values,
            &mut activity,
            &signed_goal,
        );
    }
    let guarded = [
        Proposition::LessThan(signed_sum, b),
        Proposition::LessOrEqual(signed_zero, d),
    ];
    let (_, accepted) = prove_and_admit_with_activity(
        &signed_context,
        &guarded,
        &[],
        &signed_values,
        &mut activity,
        &signed_strict_goal,
    );
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
}

#[test]
fn compound_constant_offsets_tighten_literal_and_chained_bounds_without_poisoning_ssa_results() {
    let mut activity = ProofSearchActivity::default();
    let u8_type = unsigned_integer_type(8);
    let u8_scalar = ScalarType::Integer(u8_type);
    let mut values = IdTable::default();
    let [index_id, limit_id, count_id, next_id] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::MachineParameter { position: 1 },
        ValueOrigin::MachineParameter { position: 2 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| values.push(value_row(u8_scalar, origin)));
    let [index, limit, count, next] =
        [index_id, limit_id, count_id, next_id].map(|id| ScalarTerm::value(id, u8_scalar));
    let context = proof_context(&values);
    let lit = |n| unsigned_literal(u8_type, n);
    let add = |a: &ScalarTerm, b: &ScalarTerm| {
        ScalarTerm::exact_integer_add(u8_type, a.clone(), b.clone()).unwrap()
    };
    let sub = |a: &ScalarTerm, b: &ScalarTerm| {
        ScalarTerm::exact_integer_subtract(u8_type, a.clone(), b.clone()).unwrap()
    };

    // `index + 1 < 4` tightens `index` all the way to `<= 2`, not just `<= 3`.
    let assumptions = [Proposition::LessThan(add(&index, &lit(1)), lit(4))];
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert_eq!(
        prover.literal_bounds(index_id),
        (None, Some(IntegerValue::Unsigned(2)))
    );
    let before_copies = prover.activity.bound_proof_evidence_copies;
    assert_eq!(
        prover.literal_bounds(index_id),
        (None, Some(IntegerValue::Unsigned(2)))
    );
    assert_eq!(prover.activity.bound_proof_evidence_copies, before_copies);
    let exact_goal = Proposition::LessOrEqual(index.clone(), lit(2));
    {
        let Slot::Done(Some(bound)) =
            &prover.bounds.as_ref().unwrap().get(index_id).unwrap()[Direction::Upper.index()]
        else {
            panic!("the offset bound must retain its completed proof evidence");
        };
        let mut translated = &bound.proof;
        for expected_endpoint in [1, 0] {
            let ProofRule::IntegerOrderSubstitution {
                relation, endpoint, ..
            } = &translated.rule
            else {
                panic!(
                    "translation must restore both exact endpoints: {:?}",
                    translated.rule
                );
            };
            assert_eq!(*endpoint, expected_endpoint);
            translated = relation.as_ref();
        }
        let ProofRule::IntegerMathOrderTranslation { relation, addend } = &translated.rule else {
            panic!(
                "the exact offset must use mathematical order translation: {:?}",
                translated.rule
            );
        };
        assert_eq!(
            addend.as_ref(),
            &IntegerMathTerm::literal(IntegerValue::Signed(-1))
        );
        let ProofRule::IntegerOrderSubstitution {
            relation: original,
            endpoint: 1,
            ..
        } = &relation.rule
        else {
            panic!(
                "the original upper order must retain its literal endpoint: {:?}",
                relation.rule
            );
        };
        assert_eq!(
            original.as_ref(),
            &node(
                Proposition::LessOrEqual(add(&index, &lit(1)), lit(3)),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(node(
                        assumptions[0].clone(),
                        ProofRule::Assumption { index: 0 },
                    )),
                },
            )
        );
        admit_proof(&context, &exact_goal, &assumptions, &[], &bound.proof);
    }
    let proof = prover.prove(&exact_goal).unwrap();
    admit_proof(&context, &exact_goal, &assumptions, &[], &proof);
    assert!(
        prover
            .prove(&Proposition::LessOrEqual(index.clone(), lit(1)))
            .is_err()
    );

    // `index + 2 <= limit` with `limit <= 10` yields `index <= 8`, and
    // `0 < count - 1` yields `2 <= count`.
    let chained = [
        Proposition::LessOrEqual(add(&index, &lit(2)), limit.clone()),
        Proposition::LessOrEqual(limit, lit(10)),
        Proposition::LessThan(lit(0), sub(&count, &lit(1))),
    ];
    let mut prover = Prover::new(&context, &chained, &[], &values, &mut activity);
    for goal in [
        Proposition::LessOrEqual(index.clone(), lit(8)),
        Proposition::LessOrEqual(lit(2), count.clone()),
    ] {
        let proof = prover.prove(&goal).unwrap();
        admit_proof(&context, &goal, &chained, &[], &proof);
    }
    assert!(
        prover
            .prove(&Proposition::LessOrEqual(index.clone(), lit(7)))
            .is_err()
    );
    assert!(
        prover
            .prove(&Proposition::LessOrEqual(lit(3), count))
            .is_err()
    );

    // Querying `index`'s upper bound first must not poison an SSA result `next = index + 1`.
    let ssa_assumptions = [Proposition::LessOrEqual(index.clone(), lit(5))];
    let ssa_axioms = [Proposition::Equal(next.clone(), add(&index, &lit(1)))];
    let mut prover = Prover::new(
        &context,
        &ssa_assumptions,
        &ssa_axioms,
        &values,
        &mut activity,
    );
    assert_eq!(
        prover.literal_bounds(index_id),
        (None, Some(IntegerValue::Unsigned(5)))
    );
    let next_goal = Proposition::LessOrEqual(next, lit(6));
    let proof = prover.prove(&next_goal).unwrap();
    admit_proof(&context, &next_goal, &ssa_assumptions, &ssa_axioms, &proof);
}

#[test]
fn numeric_conclusions_use_checked_implications_and_keep_their_premises() {
    let byte = unsigned_integer_type(8);
    let mut values = IdTable::default();
    let condition = values.push(parameter_row(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        0,
    ));
    let read = values.push(parameter_row(ScalarType::Integer(byte), 1));
    let context = proof_context(&values);
    let premise = Proposition::Equal(
        ScalarTerm::value(
            condition,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        ScalarTerm::Boolean(true),
    );
    let goal = Proposition::LessOrEqual(
        ScalarTerm::value(read, ScalarType::Integer(byte)),
        unsigned_literal(byte, 127),
    );
    let implication = implication_proposition(premise.clone(), goal.clone());
    let assumptions = [premise.clone(), implication.clone()];
    let mut activity = ProofSearchActivity::default();
    let (_, accepted) =
        prove_and_admit_with_activity(&context, &assumptions, &[], &values, &mut activity, &goal);
    assert_eq!(accepted.assumptions.len(), 2);
    let observed = ScalarTerm::value(read, ScalarType::Integer(byte));
    let literal = unsigned_literal(byte, 7);
    let equality = Proposition::Equal(observed.clone(), literal.clone());
    let reversed = [
        premise.clone(),
        implication_proposition(premise.clone(), Proposition::Equal(literal, observed)),
    ];
    let (_, accepted) =
        prove_and_admit_with_activity(&context, &reversed, &[], &values, &mut activity, &equality);
    assert_eq!(accepted.assumptions.len(), 2);

    for missing in [
        vec![premise],
        vec![implication],
        vec![implication_proposition(goal.clone(), goal.clone())],
    ] {
        assert_unproved_with_activity(&context, &missing, &[], &values, &mut activity, &goal);
    }
}

#[test]
fn irrelevant_subtraction_endpoints_do_not_start_sign_searches() {
    let integer = signed_integer_type(64);
    let scalar = ScalarType::Integer(integer);
    let (values, context, [subject, other]) = parameter_terms(scalar);
    let ScalarTerm::Value { id, .. } = subject else {
        unreachable!();
    };
    let three = signed_literal(integer, 3);
    let difference =
        ScalarTerm::exact_integer_subtract(integer, other.clone(), subject.clone()).unwrap();
    let assumptions = [Proposition::LessOrEqual(three, difference)];
    let mut activity = ProofSearchActivity::default();
    let bounds =
        Prover::new(&context, &assumptions, &[], &values, &mut activity).literal_bounds(id);
    assert_eq!(bounds, (None, None));
    assert_eq!(activity.sign_queries, 0, "the offset is not the minuend");

    let sum = ScalarTerm::exact_integer_add(integer, subject.clone(), other.clone()).unwrap();
    let difference = ScalarTerm::exact_integer_subtract(integer, subject.clone(), other).unwrap();
    let assumptions = [Proposition::LessOrEqual(sum, difference)];
    let mut activity = ProofSearchActivity::default();
    let steps = Prover::new(&context, &assumptions, &[], &values, &mut activity)
        .steps(&subject, &subject, false);
    assert!(
        steps.is_empty(),
        "an order step cannot return its starting value"
    );
    assert_eq!(
        activity.sign_queries, 0,
        "a self-step needs no offset proof"
    );
}

#[test]
fn unsigned_carrier_endpoint_uses_the_existing_checked_primitive() {
    let integer = unsigned_integer_type(64);
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let id = values.push(parameter_row(scalar, 0));
    let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
    let goal =
        Proposition::LessOrEqual(unsigned_literal(integer, 0), ScalarTerm::value(id, scalar));
    let mut activity = ProofSearchActivity::default();
    let proof = Prover::new(&context, &[], &[], &values, &mut activity)
        .prove(&goal)
        .unwrap();
    assert!(matches!(
        proof.rule,
        ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound)
    ));
    let accepted = admit_proof(&context, &goal, &[], &[], &proof);
    assert!(accepted.assumptions.is_empty());
    assert!(accepted.semantic_axioms.is_empty());

    let signed = signed_integer_type(64);
    let scalar = ScalarType::Integer(signed);
    let mut values = IdTable::default();
    let id = values.push(parameter_row(scalar, 0));
    let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
    let goal = Proposition::LessOrEqual(signed_literal(signed, 0), ScalarTerm::value(id, scalar));
    assert_unproved_with_activity(&context, &[], &[], &values, &mut activity, &goal);
}

#[test]
fn falsehood_implications_do_not_restart_the_same_contradiction_search() {
    let integer = unsigned_integer_type(64);
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let id = values.push(parameter_row(scalar, 0));
    let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
    let value = ScalarTerm::value(id, scalar);
    let literal = |n| unsigned_literal(integer, n);
    let premise = Proposition::LessOrEqual(value.clone(), literal(3));
    let excludes = implication_proposition(premise.clone(), Proposition::Falsehood);
    let mut activity = ProofSearchActivity::default();
    assert_unproved_with_activity(
        &context,
        std::slice::from_ref(&excludes),
        &[],
        &values,
        &mut activity,
        &Proposition::Falsehood,
    );
    assert_eq!(activity.contradiction_searches, 1);

    // A proved antecedent still eliminates its implication, with both actual
    // assumptions cited in the proof evidence.
    let assumptions = [excludes.clone(), premise];
    let (_, accepted) = prove_and_admit_with_activity(
        &context,
        &assumptions,
        &[],
        &values,
        &mut activity,
        &Proposition::Falsehood,
    );
    assert_eq!(accepted.assumptions.len(), 2);

    // The outer contradiction pass remains available when a different pair
    // of arithmetic assumptions contradicts. No antecedent proves itself.
    let assumptions = [
        excludes,
        Proposition::LessOrEqual(value.clone(), literal(5)),
        Proposition::LessOrEqual(literal(8), value),
    ];
    prove_and_admit_with_activity(
        &context,
        &assumptions,
        &[],
        &values,
        &mut activity,
        &Proposition::Falsehood,
    );
}

#[test]
fn contradictory_strict_orders_discharge_an_unrelated_goal_with_an_admitted_proof_evidence() {
    use semantic_vocabulary::IntegerValue;
    let mut activity = ProofSearchActivity::default();
    let signed = signed_integer_type(32);
    let scalar = ScalarType::Integer(signed);
    let mut values = IdTable::default();
    let [x, y, z] = [1, 2, 3].map(|raw| {
        let id = values.push(operation_row(scalar, raw));
        ScalarTerm::value(id, scalar)
    });
    let literal = |n: i128| {
        ScalarTerm::integer(
            signed,
            IntegerValue::for_sign(IntegerSign::Signed, n).unwrap(),
        )
        .unwrap()
    };
    let context = proof_context(&values);
    let goal = Proposition::LessOrEqual(z, literal(0));
    for (y_value, inconsistent) in [(-100, true), (10, false)] {
        let assumptions = [
            Proposition::LessThan(literal(0), x.clone()),
            Proposition::LessThan(x.clone(), y.clone()),
            Proposition::Equal(y.clone(), literal(y_value)),
        ];
        let result = Prover::new(&context, &assumptions, &[], &values, &mut activity).prove(&goal);
        assert_eq!(result.is_ok(), inconsistent);
        if let Ok(proof) = result {
            admit_proof(&context, &goal, &assumptions, &[], &proof);
        }
    }
}

#[test]
fn dense_order_arrivals_copy_only_the_bounds_the_proof_evidence_uses() {
    // The relations have quadratic size, but they all carry the same endpoint.
    // Replaying equal endpoints must not copy a growing proof evidence record per edge.
    for count in [4, 8, 16] {
        let integer = unsigned_integer_type(32);
        let scalar_type = ScalarType::Integer(integer);
        let mut values = IdTable::default();
        let inputs: Vec<_> = (0..count)
            .map(|position| {
                let id = values.push(parameter_row(scalar_type, position as u32));
                ScalarTerm::value(id, scalar_type)
            })
            .collect();
        let context = proof_context(&values);
        let limit = unsigned_literal(integer, 9);
        let goal = Proposition::LessOrEqual(inputs[count - 1].clone(), limit.clone());
        let mut assumptions = vec![Proposition::LessOrEqual(inputs[0].clone(), limit)];
        for (left, input) in inputs.iter().enumerate() {
            for (right, other) in inputs.iter().enumerate() {
                if left != right {
                    assumptions.push(Proposition::LessOrEqual(input.clone(), other.clone()));
                }
            }
        }
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        let proof = prover.prove(&goal).unwrap();
        let accepted = admit_proof(&context, &goal, &assumptions, &[], &proof);
        assert!(accepted.assumptions.iter().any(|used| used.index == 0));
        assert!(accepted.assumptions.iter().any(|used| used.index > 0));
        assert!(
            prover.activity.bound_proof_evidence_copies <= count,
            "{} copies for {count} subjects",
            prover.activity.bound_proof_evidence_copies,
        );

        // Without the literal arrival, all subjects can be 10. Keep this
        // semantic falsifier small; the growing cases above measure work.
        if count == 4 {
            assert_unproved(&context, &assumptions[1..], &[], &values, &goal);
        }
    }
}

#[test]
fn an_undecided_comparison_does_not_copy_its_endpoint_proofs() {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [left_id, right_id] =
        [0, 1].map(|position| values.push(parameter_row(scalar_type, position)));
    let left = ScalarTerm::value(left_id, scalar_type);
    let right = ScalarTerm::value(right_id, scalar_type);
    let limit = unsigned_literal(integer, 8);
    let assumptions = [
        Proposition::LessOrEqual(left.clone(), limit.clone()),
        Proposition::LessOrEqual(limit, right.clone()),
    ];
    let context = proof_context(&values);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);

    // Both values can be eight. The strict goal still settles both bounds,
    // which the next comparison can use without searching again.
    assert!(prover.compare(&left, &right, true).is_err());
    assert_eq!(prover.activity.bound_value_searches, 2);
    assert_eq!(prover.activity.bound_proof_evidence_copies, 0);

    let proof = prover.compare(&left, &right, false).unwrap();
    assert_eq!(prover.activity.bound_value_searches, 2);
    assert_eq!(prover.activity.bound_proof_evidence_copies, 2);
    let goal = Proposition::LessOrEqual(left, right);
    let accepted = admit_proof(&context, &goal, &assumptions, &[], &proof);
    assert_eq!(
        accepted
            .assumptions
            .iter()
            .map(|used| used.index)
            .collect::<Vec<_>>(),
        vec![0, 1],
    );
}

#[test]
fn discarded_compound_endpoints_keep_queries_without_copying_their_bound() {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [subject_id, limit_id, offset_id] =
        [0, 1, 2].map(|position| values.push(parameter_row(scalar_type, position)));
    let [subject, limit, offset] =
        [subject_id, limit_id, offset_id].map(|id| ScalarTerm::value(id, scalar_type));
    let context = proof_context(&values);
    let literal = |value| unsigned_literal(integer, value);
    let difference =
        ScalarTerm::exact_integer_subtract(integer, limit.clone(), offset.clone()).unwrap();
    let assumptions = [
        Proposition::LessOrEqual(subject.clone(), literal(5)),
        Proposition::LessOrEqual(limit.clone(), literal(9)),
        Proposition::LessOrEqual(literal(1), offset.clone()),
        Proposition::LessOrEqual(subject.clone(), difference),
    ];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    // Hold the offset's completed proof fixed. The measured query must still
    // prove its sign and settle the limit before discarding the weaker result.
    assert_eq!(
        prover.bound_literal(offset_id, Direction::Lower),
        Some(IntegerValue::Unsigned(1))
    );
    assert!(matches!(
        prover.bounds.as_ref().unwrap().get(limit_id).unwrap()[Direction::Upper.index()],
        Slot::Unknown
    ));
    let before_copies = prover.activity.bound_proof_evidence_copies;
    let before_signs = prover.activity.sign_queries;
    assert_eq!(
        prover.bound_literal(subject_id, Direction::Upper),
        Some(IntegerValue::Unsigned(5))
    );
    assert_eq!(prover.activity.sign_queries - before_signs, 1);
    assert!(matches!(
        &prover.bounds.as_ref().unwrap().get(limit_id).unwrap()[Direction::Upper.index()],
        Slot::Done(Some(bound)) if bound.literal.compact() == Some(IntegerValue::Unsigned(9))
    ));
    // The sign query may use the offset proof. Discarding the weaker bound
    // needs no additional copy of the limit proof.
    assert!(prover.activity.bound_proof_evidence_copies - before_copies <= 1);
    let goal = Proposition::LessOrEqual(subject.clone(), literal(5));
    let proof = prover.prove(&goal).unwrap();
    let accepted = admit_proof(&context, &goal, &assumptions, &[], &proof);
    assert_eq!(
        accepted
            .assumptions
            .iter()
            .map(|used| used.index)
            .collect::<Vec<_>>(),
        vec![0]
    );
    assert!(
        prover
            .prove(&Proposition::LessOrEqual(subject, literal(4)))
            .is_err()
    );
}

#[test]
fn selected_relation_bounds_keep_strict_steps_and_equality_direction() {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let inputs: Vec<_> = (0..2)
        .map(|position| {
            let id = values.push(parameter_row(scalar_type, position));
            ScalarTerm::value(id, scalar_type)
        })
        .collect();
    let (left, right) = (&inputs[0], &inputs[1]);
    let context = proof_context(&values);
    let literal = |n| unsigned_literal(integer, n);
    for direction in [Direction::Upper, Direction::Lower] {
        for relation in [
            Proposition::LessThan(left.clone(), right.clone()),
            Proposition::Equal(left.clone(), right.clone()),
            Proposition::Equal(right.clone(), left.clone()),
        ] {
            let strict = matches!(relation, Proposition::LessThan(..));
            let (subject, bounded) = match direction {
                Direction::Upper => (left, right),
                Direction::Lower => (right, left),
            };
            let endpoint = if strict {
                match direction {
                    Direction::Upper => 8,
                    Direction::Lower => 10,
                }
            } else {
                9
            };
            let assumptions = [relation, Prover::oriented(bounded, literal(9), direction)];
            let goal = Prover::oriented(subject, literal(endpoint), direction);
            let mut activity = ProofSearchActivity::default();
            let (_, accepted) = prove_and_admit_with_activity(
                &context,
                &assumptions,
                &[],
                &values,
                &mut activity,
                &goal,
            );
            assert!(accepted.assumptions.iter().any(|used| used.index == 0));
            assert!(accepted.assumptions.iter().any(|used| used.index == 1));
            let beyond = match direction {
                Direction::Upper => endpoint - 1,
                Direction::Lower => endpoint + 1,
            };
            let unproved = Prover::oriented(subject, literal(beyond), direction);
            assert_unproved_with_activity(
                &context,
                &assumptions,
                &[],
                &values,
                &mut activity,
                &unproved,
            );
        }
    }
}

/// A value-to-value order cannot finish `refute`'s existing closed-endpoint
/// chain. Refusing before the opposite search must copy no bound evidence.
#[test]
fn refutation_without_a_closed_endpoint_skips_bound_work() {
    let integer = unsigned_integer_type(32);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let inputs: Vec<_> = (0..2)
        .map(|position| {
            let id = values.push(parameter_row(scalar_type, position));
            ScalarTerm::value(id, scalar_type)
        })
        .collect();
    let context = proof_context(&values);
    let assumptions = [Proposition::LessOrEqual(
        inputs[0].clone(),
        inputs[1].clone(),
    )];
    let local = node(assumptions[0].clone(), ProofRule::Assumption { index: 0 });
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert!(
        prover
            .refute(&assumptions[0], |_, _| Some(local), &Proposition::Falsehood)
            .is_none()
    );
    let copied_for_refutation = prover.activity.bound_proof_evidence_copies;
    assert_eq!(
        prover.remaining_case_combinations,
        CASE_COMBINATION_BUDGET - 1
    );
    assert!(prover.prove(&Proposition::Falsehood).is_err());
    assert_eq!(copied_for_refutation, 0);
}

/// Skipping an unusable first order must retain the later literal-endpoint
/// contradiction and its real premises, in either orientation. Removing
/// either conflicting premise leaves a consistent context and must refuse.
#[test]
fn literal_endpoint_refutation_keeps_the_actual_conflicting_premises() {
    let integer = unsigned_integer_type(32);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let inputs: Vec<_> = (0..2)
        .map(|position| {
            let id = values.push(parameter_row(scalar_type, position));
            ScalarTerm::value(id, scalar_type)
        })
        .collect();
    let context = proof_context(&values);
    let literal = |n| unsigned_literal(integer, n);
    let upper = Proposition::LessOrEqual(inputs[0].clone(), literal(3));
    let lower = Proposition::LessOrEqual(literal(4), inputs[0].clone());
    for reversed in [false, true] {
        let mut assumptions = vec![Proposition::LessOrEqual(
            inputs[0].clone(),
            inputs[1].clone(),
        )];
        if reversed {
            assumptions.extend([lower.clone(), upper.clone()]);
        } else {
            assumptions.extend([upper.clone(), lower.clone()]);
        }
        let (_, accepted) = prove_and_admit(
            &context,
            &assumptions,
            &[],
            &values,
            &Proposition::Falsehood,
        );
        let mut cited: Vec<_> = accepted.assumptions.iter().map(|used| used.index).collect();
        cited.sort_unstable();
        assert_eq!(cited, [1, 2]);
        assert!(accepted.semantic_axioms.is_empty());
        for missing in [1, 2] {
            let mut remaining = assumptions.clone();
            remaining.remove(missing);
            assert_unproved(&context, &remaining, &[], &values, &Proposition::Falsehood);
        }
    }
}

#[test]
fn a_compound_direct_endpoint_tightens_a_raw_tie_by_its_strict_step() {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [subject_id, limit_id, offset_id] =
        [0, 1, 2].map(|position| values.push(parameter_row(scalar_type, position)));
    let [subject, limit, offset] =
        [subject_id, limit_id, offset_id].map(|id| ScalarTerm::value(id, scalar_type));
    let context = proof_context(&values);
    let literal = |value| unsigned_literal(integer, value);
    let difference =
        ScalarTerm::exact_integer_subtract(integer, limit.clone(), offset.clone()).unwrap();
    let assumptions = [
        Proposition::LessOrEqual(subject.clone(), literal(5)),
        Proposition::LessOrEqual(limit, literal(5)),
        Proposition::LessOrEqual(literal(1), offset),
        Proposition::LessOrEqual(subject.clone(), difference),
    ];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    // The raw limit ties the retained five. The positive offset makes the
    // final endpoint four, so filtering before that strict step loses proof.
    assert_eq!(
        prover.bound_literal(subject_id, Direction::Upper),
        Some(IntegerValue::Unsigned(4)),
    );
    let goal = Proposition::LessOrEqual(subject.clone(), literal(4));
    let proof = prover.prove(&goal).unwrap();
    let accepted = admit_proof(&context, &goal, &assumptions, &[], &proof);
    for required in [1, 2, 3] {
        assert!(
            accepted
                .assumptions
                .iter()
                .any(|used| used.index == required)
        );
    }
    assert!(
        prover
            .prove(&Proposition::LessOrEqual(subject, literal(3)))
            .is_err()
    );
}

#[test]
fn discarded_compound_orders_preserve_queries_without_materializing_facts() {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [subject_id, limit_id, offset_id] =
        [0, 1, 2].map(|position| values.push(parameter_row(scalar_type, position)));
    let [subject, limit, offset] =
        [subject_id, limit_id, offset_id].map(|id| ScalarTerm::value(id, scalar_type));
    let context = proof_context(&values);
    let literal = |n| unsigned_literal(integer, n);
    let difference =
        ScalarTerm::exact_integer_subtract(integer, limit.clone(), offset.clone()).unwrap();
    let assumptions = [
        Proposition::LessOrEqual(subject.clone(), literal(5)),
        Proposition::LessOrEqual(limit.clone(), literal(9)),
        Proposition::LessOrEqual(literal(1), offset),
        Proposition::LessOrEqual(subject.clone(), difference),
    ];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert_eq!(
        prover.bound_literal(offset_id, Direction::Lower),
        Some(IntegerValue::Unsigned(1))
    );
    let before_nodes = prover.activity.compound_order_fact_nodes;
    let before_signs = prover.activity.sign_queries;
    let before_copies = prover.activity.bound_proof_evidence_copies;
    assert_eq!(
        prover.bound_literal(subject_id, Direction::Upper),
        Some(IntegerValue::Unsigned(5))
    );
    assert_eq!(prover.activity.sign_queries - before_signs, 1);
    // The sign query may settle `0 < offset` from the fact `1 <= offset`
    // without copying the offset's bound proof evidence.
    assert!(prover.activity.bound_proof_evidence_copies - before_copies <= 1);
    assert!(
        matches!(&prover.bounds.as_ref().unwrap().get(limit_id).unwrap()[Direction::Upper.index()],
        Slot::Done(Some(bound)) if bound.literal.compact() == Some(IntegerValue::Unsigned(9)))
    );
    assert_eq!(prover.activity.compound_order_fact_nodes - before_nodes, 0);
    let goal = Proposition::LessOrEqual(subject.clone(), literal(5));
    let proof = prover.prove(&goal).unwrap();
    let accepted = admit_proof(&context, &goal, &assumptions, &[], &proof);
    assert_eq!(
        accepted
            .assumptions
            .iter()
            .map(|used| used.index)
            .collect::<Vec<_>>(),
        vec![0]
    );
    assert!(
        prover
            .prove(&Proposition::LessOrEqual(subject.clone(), literal(4)))
            .is_err()
    );

    // The same order owner must retain forward and reversed equality proofs,
    // and keep the exact offset rather than weakening it to a monotone bound.
    let sum = ScalarTerm::exact_integer_add(integer, subject.clone(), literal(1)).unwrap();
    for equality in [
        Proposition::Equal(sum.clone(), limit.clone()),
        Proposition::Equal(limit.clone(), sum),
    ] {
        for direction in [Direction::Upper, Direction::Lower] {
            let assumptions = [
                equality.clone(),
                Prover::oriented(&limit, literal(9), direction),
            ];
            let mut activity = ProofSearchActivity::default();
            let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
            let goal = Prover::oriented(&subject, literal(8), direction);
            let proof = prover.prove(&goal).unwrap();
            let accepted = admit_proof(&context, &goal, &assumptions, &[], &proof);
            for index in [0, 1] {
                assert!(accepted.assumptions.iter().any(|used| used.index == index));
            }
            // Which search finds the bound is not pinned: the proof evidence
            // must cite both premises, and the exact offset must survive.
            let beyond = match direction {
                Direction::Upper => 7,
                Direction::Lower => 9,
            };
            assert!(
                prover
                    .prove(&Prover::oriented(&subject, literal(beyond), direction))
                    .is_err()
            );
        }
    }
}

/// `x == top` under `1 <= x <= top` and `x != k` for every `k` below `top`:
/// each disequality is a cut whose low arm contradicts the previous one, so
/// the case tree has `top` leaves. Ten disequalities over an unrelated `y`
/// come first; they share no subject with the goal and are never split.
fn disequality_chain(
    top: u128,
) -> (
    PropositionContext,
    IdTable<ValueId, ValueRow>,
    Vec<Proposition>,
    Proposition,
) {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut parameter = |position| values.push(parameter_row(scalar_type, position));
    let (x, y) = (parameter(0), parameter(1));
    let literal = |n| unsigned_literal(integer, n);
    let x = ScalarTerm::value(x, scalar_type);
    let y = ScalarTerm::value(y, scalar_type);
    let unequal = |subject: &ScalarTerm, k| {
        Proposition::Disjunction(vec![
            Proposition::LessThan(subject.clone(), literal(k)),
            Proposition::LessThan(literal(k), subject.clone()),
        ])
    };
    let mut assumptions: Vec<_> = (1..=10).map(|k| unequal(&y, k)).collect();
    assumptions.push(Proposition::LessOrEqual(literal(1), x.clone()));
    assumptions.push(Proposition::LessOrEqual(x.clone(), literal(top)));
    assumptions.extend((1..top).map(|k| unequal(&x, k)));
    let context = proof_context(&values);
    let goal = Proposition::Equal(x, literal(top));
    (context, values, assumptions, goal)
}

// `wiki/spec/proofs/contracts.md`, "Case splits": "for up to 64 arm
// combinations per obligation", over the disjunctions "whose atoms share a
// subject with the goal". The old search charged each visited alternative,
// including those of unrelated and failed cuts, and gave up long before.
#[test]
fn sixty_four_goal_relevant_combinations_prove_beside_unrelated_disjunctions() {
    let (context, values, assumptions, goal) = disequality_chain(64);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    assert_eq!(prover.remaining_case_combinations, 0);
    assert!(!prover.case_combinations_exhausted);
    assert_eq!(prover.activity.disjunction_materializations, 63);
    admit_proof(&context, &goal, &assumptions, &[], &proof);
}

#[test]
fn a_sixty_fifth_combination_is_reported_as_exhausted_search() {
    let (context, values, assumptions, goal) = disequality_chain(65);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert_eq!(
        prover.prove(&goal).unwrap_err(),
        "the bounded disjunction search was exhausted"
    );
    assert!(prover.case_combinations_exhausted);
    // The failed tree gave its combinations back.
    assert_eq!(
        prover.remaining_case_combinations,
        CASE_COMBINATION_BUDGET - 1
    );
}

#[test]
fn an_endpoint_counterexample_must_satisfy_all_correlated_choices() {
    let integer_type = unsigned_integer_type(8);
    let scalar = ScalarType::Integer(integer_type);
    let mut values = IdTable::default();
    let id = values.push(parameter_row(scalar, 0));
    let tag = values.push(parameter_row(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        1,
    ));
    let context = proof_context(&values);
    let x = ScalarTerm::value(id, scalar);
    let b = |v| {
        Proposition::Equal(
            ScalarTerm::value(
                tag,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(v),
        )
    };
    let lit = |n| unsigned_literal(integer_type, n);
    let eq = |n| Proposition::Equal(x.clone(), lit(n));
    let upper = |n| Proposition::LessOrEqual(x.clone(), lit(n));
    let lower = |n| Proposition::LessOrEqual(lit(n), x.clone());
    let tagged = |a, z| {
        Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![b(true), a]),
            Proposition::Conjunction(vec![b(false), z]),
        ])
    };
    let u = |n| Some(IntegerValue::Unsigned(n));
    for (assumptions, required, expected) in [
        (
            vec![b(true), tagged(upper(1), upper(9))],
            upper(1),
            (None, u(1)),
        ),
        (
            vec![
                Proposition::Disjunction(vec![eq(1), eq(9)]),
                Proposition::Disjunction(vec![eq(2), eq(9)]),
            ],
            lower(9),
            (u(9), u(9)),
        ),
        (
            vec![tagged(upper(1), upper(9)), tagged(upper(9), upper(1))],
            upper(1),
            (None, u(1)),
        ),
        (
            vec![tagged(lower(8), lower(0)), b(true)],
            lower(8),
            (u(8), None),
        ),
    ] {
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        let found = prover.literal_bounds(id);
        let proved = prover.prove(&required).ok().is_some_and(|proof| {
            proof_admission::accept_proof_evidence(&context, &required, &assumptions, &[], &proof)
                .is_ok()
        });
        assert_eq!(found, expected, "{assumptions:?}");
        assert!(proved, "{required:?}");
    }
}

#[test]
fn equal_strides_prove_the_cross_product_only_with_both_footprints() {
    let integer_type = unsigned_integer_type(64);
    let values = parameter_values(ScalarType::Integer(integer_type), 0..6);
    let context = proof_context(&values);
    let scalar =
        |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(integer_type));
    let term = |id| IntegerMathTerm::embed(scalar(id)).unwrap();
    let mul = |left, right| IntegerMathTerm::Multiply(Box::new(left), Box::new(right));
    let footprint = |bytes, count, stride| {
        Proposition::IntegerMathEqual(term(bytes), mul(term(count), term(stride)))
    };
    let goal = Proposition::IntegerMathEqual(mul(term(1), term(4)), mul(term(3), term(2)));
    // Bytes/count of the first and second run, followed by two independent strides.
    let left = footprint(1, 2, 5);
    let singleton = Proposition::Equal(scalar(4), unsigned_literal(integer_type, 1));
    let cases = [
        (vec![left.clone(), footprint(3, 4, 5)], true),
        (
            vec![
                left.clone(),
                singleton.clone(),
                Proposition::Equal(scalar(3), scalar(5)),
            ],
            true,
        ),
        (vec![left.clone(), footprint(3, 4, 6)], false),
        (vec![left, singleton], false),
    ];
    for (facts, valid) in cases {
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &facts, &[], &values, &mut activity);
        let result = prover.prove(&goal);
        assert_eq!(result.is_ok(), valid, "{facts:?}: {result:?}");
        if let Ok(proof) = result {
            proof_admission::verify_bounded_proof_evidence(
                &context,
                &goal,
                &facts,
                &[],
                &proof,
                &mut mathematical_kernel::Budget::default(),
            )
            .unwrap();
        }
    }
}

#[test]
fn equal_through_equations_cites_only_reachable_first_wins_equalities() {
    let integer_type = unsigned_integer_type(64);
    let values = parameter_values(ScalarType::Integer(integer_type), 0..8);
    let context = proof_context(&values);
    let scalar =
        |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(integer_type));
    let term = |id| IntegerMathTerm::embed(scalar(id)).unwrap();
    let add = |left, right| IntegerMathTerm::Add(Box::new(left), Box::new(right));
    let lit = |value| unsigned_literal(integer_type, value);
    let assumptions = [
        Proposition::IntegerMathEqual(term(1), add(term(3), term(4))),
        Proposition::IntegerMathEqual(term(2), add(term(3), term(5))),
        Proposition::Equal(scalar(5), scalar(4)),
        // Unrelated definitions and a duplicate later definition for `v5`.
        Proposition::Equal(scalar(6), lit(10)),
        Proposition::Equal(scalar(7), lit(20)),
        Proposition::Equal(scalar(8), lit(30)),
        Proposition::Equal(scalar(5), scalar(4)),
    ];
    let goal = Proposition::Equal(scalar(1), scalar(2));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.equal_through_equations(&goal).unwrap();
    let accepted = admit_proof(&context, &goal, &assumptions, &[], &proof);
    let used: Vec<usize> = accepted.assumptions.iter().map(|used| used.index).collect();
    assert_eq!(used, vec![0, 1, 2]);
}

#[test]
fn branch_refutation_offsets_assumption_index_for_restated_math_bound() {
    let integer_type = unsigned_integer_type(64);
    let values = parameter_values(ScalarType::Integer(integer_type), 0..3);
    let context = proof_context(&values);
    let scalar =
        |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(integer_type));
    let term = |id| IntegerMathTerm::embed(scalar(id)).unwrap();
    let add = |left, right| IntegerMathTerm::Add(Box::new(left), Box::new(right));
    let lit = |value| unsigned_literal(integer_type, value);
    let m_lit = |value| IntegerMathTerm::embed(lit(value)).unwrap();
    // `v1 == v2 + v3` with `v2 <= 10` and `v3 <= 15` lets mathematical bounds
    // prove `v1 <= 25` via `restate_integer_relation`. When `branch` refutes
    // the impossible `25 < v1` arm of the disjunction, the restated
    // `ImplicationIntroduction` must account for the arm's assumption slot.
    let assumptions = [
        Proposition::IntegerMathEqual(term(1), add(term(2), term(3))),
        Proposition::IntegerMathLessOrEqual(term(2), m_lit(10)),
        Proposition::IntegerMathLessOrEqual(term(3), m_lit(15)),
        Proposition::Disjunction(vec![
            Proposition::LessOrEqual(scalar(1), lit(20)),
            Proposition::LessThan(lit(25), scalar(1)),
        ]),
    ];
    let goal = Proposition::LessOrEqual(scalar(1), lit(20));
    prove_and_admit(&context, &assumptions, &[], &values, &goal);
}

#[test]
fn unit_disjunction_pre_refutation_offsets_assumption_index_for_restated_order() {
    let integer_type = signed_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let (values, context) = parameter_fixture(scalar_type, 2);
    let scalar = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar_type);
    let term = |id| IntegerMathTerm::embed(scalar(id)).unwrap();
    let lit = |value: i64| {
        ScalarTerm::integer(integer_type, IntegerValue::Signed(i128::from(value))).unwrap()
    };
    let m_lit = |value: i64| IntegerMathTerm::embed(lit(value)).unwrap();

    // Scalar `v1 <= -1` refutes the mathematical arm `-1 < v1` via
    // `restate_integer_relation`. Because `unit_disjunction_refutations`
    // reuses the resulting `Falsehood` proof directly as a
    // `DisjunctionElimination` branch, it must bump `scoped_depth` so the
    // restated `ImplicationIntroduction` binds past the branch assumption slot.
    let assumptions = [
        Proposition::LessOrEqual(scalar(1), lit(-1)),
        Proposition::Disjunction(vec![
            Proposition::IntegerMathLessThan(m_lit(-1), term(1)),
            Proposition::LessOrEqual(lit(1), scalar(2)),
        ]),
        Proposition::Disjunction(vec![
            Proposition::Equal(scalar(2), lit(0)),
            Proposition::Equal(scalar(2), lit(1)),
        ]),
    ];
    let goal = Proposition::LessOrEqual(lit(1), scalar(2));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    admit_proof(&context, &goal, &assumptions, &[], &proof);
    assert!(prover.unit_disjunction_state.contains(&1));
}

/// Zeroed `[u8; N] in Utf8` storage owes the UTF-8 rules over all-zero bytes,
/// so each multi-byte case becomes a closed implication such as
/// `224 == 0 => 160 <= 0 && 0 <= 191`. Its premise is false, so the
/// conclusion follows by contradiction, and the kernel must accept every step
/// the prover takes to it (sort_visualizer, run_length_encode and
/// substring_search declare such storage).
#[test]
fn zeroed_utf8_byte_cases_follow_from_their_impossible_premises() {
    let integer_type = unsigned_integer_type(8);
    let values = IdTable::<ValueId, ValueRow>::default();
    let context = PropositionContext::default();
    let byte = |value| unsigned_literal(integer_type, value);
    let within = |low, high| {
        Proposition::Conjunction(vec![
            Proposition::LessOrEqual(byte(low), byte(0)),
            Proposition::LessOrEqual(byte(0), byte(high)),
        ])
    };
    let case = |lead, conclusion| {
        implication_proposition(Proposition::Equal(byte(lead), byte(0)), conclusion)
    };
    let continuation = |premise, conclusion| implication_proposition(premise, conclusion);
    let goal = Proposition::Conjunction(vec![
        Proposition::Disjunction(vec![
            Proposition::LessOrEqual(byte(0), byte(191)),
            within(194, 244),
        ]),
        case(224, Proposition::Falsehood),
        case(224, within(160, 191)),
        case(237, within(128, 159)),
        case(240, within(144, 191)),
        case(244, within(128, 143)),
        continuation(within(128, 191), within(194, 244)),
        continuation(
            within(128, 191),
            Proposition::Disjunction(vec![within(194, 244), within(224, 244)]),
        ),
        continuation(within(194, 223), within(128, 191)),
        continuation(within(240, 244), Proposition::Falsehood),
    ]);
    prove_and_admit(&context, &[], &[], &values, &goal);
}

#[test]
fn deep_saturating_contract_equality_chain_proves_on_two_mib_stack() {
    // A 250-step chain of non-axiom `v_{k+1} == v_k +| 1` contract equalities
    // (as produced by `Saturating` operator calls) must neither recurse forward
    // from `v_0` through non-extractable compound open sides nor overflow an
    // ordinary 2 MiB worker stack when proving the bound on `v_250`.
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let depth: u32 = 250;
            let integer_type = signed_integer_type(32);
            let scalar_type = ScalarType::Integer(integer_type);
            let values = parameter_values(scalar_type, 0..=depth + 1);
            let context = proof_context(&values);
            let vid = |index: u32| ValueId::new(u64::from(index) + 1).unwrap();
            let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
            let lit = |value: i128| signed_literal(integer_type, value);
            let one_term = scalar(depth + 1);
            let mut assumptions = Vec::with_capacity(depth as usize + 3);
            assumptions.push(Proposition::Equal(one_term.clone(), lit(1)));
            assumptions.push(Proposition::LessOrEqual(lit(0), scalar(0)));
            assumptions.push(Proposition::LessOrEqual(scalar(0), lit(10)));
            for step in 0..depth {
                let sum = ScalarTerm::saturating_integer_add(
                    integer_type,
                    scalar(step),
                    one_term.clone(),
                )
                .unwrap();
                assumptions.push(Proposition::Equal(scalar(step + 1), sum));
            }
            let mut activity = ProofSearchActivity::default();
            let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
            assert_eq!(
                prover.bound_literal(vid(0), Direction::Upper),
                Some(IntegerValue::Signed(10))
            );
            assert_eq!(
                prover.activity.bound_value_searches, 1,
                "querying v_0 must not chase non-extractable saturating equalities into v_1..v_250"
            );
            let goal = Proposition::LessOrEqual(scalar(depth), lit(i128::from(depth) + 10));
            let proof = prover.prove(&goal).unwrap();
            admit_proof(&context, &goal, &assumptions, &[], &proof);
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn deep_nested_cast_chain_prewarms_on_two_mib_stack() {
    // A 120-step chain of `v_{k+1} == IntegerExactCast(WrappingIntegerAdd(v_k, 1))`
    // nests each dependency inside a compound operand of `IntegerExactCast` and
    // exercises `landed_expression_bound` (which queries both `Lower` and `Upper`
    // bounds). `prewarm_deep_bounds` must discover all nested `ValueId`
    // dependencies in both directions so settling `v_120` never overflows a
    // 2 MiB thread stack.
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let depth: u32 = 120;
            let integer_type = unsigned_integer_type(64);
            let scalar_type = ScalarType::Integer(integer_type);
            let values = parameter_values(scalar_type, 0..=depth);
            let context = proof_context(&values);
            let vid = |index: u32| ValueId::new(u64::from(index) + 1).unwrap();
            let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
            let lit = |value: u128| unsigned_literal(integer_type, value);
            let mut assumptions = Vec::with_capacity(depth as usize + 1);
            assumptions.push(Proposition::Equal(scalar(0), lit(0)));
            for step in 0..depth {
                let sum =
                    ScalarTerm::wrapping_integer_add(integer_type, scalar(step), lit(1)).unwrap();
                let cast = ScalarTerm::integer_exact_cast(integer_type, integer_type, sum).unwrap();
                assumptions.push(Proposition::Equal(scalar(step + 1), cast));
            }
            let mut activity = ProofSearchActivity::default();
            let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
            assert_eq!(
                prover.bound_literal(vid(depth), Direction::Upper),
                Some(IntegerValue::Unsigned(u128::from(depth)))
            );
            assert_eq!(
                prover.bound_literal(vid(depth), Direction::Lower),
                Some(IntegerValue::Unsigned(u128::from(depth)))
            );
        })
        .unwrap();
    handle.join().unwrap();
}

/// `result == input & mask` or `result == input | mask`, with `input` in
/// `low..=high` and `mask` fixed either by the literal in the result equation
/// or by the premise `mask == literal`.
fn bitwise_prefix_goal(
    sign: IntegerSign,
    and: bool,
    mask_is_premise: bool,
    (low, high, mask): (i128, i128, i128),
    goal: impl Fn(ScalarTerm, &dyn Fn(i128) -> ScalarTerm) -> Proposition,
) -> Option<bool> {
    let integer = IntegerType::new(sign, 64).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut add_value = |origin| values.push(value_row(scalar_type, origin));
    let input = add_value(ValueOrigin::MachineParameter { position: 0 });
    let mask_value = add_value(ValueOrigin::MachineParameter { position: 1 });
    let result = add_value(ValueOrigin::Operation(OperationId::new(1).unwrap()));
    let term = |id| ScalarTerm::value(id, scalar_type);
    let literal =
        |n: i128| ScalarTerm::integer(integer, IntegerValue::for_sign(sign, n).unwrap()).unwrap();
    let mut assumptions = vec![
        Proposition::LessOrEqual(literal(low), term(input)),
        Proposition::LessOrEqual(term(input), literal(high)),
    ];
    let sibling = if mask_is_premise {
        assumptions.push(Proposition::Equal(term(mask_value), literal(mask)));
        term(mask_value)
    } else {
        literal(mask)
    };
    let (left, right) = (Box::new(term(input)), Box::new(sibling));
    let operation = if and {
        ScalarTerm::IntegerBitwiseAnd {
            scalar_type: integer,
            left,
            right,
        }
    } else {
        ScalarTerm::IntegerBitwiseOr {
            scalar_type: integer,
            left,
            right,
        }
    };
    let axioms = [Proposition::Equal(term(result), operation)];
    let context = proof_context(&values);
    let goal = goal(term(result), &literal);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
    // `None` when unproved or refused by the kernel; otherwise whether the
    // proof evidence used the within-prefix form.
    let proof = prover.prove(&goal).ok()?;
    let accepted =
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
            .ok()?;
    Some(
        accepted
            .rules
            .contains(&proof_admission::AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix),
    )
}

#[test]
fn a_mask_or_an_or_with_a_literal_takes_both_bounds_of_its_operand() {
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        for mask_is_premise in [false, true] {
            let lower = |bound: i128| {
                move |result: ScalarTerm, literal: &dyn Fn(i128) -> ScalarTerm| {
                    Proposition::LessOrEqual(literal(bound), result)
                }
            };
            let upper = |bound: i128| {
                move |result: ScalarTerm, literal: &dyn Fn(i128) -> ScalarTerm| {
                    Proposition::LessOrEqual(result, literal(bound))
                }
            };
            let case = format!("{sign:?}, mask from a premise: {mask_is_premise}");
            // `112..=127 & 63` is `48..=63`; the one-endpoint step says `0`.
            let and = (112, 127, 63);
            assert_eq!(
                bitwise_prefix_goal(sign, true, mask_is_premise, and, lower(40)),
                Some(true),
                "{case}"
            );
            assert_eq!(
                bitwise_prefix_goal(sign, true, mask_is_premise, and, lower(48)),
                Some(true),
                "{case}"
            );
            assert_eq!(
                bitwise_prefix_goal(sign, true, mask_is_premise, and, lower(49)),
                None,
                "{case}"
            );
            // The twin: `64..=127 & 63` reaches zero.
            assert_eq!(
                bitwise_prefix_goal(sign, true, mask_is_premise, (64, 127, 63), lower(40)),
                None,
                "{case}"
            );
            // `16..=31 | 32` is `48..=63`.
            let or = (16, 31, 32);
            assert_eq!(
                bitwise_prefix_goal(sign, false, mask_is_premise, or, lower(48)),
                Some(true),
                "{case}"
            );
            assert!(
                bitwise_prefix_goal(sign, false, mask_is_premise, or, upper(63)).is_some(),
                "{case}"
            );
            assert_eq!(
                bitwise_prefix_goal(sign, false, mask_is_premise, or, upper(62)),
                None,
                "{case}"
            );
            // The twin: `0..=31 | 32` starts at 32.
            assert_eq!(
                bitwise_prefix_goal(sign, false, mask_is_premise, (0, 31, 32), lower(40)),
                None,
                "{case}"
            );
        }
    }
}

#[test]
fn open_self_containing_sum_image_fails_without_exhausting_steps() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    // 1: base, 2: addend, 3: sum (= base + addend), 4: outer_limit, 5: guard_limit
    let values = parameter_values(scalar_type, 0..5);
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit = |value: u64| {
        ScalarTerm::integer(integer_type, IntegerValue::Unsigned(u128::from(value))).unwrap()
    };
    let exact_sum = ScalarTerm::exact_integer_add(integer_type, scalar(1), scalar(2)).unwrap();

    let base_assumptions = vec![
        Proposition::Equal(scalar(3), exact_sum),
        Proposition::LessOrEqual(scalar(2), lit(16)),
        Proposition::LessOrEqual(scalar(1), scalar(3)),
    ];
    let context = proof_context(&values);
    let goal = Proposition::LessOrEqual(scalar(3), scalar(4));

    // Negative twin: `sum == base + addend` with `base <= sum` and `addend <= 16`
    // must not expand `sum <= Embed(sum) + 16` indefinitely into step exhaustion.
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &base_assumptions, &[], &values, &mut activity);
    assert!(prover.prove(&goal).is_err());
    assert!(
        !prover.steps_exhausted(),
        "unprovable self-containing sum image should terminate cleanly without step exhaustion"
    );

    // Positive twin: when `sum <= guard_limit` and `guard_limit <= outer_limit`
    // hold alongside the open relation, the goal proves and passes admission.
    let mut positive_assumptions = base_assumptions;
    positive_assumptions.push(Proposition::LessOrEqual(scalar(3), scalar(5)));
    positive_assumptions.push(Proposition::LessOrEqual(scalar(5), scalar(4)));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &positive_assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    assert!(!prover.steps_exhausted());
    admit_proof(&context, &goal, &positive_assumptions, &[], &proof);
}

#[test]
fn mutual_open_sum_cycle_terminates_cleanly_at_landing_limit() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    // 1: x, 2: y, 3: step_one (= 1), 4: x_plus (= y + 1), 5: y_plus (= x + 1), 6: limit
    let values = parameter_values(scalar_type, 0..6);
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit = |value: u64| {
        ScalarTerm::integer(integer_type, IntegerValue::Unsigned(u128::from(value))).unwrap()
    };

    let x_eq = ScalarTerm::exact_integer_add(integer_type, scalar(2), lit(1)).unwrap();
    let y_eq = ScalarTerm::exact_integer_add(integer_type, scalar(1), lit(1)).unwrap();
    let mut assumptions = vec![
        Proposition::Equal(scalar(4), x_eq),
        Proposition::Equal(scalar(5), y_eq),
        Proposition::LessOrEqual(scalar(1), scalar(4)),
        Proposition::LessOrEqual(scalar(2), scalar(5)),
        Proposition::LessOrEqual(scalar(3), lit(10)),
        Proposition::LessOrEqual(lit(10), scalar(6)),
    ];
    let context = proof_context(&values);

    let unprovable = Proposition::LessOrEqual(scalar(1), scalar(6));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert!(prover.prove(&unprovable).is_err());
    assert!(
        !prover.steps_exhausted(),
        "mutual open cycle must hit landing depth limit without burning the step budget"
    );

    // An independent provable goal afterward must still succeed.
    let provable = Proposition::LessOrEqual(scalar(3), scalar(6));
    let proof = prover.prove(&provable).unwrap();
    admit_proof(&context, &provable, &assumptions, &[], &proof);

    // Even when `x <= limit` becomes provable under a branch/different prover with `x <= 5`,
    // clean failure caching on truncated searches must not reject a direct fact.
    assumptions.push(Proposition::LessOrEqual(scalar(1), scalar(3)));
    prove_and_admit(&context, &assumptions, &[], &values, &unprovable);
}

#[test]
fn nested_interior_sum_edges_do_not_recurse_reentrantly() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let mut values = IdTable::default();
    let mut next_param = |position: u32| {
        let id = values.push(parameter_row(scalar_type, position));
        ScalarTerm::value(id, scalar_type)
    };
    let mut pos = 0u32;
    let mut vars = || {
        let v = next_param(pos);
        pos += 1;
        v
    };
    // Build a 6-stage chain of symbolic offset rooms `end_i - start_i` paired with
    // exact sums `sum_i = start_i + offset_i`, where `end_i` is a symbolic value so
    // `interior_sum_edges` is eligible at every stage.
    let mut starts = Vec::new();
    let mut ends = Vec::new();
    let mut counts = Vec::new();
    let mut offsets = Vec::new();
    let mut sums = Vec::new();
    for _ in 0..6 {
        starts.push(vars());
        ends.push(vars());
        counts.push(vars());
        offsets.push(vars());
        sums.push(vars());
    }
    let unrelated = vars();

    let mut assumptions = Vec::new();
    for end_index in 0..6 {
        let gap = ScalarTerm::exact_integer_subtract(
            integer_type,
            ends[end_index].clone(),
            starts[end_index].clone(),
        )
        .unwrap();
        let sum = ScalarTerm::exact_integer_add(
            integer_type,
            starts[end_index].clone(),
            offsets[end_index].clone(),
        )
        .unwrap();
        assumptions.push(Proposition::LessOrEqual(
            starts[end_index].clone(),
            ends[end_index].clone(),
        ));
        assumptions.push(Proposition::LessOrEqual(counts[end_index].clone(), gap));
        assumptions.push(Proposition::LessOrEqual(
            offsets[end_index].clone(),
            counts[end_index].clone(),
        ));
        assumptions.push(Proposition::Equal(sums[end_index].clone(), sum));
        if end_index + 1 < 6 {
            assumptions.push(Proposition::LessOrEqual(
                ends[end_index].clone(),
                sums[end_index + 1].clone(),
            ));
        }
    }
    let context = proof_context(&values);

    // Unprovable goal over the chained offset-room sums must fail quickly without
    // exhausting the step budget or recursing exponentially through `interior_sum_edges`.
    let unprovable = Proposition::LessThan(sums[0].clone(), unrelated);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert!(prover.prove(&unprovable).is_err());
    assert!(
        !prover.steps_exhausted(),
        "nested interior_sum_edges must not exhaust the step budget"
    );
    let spent = PROOF_STEP_BUDGET - prover.remaining_steps;
    assert!(
        spent < 4_000,
        "expected bounded search under interior_sum_search guard, spent {spent} steps"
    );

    // Positive check: a single-step strict interior sum `offset_0 < count_0 <= end_0 - start_0`
    // still proves `sum_0 < end_0` and chains to `sum_0 < sums[1]`.
    assumptions.push(Proposition::LessThan(offsets[0].clone(), counts[0].clone()));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let provable = Proposition::LessThan(sums[0].clone(), sums[1].clone());
    let proof = prover.prove(&provable).unwrap();
    admit_proof(&context, &provable, &assumptions, &[], &proof);
}

#[test]
fn unanimous_disjunction_arm_bounds_discharge_sum_without_splitting() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    // 1: x, 2: y, 3: base (24 | 54 | 84), 4: delta (0 | 62),
    // 5: x_low (x & 1), 6: scaled_x (40 * x_low), 7: base_plus (base + scaled_x),
    // 8: value (base_plus + delta), 9: y_low (y & 1), 10: scaled_value (4 * value),
    // 11: sample (scaled_value + y_low), 12..=13: irrelevant flag / aux
    let mut rows: Vec<(ValueId, ValueRow)> = (0..11u32)
        .map(|position| {
            (
                ValueId::new(u64::from(position) + 1).unwrap(),
                parameter_row(scalar_type, position),
            )
        })
        .collect();
    rows.push((
        ValueId::new(12).unwrap(),
        parameter_row(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            11,
        ),
    ));
    let values = IdTable::from_rows(rows).unwrap();
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit = |value: u64| {
        ScalarTerm::integer(integer_type, IntegerValue::Unsigned(u128::from(value))).unwrap()
    };
    let flag = ScalarTerm::value(
        vid(12),
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );

    let x_low_expression = ScalarTerm::IntegerBitwiseAnd {
        scalar_type: integer_type,
        left: Box::new(scalar(1)),
        right: Box::new(lit(1)),
    };
    let y_low_expression = ScalarTerm::IntegerBitwiseAnd {
        scalar_type: integer_type,
        left: Box::new(scalar(2)),
        right: Box::new(lit(1)),
    };
    let base_disjunction = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(scalar(3), lit(84)),
            Proposition::Disjunction(vec![
                Proposition::LessThan(scalar(1), lit(10)),
                Proposition::LessOrEqual(lit(10), scalar(1)),
            ]),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(scalar(3), lit(54)),
        ]),
        Proposition::Equal(scalar(3), lit(24)),
    ]);
    let delta_disjunction = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(scalar(4), lit(62)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(scalar(4), lit(0)),
            Proposition::Disjunction(vec![
                Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
                Proposition::Equal(flag, ScalarTerm::Boolean(true)),
            ]),
        ]),
    ]);
    let assumptions = vec![
        base_disjunction,
        delta_disjunction,
        Proposition::Equal(scalar(5), x_low_expression),
        Proposition::Equal(
            scalar(6),
            ScalarTerm::exact_integer_multiply(integer_type, lit(40), scalar(5)).unwrap(),
        ),
        Proposition::Equal(
            scalar(7),
            ScalarTerm::exact_integer_add(integer_type, scalar(3), scalar(6)).unwrap(),
        ),
        Proposition::Equal(
            scalar(8),
            ScalarTerm::exact_integer_add(integer_type, scalar(7), scalar(4)).unwrap(),
        ),
        Proposition::Equal(scalar(9), y_low_expression),
        Proposition::Equal(
            scalar(10),
            ScalarTerm::exact_integer_multiply(integer_type, lit(4), scalar(8)).unwrap(),
        ),
        Proposition::Equal(
            scalar(11),
            ScalarTerm::exact_integer_add(integer_type, scalar(10), scalar(9)).unwrap(),
        ),
    ];
    let context = proof_context(&values);

    // Positive twin: 4 * (84 + 40*1 + 62) + 1 = 745, proved with zero disjunction splits.
    let valid_goal = Proposition::LessOrEqual(scalar(11), lit(745));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&valid_goal).unwrap();
    assert_eq!(prover.activity.disjunction_materializations, 0);
    admit_proof(&context, &valid_goal, &assumptions, &[], &proof);

    // Negative twin: 744 is 1 below the worst-case arm sum and must be rejected.
    let too_tight = Proposition::LessOrEqual(scalar(11), lit(744));
    assert_unproved(&context, &assumptions, &[], &values, &too_tight);
}

#[test]
fn disjunction_arm_bounds_compose_with_other_disjunctions() {
    let integer = signed_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let value_id = |position| ValueId::new(u64::from(position) + 1).unwrap();
    let values = IdTable::from_rows(
        (0..3).map(|position| (value_id(position), parameter_row(scalar_type, position))),
    )
    .unwrap();
    let context = proof_context(&values);
    let value = |position| ScalarTerm::value(value_id(position), scalar_type);
    let literal = |number| signed_literal(integer, number);
    let alternatives = |subject, first, second| {
        Proposition::Disjunction(vec![
            Proposition::Equal(first, value(subject)),
            Proposition::Equal(value(subject), second),
        ])
    };
    let assumptions = [
        alternatives(0, literal(10), literal(18)),
        alternatives(1, literal(-8), literal(14)),
        alternatives(2, value(0), value(1)),
    ];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    for (direction, goal) in [
        (
            Direction::Lower,
            Proposition::LessOrEqual(literal(-8), value(2)),
        ),
        (
            Direction::Upper,
            Proposition::LessOrEqual(value(2), literal(18)),
        ),
    ] {
        let bound = prover.bound(value_id(2), direction).unwrap();
        assert_eq!(bound.proof.conclusion, goal);
        admit_proof(&context, &goal, &assumptions, &[], &bound.proof);
    }

    let too_tight = Proposition::LessOrEqual(value(2), literal(17));
    assert!(prover.prove(&too_tight).is_err());
}

#[test]
fn linear_equations_preserve_weighted_decimal_budget() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let (values, context) = parameter_fixture(scalar_type, 4);
    let term = |id| {
        IntegerMathTerm::embed(ScalarTerm::value(ValueId::new(id).unwrap(), scalar_type)).unwrap()
    };
    let lit = |n| {
        IntegerMathTerm::IntegerLiteral(
            semantic_vocabulary::IntegerMathLiteral::new(false, n).unwrap(),
        )
    };
    let add = |left, right| IntegerMathTerm::Add(Box::new(left), Box::new(right));
    let budget = |rest, count| {
        add(
            term(rest),
            IntegerMathTerm::Multiply(Box::new(term(count)), Box::new(lit(100))),
        )
    };
    let goal = Proposition::IntegerMathLessOrEqual(budget(3, 4), lit(999));
    // Subtracting 100 pays for one more hundred. Subtracting 99 overshoots at (999, 0).
    for (decrement, valid) in [(100, true), (99, false)] {
        let assumptions = [
            Proposition::IntegerMathEqual(
                term(3),
                IntegerMathTerm::Subtract(Box::new(term(1)), Box::new(lit(decrement))),
            ),
            Proposition::IntegerMathEqual(term(4), add(term(2), lit(1))),
            Proposition::IntegerMathLessOrEqual(budget(1, 2), lit(999)),
        ];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        let result = prover.prove(&goal);
        assert_eq!(result.is_ok(), valid, "decrement {decrement}: {result:?}");
        if let Ok(proof) = result {
            admit_proof(&context, &goal, &assumptions, &[], &proof);
        }
    }
}

#[test]
fn linear_order_proves_multi_stride_sum_and_subtract_headroom() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    // 1: stride, 2: len, 3: length, 4..=9: s2..=s7, 10: end2 (s2 + len), 11: end7 (s7 + len)
    let values = parameter_values(scalar_type, 0..11);
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit = |value: u64| {
        ScalarTerm::integer(integer_type, IntegerValue::Unsigned(u128::from(value))).unwrap()
    };

    let s2_def = ScalarTerm::exact_integer_add(integer_type, scalar(1), scalar(1)).unwrap();
    let s3_def = ScalarTerm::exact_integer_add(integer_type, scalar(4), scalar(1)).unwrap();
    let s4_def = ScalarTerm::exact_integer_add(integer_type, scalar(5), scalar(1)).unwrap();
    let s5_def = ScalarTerm::exact_integer_add(integer_type, scalar(6), scalar(1)).unwrap();
    let s6_def = ScalarTerm::exact_integer_add(integer_type, scalar(7), scalar(1)).unwrap();
    let s7_def = ScalarTerm::exact_integer_add(integer_type, scalar(8), scalar(1)).unwrap();
    let end2_def = ScalarTerm::exact_integer_add(integer_type, scalar(4), scalar(2)).unwrap();
    let end7_def = ScalarTerm::exact_integer_add(integer_type, scalar(9), scalar(2)).unwrap();
    let seven_stride_plus_len = ScalarTerm::exact_integer_add(
        integer_type,
        ScalarTerm::exact_integer_multiply(integer_type, lit(7), scalar(1)).unwrap(),
        scalar(2),
    )
    .unwrap();

    let base_defs = vec![
        Proposition::Equal(scalar(4), s2_def.clone()),
        Proposition::Equal(scalar(5), s3_def),
        Proposition::Equal(scalar(6), s4_def),
        Proposition::Equal(scalar(7), s5_def),
        Proposition::Equal(scalar(8), s6_def),
        Proposition::Equal(scalar(9), s7_def),
        Proposition::Equal(scalar(10), end2_def),
        Proposition::Equal(scalar(11), end7_def),
    ];
    let context = proof_context(&values);

    // Positive twin 1: `7 * stride + len <= length` proves both `s2 + len <= length`
    // and `s7 + len <= length`.
    let mut req_assumptions = base_defs.clone();
    req_assumptions.push(Proposition::LessOrEqual(seven_stride_plus_len, scalar(3)));
    let goal2 = Proposition::LessOrEqual(scalar(10), scalar(3));
    let goal7 = Proposition::LessOrEqual(scalar(11), scalar(3));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &req_assumptions, &[], &values, &mut activity);
    let proof2 = prover.prove(&goal2).unwrap();
    let proof7 = prover.prove(&goal7).unwrap();
    admit_proof(&context, &goal2, &req_assumptions, &[], &proof2);
    admit_proof(&context, &goal7, &req_assumptions, &[], &proof7);

    // Negative twin 1: `6 * stride + len <= length` does NOT prove `s7 + len <= length`.
    let six_stride_plus_len = ScalarTerm::exact_integer_add(
        integer_type,
        ScalarTerm::exact_integer_multiply(integer_type, lit(6), scalar(1)).unwrap(),
        scalar(2),
    )
    .unwrap();
    let mut short_req = base_defs.clone();
    short_req.push(Proposition::LessOrEqual(six_stride_plus_len, scalar(3)));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &short_req, &[], &values, &mut activity);
    assert!(prover.prove(&goal7).is_err());

    // Positive twin 2: explicit subtraction headroom `(stride + stride) <= length - len`
    // proves `s2 + len <= length` without splitting.
    let mut guard_assumptions = base_defs.clone();
    guard_assumptions.push(Proposition::LessOrEqual(
        s2_def,
        ScalarTerm::exact_integer_subtract(integer_type, scalar(3), scalar(2)).unwrap(),
    ));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &guard_assumptions, &[], &values, &mut activity);
    let proof_guard = prover.prove(&goal2).unwrap();
    admit_proof(&context, &goal2, &guard_assumptions, &[], &proof_guard);

    // Negative twin 2: `stride <= length - len` only covers `s1`, not `s2`.
    let mut short_guard = base_defs;
    short_guard.push(Proposition::LessOrEqual(
        scalar(1),
        ScalarTerm::exact_integer_subtract(integer_type, scalar(3), scalar(2)).unwrap(),
    ));
    assert_unproved(&context, &short_guard, &[], &values, &goal2);
}

#[test]
fn signed_multi_stride_requires_nonnegative_stride_proof() {
    let integer_type = signed_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    // 1: stride (i64, possibly negative), 2: len, 3: length, 4: s2 (= stride + stride), 5: s2 + len
    let values = parameter_values(scalar_type, 0..5);
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit = |value: i128| signed_literal(integer_type, value);
    let five_stride_plus_len = ScalarTerm::exact_integer_add(
        integer_type,
        ScalarTerm::exact_integer_multiply(integer_type, lit(5), scalar(1)).unwrap(),
        scalar(2),
    )
    .unwrap();
    let assumptions = vec![
        Proposition::Equal(
            scalar(4),
            ScalarTerm::exact_integer_add(integer_type, scalar(1), scalar(1)).unwrap(),
        ),
        Proposition::Equal(
            scalar(5),
            ScalarTerm::exact_integer_add(integer_type, scalar(4), scalar(2)).unwrap(),
        ),
        Proposition::LessOrEqual(five_stride_plus_len, scalar(3)),
    ];
    let context = proof_context(&values);
    let goal = Proposition::LessOrEqual(scalar(5), scalar(3));

    // Negative twin: without `0 <= stride`, `5 * (-1) + len < 2 * (-1) + len`.
    assert_unproved(&context, &assumptions, &[], &values, &goal);

    // Positive twin: once `0 <= stride` is known, `s2 + len <= 5 * stride + len <= length`.
    let mut positive = assumptions;
    positive.push(Proposition::LessOrEqual(lit(0), scalar(1)));
    prove_and_admit(&context, &positive, &[], &values, &goal);
}

// A fixed-array UTF-8 obligation expands to several implications per byte
// whose antecedents (`0xC2 <= b && b <= 0xDF`, `b == 0xE0`, etc.) contradict
// `b <= 0x7F` (`AsciiOnly`). Refuting those antecedents in place avoids
// cloning every fact per implication in `prove_under`, while a byte whose
// bound still admits the antecedent must remain refused.
#[test]
fn vacuous_implication_premises_refute_in_place_without_exhausting_steps() {
    let byte = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(byte);
    let count = 31u32;
    let extra = 40u32;
    let values = parameter_values(scalar_type, 0..(count + extra));
    let context = proof_context(&values);
    let term =
        |index: u32| ScalarTerm::value(ValueId::new(u64::from(index) + 1).unwrap(), scalar_type);
    let lit =
        |value: u8| ScalarTerm::integer(byte, IntegerValue::Unsigned(u128::from(value))).unwrap();

    let mut assumptions = Vec::new();
    for i in 0..count {
        assumptions.push(Proposition::LessOrEqual(term(i), lit(0x7F)));
    }
    for i in count..(count + extra) {
        assumptions.push(Proposition::LessOrEqual(term(i), lit(200)));
    }

    let mut rules = Vec::new();
    for i in 0..count {
        let b = term(i);
        for (low, high) in [(0xC2, 0xDF), (0xE0, 0xEF), (0xF0, 0xF4), (0x80, 0xBF)] {
            rules.push(implication_proposition(
                Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(lit(low), b.clone()),
                    Proposition::LessOrEqual(b.clone(), lit(high)),
                ]),
                Proposition::Falsehood,
            ));
        }
        for exact in [0xE0, 0xED, 0xF0, 0xF4] {
            rules.push(implication_proposition(
                Proposition::Equal(b.clone(), lit(exact)),
                Proposition::Falsehood,
            ));
        }
    }
    let goal = Proposition::Conjunction(rules);

    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    assert!(!prover.steps_exhausted());
    assert_eq!(activity.started, 1);
    admit_proof(&context, &goal, &assumptions, &[], &proof);

    // Negative twin: relaxing byte 0 to `<= 0xE0` leaves `b0 == 0xE0` possible.
    let mut negative = assumptions;
    negative[0] = Proposition::LessOrEqual(term(0), lit(0xE0));
    assert_unproved(&context, &negative, &[], &values, &goal);
}

/// Unit-propagatable disjunctions (including an unsigned `stride < 0 || 0 < stride`
/// disequality connected through an equality) collapse linearly before the prover
/// branches on undecided disjunctions that appear earlier in `facts`.
#[test]
fn unit_disjunctions_propagate_before_exponential_branching() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    // 0: stride, 1: storage_len, 2: merged_base, 3: expected_base, 4..16: distractors
    let total = 16u32;
    let (values, context) = parameter_fixture(scalar_type, total);
    let term =
        |index: u32| ScalarTerm::value(ValueId::new(u64::from(index) + 1).unwrap(), scalar_type);
    let lit = |value: u64| {
        ScalarTerm::integer(integer_type, IntegerValue::Unsigned(u128::from(value))).unwrap()
    };

    let stride = term(0);
    let storage_len = term(1);
    let merged_base = term(2);
    let expected_base = term(3);

    let mut assumptions = Vec::new();
    // Twelve undecided branching disjunctions sharing `merged_base` appear first.
    // Splitting them before unit-propagating `stride` and `storage_len` would
    // hit the case-combination / step budget.
    for i in 4..total {
        assumptions.push(Proposition::Disjunction(vec![
            Proposition::Equal(term(i), lit(0)),
            Proposition::Equal(merged_base.clone(), term(i)),
        ]));
    }
    // Unsigned `stride != 0` as `stride < 0 || 0 < stride`, tied to `storage_len`.
    assumptions.push(Proposition::LessOrEqual(lit(0), stride.clone()));
    assumptions.push(Proposition::Equal(storage_len.clone(), stride.clone()));
    assumptions.push(Proposition::Disjunction(vec![
        Proposition::LessThan(stride.clone(), lit(0)),
        Proposition::LessThan(lit(0), stride.clone()),
    ]));
    assumptions.push(Proposition::Disjunction(vec![
        Proposition::Equal(storage_len.clone(), lit(0)),
        Proposition::Equal(merged_base.clone(), expected_base.clone()),
    ]));

    let goal = Proposition::Equal(merged_base.clone(), expected_base.clone());
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    assert!(!prover.steps_exhausted());
    admit_proof(&context, &goal, &assumptions, &[], &proof);

    // Negative twin: without `stride != 0`, `storage_len == 0` stays possible
    // and `merged_base == expected_base` must not be proved.
    let mut negative = assumptions;
    negative.remove(negative.len() - 2);
    assert_unproved(&context, &negative, &[], &values, &goal);
}

#[test]
fn repeated_refutation_checks_preserve_scoped_bounds_and_unit_disjunction_state() {
    let integer_type = signed_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let (values, context) = parameter_fixture(scalar_type, 4);
    let term =
        |index: u32| ScalarTerm::value(ValueId::new(u64::from(index) + 1).unwrap(), scalar_type);
    let lit = |value: i64| {
        ScalarTerm::integer(integer_type, IntegerValue::Signed(i128::from(value))).unwrap()
    };

    let x = term(0);
    let y = term(1);
    let z = term(2);
    let w = term(3);

    // `x >= 10` (from a disjunction bound) and `y == x` force `scoped_bounds`
    // at depth 1 to carry a nested `DisjunctionElimination` binder when
    // refuting `y <= 5` and `y <= 4` in sequence on the same prover.
    let assumptions = vec![
        Proposition::Disjunction(vec![
            Proposition::LessOrEqual(lit(10), x.clone()),
            Proposition::LessOrEqual(lit(20), x.clone()),
        ]),
        Proposition::Equal(y.clone(), x.clone()),
        Proposition::Disjunction(vec![
            Proposition::LessOrEqual(y.clone(), lit(5)),
            Proposition::LessOrEqual(lit(1), z.clone()),
        ]),
        Proposition::Disjunction(vec![
            Proposition::Equal(w.clone(), lit(0)),
            Proposition::Equal(w.clone(), lit(1)),
        ]),
    ];

    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);

    let first = implication_proposition(
        Proposition::LessOrEqual(y.clone(), lit(5)),
        Proposition::LessOrEqual(lit(99), z.clone()),
    );
    let proof1 = prover.prove(&first).unwrap();
    admit_proof(&context, &first, &assumptions, &[], &proof1);
    assert!(!prover.scoped_bounds.is_empty());

    let second = implication_proposition(
        Proposition::LessOrEqual(y.clone(), lit(4)),
        Proposition::LessOrEqual(lit(77), z.clone()),
    );
    let proof2 = prover.prove(&second).unwrap();
    admit_proof(&context, &second, &assumptions, &[], &proof2);

    let unit_goal = Proposition::LessOrEqual(lit(1), z.clone());
    let proof3 = prover.prove(&unit_goal).unwrap();
    admit_proof(&context, &unit_goal, &assumptions, &[], &proof3);
    assert!(prover.unit_disjunction_state.contains(&1));

    // Negative twin: a satisfiable premise (`y <= 15`) must not refute, and
    // an open order failure must not be reported as structurally false.
    let open_fail = Proposition::LessOrEqual(lit(2), z.clone());
    assert_ne!(
        prover.prove(&open_fail).unwrap_err(),
        "the instantiated fact is structurally false"
    );

    // Structurally false top-level conjunction still reports exact falsehood.
    let false_conj = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(lit(1), z.clone()),
        Proposition::LessOrEqual(lit(1), lit(0)),
    ]);
    assert_ne!(
        prover.prove_with_diagnosis(&false_conj, false).unwrap_err(),
        "the instantiated fact is structurally false"
    );
    assert_eq!(
        prover.prove(&false_conj).unwrap_err(),
        "the instantiated fact is structurally false"
    );
}

#[test]
fn interior_sum_edges_memoize_without_exhausting_step_budget() {
    let u64_ty = unsigned_integer_type(64);
    let u64_scalar = ScalarType::Integer(u64_ty);
    let mut values = IdTable::default();
    let mut next_param = |position: u32| {
        let id = values.push(parameter_row(u64_scalar, position));
        ScalarTerm::value(id, u64_scalar)
    };
    let source_length = next_param(0);
    let block_start = next_param(1);
    let block_end = next_param(2);
    let cap_ok = next_param(3);
    let cap_too_large = next_param(4);
    let end_pos = next_param(5);
    let raw_len = next_param(6);
    let gap = next_param(7);
    let bool_terms: Vec<_> = (0..8u32)
        .map(|i| {
            let id = values.push(parameter_row(
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                8 + i,
            ));
            ScalarTerm::value(
                id,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            )
        })
        .collect();

    let context = proof_context(&values);
    let lit = |value: u64| {
        ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(u128::from(value))).unwrap()
    };

    let build_problem = |cap_term: &ScalarTerm, cap_val: u64| {
        let sum = ScalarTerm::exact_integer_add(u64_ty, block_start.clone(), lit(cap_val)).unwrap();
        let diff_gap =
            ScalarTerm::exact_integer_subtract(u64_ty, block_end.clone(), block_start.clone())
                .unwrap();
        let diff_raw =
            ScalarTerm::exact_integer_subtract(u64_ty, end_pos.clone(), block_start.clone())
                .unwrap();
        let axioms = vec![
            Proposition::Equal(gap.clone(), diff_gap),
            Proposition::Equal(cap_term.clone(), sum),
            Proposition::Equal(raw_len.clone(), diff_raw),
        ];
        let mut assumptions = vec![
            Proposition::LessOrEqual(block_start.clone(), block_end.clone()),
            Proposition::LessOrEqual(block_end.clone(), source_length.clone()),
            Proposition::LessOrEqual(source_length.clone(), lit(1_073_741_824)),
            Proposition::Disjunction(vec![
                Proposition::Conjunction(vec![
                    Proposition::LessThan(lit(65_535), gap.clone()),
                    Proposition::LessOrEqual(block_start.clone(), end_pos.clone()),
                    Proposition::LessOrEqual(end_pos.clone(), cap_term.clone()),
                ]),
                Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(gap.clone(), lit(65_535)),
                    Proposition::LessOrEqual(block_start.clone(), end_pos.clone()),
                    Proposition::Equal(end_pos.clone(), block_end.clone()),
                ]),
            ]),
        ];
        // Include extra non-unit boolean disjunctions to mirror join facts in scope.
        for bool_term in &bool_terms {
            assumptions.push(Proposition::Disjunction(vec![
                Proposition::Equal(bool_term.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(bool_term.clone(), ScalarTerm::Boolean(false)),
            ]));
        }
        (assumptions, axioms)
    };

    let goal = Proposition::LessOrEqual(raw_len.clone(), lit(65_535));
    let (positive, pos_axioms) = build_problem(&cap_ok, 65_535);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &positive, &pos_axioms, &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    assert!(!prover.steps_exhausted());
    admit_proof(&context, &goal, &positive, &pos_axioms, &proof);

    // Negative twin: clamping at 65_536 instead of 65_535 must be refused cleanly
    // without exhausting the proof search step budget.
    let (negative, neg_axioms) = build_problem(&cap_too_large, 65_536);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &negative, &neg_axioms, &values, &mut activity);
    assert!(prover.prove(&goal).is_err());
    assert!(!prover.steps_exhausted());
}

#[test]
fn proved_constant_u64_resolves_pinned_and_linear_constants_and_skips_ranges() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let (values, context) = parameter_fixture(scalar_type, 4);
    let v0 = ValueId::new(1).unwrap();
    let v1 = ValueId::new(2).unwrap();
    let v2 = ValueId::new(3).unwrap();
    let v3 = ValueId::new(4).unwrap();
    let t0 = ScalarTerm::value(v0, scalar_type);
    let t1 = ScalarTerm::value(v1, scalar_type);
    let t2 = ScalarTerm::value(v2, scalar_type);
    let t3 = ScalarTerm::value(v3, scalar_type);
    let lit = |value: u128| unsigned_literal(integer_type, value);
    let m1 = IntegerMathTerm::embed(t1.clone()).unwrap();
    let m3 = IntegerMathTerm::embed(t3.clone()).unwrap();
    let m_lit = |value: u128| {
        IntegerMathTerm::IntegerLiteral(
            semantic_vocabulary::IntegerMathLiteral::from_integer_value(IntegerValue::Unsigned(
                value,
            )),
        )
    };
    let assumptions = vec![
        // v0 is pinned to 70 (beyond the old 64-slot linear probe cap) by tight bounds.
        Proposition::LessOrEqual(lit(70), t0.clone()),
        Proposition::LessOrEqual(t0.clone(), lit(70)),
        // v1 is pinned to 7 only via an integer linear combination:
        // v1 + v3 == 12 and (v1 + v1) + v3 == 19.
        Proposition::IntegerMathEqual(
            IntegerMathTerm::Add(Box::new(m1.clone()), Box::new(m3.clone())),
            m_lit(12),
        ),
        Proposition::IntegerMathEqual(
            IntegerMathTerm::Add(
                Box::new(IntegerMathTerm::Add(Box::new(m1.clone()), Box::new(m1))),
                Box::new(m3),
            ),
            m_lit(19),
        ),
        // v2 is an unpinned range [0, 63] and must return None without probing.
        Proposition::LessOrEqual(t2.clone(), lit(63)),
    ];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert_eq!(prover.proved_constant_u64(v0, 128), Some(70));
    assert_eq!(prover.proved_constant_u64(v0, 64), None);
    assert_eq!(prover.proved_constant_u64(v1, 64), Some(7));
    assert_eq!(prover.proved_constant_u64(v2, 64), None);
    assert!(!prover.steps_exhausted());
}

#[test]
fn unit_disjunction_refutation_offsets_nested_binder_assumption_index() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let (values, context) = parameter_fixture(scalar_type, 2);
    let x = ScalarTerm::value(ValueId::new(1).unwrap(), scalar_type);
    let z = ScalarTerm::value(ValueId::new(2).unwrap(), scalar_type);
    let lit = |value: u64| {
        ScalarTerm::integer(integer_type, IntegerValue::Unsigned(u128::from(value))).unwrap()
    };

    // `unit_disjunction_refutations` refutes the `63 < x` arm of the second
    // disjunction by proving `x <= 63` from the first disjunction via an inner
    // `DisjunctionElimination`. Reusing that `Falsehood` proof directly as a
    // `DisjunctionElimination` branch requires bumping `scoped_depth` so the
    // inner branch assumptions index past `63 < x`.
    let positive = vec![
        Proposition::Disjunction(vec![
            Proposition::LessOrEqual(x.clone(), lit(10)),
            Proposition::LessOrEqual(x.clone(), lit(63)),
        ]),
        Proposition::Disjunction(vec![
            Proposition::LessThan(lit(63), x.clone()),
            Proposition::LessOrEqual(lit(1), z.clone()),
        ]),
    ];
    let goal = Proposition::LessOrEqual(lit(1), z.clone());
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &positive, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    admit_proof(&context, &goal, &positive, &[], &proof);

    // Negative twin: relaxing the upper arm to `x <= 64` leaves `63 < x`
    // satisfiable (`x == 64`), so `1 <= z` must be refused.
    let negative = vec![
        Proposition::Disjunction(vec![
            Proposition::LessOrEqual(x.clone(), lit(10)),
            Proposition::LessOrEqual(x, lit(64)),
        ]),
        Proposition::Disjunction(vec![
            Proposition::LessThan(
                lit(63),
                ScalarTerm::value(ValueId::new(1).unwrap(), scalar_type),
            ),
            Proposition::LessOrEqual(lit(1), z),
        ]),
    ];
    assert_unproved(&context, &negative, &[], &values, &goal);
}

#[test]
fn integer_leaves_require_exact_evidence_before_search() {
    let integer = signed_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut parameter = |position| values.push(parameter_row(scalar_type, position));
    let first = parameter(0);
    let second = parameter(1);
    let context =
        PropositionContext::from_value_types([(first, scalar_type), (second, scalar_type)])
            .unwrap();
    let value = ScalarTerm::value(first, scalar_type);
    let other = ScalarTerm::value(second, scalar_type);
    let literal = |number| signed_literal(integer, number);
    let math = |value| IntegerMathTerm::MathValue {
        source_type: integer,
        value,
    };
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &[], &[], &values, &mut activity);
    for goal in [
        Proposition::LessOrEqual(literal(-128), value.clone()),
        Proposition::LessOrEqual(value.clone(), literal(127)),
        Proposition::LessOrEqual(value.clone(), value.clone()),
        Proposition::Equal(value.clone(), value.clone()),
        Proposition::IntegerMathEqual(math(first), math(first)),
        Proposition::LessThan(literal(-1), literal(0)),
        Proposition::LessOrEqual(literal(0), literal(0)),
        Proposition::Equal(literal(-1), literal(-1)),
    ] {
        let proof = prover.prove(&goal).unwrap();
        admit_proof(&context, &goal, &[], &[], &proof);
        assert_eq!(prover.active_goals.capacity(), 0, "{goal:?}");
        assert!(prover.order_graph.get().is_none());
    }
    for goal in [
        Proposition::LessOrEqual(literal(-127), value.clone()),
        Proposition::LessOrEqual(value.clone(), literal(126)),
        Proposition::LessThan(value.clone(), value.clone()),
        Proposition::Equal(value, other),
        Proposition::IntegerMathEqual(math(first), math(second)),
        Proposition::LessThan(literal(0), literal(0)),
        Proposition::LessOrEqual(literal(0), literal(-1)),
        Proposition::Equal(literal(-1), literal(0)),
    ] {
        assert!(prover.direct_leaf_proof(&goal).is_none());
        assert!(prover.prove(&goal).is_err(), "{goal:?}");
    }
}

#[test]
fn direct_bound_extraction_on_exact_subtract_avoids_nested_case_splits() {
    let integer = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let flag_id = values.push(parameter_row(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        0,
    ));
    let mut param = |position| values.push(parameter_row(scalar_type, position));
    let upper_id = param(1);
    let lower_id = param(2);
    let diff_id = values.push(operation_row(scalar_type, 1));
    let context = PropositionContext::from_value_types([
        (
            flag_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (upper_id, scalar_type),
        (lower_id, scalar_type),
        (diff_id, scalar_type),
    ])
    .unwrap();
    let flag = ScalarTerm::value(
        flag_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let upper = ScalarTerm::value(upper_id, scalar_type);
    let lower = ScalarTerm::value(lower_id, scalar_type);
    let diff = ScalarTerm::value(diff_id, scalar_type);
    let lit = |value| unsigned_literal(integer, value);
    let subtract_axiom = Proposition::Equal(
        diff.clone(),
        ScalarTerm::ExactIntegerSubtract {
            scalar_type: integer,
            left: Box::new(upper.clone()),
            right: Box::new(lower.clone()),
        },
    );
    let positive_split = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::LessThan(lower.clone(), upper.clone()),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
            Proposition::LessThan(lower.clone(), upper.clone()),
        ]),
    ]);
    let negative_split = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::LessThan(lower.clone(), upper.clone()),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag, ScalarTerm::Boolean(false)),
            Proposition::Equal(lower, upper),
        ]),
    ]);
    let axioms = [subtract_axiom];
    let goal = Proposition::LessThan(lit(0), diff);

    // Positive twin: `bound_literal` stays direct (no nested case splits), while
    // outer `prove(0 < diff)` still splits the disjunction and proves the goal.
    let positive_assumptions = [positive_split];
    let mut positive_activity = ProofSearchActivity::default();
    let mut positive = Prover::new(
        &context,
        &positive_assumptions,
        &axioms,
        &values,
        &mut positive_activity,
    );
    let budget_before = positive.remaining_case_combinations;
    let _ = positive.bound_literal(diff_id, Direction::Lower);
    assert_eq!(positive.remaining_case_combinations, budget_before);
    assert_eq!(positive.activity.disjunction_materializations, 0);
    let proof = positive.prove(&goal).unwrap();
    admit_proof(&context, &goal, &positive_assumptions, &axioms, &proof);

    // Negative twin: arm 2 allows `lower == upper`, so `0 < diff` must be refused.
    let negative_assumptions = [negative_split];
    assert_unproved(&context, &negative_assumptions, &axioms, &values, &goal);
}

#[test]
fn guided_boolean_choice_with_ruled_out_branch_literal_finds_open_model() {
    let mut values = IdTable::default();
    let mut bool_param = |position| {
        values.push(parameter_row(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            position,
        ))
    };
    let case_a = bool_param(0);
    let case_b = bool_param(1);
    let case_c = bool_param(2);
    let context = PropositionContext::from_value_types([
        (
            case_a,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            case_b,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            case_c,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ])
    .unwrap();
    let term = |id| {
        ScalarTerm::value(
            id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    };
    let is_true = |id| Proposition::Equal(term(id), ScalarTerm::Boolean(true));
    let is_false = |id| Proposition::Equal(term(id), ScalarTerm::Boolean(false));
    let choice = Proposition::Disjunction(vec![is_true(case_a), is_true(case_b), is_true(case_c)]);
    let mutex_ab = implication_proposition(is_true(case_a), is_false(case_b));
    let mutex_ac = implication_proposition(is_true(case_a), is_false(case_c));
    let mutex_bc = implication_proposition(is_true(case_b), is_false(case_c));

    // Open twin: `case_a == false` rules out one variant, leaving `case_b` and
    // `case_c` satisfiable; guided search finds a model and `Falsehood` is refused.
    let open_assumptions = [
        choice.clone(),
        mutex_ab.clone(),
        mutex_ac.clone(),
        mutex_bc.clone(),
        is_false(case_a),
    ];
    let mut open_activity = ProofSearchActivity::default();
    let mut open_prover = Prover::new(
        &context,
        &open_assumptions,
        &[],
        &values,
        &mut open_activity,
    );
    assert!(open_prover.has_scalar_counterexample(&Proposition::Falsehood));
    assert!(open_prover.prove(&Proposition::Falsehood).is_err());

    // Closed twin: all three variants are false, so `Falsehood` must be proved.
    let closed_assumptions = [
        choice,
        mutex_ab,
        mutex_ac,
        mutex_bc,
        is_false(case_a),
        is_false(case_b),
        is_false(case_c),
    ];
    prove_and_admit(
        &context,
        &closed_assumptions,
        &[],
        &values,
        &Proposition::Falsehood,
    );
}

#[test]
fn matching_literal_definitions_close_a_later_arm_without_recursive_search() {
    let integer = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut operation = |index| {
        let id = values.push(operation_row(scalar_type, index));
        ScalarTerm::value(id, scalar_type)
    };
    let left = operation(1);
    let right = operation(2);
    let context = proof_context(&values);
    let literal = |number| unsigned_literal(integer, number);
    let goal = Proposition::Disjunction(vec![
        Proposition::Equal(left.clone(), literal(9)),
        Proposition::Conjunction(vec![
            Proposition::Equal(left.clone(), right.clone()),
            Proposition::Equal(left.clone(), left.clone()),
        ]),
    ]);
    let premises = |number| {
        [
            Proposition::Equal(left.clone(), literal(0)),
            Proposition::Equal(right.clone(), literal(number)),
        ]
    };
    let matching = premises(0);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &matching, &[], &values, &mut activity);
    prover.speculative_step_limit = Some(1);
    let proof = prover.prove(&goal).unwrap();
    admit_proof(&context, &goal, &matching, &[], &proof);

    // A distinct definition must still fail with the full search budget.
    let different = premises(1);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &different, &[], &values, &mut activity);
    assert!(prover.prove(&goal).is_err());
    assert!(!prover.steps_exhausted());
}

#[test]
fn fast_transport_exact_preserves_kernel_soundness_on_disjunctions_with_dead_arms() {
    let integer = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let flag_id = values.push(parameter_row(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        0,
    ));
    let input_id = values.push(parameter_row(scalar_type, 1));
    let alias_id = values.push(operation_row(scalar_type, 1));
    let context = PropositionContext::from_value_types([
        (
            flag_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (input_id, scalar_type),
        (alias_id, scalar_type),
    ])
    .unwrap();
    let flag = ScalarTerm::value(
        flag_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let input = ScalarTerm::value(input_id, scalar_type);
    let alias = ScalarTerm::value(alias_id, scalar_type);
    let lit = |value| unsigned_literal(integer, value);

    // Case 1: renamed carried disjunction transports directly to the exact premise.
    let carried = Proposition::Disjunction(vec![
        Proposition::Equal(input.clone(), lit(1)),
        Proposition::Equal(input.clone(), lit(2)),
    ]);
    let goal_carried = Proposition::Disjunction(vec![
        Proposition::Equal(alias.clone(), lit(1)),
        Proposition::Equal(alias.clone(), lit(2)),
    ]);
    let assumptions_carried = [carried, Proposition::Equal(alias.clone(), input.clone())];
    prove_and_admit(&context, &assumptions_carried, &[], &values, &goal_carried);

    // Case 2: a disjunction whose live arm holds (`flag == true`) while its dead
    // arm has a guarded exact subtraction must NOT transport to `Truth` (which
    // kernel `ValueEqualityTransport` rejects on unformed dead subterms); it
    // proves via `DisjunctionIntroduction` and passes kernel admission cleanly.
    let dead_sub_goal = Proposition::Disjunction(vec![
        Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(
                alias,
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type: integer,
                    left: Box::new(input),
                    right: Box::new(lit(1)),
                },
            ),
        ]),
    ]);
    let assumptions_live = [Proposition::Equal(flag, ScalarTerm::Boolean(true))];
    prove_and_admit(&context, &assumptions_live, &[], &values, &dead_sub_goal);
}

#[test]
fn unit_disjunction_refute_guard_and_min_integer_fast_paths_preserve_verdicts() {
    let integer = unsigned_integer_type(8);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let flag_id = values.push(parameter_row(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        0,
    ));
    let tag_id = values.push(parameter_row(scalar_type, 1));
    let result_id = values.push(parameter_row(scalar_type, 2));
    let context = PropositionContext::from_value_types([
        (
            flag_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (tag_id, scalar_type),
        (result_id, scalar_type),
    ])
    .unwrap();
    let flag = ScalarTerm::value(
        flag_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let tag = ScalarTerm::value(tag_id, scalar_type);
    let result = ScalarTerm::value(result_id, scalar_type);
    let lit = |value| unsigned_literal(integer, value);

    let guard_disj = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(result.clone(), lit(9)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
            Proposition::Equal(result.clone(), lit(4)),
        ]),
    ]);
    let tag_disj = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(tag.clone(), lit(0)),
            Proposition::Equal(result.clone(), lit(9)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(tag.clone(), lit(1)),
            Proposition::Equal(result.clone(), lit(4)),
        ]),
    ]);
    let goal = Proposition::Equal(result, lit(4));

    // Positive twin: `flag == false` (exact guard refutation) + `tag == 1` (refutes `tag == 0`).
    let positive_assumptions = [
        guard_disj.clone(),
        tag_disj.clone(),
        Proposition::Equal(flag, ScalarTerm::Boolean(false)),
        Proposition::Equal(tag.clone(), lit(1)),
    ];
    prove_and_admit(&context, &positive_assumptions, &[], &values, &goal);

    // Negative twin: `tag == 0` leaves `result == 4` unproved.
    let negative_assumptions = [guard_disj, tag_disj, Proposition::Equal(tag, lit(0))];
    assert_unproved(&context, &negative_assumptions, &[], &values, &goal);
}

#[test]
fn open_order_disjunction_unit_propagates_strict_order_from_le() {
    let integer = signed_integer_type(64);
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let x_id = values.push(parameter_row(scalar_type, 0));
    let y_id = values.push(parameter_row(scalar_type, 1));
    let context =
        PropositionContext::from_value_types([(x_id, scalar_type), (y_id, scalar_type)]).unwrap();
    let tx = ScalarTerm::value(x_id, scalar_type);
    let value_type = ScalarTerm::value(y_id, scalar_type);

    let assumptions = [
        Proposition::LessOrEqual(tx.clone(), value_type.clone()),
        Proposition::Disjunction(vec![
            Proposition::LessThan(tx.clone(), value_type.clone()),
            Proposition::LessThan(value_type.clone(), tx.clone()),
        ]),
    ];
    let goal = Proposition::LessThan(tx.clone(), value_type.clone());
    prove_and_admit(&context, &assumptions, &[], &values, &goal);

    let neg_assumptions = [Proposition::Disjunction(vec![
        Proposition::LessThan(tx.clone(), value_type.clone()),
        Proposition::LessThan(value_type, tx),
    ])];
    assert_unproved(&context, &neg_assumptions, &[], &values, &goal);
}

#[test]
fn batch_unit_propagation_unwraps_multiple_disjunctions_with_kernel_accepted_evidence() {
    let integer = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let tag_a = values.push(parameter_row(scalar_type, 0));
    let tag_b = values.push(parameter_row(scalar_type, 1));
    let tag_c = values.push(parameter_row(scalar_type, 2));
    let sum_id = values.push(parameter_row(scalar_type, 3));
    let context = PropositionContext::from_value_types([
        (tag_a, scalar_type),
        (tag_b, scalar_type),
        (tag_c, scalar_type),
        (sum_id, scalar_type),
    ])
    .unwrap();
    let va = ScalarTerm::value(tag_a, scalar_type);
    let vb = ScalarTerm::value(tag_b, scalar_type);
    let vc = ScalarTerm::value(tag_c, scalar_type);
    let vs = ScalarTerm::value(sum_id, scalar_type);
    let lit = |value| ScalarTerm::Integer {
        scalar_type: integer,
        value: IntegerValue::Unsigned(value),
    };
    let assumptions = [
        Proposition::Equal(va.clone(), lit(1)),
        Proposition::Equal(vb.clone(), lit(2)),
        Proposition::Equal(vc.clone(), lit(3)),
        Proposition::Disjunction(vec![
            Proposition::Equal(va.clone(), lit(0)),
            Proposition::LessOrEqual(lit(10), vs.clone()),
        ]),
        Proposition::Disjunction(vec![
            Proposition::Equal(vb.clone(), lit(0)),
            Proposition::LessOrEqual(vs.clone(), lit(20)),
        ]),
        Proposition::Disjunction(vec![
            Proposition::Equal(vc.clone(), lit(0)),
            Proposition::LessOrEqual(lit(15), vs.clone()),
        ]),
    ];
    let goal = Proposition::Conjunction(vec![
        Proposition::LessOrEqual(lit(15), vs.clone()),
        Proposition::LessOrEqual(vs.clone(), lit(20)),
    ]);
    prove_and_admit(&context, &assumptions, &[], &values, &goal);

    // Negative twin: dropping `tag_c == 3` leaves the third disjunction ambiguous.
    let mut neg_activity = ProofSearchActivity::default();
    let neg_assumptions = [
        assumptions[0].clone(),
        assumptions[1].clone(),
        assumptions[3].clone(),
        assumptions[4].clone(),
        assumptions[5].clone(),
    ];
    assert_unproved_with_activity(
        &context,
        &neg_assumptions,
        &[],
        &values,
        &mut neg_activity,
        &goal,
    );
}

#[test]
fn wide_disjunction_skips_explicitly_negated_arms_and_still_proves_live_arm() {
    let integer = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let tag_id = values.push(parameter_row(scalar_type, 0));
    let payload_id = values.push(parameter_row(scalar_type, 1));
    let context =
        PropositionContext::from_value_types([(tag_id, scalar_type), (payload_id, scalar_type)])
            .unwrap();
    let tag = ScalarTerm::value(tag_id, scalar_type);
    let payload = ScalarTerm::value(payload_id, scalar_type);
    let lit = |value| ScalarTerm::Integer {
        scalar_type: integer,
        value: IntegerValue::Unsigned(value),
    };
    let assumptions = [
        implication_proposition(
            Proposition::Equal(tag.clone(), lit(0)),
            Proposition::Falsehood,
        ),
        implication_proposition(
            Proposition::Equal(tag.clone(), lit(1)),
            Proposition::Falsehood,
        ),
        Proposition::Equal(tag.clone(), lit(2)),
        Proposition::LessOrEqual(payload.clone(), lit(42)),
    ];
    let goal = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(tag.clone(), lit(0)),
            Proposition::LessOrEqual(payload.clone(), lit(10)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(tag.clone(), lit(1)),
            Proposition::LessOrEqual(payload.clone(), lit(20)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(tag.clone(), lit(2)),
            Proposition::LessOrEqual(payload.clone(), lit(100)),
        ]),
    ]);
    prove_and_admit(&context, &assumptions, &[], &values, &goal);

    // Negative twin: when the live arm's payload bound fails, the disjunction is unprovable.
    let tighter_goal = Proposition::Disjunction(vec![
        Proposition::Conjunction(vec![
            Proposition::Equal(tag.clone(), lit(0)),
            Proposition::LessOrEqual(payload.clone(), lit(10)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(tag.clone(), lit(1)),
            Proposition::LessOrEqual(payload.clone(), lit(20)),
        ]),
        Proposition::Conjunction(vec![
            Proposition::Equal(tag, lit(2)),
            Proposition::LessOrEqual(payload, lit(30)),
        ]),
    ]);
    assert_unproved(&context, &assumptions, &[], &values, &tighter_goal);
}

/// Regression test for #29259: a guarded middle bound (`!enabled || middle <= upper`,
/// lowered as `Disjunction([Implication(enabled == true, Falsehood), middle <= upper])`)
/// between two unconditional entry bounds (`position < middle` and `upper <= length`)
/// shares no direct subject with the goal `position < length`, so it must unit-propagate
/// by refuting its negated-implication arm across all clause orders and strict positions.
#[test]
fn guarded_middle_bound_unit_propagates_across_all_permutations_and_strict_positions() {
    let u64_ty = unsigned_integer_type(64);
    let u64_scalar = ScalarType::Integer(u64_ty);
    let mut values = IdTable::default();
    let enabled_id = values.push(parameter_row(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        0,
    ));
    let pos_id = values.push(parameter_row(u64_scalar, 1));
    let mid_id = values.push(parameter_row(u64_scalar, 2));
    let upper_id = values.push(parameter_row(u64_scalar, 3));
    let len_id = values.push(parameter_row(u64_scalar, 4));
    let context = proof_context(&values);

    let enabled = ScalarTerm::value(
        enabled_id,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let pos = ScalarTerm::value(pos_id, u64_scalar);
    let mid = ScalarTerm::value(mid_id, u64_scalar);
    let upper = ScalarTerm::value(upper_id, u64_scalar);
    let len = ScalarTerm::value(len_id, u64_scalar);

    let not_enabled = implication_proposition(
        Proposition::Equal(enabled.clone(), ScalarTerm::Boolean(true)),
        Proposition::Falsehood,
    );
    let goal = Proposition::LessThan(pos.clone(), len.clone());

    let permutations: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];

    for strict_pos in 0..3 {
        let first = if strict_pos == 0 {
            Proposition::LessThan(pos.clone(), mid.clone())
        } else {
            Proposition::LessOrEqual(pos.clone(), mid.clone())
        };
        let middle = Proposition::Disjunction(vec![
            not_enabled.clone(),
            if strict_pos == 1 {
                Proposition::LessThan(mid.clone(), upper.clone())
            } else {
                Proposition::LessOrEqual(mid.clone(), upper.clone())
            },
        ]);
        let last = if strict_pos == 2 {
            Proposition::LessThan(upper.clone(), len.clone())
        } else {
            Proposition::LessOrEqual(upper.clone(), len.clone())
        };
        let clauses = [first, middle, last];

        for perm in permutations {
            let assumptions = vec![
                clauses[perm[0]].clone(),
                clauses[perm[1]].clone(),
                clauses[perm[2]].clone(),
                Proposition::Equal(enabled.clone(), ScalarTerm::Boolean(true)),
            ];
            let mut activity = ProofSearchActivity::default();
            let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
            let proof = prover
                .prove(&goal)
                .unwrap_or_else(|err| panic!("strict={strict_pos} perm={perm:?} failed: {err}"));
            admit_proof(&context, &goal, &assumptions, &[], &proof);
        }
    }

    // Negative twin 1: all-inclusive chain (`position <= middle <= upper <= len`) cannot prove `<`.
    let inclusive = vec![
        Proposition::LessOrEqual(pos.clone(), mid.clone()),
        Proposition::Disjunction(vec![
            not_enabled.clone(),
            Proposition::LessOrEqual(mid.clone(), upper.clone()),
        ]),
        Proposition::LessOrEqual(upper.clone(), len.clone()),
        Proposition::Equal(enabled.clone(), ScalarTerm::Boolean(true)),
    ];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &inclusive, &[], &values, &mut activity);
    assert!(prover.prove(&goal).is_err());

    // Negative twin 2: opposite branch (`enabled == false`) must not discharge the guarded edge.
    let opposite = vec![
        Proposition::LessThan(pos.clone(), mid.clone()),
        Proposition::Disjunction(vec![
            not_enabled.clone(),
            Proposition::LessOrEqual(mid.clone(), upper.clone()),
        ]),
        Proposition::LessOrEqual(upper.clone(), len.clone()),
        Proposition::Equal(enabled.clone(), ScalarTerm::Boolean(false)),
    ];
    let mut activity = ProofSearchActivity::default();
    assert_unproved_with_activity(&context, &opposite, &[], &values, &mut activity, &goal);

    // Negative twin 3: missing edge (`upper <= len` omitted) must stay refused.
    let missing_edge = vec![
        Proposition::LessThan(pos, mid.clone()),
        Proposition::Disjunction(vec![not_enabled, Proposition::LessOrEqual(mid, upper)]),
        Proposition::Equal(enabled, ScalarTerm::Boolean(true)),
    ];
    assert_unproved(&context, &missing_edge, &[], &values, &goal);
}

#[test]
fn equal_term_order_bfs_handles_dense_equality_clique_and_refuses_tight_twin() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let mut values = IdTable::default();
    let mut terms = Vec::new();
    for parameter_index in 0..8u32 {
        let value_id = values.push(parameter_row(scalar_type, parameter_index));
        terms.push(IntegerMathTerm::embed(ScalarTerm::value(value_id, scalar_type)).unwrap());
    }
    let context = proof_context(&values);

    // Dense pairwise clique of `IntegerMathEqual` facts over 8 terms plus one upper bound on the last term.
    let mut assumptions = Vec::new();
    for left_index in 0..terms.len() {
        for right_index in (left_index + 1)..terms.len() {
            assumptions.push(Proposition::IntegerMathEqual(
                terms[left_index].clone(),
                terms[right_index].clone(),
            ));
        }
    }
    let ten = IntegerMathTerm::literal(IntegerValue::Unsigned(10));
    let nine = IntegerMathTerm::literal(IntegerValue::Unsigned(9));
    assumptions.push(Proposition::IntegerMathLessOrEqual(
        terms[terms.len() - 1].clone(),
        ten.clone(),
    ));

    // Positive twin: BFS reaches `terms[7] <= 10` in linear passes and produces kernel-accepted evidence.
    let goal = Proposition::IntegerMathLessOrEqual(terms[0].clone(), ten);
    prove_and_admit(&context, &assumptions, &[], &values, &goal);

    // Negative twin: `terms[0] <= 9` is not entailed and must fail closed without exponential DFS blowup.
    let too_tight = Proposition::IntegerMathLessOrEqual(terms[0].clone(), nine);
    let mut negative_activity = ProofSearchActivity::default();
    assert_unproved_with_activity(
        &context,
        &assumptions,
        &[],
        &values,
        &mut negative_activity,
        &too_tight,
    );
    assert_eq!(negative_activity.exhausted_steps, 0);
    assert!(
        negative_activity.started < 500,
        "dense equality clique refusal should stay linear, spent {} steps",
        negative_activity.started
    );
}

#[test]
fn translated_equality_order_index_proves_both_orientations_and_refuses_twin() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let mut values = IdTable::default();
    let base = IntegerMathTerm::embed(ScalarTerm::value(
        values.push(parameter_row(scalar_type, 0)),
        scalar_type,
    ))
    .unwrap();
    let step_first = IntegerMathTerm::embed(ScalarTerm::value(
        values.push(parameter_row(scalar_type, 1)),
        scalar_type,
    ))
    .unwrap();
    let middle = IntegerMathTerm::embed(ScalarTerm::value(
        values.push(parameter_row(scalar_type, 2)),
        scalar_type,
    ))
    .unwrap();
    let step_second = IntegerMathTerm::embed(ScalarTerm::value(
        values.push(parameter_row(scalar_type, 3)),
        scalar_type,
    ))
    .unwrap();
    let context = proof_context(&values);

    let base_plus_first =
        IntegerMathTerm::Add(Box::new(base.clone()), Box::new(step_first.clone()));
    let middle_plus_second =
        IntegerMathTerm::Add(Box::new(middle.clone()), Box::new(step_second.clone()));
    let base_plus_both = IntegerMathTerm::Add(
        Box::new(base),
        Box::new(IntegerMathTerm::Add(
            Box::new(step_first),
            Box::new(step_second),
        )),
    );
    let ten = IntegerMathTerm::literal(IntegerValue::Unsigned(10));
    let nine = IntegerMathTerm::literal(IntegerValue::Unsigned(9));
    let equality = if base_plus_first <= middle {
        Proposition::IntegerMathEqual(base_plus_first, middle)
    } else {
        Proposition::IntegerMathEqual(middle, base_plus_first)
    };

    // Positive twins: both forward (`b + y <= 10 => a + (x + y) <= 10`) and
    // reversed (`a + (x + y) <= 10 => b + y <= 10`) orientations of `EqualityDiffIndex`
    // produce kernel-accepted evidence, while tighter `<= 9` twins fail closed.
    for (known_bound, goal, too_tight) in [
        (
            Proposition::IntegerMathLessOrEqual(middle_plus_second.clone(), ten.clone()),
            Proposition::IntegerMathLessOrEqual(base_plus_both.clone(), ten.clone()),
            Proposition::IntegerMathLessOrEqual(base_plus_both.clone(), nine.clone()),
        ),
        (
            Proposition::IntegerMathLessOrEqual(base_plus_both, ten.clone()),
            Proposition::IntegerMathLessOrEqual(middle_plus_second.clone(), ten),
            Proposition::IntegerMathLessOrEqual(middle_plus_second, nine),
        ),
    ] {
        let assumptions = vec![equality.clone(), known_bound];
        prove_and_admit(&context, &assumptions, &[], &values, &goal);

        assert_unproved(&context, &assumptions, &[], &values, &too_tight);
    }
}

#[test]
fn carrier_order_checked_proves_lifted_relation_and_refuses_invalid_twin() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let mut values = IdTable::default();
    let left_id = values.push(parameter_row(scalar_type, 0));
    let right_id = values.push(parameter_row(scalar_type, 1));
    let left_scalar = ScalarTerm::value(left_id, scalar_type);
    let right_scalar = ScalarTerm::value(right_id, scalar_type);
    let left_math = IntegerMathTerm::embed(left_scalar.clone()).unwrap();
    let right_math = IntegerMathTerm::embed(right_scalar.clone()).unwrap();
    let context = proof_context(&values);

    // Positive twin: scalar `left <= right` lifts cleanly to `IntegerMathLessOrEqual`.
    let assumptions = [Proposition::LessOrEqual(left_scalar, right_scalar)];
    let goal = Proposition::IntegerMathLessOrEqual(left_math.clone(), right_math.clone());
    prove_and_admit(&context, &assumptions, &[], &values, &goal);

    // Negative twin: reversed relation `right <= left` must remain refused.
    let reversed = Proposition::IntegerMathLessOrEqual(right_math, left_math);
    assert_unproved(&context, &assumptions, &[], &values, &reversed);
}

#[test]
fn equal_term_order_nested_distinct_components_sharing_limit_prove_and_refuse_twin() {
    let unsigned_u64 = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(unsigned_u64);
    let mut values = IdTable::default();
    let root_length_id = values.push(parameter_row(scalar_type, 0));
    let separator_id = values.push(parameter_row(scalar_type, 1));
    let relative_length_id = values.push(parameter_row(scalar_type, 2));
    let available_id = values.push(parameter_row(scalar_type, 3));
    let remaining_id = values.push(parameter_row(scalar_type, 4));
    let relative_offset_id = values.push(parameter_row(scalar_type, 5));

    let root_length = ScalarTerm::value(root_length_id, scalar_type);
    let separator = ScalarTerm::value(separator_id, scalar_type);
    let relative_length = ScalarTerm::value(relative_length_id, scalar_type);
    let available = ScalarTerm::value(available_id, scalar_type);
    let remaining = ScalarTerm::value(remaining_id, scalar_type);
    let relative_offset = ScalarTerm::value(relative_offset_id, scalar_type);
    let scalar_literal =
        |value: u128| ScalarTerm::integer(unsigned_u64, IntegerValue::Unsigned(value)).unwrap();
    let math_embed = |term: &ScalarTerm| IntegerMathTerm::embed(term.clone()).unwrap();
    let math_literal = |value: u128| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
    let context = proof_context(&values);

    // Models `host_capability.omg::join_relative_to_root`:
    //   root_length <= 512, relative_length <= 512, separator <= 1
    //   available == 512 - root_length, separator <= available
    //   remaining == available - separator, relative_length <= remaining
    //   relative_offset == root_length + separator
    // Proving `relative_offset + relative_length <= 512` (or `relative_length <= 512 - relative_offset`)
    // traverses distinct `IntegerMathEqual` components sharing boundary literal `512`.
    let assumptions = vec![
        Proposition::LessOrEqual(root_length.clone(), scalar_literal(512)),
        Proposition::LessOrEqual(relative_length.clone(), scalar_literal(512)),
        Proposition::LessOrEqual(separator.clone(), scalar_literal(1)),
        Proposition::Equal(
            available.clone(),
            ScalarTerm::ExactIntegerSubtract {
                scalar_type: unsigned_u64,
                left: Box::new(scalar_literal(512)),
                right: Box::new(root_length.clone()),
            },
        ),
        Proposition::IntegerMathEqual(
            math_embed(&available),
            IntegerMathTerm::Subtract(
                Box::new(math_literal(512)),
                Box::new(math_embed(&root_length)),
            ),
        ),
        Proposition::LessOrEqual(separator.clone(), available.clone()),
        Proposition::Equal(
            remaining.clone(),
            ScalarTerm::ExactIntegerSubtract {
                scalar_type: unsigned_u64,
                left: Box::new(available.clone()),
                right: Box::new(separator.clone()),
            },
        ),
        Proposition::IntegerMathEqual(
            math_embed(&remaining),
            IntegerMathTerm::Subtract(
                Box::new(math_embed(&available)),
                Box::new(math_embed(&separator)),
            ),
        ),
        Proposition::LessOrEqual(relative_length.clone(), remaining.clone()),
        Proposition::Equal(
            relative_offset.clone(),
            ScalarTerm::ExactIntegerAdd {
                scalar_type: unsigned_u64,
                left: Box::new(root_length.clone()),
                right: Box::new(separator.clone()),
            },
        ),
        Proposition::IntegerMathEqual(
            math_embed(&relative_offset),
            IntegerMathTerm::Add(
                Box::new(math_embed(&root_length)),
                Box::new(math_embed(&separator)),
            ),
        ),
    ];

    let goal = Proposition::LessOrEqual(
        relative_length.clone(),
        ScalarTerm::ExactIntegerSubtract {
            scalar_type: unsigned_u64,
            left: Box::new(scalar_literal(512)),
            right: Box::new(relative_offset.clone()),
        },
    );
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover
        .prove(&goal)
        .expect("distinct equality components sharing limit 512 must both be searched");
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();

    // Negative twin: `relative_length <= 511 - relative_offset` is strictly too tight and must fail closed.
    let too_tight_goal = Proposition::LessOrEqual(
        relative_length,
        ScalarTerm::ExactIntegerSubtract {
            scalar_type: unsigned_u64,
            left: Box::new(scalar_literal(511)),
            right: Box::new(relative_offset),
        },
    );
    let mut negative_activity = ProofSearchActivity::default();
    let mut negative_prover =
        Prover::new(&context, &assumptions, &[], &values, &mut negative_activity);
    assert!(negative_prover.prove(&too_tight_goal).is_err());
}

#[test]
fn split_candidate_prefers_smaller_branch_and_deduplicates_transported_conjunction_disjunction() {
    let integer_type = unsigned_integer_type(64);
    let scalar_type = ScalarType::Integer(integer_type);
    let mut values = IdTable::default();
    let mut parameter = |position| values.push(parameter_row(scalar_type, position));
    let offset_id = parameter(0);
    let length_id = parameter(1);
    let next_offset_id = parameter(2);
    let length_alias_id = parameter(3);
    let tag_a_id = parameter(4);
    let tag_b_id = parameter(5);
    let tag_c_id = parameter(6);

    let offset = ScalarTerm::value(offset_id, scalar_type);
    let length = ScalarTerm::value(length_id, scalar_type);
    let next_offset = ScalarTerm::value(next_offset_id, scalar_type);
    let length_alias = ScalarTerm::value(length_alias_id, scalar_type);
    let tag_a = ScalarTerm::value(tag_a_id, scalar_type);
    let tag_b = ScalarTerm::value(tag_b_id, scalar_type);
    let tag_c = ScalarTerm::value(tag_c_id, scalar_type);

    let scalar_literal = |magnitude: u128| unsigned_literal(integer_type, magnitude);
    let math_embed = |term: &ScalarTerm| IntegerMathTerm::embed(term.clone()).unwrap();
    let math_literal =
        |magnitude: u128| IntegerMathTerm::literal(IntegerValue::Unsigned(magnitude));
    let context = proof_context(&values);

    // Three wide 6-arm disjunctions (`6^3 = 216 > 64`) mentioning `offset` and
    // `length` precede the compact 2-arm disjunction for `next_offset` wrapped
    // in a `Conjunction` alongside a shared lower bound `1 <= next_offset`.
    // Because `length_alias == length`, `Known::normalize` transports both the
    // child disjunction and the enclosing conjunction, emitting a duplicate
    // normalized 2-arm disjunction without `disjunction_origin`.
    let wide_disjunction = |tag: &ScalarTerm| {
        Proposition::Disjunction(
            (0u128..6)
                .map(|arm| {
                    Proposition::Conjunction(vec![
                        Proposition::Equal(tag.clone(), scalar_literal(arm)),
                        Proposition::LessThan(offset.clone(), length.clone()),
                    ])
                })
                .collect(),
        )
    };
    let make_assumptions = |false_step: u128| {
        vec![
            Proposition::LessThan(offset.clone(), length.clone()),
            Proposition::Equal(length_alias.clone(), length.clone()),
            wide_disjunction(&tag_a),
            wide_disjunction(&tag_b),
            wide_disjunction(&tag_c),
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(scalar_literal(1), next_offset.clone()),
                Proposition::Disjunction(vec![
                    Proposition::Conjunction(vec![
                        Proposition::LessThan(offset.clone(), length_alias.clone()),
                        Proposition::IntegerMathEqual(
                            math_embed(&next_offset),
                            IntegerMathTerm::Add(
                                Box::new(math_embed(&offset)),
                                Box::new(math_literal(2)),
                            ),
                        ),
                    ]),
                    Proposition::Conjunction(vec![
                        Proposition::LessThan(offset.clone(), length_alias.clone()),
                        Proposition::IntegerMathEqual(
                            math_embed(&next_offset),
                            IntegerMathTerm::Add(
                                Box::new(math_embed(&offset)),
                                Box::new(math_literal(false_step)),
                            ),
                        ),
                    ]),
                ]),
            ]),
        ]
    };

    let goal = Proposition::LessThan(offset.clone(), next_offset.clone());

    // Positive: preferring the smaller 2-arm branch at equal relevance proves
    // `offset < next_offset` in a single 2-arm split instead of exhausting the
    // 64-combination budget across the three preceding 6-arm disjunctions.
    let positive_assumptions = make_assumptions(1);
    let mut positive_activity = ProofSearchActivity::default();
    let mut positive_prover = Prover::new(
        &context,
        &positive_assumptions,
        &[],
        &values,
        &mut positive_activity,
    );
    let proof = positive_prover
        .prove(&goal)
        .expect("2-arm next_offset disjunction must prove strict progress over wide disjunctions");
    assert_eq!(
        positive_prover.remaining_case_combinations,
        CASE_COMBINATION_BUDGET - 2
    );
    admit_proof(&context, &goal, &positive_assumptions, &[], &proof);

    // Negative twin: when the false arm does not advance (`offset + 0`),
    // `offset < next_offset` does not hold and must fail closed.
    let negative_assumptions = make_assumptions(0);
    let mut negative_activity = ProofSearchActivity::default();
    let mut negative_prover = Prover::new(
        &context,
        &negative_assumptions,
        &[],
        &values,
        &mut negative_activity,
    );
    assert!(negative_prover.prove(&goal).is_err());
}

#[test]
fn directional_projection_requires_every_live_arm_on_each_side() {
    let integer = unsigned_integer_type(8);
    let scalar = ScalarType::Integer(integer);
    let (values, context) = parameter_fixture(scalar, 3);
    let subject_id = ValueId::new(1).unwrap();
    let subject = ScalarTerm::value(subject_id, scalar);
    let other = ScalarTerm::value(ValueId::new(2).unwrap(), scalar);
    let literal = |number| unsigned_literal(integer, number);
    for missing in [false, true] {
        let first = Proposition::Conjunction(vec![
            Proposition::LessThan(literal(4), subject.clone()),
            Proposition::LessThan(subject.clone(), literal(15)),
        ]);
        let second = if missing {
            Proposition::LessOrEqual(subject.clone(), literal(12))
        } else {
            Proposition::Equal(
                subject.clone(),
                ScalarTerm::exact_integer_add(integer, other.clone(), literal(1)).unwrap(),
            )
        };
        let assumptions = [
            Proposition::LessOrEqual(literal(6), other.clone()),
            Proposition::LessOrEqual(other.clone(), literal(11)),
            Proposition::Disjunction(vec![first, second]),
        ];
        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
        let [lower, upper] = prover.disjunction_arm_bound_candidates(subject_id, &subject, integer);
        assert_eq!(upper, vec![IntegerValue::Unsigned(14)]);
        if missing {
            assert!(lower.is_empty());
            assert!(
                prover
                    .prove(&Proposition::LessOrEqual(literal(5), subject.clone()))
                    .is_err()
            );
        } else {
            assert_eq!(lower, vec![IntegerValue::Unsigned(5)]);
            let goal = Proposition::LessOrEqual(literal(5), subject.clone());
            let proof = prover.prove(&goal).unwrap();
            admit_proof(&context, &goal, &assumptions, &[], &proof);
        }
    }
}

#[test]
fn disjunct_split_charges_consumed_cases_on_success_and_failure() {
    let scalar = ScalarType::Integer(unsigned_integer_type(8));
    let (values, context) = parameter_fixture(scalar, 1);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &[], &[], &values, &mut activity);
    for success in [true, false] {
        let before = prover.remaining_case_combinations;
        let result = prover.with_disjunct_budget(|branch| {
            assert!(branch.in_disjunct_arm_split);
            assert_eq!(branch.remaining_case_combinations, 16);
            branch.remaining_case_combinations -= 7;
            success.then_some(())
        });
        assert_eq!(result.is_some(), success);
        assert!(!prover.in_disjunct_arm_split);
        assert_eq!(prover.remaining_case_combinations, before - 7);
    }
}

#[test]
fn bounded_integer_equality_disjunction_proves_and_rejects_wider_range() {
    let u64_type = unsigned_integer_type(64);
    let u64_scalar = ScalarType::Integer(u64_type);
    let (values, context, [value]) = parameter_terms::<1>(u64_scalar);
    let literal = |number| unsigned_literal(u64_type, number);
    let goal = Proposition::Disjunction(vec![
        Proposition::Equal(value.clone(), literal(0)),
        Proposition::Equal(value.clone(), literal(1)),
    ]);

    let positive_assumptions = [Proposition::LessOrEqual(value.clone(), literal(1))];
    let mut positive_activity = ProofSearchActivity::default();
    let proof = Prover::new(
        &context,
        &positive_assumptions,
        &[],
        &values,
        &mut positive_activity,
    )
    .prove(&goal)
    .unwrap_or_else(|error| panic!("expected x <= 1 => x == 0 || x == 1 to prove: {error:?}"));
    admit_proof(&context, &goal, &positive_assumptions, &[], &proof);

    let negative_assumptions = [Proposition::LessOrEqual(value, literal(2))];
    let mut negative_activity = ProofSearchActivity::default();
    assert!(
        Prover::new(
            &context,
            &negative_assumptions,
            &[],
            &values,
            &mut negative_activity,
        )
        .prove(&goal)
        .is_err()
    );
}

#[test]
fn linear_interval_order_proves_shifted_quotient_bit_and_rejects_off_by_one() {
    let u64_type = unsigned_integer_type(64);
    let u64_scalar = ScalarType::Integer(u64_type);
    let (values, context, [word, low, high]) = parameter_terms::<3>(u64_scalar);
    let literal = |number| unsigned_literal(u64_type, number);
    let embed = |term: &ScalarTerm| IntegerMathTerm::embed(term.clone()).unwrap();
    let math_lit = |value: u128| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
    let sum = ScalarTerm::exact_integer_add(u64_type, word.clone(), literal(62207)).unwrap();
    let scaled_high = IntegerMathTerm::Multiply(Box::new(embed(&high)), Box::new(math_lit(65536)));
    let lhs = IntegerMathTerm::Add(Box::new(scaled_high), Box::new(embed(&low)));
    let rhs = embed(&sum);
    let split_equation = if lhs <= rhs {
        Proposition::IntegerMathEqual(lhs, rhs)
    } else {
        Proposition::IntegerMathEqual(rhs, lhs)
    };
    let assumptions = [
        Proposition::LessOrEqual(word.clone(), literal(6657)),
        Proposition::LessThan(low.clone(), literal(65536)),
        Proposition::LessOrEqual(high.clone(), literal(1)),
        split_equation,
    ];

    let ge_goal = Proposition::Disjunction(vec![
        Proposition::LessOrEqual(literal(3329), word.clone()),
        Proposition::Equal(high.clone(), literal(0)),
    ]);
    let lt_goal = Proposition::Disjunction(vec![
        Proposition::LessThan(word.clone(), literal(3329)),
        Proposition::Equal(high.clone(), literal(1)),
    ]);
    for goal in [&ge_goal, &lt_goal] {
        let mut activity = ProofSearchActivity::default();
        let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
            .prove(goal)
            .unwrap_or_else(|error| panic!("expected {goal:?} to prove: {error:?}"));
        admit_proof(&context, goal, &assumptions, &[], &proof);
    }

    let unsound_ge_goal = Proposition::Disjunction(vec![
        Proposition::LessOrEqual(literal(3330), word.clone()),
        Proposition::Equal(high.clone(), literal(0)),
    ]);
    let unsound_lt_goal = Proposition::Disjunction(vec![
        Proposition::LessThan(word, literal(3328)),
        Proposition::Equal(high, literal(1)),
    ]);
    for goal in [&unsound_ge_goal, &unsound_lt_goal] {
        let mut activity = ProofSearchActivity::default();
        assert!(
            Prover::new(&context, &assumptions, &[], &values, &mut activity)
                .prove(goal)
                .is_err()
        );
    }
}
