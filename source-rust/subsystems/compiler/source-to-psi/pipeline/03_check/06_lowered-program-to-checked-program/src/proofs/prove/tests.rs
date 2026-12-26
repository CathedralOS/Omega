// Support for `prove`: unit and regression tests for step/case budgets,
// exact/bound fact indexes, IEEE floats, compound/linear arithmetic, and splits.

use super::*;
use arena::IdTable;
use semantic_vocabulary::{IntegerSign, OperationId};
use terminal_check_tables::values::{ValueOrigin, ValueRow};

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
            let integer = IntegerType::new(IntegerSign::Signed, 64).unwrap();
            let scalar_type = ScalarType::Integer(integer);
            let level = ValueId::new(1).unwrap();
            let values = IdTable::from_rows([(
                level,
                ValueRow {
                    scalar_type,
                    origin: ValueOrigin::MachineParameter { position: 0 },
                    rigid: None,
                },
            )])
            .unwrap();
            let context = PropositionContext::from_value_types([(level, scalar_type)]).unwrap();
            let term = ScalarTerm::value(level, scalar_type);
            let literal = |n| ScalarTerm::integer(integer, IntegerValue::Signed(n)).unwrap();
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
                proof_admission::accept_proof_evidence(&context, &goal, &known, &[], &proof)
                    .unwrap();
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
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
    }

    fn literal(n: u128) -> ScalarTerm {
        ScalarTerm::integer(integer(), IntegerValue::Unsigned(n)).unwrap()
    }

    fn value(id: u64) -> ScalarTerm {
        ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(integer()))
    }

    fn inputs() -> IdTable<ValueId, ValueRow> {
        IdTable::from_rows((0..2).map(|position| {
            (
                ValueId::new(u64::from(position) + 1).unwrap(),
                ValueRow {
                    scalar_type: ScalarType::Integer(integer()),
                    origin: ValueOrigin::MachineParameter { position },
                    rigid: None,
                },
            )
        }))
        .unwrap()
    }

    fn context(values: &IdTable<ValueId, ValueRow>) -> PropositionContext {
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap()
    }

    #[test]
    fn collisions_keep_exact_equality_first_ordinal_and_missing_goals() {
        let values = inputs();
        let context = context(&values);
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
        let context = context(&values);
        let goal = Proposition::LessOrEqual(value(1), literal(7));
        let assumptions = [Proposition::Falsehood, goal.clone(), goal.clone()];
        let axioms = [goal.clone()];
        let mut activity = ProofSearchActivity::default();
        let proof = Prover::new(&context, &assumptions, &axioms, &values, &mut activity)
            .prove(&goal)
            .unwrap();
        let expected = node(goal.clone(), ProofRule::Assumption { index: 1 });
        assert_eq!(format!("{proof:?}"), format!("{expected:?}"));
        let accepted =
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
                .unwrap();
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
        let signed = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let scalar = ScalarType::Integer(signed);
        let values = IdTable::from_rows([(
            id,
            ValueRow {
                scalar_type: scalar,
                origin: ValueOrigin::MachineParameter { position: 0 },
                rigid: None,
            },
        )])
        .unwrap();
        let context = context(&values);
        let index = ScalarTerm::value(id, scalar);
        let fixed_limit = ScalarTerm::integer(signed, IntegerValue::Signed(12)).unwrap();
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
            let proof = Prover::new(&context, &premises, &[], &values, &mut activity)
                .prove(&goal)
                .unwrap();
            proof_admission::accept_proof_evidence(&context, &goal, &premises, &[], &proof)
                .unwrap();
        }
        for limit in [13, u128::from(u64::MAX)] {
            let premises = [mathematical(limit)];
            let mut activity = ProofSearchActivity::default();
            assert!(
                Prover::new(&context, &premises, &[], &values, &mut activity)
                    .prove(&goal)
                    .is_err()
            );
        }
    }

    #[test]
    fn falsehood_remains_available_but_no_answer_crosses_premise_contexts() {
        let values = inputs();
        let context = context(&values);
        let goal = Proposition::LessOrEqual(value(1), literal(7));
        let assumptions = [Proposition::Falsehood];
        let mut activity = ProofSearchActivity::default();
        let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
            .prove(&goal)
            .unwrap();
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
        assert!(
            Prover::new(&context, &[], &[], &values, &mut activity)
                .prove(&goal)
                .is_err()
        );
    }

    #[test]
    fn transport_after_normalization_uses_only_the_new_goals_definitions() {
        let values = inputs();
        let context = context(&values);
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
            let accepted = proof_admission::accept_proof_evidence(
                &context,
                goal,
                &assumptions,
                &axioms,
                &proof,
            )
            .unwrap();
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
        let context = context(&values);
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
        let accepted =
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                .unwrap();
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
        let context = context(&values);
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
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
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
                ValueRow {
                    scalar_type: ScalarType::Integer(integer()),
                    origin: ValueOrigin::MachineParameter {
                        position: u32::try_from(position).unwrap(),
                    },
                    rigid: None,
                },
            )
        }))
        .unwrap()
    }

    fn context(values: &IdTable<ValueId, ValueRow>) -> PropositionContext {
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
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
        let context = context(&values);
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
            (
                id,
                ValueRow {
                    scalar_type: ScalarType::Integer(address),
                    origin: ValueOrigin::MachineParameter { position: 0 },
                    rigid: None,
                },
            ),
            (
                count,
                ValueRow {
                    scalar_type: ScalarType::Integer(integer()),
                    origin: ValueOrigin::MachineParameter { position: 1 },
                    rigid: None,
                },
            ),
        ])
        .unwrap();
        let context = context(&values);
        let subject = IntegerMathTerm::MathValue {
            source_type: address,
            value: id,
        };
        let mut activity = ProofSearchActivity::with_mode(crate::AutomaticDischargeMode::FloorOnly);
        let mut prover = Prover::new(&context, &[], &[], &values, &mut activity);
        for direction in [Direction::Lower, Direction::Upper] {
            let proof = prover.arithmetic_image(&subject, direction).unwrap();
            proof_admission::accept_proof_evidence(&context, &proof.conclusion, &[], &[], &proof)
                .unwrap();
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
            proof_admission::accept_proof_evidence(&context, &order, &[], &[], &proof).unwrap();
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
                ValueRow {
                    scalar_type: ScalarType::Integer(if position == 0 || position == 3 {
                        address
                    } else {
                        integer()
                    }),
                    origin: ValueOrigin::MachineParameter {
                        position: position as u32,
                    },
                    rigid: None,
                },
            )
        }))
        .unwrap();
        let context = context(&values);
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
                proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                    .unwrap();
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
        assert!(
            Prover::new(&context, &assumptions, &[], &values, &mut activity)
                .prove(&alias_goal)
                .is_err(),
            "a missing stored-value equality must not transfer the bound"
        );
        let proof = Prover::new(&context, &assumptions, &axioms, &values, &mut activity)
            .prove(&alias_goal)
            .unwrap();
        proof_admission::accept_proof_evidence(
            &context,
            &alias_goal,
            &assumptions,
            &axioms,
            &proof,
        )
        .unwrap();
    }

    #[test]
    fn scalar_compound_and_mathematical_bounds_keep_their_evidence() {
        let values = inputs(41, 1);
        let id = values.identity_at(0).unwrap();
        let subject = value(id);
        let context = context(&values);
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
            proof_admission::accept_proof_evidence(
                &context,
                &bound.proof.conclusion,
                &assumptions,
                &[],
                &bound.proof,
            )
            .unwrap();
        }
    }

    #[test]
    fn tied_bounds_keep_the_first_proof_evidence_and_original_premise_ordinal() {
        let values = inputs(11, 2);
        let subject = values.identity_at(0).unwrap();
        let other = values.identity_at(1).unwrap();
        let context = context(&values);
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
        proof_admission::accept_proof_evidence(
            &context,
            &expected.conclusion,
            &assumptions,
            &[],
            &bound.proof,
        )
        .unwrap();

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
        proof_admission::accept_proof_evidence(&context, &goal, &raw_tie, &[], &bound.proof)
            .unwrap();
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
        let context = context(&values);
        let assumptions = [
            Proposition::LessOrEqual(value(other), literal(3)),
            Proposition::LessOrEqual(literal(4), value(other)),
        ];
        let goal = Proposition::LessThan(value(subject), literal(0));
        let mut activity = ProofSearchActivity::default();
        let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
            .prove(&goal)
            .unwrap();
        let accepted =
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                .unwrap();
        let mut cited: Vec<_> = accepted.assumptions.iter().map(|used| used.index).collect();
        cited.sort_unstable();
        assert_eq!(cited, [0, 1]);
        for removed in [0, 1] {
            let remaining = [assumptions[1 - removed].clone()];
            assert!(
                Prover::new(
                    &context,
                    &remaining,
                    &[],
                    &values,
                    &mut ProofSearchActivity::default(),
                )
                .prove(&goal)
                .is_err()
            );
        }
    }

    #[test]
    fn case_branches_share_only_premises_with_the_same_substitutions() {
        let values = inputs(21, 3);
        let context = context(&values);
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
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
            .unwrap();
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
        let context = context(&values);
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
        let context = context(&values);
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
                proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                    .unwrap();
            }
        }
    }

    #[test]
    fn a_bound_does_not_scan_unrelated_literal_premises() {
        for count in [8, 128] {
            let values = inputs(61, count + 1);
            let subject = values.identity_at(0).unwrap();
            let context = context(&values);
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
            proof_admission::accept_proof_evidence(
                &context,
                &bound.proof.conclusion,
                &assumptions,
                &[],
                &bound.proof,
            )
            .unwrap();
            assert_eq!(activity.bound_value_searches, 1);
            assert!(activity.bound_fact_visits <= 4);
        }
    }
}

#[test]
fn failed_opposite_searches_leave_candidate_fact_proofs_unbuilt() {
    let integer = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let value = values.push(ValueRow {
        scalar_type: scalar,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let condition = values.push(ValueRow {
        scalar_type: ScalarType::Boolean,
        origin: ValueOrigin::MachineParameter { position: 1 },
        rigid: None,
    });
    let value = ScalarTerm::value(value, scalar);
    let literal = ScalarTerm::integer(integer, IntegerValue::Signed(3)).unwrap();
    let candidates = [
        Proposition::LessOrEqual(value.clone(), literal.clone()),
        Proposition::Equal(value, literal),
        Proposition::Equal(
            ScalarTerm::value(condition, ScalarType::Boolean),
            ScalarTerm::Boolean(true),
        ),
    ];
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
        let id = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position: 0 },
            rigid: None,
        });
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
            let goal = Proposition::Implication {
                premise: Box::new(failure.clone()),
                conclusion: Box::new(Proposition::Falsehood),
            };
            // Equality alone is the Eq/Ne premise; the bounds are separate
            // cases, since their positive order already excludes NaN.
            let selected = if index == 0 {
                &assumptions[..1]
            } else {
                &assumptions[..]
            };
            let proof = Prover::new(&context, selected, &[], &values, &mut activity)
                .prove(&goal)
                .unwrap();
            let accepted =
                proof_admission::accept_proof_evidence(&context, &goal, selected, &[], &proof)
                    .unwrap();
            assert!(accepted.semantic_axioms.is_empty());
            assert!(accepted.assumptions.iter().any(|used| used.index == index));
            let mut missing = selected.to_vec();
            missing.remove(index);
            assert!(
                Prover::new(&context, &missing, &[], &values, &mut activity)
                    .prove(&goal)
                    .is_err()
            );
        }
        // An exact logical complement can refute its matching predicate,
        // but does not establish the reversed positive order for NaN.
        let unordered_lower = relation(Kind::NotLessThan, value.clone(), zero.clone());
        let goal = Proposition::Implication {
            premise: Box::new(relation(Kind::LessThan, value.clone(), zero.clone())),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let proof = Prover::new(
            &context,
            std::slice::from_ref(&unordered_lower),
            &[],
            &values,
            &mut activity,
        )
        .prove(&goal)
        .unwrap();
        proof_admission::accept_proof_evidence(
            &context,
            &goal,
            std::slice::from_ref(&unordered_lower),
            &[],
            &proof,
        )
        .unwrap();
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
        let id = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::Operation(OperationId::new(1).unwrap()),
            rigid: None,
        });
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
            let excludes_opposite = Proposition::Implication {
                premise: Box::new(opposite.clone()),
                conclusion: Box::new(Proposition::Falsehood),
            };
            for goal in [tested(expected), excludes_opposite] {
                let mut activity = ProofSearchActivity::default();
                let proof = Prover::new(&context, &[], &facts, &values, &mut activity)
                    .prove(&goal)
                    .unwrap();
                proof_admission::accept_proof_evidence(&context, &goal, &[], &facts, &proof)
                    .unwrap();
            }
            assert!(
                Prover::new(
                    &context,
                    &[],
                    &facts,
                    &values,
                    &mut ProofSearchActivity::default()
                )
                .prove(&opposite)
                .is_err()
            );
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
        let value = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::Operation(OperationId::new(1).unwrap()),
            rigid: None,
        });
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
        let excludes_invalid = Proposition::Implication {
            premise: Box::new(invalid),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let context = PropositionContext::from_value_types(
            values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();
        for (literal, excludes) in [(quarter, true), (nan, false)] {
            let axioms = [Proposition::Equal(value.clone(), literal)];
            let result = Prover::new(&context, &[], &axioms, &values, &mut activity)
                .prove(&excludes_invalid);
            assert_eq!(result.is_ok(), excludes);
            if let Ok(proof) = result {
                let accepted = proof_admission::accept_proof_evidence(
                    &context,
                    &excludes_invalid,
                    &[],
                    &axioms,
                    &proof,
                )
                .unwrap();
                assert!(accepted.assumptions.is_empty());
                assert_eq!(accepted.semantic_axioms.len(), 1);
                assert_eq!(accepted.semantic_axioms[0].index, 0);
            }
            let assumptions = [Proposition::Truth, unordered.clone()];
            let result = Prover::new(&context, &assumptions, &axioms, &values, &mut activity)
                .prove(&Proposition::Falsehood);
            assert_eq!(result.is_ok(), excludes);
            if let Ok(proof) = result {
                let accepted = proof_admission::accept_proof_evidence(
                    &context,
                    &Proposition::Falsehood,
                    &assumptions,
                    &axioms,
                    &proof,
                )
                .unwrap();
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [dividend, divisor, first, second] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::MachineParameter { position: 1 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
        ValueOrigin::Operation(OperationId::new(2).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(ValueRow {
            scalar_type,
            origin,
            rigid: None,
        });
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

    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
    let side = prover
        .comparison_side(&expression, Direction::Upper)
        .unwrap();
    assert_eq!(side.literal.compact(), Some(endpoint));
    let proof = prover
        .comparison_proof(&expression, Direction::Upper, side)
        .unwrap();
    let goal = Proposition::LessOrEqual(expression, limit);
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof.unwrap())
        .unwrap();
}

#[test]
fn an_unfolded_expression_keeps_its_known_range() {
    let integer = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let input = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let context = PropositionContext::from_value_types([(input, scalar_type)]).unwrap();
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Signed(n)).unwrap();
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
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
    }
    for goal in [lower(49), upper(56)] {
        assert!(prover.prove(&goal).is_err());
    }
}

#[test]
fn wrapping_product_bounds_stop_at_the_first_overflowing_input() {
    let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [input, result] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(ValueRow {
            scalar_type,
            origin,
            rigid: None,
        });
        ScalarTerm::value(id, scalar_type)
    });
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Signed(n)).unwrap();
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
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
                .unwrap();
        }
    }
}

#[test]
fn wrapping_decimal_division_and_remainder_propagate_checked_bounds() {
    let integer = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [input, result] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(ValueRow {
            scalar_type,
            origin,
            rigid: None,
        });
        ScalarTerm::value(id, scalar_type)
    });
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Signed(n)).unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
                .unwrap();
        }
    }
}

#[test]
fn policy_translation_maps_bounds_only_with_the_required_headroom() {
    let mut activity = ProofSearchActivity::default();
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [input, result] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(ValueRow {
            scalar_type,
            origin,
            rigid: None,
        });
        ScalarTerm::value(id, scalar_type)
    });
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
            proof_admission::accept_proof_evidence(&context, goal, &assumptions, &axioms, &proof)
                .unwrap();
        }
        assert!(
            Prover::new(&context, &[], &axioms, &values, &mut activity)
                .prove(&dependent_bound)
                .is_err()
        );
    }
}

#[test]
fn wrapping_headroom_reuses_a_completed_bound_without_assuming_its_goal() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [input, result] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| {
        let id = values.push(ValueRow {
            scalar_type,
            origin,
            rigid: None,
        });
        ScalarTerm::value(id, scalar_type)
    });
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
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
    proof_admission::accept_proof_evidence(
        &context,
        &bound.proof.conclusion,
        &assumptions,
        &axioms,
        &bound.proof,
    )
    .unwrap();
    let goal = Proposition::LessOrEqual(literal(2), result.clone());
    let proof = prover.prove(&goal).unwrap();
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof).unwrap();
    assert!(prover.activity.in_progress_bound_reuses > 0);

    // With no headroom premise, 254 + 2 wraps to 0. A pending attempt to
    // bound that same operand must never serve as evidence for its own guard.
    assert!(
        Prover::new(&context, &[], &axioms, &values, &mut activity)
            .prove(&goal)
            .is_err()
    );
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
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
                .unwrap();
        } else {
            assert!(proof.is_err(), "254 + 2 may produce zero");
        }
    }
}

#[test]
fn only_a_proved_nonzero_difference_refutes_a_wrapping_result() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut parameter = |position| {
        ScalarTerm::value(
            values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            }),
            scalar_type,
        )
    };
    let input = parameter(0);
    let result = parameter(1);
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
    let add = |left, right| ScalarTerm::WrappingIntegerAdd {
        scalar_type: integer,
        left: Box::new(left),
        right: Box::new(right),
    };
    let assumptions = [Proposition::Equal(
        result.clone(),
        add(input.clone(), literal(7)),
    )];
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
    let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut add_value = |origin| {
        values.push(ValueRow {
            scalar_type,
            origin,
            rigid: None,
        })
    };
    let input = add_value(ValueOrigin::MachineParameter { position: 0 });
    let result = add_value(ValueOrigin::Operation(OperationId::new(1).unwrap()));
    let term = |id| ScalarTerm::value(id, scalar_type);
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Signed(n)).unwrap();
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
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
    let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let input = ScalarTerm::value(
        values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position: 0 },
            rigid: None,
        }),
        scalar_type,
    );
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Signed(n)).unwrap();
    let excluded = |key| {
        Proposition::Disjunction(vec![
            Proposition::LessThan(input.clone(), literal(key)),
            Proposition::LessThan(literal(key), input.clone()),
        ])
    };
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
    proof_admission::accept_proof_evidence(
        &context,
        &Proposition::Falsehood,
        &assumptions,
        &conflicting,
        &proof,
    )
    .unwrap();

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
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut param = |pos: u32| {
        ScalarTerm::value(
            values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position: pos },
                rigid: None,
            }),
            scalar_type,
        )
    };
    let start = param(0);
    let len = param(1);
    let src_len = param(2);
    let literal = |n: u128| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
    let excluded = |v: &ScalarTerm, k: u128| {
        Proposition::Disjunction(vec![
            Proposition::LessThan(v.clone(), literal(k)),
            Proposition::LessThan(literal(k), v.clone()),
        ])
    };
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();

    // Positive: `len != 0, 1, 2, 3`, `start <= src_len`, `len <= src_len - start`
    // (as in compiler_snapshot match wildcards). Neither all-min (`0, 4, 0`) nor
    // all-max (`MAX, MAX, MAX`) satisfies `len <= src_len - start`, yet variable
    // relaxation / mixed interior flip finds a concrete witness without splitting.
    let diff = ScalarTerm::exact_integer_subtract(integer, src_len.clone(), start.clone()).unwrap();
    let assumptions = [
        excluded(&len, 0),
        excluded(&len, 1),
        excluded(&len, 2),
        excluded(&len, 3),
        Proposition::LessOrEqual(start.clone(), src_len.clone()),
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
    contradictory.push(Proposition::LessOrEqual(src_len, literal(3)));
    let mut prover = Prover::new(&context, &contradictory, &[], &values, &mut activity);
    assert!(!prover.has_scalar_counterexample(&Proposition::Falsehood));
    let proof = prover.prove(&Proposition::Falsehood).unwrap();
    proof_admission::accept_proof_evidence(
        &context,
        &Proposition::Falsehood,
        &contradictory,
        &[],
        &proof,
    )
    .unwrap();
}

#[test]
fn a_taken_equality_can_supply_a_counterexample_between_both_extrema() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let input = ScalarTerm::value(
        values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position: 0 },
            rigid: None,
        }),
        scalar,
    );
    let guard = ScalarTerm::value(
        values.push(ValueRow {
            scalar_type: ScalarType::Boolean,
            origin: ValueOrigin::Operation(OperationId::new(1).unwrap()),
            rigid: None,
        }),
        ScalarType::Boolean,
    );
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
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
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
            proof_admission::accept_proof_evidence(
                &context,
                &Proposition::Falsehood,
                &assumptions,
                &axioms,
                &proof.unwrap(),
            )
            .unwrap();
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
            ValueRow {
                scalar_type: ScalarType::Boolean,
                origin: ValueOrigin::MachineParameter {
                    position: u32::try_from(raw - 1).unwrap(),
                },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let name = |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), ScalarType::Boolean);
    let holds = |raw, value| Proposition::Equal(name(raw), ScalarTerm::Boolean(value));
    let mut names = vec![Proposition::Disjunction(vec![
        holds(1, true),
        holds(2, true),
        holds(3, true),
    ])];
    for chosen in 1..=3 {
        names.push(Proposition::Implication {
            premise: Box::new(holds(chosen, true)),
            conclusion: Box::new(Proposition::Conjunction(
                (1..=3)
                    .filter(|other| *other != chosen)
                    .map(|other| holds(other, false))
                    .collect(),
            )),
        });
    }
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
    proof_admission::accept_proof_evidence(
        &context,
        &Proposition::Falsehood,
        &impossible,
        &[],
        &proof,
    )
    .unwrap();
}

#[test]
fn sibling_disjunctions_in_one_premise_remain_separate_cuts() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar = ScalarType::Integer(integer);
    let values = IdTable::from_rows((1..=2).map(|raw| {
        (
            ValueId::new(raw).unwrap(),
            ValueRow {
                scalar_type: scalar,
                origin: ValueOrigin::MachineParameter {
                    position: u32::try_from(raw - 1).unwrap(),
                },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
                        Proposition::LessOrEqual(
                            term.clone(),
                            ScalarTerm::integer(integer, IntegerValue::Unsigned(limit)).unwrap(),
                        )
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
    let proof = Prover::new(
        &context,
        &assumptions,
        &[],
        &values,
        &mut ProofSearchActivity::default(),
    )
    .prove(&goal)
    .unwrap();
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
    for omitted in 0..cuts.len() {
        let assumptions = [cuts[1 - omitted].clone()];
        assert!(
            Prover::new(
                &context,
                &assumptions,
                &[],
                &values,
                &mut ProofSearchActivity::default(),
            )
            .prove(&goal)
            .is_err()
        );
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let values = IdTable::from_rows((0..NAMESPACE).map(|position| {
        (
            ValueId::new(1 + u64::try_from(position).unwrap()).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter {
                    position: u32::try_from(position).unwrap(),
                },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let id = values.identity_at(NAMESPACE - 1).unwrap();
    let input = ScalarTerm::value(id, scalar_type);
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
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
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let input = ScalarTerm::value(id, scalar_type);
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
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
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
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
    let flag = values.push(ValueRow {
        scalar_type: ScalarType::Boolean,
        origin: ValueOrigin::Operation(OperationId::new(1).unwrap()),
        rigid: None,
    });
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let definition = Proposition::Equal(
        ScalarTerm::value(flag, ScalarType::Boolean),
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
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
        let id = values.push(ValueRow {
            scalar_type,
            origin,
            rigid: None,
        });
        ScalarTerm::value(id, scalar_type)
    });
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
        let proof = Prover::new(&context, &assumptions, axioms, &values, &mut activity)
            .prove(goal)
            .unwrap();
        proof_admission::accept_proof_evidence(&context, goal, &assumptions, axioms, &proof)
            .unwrap();
        let reversed = [
            assumptions[0].clone(),
            Proposition::LessOrEqual(capacity.clone(), count.clone()),
        ];
        assert!(
            Prover::new(&context, &reversed, axioms, &values, &mut activity)
                .prove(goal)
                .is_err()
        );
    }
}

#[test]
fn strict_index_inside_remaining_capacity() {
    let mut activity = ProofSearchActivity::default();
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [start, count, index] = [0, 1, 2].map(|position| {
        let id = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        });
        ScalarTerm::value(id, scalar)
    });
    let limit = ScalarTerm::integer(integer, IntegerValue::Unsigned(8184)).unwrap();
    let remaining =
        ScalarTerm::exact_integer_subtract(integer, limit.clone(), start.clone()).unwrap();
    let sum = ScalarTerm::exact_integer_add(integer, start, index.clone()).unwrap();
    let goal = Proposition::LessThan(sum, limit);
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let capacity = Proposition::LessOrEqual(count.clone(), remaining);
    let strict = [
        capacity.clone(),
        Proposition::LessThan(index.clone(), count.clone()),
    ];
    let proof = Prover::new(&context, &strict, &[], &values, &mut activity)
        .prove(&goal)
        .unwrap();
    proof_admission::accept_proof_evidence(&context, &goal, &strict, &[], &proof).unwrap();
    let inclusive = [capacity, Proposition::LessOrEqual(index, count)];
    assert!(
        Prover::new(&context, &inclusive, &[], &values, &mut activity)
            .prove(&goal)
            .is_err()
    );
}

#[test]
fn ieee_order_search_uses_only_connected_ordered_premises() {
    use semantic_vocabulary::{IeeeFloatComparisonKind as Kind, IeeeFloatFormat, IeeeFloatValue};
    let mut activity = ProofSearchActivity::default();
    let format = IeeeFloatFormat::Binary64;
    let scalar = ScalarType::IeeeFloat(format);
    let mut values = IdTable::default();
    let id = values.push(ValueRow {
        scalar_type: scalar,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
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
    let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
        .prove(&goal)
        .unwrap();
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
    assert!(
        Prover::new(&context, &[], &[], &values, &mut activity)
            .prove(&goal)
            .is_err()
    );
    let complement = relation(
        Kind::NotLessThan,
        literal(0x3fd0_0000_0000_0000),
        value.clone(),
    );
    assert!(
        Prover::new(&context, &[complement], &[], &values, &mut activity)
            .prove(&goal)
            .is_err()
    );
    let nan_bound = relation(
        Kind::LessOrEqual,
        value.clone(),
        literal(0x7ff8_0000_0000_0042),
    );
    assert!(
        Prover::new(&context, &[nan_bound], &[], &values, &mut activity)
            .prove(&goal)
            .is_err()
    );
    let negative_zero = literal(0x8000_0000_0000_0000);
    let zero_bound = relation(Kind::LessOrEqual, value.clone(), literal(0));
    let zero_goal = relation(Kind::LessOrEqual, value, negative_zero);
    let assumptions = [zero_bound];
    let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
        .prove(&zero_goal)
        .unwrap();
    proof_admission::accept_proof_evidence(&context, &zero_goal, &assumptions, &[], &proof)
        .unwrap();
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
    let id = values.push(ValueRow {
        scalar_type: scalar,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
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
    let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
        .prove(&equal)
        .unwrap();
    proof_admission::accept_proof_evidence(&context, &equal, &assumptions, &[], &proof).unwrap();
    let refuted = Proposition::Implication {
        premise: Box::new(relation(Kind::NotEqual, zero.clone(), value.clone())),
        conclusion: Box::new(Proposition::Falsehood),
    };
    let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
        .prove(&refuted)
        .unwrap();
    proof_admission::accept_proof_evidence(&context, &refuted, &assumptions, &[], &proof).unwrap();
    let ordered = [
        relation(Kind::LessOrEqual, value.clone(), zero.clone()),
        relation(Kind::LessOrEqual, zero.clone(), value.clone()),
    ];
    assert!(
        Prover::new(&context, &ordered, &[], &values, &mut activity)
            .prove(&equal)
            .is_err()
    );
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
            let id = values.push(ValueRow {
                scalar_type: scalar,
                origin: ValueOrigin::Operation(OperationId::new(raw).unwrap()),
                rigid: None,
            });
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
        let context = PropositionContext::from_value_types(
            values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();
        for (literal, expected) in [(quarter, true), (nan, false)] {
            let axioms = [
                Proposition::Equal(value.clone(), literal),
                Proposition::Equal(copied.clone(), value.clone()),
            ];
            let result = Prover::new(&context, &[], &axioms, &values, &mut activity).prove(&goal);
            assert_eq!(result.is_ok(), expected);
            if let Ok(proof) = result {
                let accepted =
                    proof_admission::accept_proof_evidence(&context, &goal, &[], &axioms, &proof)
                        .unwrap();
                assert_eq!(accepted.semantic_axioms.len(), 2);
            }
        }
    }
}

#[test]
fn range_endpoint_survives_a_guard_on_the_unfolded_definition() {
    let narrow = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let wide = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let mut values = IdTable::default();
    let [read, other, alias, member] =
        [(0, narrow), (1, narrow), (2, narrow), (3, wide)].map(|(position, ty)| {
            let scalar_type = ScalarType::Integer(ty);
            values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            })
        });
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let term = |id| ScalarTerm::value(id, ScalarType::Integer(narrow));
    let widen = |id| ScalarTerm::integer_widen(narrow, wide, term(id)).unwrap();
    let value = ScalarTerm::value(member, ScalarType::Integer(wide));
    let literal = |n| ScalarTerm::integer(wide, IntegerValue::Unsigned(n)).unwrap();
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
                proof_admission::accept_proof_evidence(
                    &context,
                    &goal,
                    &premises,
                    &axioms,
                    &bound.proof,
                )
                .unwrap();
            } else {
                assert_ne!(bound.proof.conclusion, goal);
                assert!(prover.prove(&goal).is_err());
            }
        }
    }
}

#[test]
fn a_strict_comparison_proves_the_same_order_on_widened_results() {
    let narrow = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let wide = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(narrow);
    let mut values = IdTable::default();
    let [left, right] = [0, 1].map(|position| {
        let id = values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        });
        ScalarTerm::integer_widen(narrow, wide, ScalarTerm::value(id, scalar_type)).unwrap()
    });
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let guard = Proposition::LessThan(left.clone(), right.clone());
    let goal = Proposition::LessOrEqual(left.clone(), right.clone());
    let premises = [guard];
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &premises, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    proof_admission::accept_proof_evidence(&context, &goal, &premises, &[], &proof).unwrap();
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

    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_scalar = ScalarType::Integer(u64_type);
    let mut values = IdTable::default();
    let [index, offset, length] = [0, 1, 2].map(|position| {
        let id = values.push(ValueRow {
            scalar_type: u64_scalar,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        });
        ScalarTerm::value(id, u64_scalar)
    });
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let lit = |n| ScalarTerm::integer(u64_type, IntegerValue::Unsigned(n)).unwrap();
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
        let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
            .prove(goal)
            .unwrap_or_else(|err| panic!("failed on {assumptions:?} |- {goal:?}: {err}"));
        let accepted =
            proof_admission::accept_proof_evidence(&context, goal, &assumptions, &[], &proof)
                .unwrap();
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
    let i64_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let i64_scalar = ScalarType::Integer(i64_type);
    let mut signed_values = IdTable::default();
    let [a, d, b] = [0, 1, 2].map(|position| {
        let id = signed_values.push(ValueRow {
            scalar_type: i64_scalar,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        });
        ScalarTerm::value(id, i64_scalar)
    });
    let signed_context = PropositionContext::from_value_types(
        signed_values.iter().map(|(id, row)| (id, row.scalar_type)),
    )
    .unwrap();
    let signed_zero = ScalarTerm::integer(i64_type, IntegerValue::Signed(0)).unwrap();
    let signed_sum = ScalarTerm::exact_integer_add(i64_type, a.clone(), d.clone()).unwrap();
    let signed_diff = ScalarTerm::exact_integer_subtract(i64_type, b.clone(), d.clone()).unwrap();
    let signed_goal = Proposition::LessOrEqual(a.clone(), b.clone());
    let signed_strict_goal = Proposition::LessThan(a.clone(), b.clone());
    for unguarded in [
        Proposition::LessThan(signed_sum.clone(), b.clone()),
        Proposition::LessOrEqual(a, signed_diff),
    ] {
        assert!(
            Prover::new(
                &signed_context,
                &[unguarded],
                &[],
                &signed_values,
                &mut activity
            )
            .prove(&signed_goal)
            .is_err()
        );
    }
    let guarded = [
        Proposition::LessThan(signed_sum, b),
        Proposition::LessOrEqual(signed_zero, d),
    ];
    let proof = Prover::new(
        &signed_context,
        &guarded,
        &[],
        &signed_values,
        &mut activity,
    )
    .prove(&signed_strict_goal)
    .unwrap();
    let accepted = proof_admission::accept_proof_evidence(
        &signed_context,
        &signed_strict_goal,
        &guarded,
        &[],
        &proof,
    )
    .unwrap();
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
}

#[test]
fn compound_constant_offsets_tighten_literal_and_chained_bounds_without_poisoning_ssa_results() {
    let mut activity = ProofSearchActivity::default();
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let u8_scalar = ScalarType::Integer(u8_type);
    let mut values = IdTable::default();
    let [index_id, limit_id, count_id, next_id] = [
        ValueOrigin::MachineParameter { position: 0 },
        ValueOrigin::MachineParameter { position: 1 },
        ValueOrigin::MachineParameter { position: 2 },
        ValueOrigin::Operation(OperationId::new(1).unwrap()),
    ]
    .map(|origin| {
        values.push(ValueRow {
            scalar_type: u8_scalar,
            origin,
            rigid: None,
        })
    });
    let [index, limit, count, next] =
        [index_id, limit_id, count_id, next_id].map(|id| ScalarTerm::value(id, u8_scalar));
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let lit = |n| ScalarTerm::integer(u8_type, IntegerValue::Unsigned(n)).unwrap();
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
        proof_admission::accept_proof_evidence(
            &context,
            &exact_goal,
            &assumptions,
            &[],
            &bound.proof,
        )
        .unwrap();
    }
    let proof = prover.prove(&exact_goal).unwrap();
    proof_admission::accept_proof_evidence(&context, &exact_goal, &assumptions, &[], &proof)
        .unwrap();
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
        proof_admission::accept_proof_evidence(&context, &goal, &chained, &[], &proof).unwrap();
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
    proof_admission::accept_proof_evidence(
        &context,
        &next_goal,
        &ssa_assumptions,
        &ssa_axioms,
        &proof,
    )
    .unwrap();
}

#[test]
fn numeric_conclusions_use_checked_implications_and_keep_their_premises() {
    let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let mut values = IdTable::default();
    let condition = values.push(ValueRow {
        scalar_type: ScalarType::Boolean,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let read = values.push(ValueRow {
        scalar_type: ScalarType::Integer(byte),
        origin: ValueOrigin::MachineParameter { position: 1 },
        rigid: None,
    });
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let premise = Proposition::Equal(
        ScalarTerm::value(condition, ScalarType::Boolean),
        ScalarTerm::Boolean(true),
    );
    let goal = Proposition::LessOrEqual(
        ScalarTerm::value(read, ScalarType::Integer(byte)),
        ScalarTerm::integer(byte, IntegerValue::Unsigned(127)).unwrap(),
    );
    let implication = Proposition::Implication {
        premise: Box::new(premise.clone()),
        conclusion: Box::new(goal.clone()),
    };
    let assumptions = [premise.clone(), implication.clone()];
    let mut activity = ProofSearchActivity::default();
    let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
        .prove(&goal)
        .unwrap();
    let accepted =
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
    assert_eq!(accepted.assumptions.len(), 2);
    let observed = ScalarTerm::value(read, ScalarType::Integer(byte));
    let literal = ScalarTerm::integer(byte, IntegerValue::Unsigned(7)).unwrap();
    let equality = Proposition::Equal(observed.clone(), literal.clone());
    let reversed = [
        premise.clone(),
        Proposition::Implication {
            premise: Box::new(premise.clone()),
            conclusion: Box::new(Proposition::Equal(literal, observed)),
        },
    ];
    let proof = Prover::new(&context, &reversed, &[], &values, &mut activity)
        .prove(&equality)
        .unwrap();
    let accepted =
        proof_admission::accept_proof_evidence(&context, &equality, &reversed, &[], &proof)
            .unwrap();
    assert_eq!(accepted.assumptions.len(), 2);

    for missing in [
        vec![premise],
        vec![implication],
        vec![Proposition::Implication {
            premise: Box::new(goal.clone()),
            conclusion: Box::new(goal.clone()),
        }],
    ] {
        assert!(
            Prover::new(&context, &missing, &[], &values, &mut activity)
                .prove(&goal)
                .is_err()
        );
    }
}

#[test]
fn irrelevant_subtraction_endpoints_do_not_start_sign_searches() {
    let integer = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [subject, other] = [0, 1].map(|position| {
        let id = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        });
        ScalarTerm::value(id, scalar)
    });
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let ScalarTerm::Value { id, .. } = subject else {
        unreachable!();
    };
    let three = ScalarTerm::integer(integer, IntegerValue::Signed(3)).unwrap();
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let id = values.push(ValueRow {
        scalar_type: scalar,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
    let goal = Proposition::LessOrEqual(
        ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).unwrap(),
        ScalarTerm::value(id, scalar),
    );
    let mut activity = ProofSearchActivity::default();
    let proof = Prover::new(&context, &[], &[], &values, &mut activity)
        .prove(&goal)
        .unwrap();
    assert!(matches!(
        proof.rule,
        ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound)
    ));
    let accepted =
        proof_admission::accept_proof_evidence(&context, &goal, &[], &[], &proof).unwrap();
    assert!(accepted.assumptions.is_empty());
    assert!(accepted.semantic_axioms.is_empty());

    let signed = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let scalar = ScalarType::Integer(signed);
    let mut values = IdTable::default();
    let id = values.push(ValueRow {
        scalar_type: scalar,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
    let goal = Proposition::LessOrEqual(
        ScalarTerm::integer(signed, IntegerValue::Signed(0)).unwrap(),
        ScalarTerm::value(id, scalar),
    );
    assert!(
        Prover::new(&context, &[], &[], &values, &mut activity)
            .prove(&goal)
            .is_err()
    );
}

#[test]
fn falsehood_implications_do_not_restart_the_same_contradiction_search() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let id = values.push(ValueRow {
        scalar_type: scalar,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let context = PropositionContext::from_value_types([(id, scalar)]).unwrap();
    let value = ScalarTerm::value(id, scalar);
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
    let premise = Proposition::LessOrEqual(value.clone(), literal(3));
    let excludes = Proposition::Implication {
        premise: Box::new(premise.clone()),
        conclusion: Box::new(Proposition::Falsehood),
    };
    let mut activity = ProofSearchActivity::default();
    assert!(
        Prover::new(
            &context,
            std::slice::from_ref(&excludes),
            &[],
            &values,
            &mut activity,
        )
        .prove(&Proposition::Falsehood)
        .is_err()
    );
    assert_eq!(activity.contradiction_searches, 1);

    // A proved antecedent still eliminates its implication, with both actual
    // assumptions cited in the proof evidence.
    let assumptions = [excludes.clone(), premise];
    let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
        .prove(&Proposition::Falsehood)
        .unwrap();
    let accepted = proof_admission::accept_proof_evidence(
        &context,
        &Proposition::Falsehood,
        &assumptions,
        &[],
        &proof,
    )
    .unwrap();
    assert_eq!(accepted.assumptions.len(), 2);

    // The outer contradiction pass remains available when a different pair
    // of arithmetic assumptions contradicts. No antecedent proves itself.
    let assumptions = [
        excludes,
        Proposition::LessOrEqual(value.clone(), literal(5)),
        Proposition::LessOrEqual(literal(8), value),
    ];
    let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
        .prove(&Proposition::Falsehood)
        .unwrap();
    proof_admission::accept_proof_evidence(
        &context,
        &Proposition::Falsehood,
        &assumptions,
        &[],
        &proof,
    )
    .unwrap();
}

#[test]
fn contradictory_strict_orders_discharge_an_unrelated_goal_with_an_admitted_proof_evidence() {
    use semantic_vocabulary::{IntegerType, IntegerValue};
    let mut activity = ProofSearchActivity::default();
    let signed = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let scalar = ScalarType::Integer(signed);
    let mut values = IdTable::default();
    let [x, y, z] = [1, 2, 3].map(|raw| {
        let id = values.push(ValueRow {
            scalar_type: scalar,
            origin: ValueOrigin::Operation(OperationId::new(raw).unwrap()),
            rigid: None,
        });
        ScalarTerm::value(id, scalar)
    });
    let literal = |n: i128| {
        ScalarTerm::integer(
            signed,
            IntegerValue::for_sign(IntegerSign::Signed, n).unwrap(),
        )
        .unwrap()
    };
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                .unwrap();
        }
    }
}

#[test]
fn dense_order_arrivals_copy_only_the_bounds_the_proof_evidence_uses() {
    // The relations have quadratic size, but they all carry the same endpoint.
    // Replaying equal endpoints must not copy a growing proof evidence record per edge.
    for count in [4, 8, 16] {
        let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let scalar_type = ScalarType::Integer(integer);
        let mut values = IdTable::default();
        let inputs: Vec<_> = (0..count)
            .map(|position| {
                let id = values.push(ValueRow {
                    scalar_type,
                    origin: ValueOrigin::MachineParameter {
                        position: position as u32,
                    },
                    rigid: None,
                });
                ScalarTerm::value(id, scalar_type)
            })
            .collect();
        let context = PropositionContext::from_value_types(
            values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();
        let limit = ScalarTerm::integer(integer, IntegerValue::Unsigned(9)).unwrap();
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
        let accepted =
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                .unwrap();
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
            assert!(
                Prover::new(
                    &context,
                    &assumptions[1..],
                    &[],
                    &values,
                    &mut ProofSearchActivity::default(),
                )
                .prove(&goal)
                .is_err()
            );
        }
    }
}

#[test]
fn an_undecided_comparison_does_not_copy_its_endpoint_proofs() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [left_id, right_id] = [0, 1].map(|position| {
        values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        })
    });
    let left = ScalarTerm::value(left_id, scalar_type);
    let right = ScalarTerm::value(right_id, scalar_type);
    let limit = ScalarTerm::integer(integer, IntegerValue::Unsigned(8)).unwrap();
    let assumptions = [
        Proposition::LessOrEqual(left.clone(), limit.clone()),
        Proposition::LessOrEqual(limit, right.clone()),
    ];
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
    let accepted =
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [subject_id, limit_id, offset_id] = [0, 1, 2].map(|position| {
        values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        })
    });
    let [subject, limit, offset] =
        [subject_id, limit_id, offset_id].map(|id| ScalarTerm::value(id, scalar_type));
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let literal = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();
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
    let accepted =
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let inputs: Vec<_> = (0..2)
        .map(|position| {
            let id = values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            });
            ScalarTerm::value(id, scalar_type)
        })
        .collect();
    let (left, right) = (&inputs[0], &inputs[1]);
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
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
            let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
                .prove(&goal)
                .unwrap();
            let accepted =
                proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                    .unwrap();
            assert!(accepted.assumptions.iter().any(|used| used.index == 0));
            assert!(accepted.assumptions.iter().any(|used| used.index == 1));
            let beyond = match direction {
                Direction::Upper => endpoint - 1,
                Direction::Lower => endpoint + 1,
            };
            let unproved = Prover::oriented(subject, literal(beyond), direction);
            assert!(
                Prover::new(&context, &assumptions, &[], &values, &mut activity)
                    .prove(&unproved)
                    .is_err()
            );
        }
    }
}

/// A value-to-value order cannot finish `refute`'s existing closed-endpoint
/// chain. Refusing before the opposite search must copy no bound evidence.
#[test]
fn refutation_without_a_closed_endpoint_skips_bound_work() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let inputs: Vec<_> = (0..2)
        .map(|position| {
            let id = values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            });
            ScalarTerm::value(id, scalar_type)
        })
        .collect();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let inputs: Vec<_> = (0..2)
        .map(|position| {
            let id = values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            });
            ScalarTerm::value(id, scalar_type)
        })
        .collect();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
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
        let mut activity = ProofSearchActivity::default();
        let proof = Prover::new(&context, &assumptions, &[], &values, &mut activity)
            .prove(&Proposition::Falsehood)
            .unwrap();
        let accepted = proof_admission::accept_proof_evidence(
            &context,
            &Proposition::Falsehood,
            &assumptions,
            &[],
            &proof,
        )
        .unwrap();
        let mut cited: Vec<_> = accepted.assumptions.iter().map(|used| used.index).collect();
        cited.sort_unstable();
        assert_eq!(cited, [1, 2]);
        assert!(accepted.semantic_axioms.is_empty());
        for missing in [1, 2] {
            let mut remaining = assumptions.clone();
            remaining.remove(missing);
            assert!(
                Prover::new(
                    &context,
                    &remaining,
                    &[],
                    &values,
                    &mut ProofSearchActivity::default(),
                )
                .prove(&Proposition::Falsehood)
                .is_err()
            );
        }
    }
}

#[test]
fn a_compound_direct_endpoint_tightens_a_raw_tie_by_its_strict_step() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [subject_id, limit_id, offset_id] = [0, 1, 2].map(|position| {
        values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        })
    });
    let [subject, limit, offset] =
        [subject_id, limit_id, offset_id].map(|id| ScalarTerm::value(id, scalar_type));
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let literal = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();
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
    let accepted =
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let [subject_id, limit_id, offset_id] = [0, 1, 2].map(|position| {
        values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        })
    });
    let [subject, limit, offset] =
        [subject_id, limit_id, offset_id].map(|id| ScalarTerm::value(id, scalar_type));
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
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
    let accepted =
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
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
            let accepted =
                proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                    .unwrap();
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut parameter = |position| {
        values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        })
    };
    let (x, y) = (parameter(0), parameter(1));
    let literal = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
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
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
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
    let ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar = ScalarType::Integer(ty);
    let mut values = IdTable::default();
    let id = values.push(ValueRow {
        scalar_type: scalar,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let tag = values.push(ValueRow {
        scalar_type: ScalarType::Boolean,
        origin: ValueOrigin::MachineParameter { position: 1 },
        rigid: None,
    });
    let ctx =
        PropositionContext::from_value_types(values.iter().map(|(v, row)| (v, row.scalar_type)))
            .unwrap();
    let x = ScalarTerm::value(id, scalar);
    let b = |v| {
        Proposition::Equal(
            ScalarTerm::value(tag, ScalarType::Boolean),
            ScalarTerm::Boolean(v),
        )
    };
    let lit = |n| ScalarTerm::integer(ty, IntegerValue::Unsigned(n)).unwrap();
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
        let mut prover = Prover::new(&ctx, &assumptions, &[], &values, &mut activity);
        let found = prover.literal_bounds(id);
        let proved = prover.prove(&required).ok().is_some_and(|proof| {
            proof_admission::accept_proof_evidence(&ctx, &required, &assumptions, &[], &proof)
                .is_ok()
        });
        assert_eq!(found, expected, "{assumptions:?}");
        assert!(proved, "{required:?}");
    }
}

#[test]
fn equal_strides_prove_the_cross_product_only_with_both_footprints() {
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let values = IdTable::from_rows((0..6).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type: ScalarType::Integer(ty),
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let scalar = |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(ty));
    let term = |id| IntegerMathTerm::embed(scalar(id)).unwrap();
    let mul = |left, right| IntegerMathTerm::Multiply(Box::new(left), Box::new(right));
    let footprint = |bytes, count, stride| {
        Proposition::IntegerMathEqual(term(bytes), mul(term(count), term(stride)))
    };
    let goal = Proposition::IntegerMathEqual(mul(term(1), term(4)), mul(term(3), term(2)));
    // Bytes/count of the first and second run, followed by two independent strides.
    let left = footprint(1, 2, 5);
    let singleton = Proposition::Equal(
        scalar(4),
        ScalarTerm::integer(ty, IntegerValue::Unsigned(1)).unwrap(),
    );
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
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let values = IdTable::from_rows((0..8u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type: ScalarType::Integer(ty),
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let scalar = |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(ty));
    let term = |id| IntegerMathTerm::embed(scalar(id)).unwrap();
    let add = |left, right| IntegerMathTerm::Add(Box::new(left), Box::new(right));
    let lit = |value| ScalarTerm::integer(ty, IntegerValue::Unsigned(value)).unwrap();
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
    let accepted =
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
    let used: Vec<usize> = accepted.assumptions.iter().map(|used| used.index).collect();
    assert_eq!(used, vec![0, 1, 2]);
}

#[test]
fn branch_refutation_offsets_assumption_index_for_restated_math_bound() {
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let values = IdTable::from_rows((0..3u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type: ScalarType::Integer(ty),
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let scalar = |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(ty));
    let term = |id| IntegerMathTerm::embed(scalar(id)).unwrap();
    let add = |left, right| IntegerMathTerm::Add(Box::new(left), Box::new(right));
    let lit = |value| ScalarTerm::integer(ty, IntegerValue::Unsigned(value)).unwrap();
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
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
}

#[test]
fn unit_disjunction_pre_refutation_offsets_assumption_index_for_restated_order() {
    let ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    let values = IdTable::from_rows((0..2u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let scalar = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar_type);
    let term = |id| IntegerMathTerm::embed(scalar(id)).unwrap();
    let lit =
        |value: i64| ScalarTerm::integer(ty, IntegerValue::Signed(i128::from(value))).unwrap();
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
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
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
    let ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let values = IdTable::<ValueId, ValueRow>::default();
    let context = PropositionContext::default();
    let byte = |value| ScalarTerm::integer(ty, IntegerValue::Unsigned(value)).unwrap();
    let within = |low, high| {
        Proposition::Conjunction(vec![
            Proposition::LessOrEqual(byte(low), byte(0)),
            Proposition::LessOrEqual(byte(0), byte(high)),
        ])
    };
    let case = |lead, conclusion| Proposition::Implication {
        premise: Box::new(Proposition::Equal(byte(lead), byte(0))),
        conclusion: Box::new(conclusion),
    };
    let continuation = |premise, conclusion| Proposition::Implication {
        premise: Box::new(premise),
        conclusion: Box::new(conclusion),
    };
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
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &[], &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    proof_admission::accept_proof_evidence(&context, &goal, &[], &[], &proof).unwrap();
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
            let ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
            let scalar_type = ScalarType::Integer(ty);
            let values = IdTable::from_rows((0..=depth + 1).map(|position| {
                (
                    ValueId::new(u64::from(position) + 1).unwrap(),
                    ValueRow {
                        scalar_type,
                        origin: ValueOrigin::MachineParameter { position },
                        rigid: None,
                    },
                )
            }))
            .unwrap();
            let context = PropositionContext::from_value_types(
                values.iter().map(|(id, row)| (id, row.scalar_type)),
            )
            .unwrap();
            let vid = |index: u32| ValueId::new(u64::from(index) + 1).unwrap();
            let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
            let lit = |value: i128| ScalarTerm::integer(ty, IntegerValue::Signed(value)).unwrap();
            let one_term = scalar(depth + 1);
            let mut assumptions = Vec::with_capacity(depth as usize + 3);
            assumptions.push(Proposition::Equal(one_term.clone(), lit(1)));
            assumptions.push(Proposition::LessOrEqual(lit(0), scalar(0)));
            assumptions.push(Proposition::LessOrEqual(scalar(0), lit(10)));
            for step in 0..depth {
                let sum =
                    ScalarTerm::saturating_integer_add(ty, scalar(step), one_term.clone()).unwrap();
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
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                .unwrap();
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
            let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
            let scalar_type = ScalarType::Integer(ty);
            let values = IdTable::from_rows((0..=depth).map(|position| {
                (
                    ValueId::new(u64::from(position) + 1).unwrap(),
                    ValueRow {
                        scalar_type,
                        origin: ValueOrigin::MachineParameter { position },
                        rigid: None,
                    },
                )
            }))
            .unwrap();
            let context = PropositionContext::from_value_types(
                values.iter().map(|(id, row)| (id, row.scalar_type)),
            )
            .unwrap();
            let vid = |index: u32| ValueId::new(u64::from(index) + 1).unwrap();
            let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
            let lit = |value: u128| ScalarTerm::integer(ty, IntegerValue::Unsigned(value)).unwrap();
            let mut assumptions = Vec::with_capacity(depth as usize + 1);
            assumptions.push(Proposition::Equal(scalar(0), lit(0)));
            for step in 0..depth {
                let sum = ScalarTerm::wrapping_integer_add(ty, scalar(step), lit(1)).unwrap();
                let cast = ScalarTerm::integer_exact_cast(ty, ty, sum).unwrap();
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
    let mut add_value = |origin| {
        values.push(ValueRow {
            scalar_type,
            origin,
            rigid: None,
        })
    };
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
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    // 1: base, 2: addend, 3: sum (= base + addend), 4: outer_limit, 5: guard_limit
    let values = IdTable::from_rows((0..5u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit =
        |value: u64| ScalarTerm::integer(ty, IntegerValue::Unsigned(u128::from(value))).unwrap();
    let exact_sum = ScalarTerm::exact_integer_add(ty, scalar(1), scalar(2)).unwrap();

    let base_assumptions = vec![
        Proposition::Equal(scalar(3), exact_sum),
        Proposition::LessOrEqual(scalar(2), lit(16)),
        Proposition::LessOrEqual(scalar(1), scalar(3)),
    ];
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
    proof_admission::accept_proof_evidence(&context, &goal, &positive_assumptions, &[], &proof)
        .unwrap();
}

#[test]
fn mutual_open_sum_cycle_terminates_cleanly_at_landing_limit() {
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    // 1: x, 2: y, 3: step_one (= 1), 4: x_plus (= y + 1), 5: y_plus (= x + 1), 6: limit
    let values = IdTable::from_rows((0..6u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit =
        |value: u64| ScalarTerm::integer(ty, IntegerValue::Unsigned(u128::from(value))).unwrap();

    let x_eq = ScalarTerm::exact_integer_add(ty, scalar(2), lit(1)).unwrap();
    let y_eq = ScalarTerm::exact_integer_add(ty, scalar(1), lit(1)).unwrap();
    let mut assumptions = vec![
        Proposition::Equal(scalar(4), x_eq),
        Proposition::Equal(scalar(5), y_eq),
        Proposition::LessOrEqual(scalar(1), scalar(4)),
        Proposition::LessOrEqual(scalar(2), scalar(5)),
        Proposition::LessOrEqual(scalar(3), lit(10)),
        Proposition::LessOrEqual(lit(10), scalar(6)),
    ];
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();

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
    proof_admission::accept_proof_evidence(&context, &provable, &assumptions, &[], &proof).unwrap();

    // Even when `x <= limit` becomes provable under a branch/different prover with `x <= 5`,
    // clean failure caching on truncated searches must not reject a direct fact.
    assumptions.push(Proposition::LessOrEqual(scalar(1), scalar(3)));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&unprovable).unwrap();
    proof_admission::accept_proof_evidence(&context, &unprovable, &assumptions, &[], &proof)
        .unwrap();
}

#[test]
fn nested_interior_sum_edges_do_not_recurse_reentrantly() {
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    let mut values = IdTable::default();
    let mut next_param = |position: u32| {
        let id = values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        });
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
    for i in 0..6 {
        let gap =
            ScalarTerm::exact_integer_subtract(ty, ends[i].clone(), starts[i].clone()).unwrap();
        let sum = ScalarTerm::exact_integer_add(ty, starts[i].clone(), offsets[i].clone()).unwrap();
        assumptions.push(Proposition::LessOrEqual(starts[i].clone(), ends[i].clone()));
        assumptions.push(Proposition::LessOrEqual(counts[i].clone(), gap));
        assumptions.push(Proposition::LessOrEqual(
            offsets[i].clone(),
            counts[i].clone(),
        ));
        assumptions.push(Proposition::Equal(sums[i].clone(), sum));
        if i + 1 < 6 {
            assumptions.push(Proposition::LessOrEqual(
                ends[i].clone(),
                sums[i + 1].clone(),
            ));
        }
    }
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();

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
    proof_admission::accept_proof_evidence(&context, &provable, &assumptions, &[], &proof).unwrap();
}

#[test]
fn unanimous_disjunction_arm_bounds_discharge_sum_without_splitting() {
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    // 1: x, 2: y, 3: base (24 | 54 | 84), 4: delta (0 | 62),
    // 5: x_low (x & 1), 6: scaled_x (40 * x_low), 7: base_plus (base + scaled_x),
    // 8: value (base_plus + delta), 9: y_low (y & 1), 10: scaled_value (4 * value),
    // 11: sample (scaled_value + y_low), 12..=13: irrelevant flag / aux
    let mut rows: Vec<(ValueId, ValueRow)> = (0..11u32)
        .map(|position| {
            (
                ValueId::new(u64::from(position) + 1).unwrap(),
                ValueRow {
                    scalar_type,
                    origin: ValueOrigin::MachineParameter { position },
                    rigid: None,
                },
            )
        })
        .collect();
    rows.push((
        ValueId::new(12).unwrap(),
        ValueRow {
            scalar_type: ScalarType::Boolean,
            origin: ValueOrigin::MachineParameter { position: 11 },
            rigid: None,
        },
    ));
    let values = IdTable::from_rows(rows).unwrap();
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit =
        |value: u64| ScalarTerm::integer(ty, IntegerValue::Unsigned(u128::from(value))).unwrap();
    let flag = ScalarTerm::value(vid(12), ScalarType::Boolean);

    let x_low_expr = ScalarTerm::IntegerBitwiseAnd {
        scalar_type: ty,
        left: Box::new(scalar(1)),
        right: Box::new(lit(1)),
    };
    let y_low_expr = ScalarTerm::IntegerBitwiseAnd {
        scalar_type: ty,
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
        Proposition::Equal(scalar(5), x_low_expr),
        Proposition::Equal(
            scalar(6),
            ScalarTerm::exact_integer_multiply(ty, lit(40), scalar(5)).unwrap(),
        ),
        Proposition::Equal(
            scalar(7),
            ScalarTerm::exact_integer_add(ty, scalar(3), scalar(6)).unwrap(),
        ),
        Proposition::Equal(
            scalar(8),
            ScalarTerm::exact_integer_add(ty, scalar(7), scalar(4)).unwrap(),
        ),
        Proposition::Equal(scalar(9), y_low_expr),
        Proposition::Equal(
            scalar(10),
            ScalarTerm::exact_integer_multiply(ty, lit(4), scalar(8)).unwrap(),
        ),
        Proposition::Equal(
            scalar(11),
            ScalarTerm::exact_integer_add(ty, scalar(10), scalar(9)).unwrap(),
        ),
    ];
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();

    // Positive twin: 4 * (84 + 40*1 + 62) + 1 = 745, proved with zero disjunction splits.
    let valid_goal = Proposition::LessOrEqual(scalar(11), lit(745));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&valid_goal).unwrap();
    assert_eq!(prover.activity.disjunction_materializations, 0);
    proof_admission::accept_proof_evidence(&context, &valid_goal, &assumptions, &[], &proof)
        .unwrap();

    // Negative twin: 744 is 1 below the worst-case arm sum and must be rejected.
    let too_tight = Proposition::LessOrEqual(scalar(11), lit(744));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert!(prover.prove(&too_tight).is_err());
}

#[test]
fn disjunction_arm_bounds_compose_with_other_disjunctions() {
    let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let value_id = |position| ValueId::new(u64::from(position) + 1).unwrap();
    let values = IdTable::from_rows((0..3).map(|position| {
        (
            value_id(position),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let value = |position| ScalarTerm::value(value_id(position), scalar_type);
    let literal = |number| ScalarTerm::integer(integer, IntegerValue::Signed(number)).unwrap();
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
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &bound.proof)
            .unwrap();
    }

    let too_tight = Proposition::LessOrEqual(value(2), literal(17));
    assert!(prover.prove(&too_tight).is_err());
}

#[test]
fn linear_equations_preserve_weighted_decimal_budget() {
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    let values = IdTable::from_rows((0..4u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
                .unwrap();
        }
    }
}

#[test]
fn linear_order_proves_multi_stride_sum_and_subtract_headroom() {
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    // 1: stride, 2: len, 3: length, 4..=9: s2..=s7, 10: end2 (s2 + len), 11: end7 (s7 + len)
    let values = IdTable::from_rows((0..11u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit =
        |value: u64| ScalarTerm::integer(ty, IntegerValue::Unsigned(u128::from(value))).unwrap();

    let s2_def = ScalarTerm::exact_integer_add(ty, scalar(1), scalar(1)).unwrap();
    let s3_def = ScalarTerm::exact_integer_add(ty, scalar(4), scalar(1)).unwrap();
    let s4_def = ScalarTerm::exact_integer_add(ty, scalar(5), scalar(1)).unwrap();
    let s5_def = ScalarTerm::exact_integer_add(ty, scalar(6), scalar(1)).unwrap();
    let s6_def = ScalarTerm::exact_integer_add(ty, scalar(7), scalar(1)).unwrap();
    let s7_def = ScalarTerm::exact_integer_add(ty, scalar(8), scalar(1)).unwrap();
    let end2_def = ScalarTerm::exact_integer_add(ty, scalar(4), scalar(2)).unwrap();
    let end7_def = ScalarTerm::exact_integer_add(ty, scalar(9), scalar(2)).unwrap();
    let seven_stride_plus_len = ScalarTerm::exact_integer_add(
        ty,
        ScalarTerm::exact_integer_multiply(ty, lit(7), scalar(1)).unwrap(),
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
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();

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
    proof_admission::accept_proof_evidence(&context, &goal2, &req_assumptions, &[], &proof2)
        .unwrap();
    proof_admission::accept_proof_evidence(&context, &goal7, &req_assumptions, &[], &proof7)
        .unwrap();

    // Negative twin 1: `6 * stride + len <= length` does NOT prove `s7 + len <= length`.
    let six_stride_plus_len = ScalarTerm::exact_integer_add(
        ty,
        ScalarTerm::exact_integer_multiply(ty, lit(6), scalar(1)).unwrap(),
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
        ScalarTerm::exact_integer_subtract(ty, scalar(3), scalar(2)).unwrap(),
    ));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &guard_assumptions, &[], &values, &mut activity);
    let proof_guard = prover.prove(&goal2).unwrap();
    proof_admission::accept_proof_evidence(&context, &goal2, &guard_assumptions, &[], &proof_guard)
        .unwrap();

    // Negative twin 2: `stride <= length - len` only covers `s1`, not `s2`.
    let mut short_guard = base_defs;
    short_guard.push(Proposition::LessOrEqual(
        scalar(1),
        ScalarTerm::exact_integer_subtract(ty, scalar(3), scalar(2)).unwrap(),
    ));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &short_guard, &[], &values, &mut activity);
    assert!(prover.prove(&goal2).is_err());
}

#[test]
fn signed_multi_stride_requires_nonnegative_stride_proof() {
    let ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    // 1: stride (i64, possibly negative), 2: len, 3: length, 4: s2 (= stride + stride), 5: s2 + len
    let values = IdTable::from_rows((0..5u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let vid = |index: u32| ValueId::new(u64::from(index)).unwrap();
    let scalar = |index: u32| ScalarTerm::value(vid(index), scalar_type);
    let lit = |value: i128| ScalarTerm::integer(ty, IntegerValue::Signed(value)).unwrap();
    let five_stride_plus_len = ScalarTerm::exact_integer_add(
        ty,
        ScalarTerm::exact_integer_multiply(ty, lit(5), scalar(1)).unwrap(),
        scalar(2),
    )
    .unwrap();
    let assumptions = vec![
        Proposition::Equal(
            scalar(4),
            ScalarTerm::exact_integer_add(ty, scalar(1), scalar(1)).unwrap(),
        ),
        Proposition::Equal(
            scalar(5),
            ScalarTerm::exact_integer_add(ty, scalar(4), scalar(2)).unwrap(),
        ),
        Proposition::LessOrEqual(five_stride_plus_len, scalar(3)),
    ];
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let goal = Proposition::LessOrEqual(scalar(5), scalar(3));

    // Negative twin: without `0 <= stride`, `5 * (-1) + len < 2 * (-1) + len`.
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    assert!(prover.prove(&goal).is_err());

    // Positive twin: once `0 <= stride` is known, `s2 + len <= 5 * stride + len <= length`.
    let mut positive = assumptions;
    positive.push(Proposition::LessOrEqual(lit(0), scalar(1)));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &positive, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    proof_admission::accept_proof_evidence(&context, &goal, &positive, &[], &proof).unwrap();
}

// A fixed-array UTF-8 obligation expands to several implications per byte
// whose antecedents (`0xC2 <= b && b <= 0xDF`, `b == 0xE0`, etc.) contradict
// `b <= 0x7F` (`AsciiOnly`). Refuting those antecedents in place avoids
// cloning every fact per implication in `prove_under`, while a byte whose
// bound still admits the antecedent must remain refused.
#[test]
fn vacuous_implication_premises_refute_in_place_without_exhausting_steps() {
    let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(byte);
    let count = 31u32;
    let extra = 40u32;
    let values = IdTable::from_rows((0..(count + extra)).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
            rules.push(Proposition::Implication {
                premise: Box::new(Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(lit(low), b.clone()),
                    Proposition::LessOrEqual(b.clone(), lit(high)),
                ])),
                conclusion: Box::new(Proposition::Falsehood),
            });
        }
        for exact in [0xE0, 0xED, 0xF0, 0xF4] {
            rules.push(Proposition::Implication {
                premise: Box::new(Proposition::Equal(b.clone(), lit(exact))),
                conclusion: Box::new(Proposition::Falsehood),
            });
        }
    }
    let goal = Proposition::Conjunction(rules);

    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover.prove(&goal).unwrap();
    assert!(!prover.steps_exhausted());
    assert_eq!(activity.started, 1);
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();

    // Negative twin: relaxing byte 0 to `<= 0xE0` leaves `b0 == 0xE0` possible.
    let mut negative = assumptions;
    negative[0] = Proposition::LessOrEqual(term(0), lit(0xE0));
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &negative, &[], &values, &mut activity);
    assert!(prover.prove(&goal).is_err());
}

/// Unit-propagatable disjunctions (including an unsigned `stride < 0 || 0 < stride`
/// disequality connected through an equality) collapse linearly before the prover
/// branches on undecided disjunctions that appear earlier in `facts`.
#[test]
fn unit_disjunctions_propagate_before_exponential_branching() {
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    // 0: stride, 1: storage_len, 2: merged_base, 3: expected_base, 4..16: distractors
    let total = 16u32;
    let values = IdTable::from_rows((0..total).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let term =
        |index: u32| ScalarTerm::value(ValueId::new(u64::from(index) + 1).unwrap(), scalar_type);
    let lit =
        |value: u64| ScalarTerm::integer(ty, IntegerValue::Unsigned(u128::from(value))).unwrap();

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
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();

    // Negative twin: without `stride != 0`, `storage_len == 0` stays possible
    // and `merged_base == expected_base` must not be proved.
    let mut negative = assumptions;
    negative.remove(negative.len() - 2);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &negative, &[], &values, &mut activity);
    assert!(prover.prove(&goal).is_err());
}

#[test]
fn repeated_refutation_checks_preserve_scoped_bounds_and_unit_disjunction_state() {
    let ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    let values = IdTable::from_rows((0..4u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let term =
        |index: u32| ScalarTerm::value(ValueId::new(u64::from(index) + 1).unwrap(), scalar_type);
    let lit =
        |value: i64| ScalarTerm::integer(ty, IntegerValue::Signed(i128::from(value))).unwrap();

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

    let first = Proposition::Implication {
        premise: Box::new(Proposition::LessOrEqual(y.clone(), lit(5))),
        conclusion: Box::new(Proposition::LessOrEqual(lit(99), z.clone())),
    };
    let proof1 = prover.prove(&first).unwrap();
    proof_admission::accept_proof_evidence(&context, &first, &assumptions, &[], &proof1).unwrap();
    assert!(!prover.scoped_bounds.is_empty());

    let second = Proposition::Implication {
        premise: Box::new(Proposition::LessOrEqual(y.clone(), lit(4))),
        conclusion: Box::new(Proposition::LessOrEqual(lit(77), z.clone())),
    };
    let proof2 = prover.prove(&second).unwrap();
    proof_admission::accept_proof_evidence(&context, &second, &assumptions, &[], &proof2).unwrap();

    let unit_goal = Proposition::LessOrEqual(lit(1), z.clone());
    let proof3 = prover.prove(&unit_goal).unwrap();
    proof_admission::accept_proof_evidence(&context, &unit_goal, &assumptions, &[], &proof3)
        .unwrap();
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
    assert_eq!(
        prover.prove(&false_conj).unwrap_err(),
        "the instantiated fact is structurally false"
    );
}

#[test]
fn interior_sum_edges_memoize_without_exhausting_step_budget() {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_scalar = ScalarType::Integer(u64_ty);
    let mut values = IdTable::default();
    let mut next_param = |position: u32| {
        let id = values.push(ValueRow {
            scalar_type: u64_scalar,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        });
        ScalarTerm::value(id, u64_scalar)
    };
    let src_len = next_param(0);
    let block_start = next_param(1);
    let block_end = next_param(2);
    let cap_ok = next_param(3);
    let cap_too_large = next_param(4);
    let end_pos = next_param(5);
    let raw_len = next_param(6);
    let gap = next_param(7);
    let bool_terms: Vec<_> = (0..8u32)
        .map(|i| {
            let id = values.push(ValueRow {
                scalar_type: ScalarType::Boolean,
                origin: ValueOrigin::MachineParameter { position: 8 + i },
                rigid: None,
            });
            ScalarTerm::value(id, ScalarType::Boolean)
        })
        .collect();

    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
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
            Proposition::LessOrEqual(block_end.clone(), src_len.clone()),
            Proposition::LessOrEqual(src_len.clone(), lit(1_073_741_824)),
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
        for b in &bool_terms {
            assumptions.push(Proposition::Disjunction(vec![
                Proposition::Equal(b.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(b.clone(), ScalarTerm::Boolean(false)),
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
    proof_admission::accept_proof_evidence(&context, &goal, &positive, &pos_axioms, &proof)
        .unwrap();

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
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    let values = IdTable::from_rows((0..4u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let v0 = ValueId::new(1).unwrap();
    let v1 = ValueId::new(2).unwrap();
    let v2 = ValueId::new(3).unwrap();
    let v3 = ValueId::new(4).unwrap();
    let t0 = ScalarTerm::value(v0, scalar_type);
    let t1 = ScalarTerm::value(v1, scalar_type);
    let t2 = ScalarTerm::value(v2, scalar_type);
    let t3 = ScalarTerm::value(v3, scalar_type);
    let lit = |value: u128| ScalarTerm::integer(ty, IntegerValue::Unsigned(value)).unwrap();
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
    let ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(ty);
    let values = IdTable::from_rows((0..2u32).map(|position| {
        (
            ValueId::new(u64::from(position) + 1).unwrap(),
            ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            },
        )
    }))
    .unwrap();
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let x = ScalarTerm::value(ValueId::new(1).unwrap(), scalar_type);
    let z = ScalarTerm::value(ValueId::new(2).unwrap(), scalar_type);
    let lit =
        |value: u64| ScalarTerm::integer(ty, IntegerValue::Unsigned(u128::from(value))).unwrap();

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
    proof_admission::accept_proof_evidence(&context, &goal, &positive, &[], &proof).unwrap();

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
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &negative, &[], &values, &mut activity);
    assert!(prover.prove(&goal).is_err());
}

#[test]
fn integer_leaves_require_exact_evidence_before_search() {
    let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut parameter = |position| {
        values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        })
    };
    let first = parameter(0);
    let second = parameter(1);
    let context =
        PropositionContext::from_value_types([(first, scalar_type), (second, scalar_type)])
            .unwrap();
    let value = ScalarTerm::value(first, scalar_type);
    let other = ScalarTerm::value(second, scalar_type);
    let literal = |number| ScalarTerm::integer(integer, IntegerValue::Signed(number)).unwrap();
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
        proof_admission::accept_proof_evidence(&context, &goal, &[], &[], &proof).unwrap();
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
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let flag_id = values.push(ValueRow {
        scalar_type: ScalarType::Boolean,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let mut param = |position| {
        values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        })
    };
    let upper_id = param(1);
    let lower_id = param(2);
    let diff_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::Operation(OperationId::new(1).unwrap()),
        rigid: None,
    });
    let context = PropositionContext::from_value_types([
        (flag_id, ScalarType::Boolean),
        (upper_id, scalar_type),
        (lower_id, scalar_type),
        (diff_id, scalar_type),
    ])
    .unwrap();
    let flag = ScalarTerm::value(flag_id, ScalarType::Boolean);
    let upper = ScalarTerm::value(upper_id, scalar_type);
    let lower = ScalarTerm::value(lower_id, scalar_type);
    let diff = ScalarTerm::value(diff_id, scalar_type);
    let lit = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();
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
    proof_admission::accept_proof_evidence(&context, &goal, &positive_assumptions, &axioms, &proof)
        .unwrap();

    // Negative twin: arm 2 allows `lower == upper`, so `0 < diff` must be refused.
    let negative_assumptions = [negative_split];
    let mut negative_activity = ProofSearchActivity::default();
    let mut negative = Prover::new(
        &context,
        &negative_assumptions,
        &axioms,
        &values,
        &mut negative_activity,
    );
    assert!(negative.prove(&goal).is_err());
}

#[test]
fn guided_boolean_choice_with_ruled_out_branch_literal_finds_open_model() {
    let mut values = IdTable::default();
    let mut bool_param = |position| {
        values.push(ValueRow {
            scalar_type: ScalarType::Boolean,
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        })
    };
    let case_a = bool_param(0);
    let case_b = bool_param(1);
    let case_c = bool_param(2);
    let context = PropositionContext::from_value_types([
        (case_a, ScalarType::Boolean),
        (case_b, ScalarType::Boolean),
        (case_c, ScalarType::Boolean),
    ])
    .unwrap();
    let term = |id| ScalarTerm::value(id, ScalarType::Boolean);
    let is_true = |id| Proposition::Equal(term(id), ScalarTerm::Boolean(true));
    let is_false = |id| Proposition::Equal(term(id), ScalarTerm::Boolean(false));
    let choice = Proposition::Disjunction(vec![is_true(case_a), is_true(case_b), is_true(case_c)]);
    let mutex_ab = Proposition::Implication {
        premise: Box::new(is_true(case_a)),
        conclusion: Box::new(is_false(case_b)),
    };
    let mutex_ac = Proposition::Implication {
        premise: Box::new(is_true(case_a)),
        conclusion: Box::new(is_false(case_c)),
    };
    let mutex_bc = Proposition::Implication {
        premise: Box::new(is_true(case_b)),
        conclusion: Box::new(is_false(case_c)),
    };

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
    let mut closed_activity = ProofSearchActivity::default();
    let mut closed_prover = Prover::new(
        &context,
        &closed_assumptions,
        &[],
        &values,
        &mut closed_activity,
    );
    let proof = closed_prover.prove(&Proposition::Falsehood).unwrap();
    proof_admission::accept_proof_evidence(
        &context,
        &Proposition::Falsehood,
        &closed_assumptions,
        &[],
        &proof,
    )
    .unwrap();
}

#[test]
fn matching_literal_definitions_close_a_later_arm_without_recursive_search() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let mut operation = |index| {
        let id = values.push(ValueRow {
            scalar_type,
            origin: ValueOrigin::Operation(OperationId::new(index).unwrap()),
            rigid: None,
        });
        ScalarTerm::value(id, scalar_type)
    };
    let left = operation(1);
    let right = operation(2);
    let context =
        PropositionContext::from_value_types(values.iter().map(|(id, row)| (id, row.scalar_type)))
            .unwrap();
    let literal = |number| ScalarTerm::integer(integer, IntegerValue::Unsigned(number)).unwrap();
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
    proof_admission::accept_proof_evidence(&context, &goal, &matching, &[], &proof).unwrap();

    // A distinct definition must still fail with the full search budget.
    let different = premises(1);
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &different, &[], &values, &mut activity);
    assert!(prover.prove(&goal).is_err());
    assert!(!prover.steps_exhausted());
}

#[test]
fn fast_transport_exact_preserves_kernel_soundness_on_disjunctions_with_dead_arms() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let flag_id = values.push(ValueRow {
        scalar_type: ScalarType::Boolean,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let input_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 1 },
        rigid: None,
    });
    let alias_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::Operation(OperationId::new(1).unwrap()),
        rigid: None,
    });
    let context = PropositionContext::from_value_types([
        (flag_id, ScalarType::Boolean),
        (input_id, scalar_type),
        (alias_id, scalar_type),
    ])
    .unwrap();
    let flag = ScalarTerm::value(flag_id, ScalarType::Boolean);
    let input = ScalarTerm::value(input_id, scalar_type);
    let alias = ScalarTerm::value(alias_id, scalar_type);
    let lit = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();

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
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions_carried, &[], &values, &mut activity);
    let proof = prover.prove(&goal_carried).unwrap();
    proof_admission::accept_proof_evidence(
        &context,
        &goal_carried,
        &assumptions_carried,
        &[],
        &proof,
    )
    .unwrap();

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
    let mut live_activity = ProofSearchActivity::default();
    let mut live_prover = Prover::new(
        &context,
        &assumptions_live,
        &[],
        &values,
        &mut live_activity,
    );
    let live_proof = live_prover.prove(&dead_sub_goal).unwrap();
    proof_admission::accept_proof_evidence(
        &context,
        &dead_sub_goal,
        &assumptions_live,
        &[],
        &live_proof,
    )
    .unwrap();
}

#[test]
fn unit_disjunction_refute_guard_and_min_integer_fast_paths_preserve_verdicts() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let flag_id = values.push(ValueRow {
        scalar_type: ScalarType::Boolean,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let tag_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 1 },
        rigid: None,
    });
    let result_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 2 },
        rigid: None,
    });
    let context = PropositionContext::from_value_types([
        (flag_id, ScalarType::Boolean),
        (tag_id, scalar_type),
        (result_id, scalar_type),
    ])
    .unwrap();
    let flag = ScalarTerm::value(flag_id, ScalarType::Boolean);
    let tag = ScalarTerm::value(tag_id, scalar_type);
    let result = ScalarTerm::value(result_id, scalar_type);
    let lit = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();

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
    let mut pos_activity = ProofSearchActivity::default();
    let mut pos = Prover::new(
        &context,
        &positive_assumptions,
        &[],
        &values,
        &mut pos_activity,
    );
    let proof = pos.prove(&goal).unwrap();
    proof_admission::accept_proof_evidence(&context, &goal, &positive_assumptions, &[], &proof)
        .unwrap();

    // Negative twin: `tag == 0` leaves `result == 4` unproved.
    let negative_assumptions = [guard_disj, tag_disj, Proposition::Equal(tag, lit(0))];
    let mut neg_activity = ProofSearchActivity::default();
    let mut neg = Prover::new(
        &context,
        &negative_assumptions,
        &[],
        &values,
        &mut neg_activity,
    );
    assert!(neg.prove(&goal).is_err());
}

#[test]
fn open_order_disjunction_unit_propagates_strict_order_from_le() {
    let integer = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let x_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let y_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 1 },
        rigid: None,
    });
    let context =
        PropositionContext::from_value_types([(x_id, scalar_type), (y_id, scalar_type)]).unwrap();
    let tx = ScalarTerm::value(x_id, scalar_type);
    let ty = ScalarTerm::value(y_id, scalar_type);

    let assumptions = [
        Proposition::LessOrEqual(tx.clone(), ty.clone()),
        Proposition::Disjunction(vec![
            Proposition::LessThan(tx.clone(), ty.clone()),
            Proposition::LessThan(ty.clone(), tx.clone()),
        ]),
    ];
    let goal = Proposition::LessThan(tx.clone(), ty.clone());
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover
        .prove(&goal)
        .expect("x <= y && (x < y || y < x) proves x < y");
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();

    let neg_assumptions = [Proposition::Disjunction(vec![
        Proposition::LessThan(tx.clone(), ty.clone()),
        Proposition::LessThan(ty, tx),
    ])];
    let mut neg_activity = ProofSearchActivity::default();
    let mut neg_prover = Prover::new(&context, &neg_assumptions, &[], &values, &mut neg_activity);
    assert!(neg_prover.prove(&goal).is_err());
}

#[test]
fn batch_unit_propagation_unwraps_multiple_disjunctions_with_kernel_accepted_evidence() {
    let integer = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let tag_a = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let tag_b = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 1 },
        rigid: None,
    });
    let tag_c = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 2 },
        rigid: None,
    });
    let sum_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 3 },
        rigid: None,
    });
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
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover
        .prove(&goal)
        .expect("simultaneously unit-propagatable disjunctions prove combined bounds");
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();

    // Negative twin: dropping `tag_c == 3` leaves the third disjunction ambiguous.
    let mut neg_activity = ProofSearchActivity::default();
    let neg_assumptions = [
        assumptions[0].clone(),
        assumptions[1].clone(),
        assumptions[3].clone(),
        assumptions[4].clone(),
        assumptions[5].clone(),
    ];
    let mut neg_prover = Prover::new(&context, &neg_assumptions, &[], &values, &mut neg_activity);
    assert!(neg_prover.prove(&goal).is_err());
}

#[test]
fn wide_disjunction_skips_explicitly_negated_arms_and_still_proves_live_arm() {
    let integer = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let mut values = IdTable::default();
    let tag_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 0 },
        rigid: None,
    });
    let payload_id = values.push(ValueRow {
        scalar_type,
        origin: ValueOrigin::MachineParameter { position: 1 },
        rigid: None,
    });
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
        Proposition::Implication {
            premise: Box::new(Proposition::Equal(tag.clone(), lit(0))),
            conclusion: Box::new(Proposition::Falsehood),
        },
        Proposition::Implication {
            premise: Box::new(Proposition::Equal(tag.clone(), lit(1))),
            conclusion: Box::new(Proposition::Falsehood),
        },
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
    let mut activity = ProofSearchActivity::default();
    let mut prover = Prover::new(&context, &assumptions, &[], &values, &mut activity);
    let proof = prover
        .prove(&goal)
        .expect("live third arm proves wide disjunction after skipping negated arms");
    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();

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
    let mut neg_activity = ProofSearchActivity::default();
    let mut neg_prover = Prover::new(&context, &assumptions, &[], &values, &mut neg_activity);
    assert!(neg_prover.prove(&tighter_goal).is_err());
}
