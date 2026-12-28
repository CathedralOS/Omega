// Integration and unit tests for bounded proof-evidence verification, DAG sharing, trust-closure recording, and default-stack deep derivations.

use crate::bounded_observations::bounded_verification_entries;
use crate::proof::{assumption_proof, semantic_axiom_proof};
use semantic_vocabulary::{
    IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, ScalarTerm, ScalarType,
};
use std::slice::from_ref;

use super::{
    AcceptedPremise, AcceptedProofRule, IntegerAffineBoundConversionError,
    IntegerAffineWitnessError, IntegerCastBoundConversionError, IntegerCastChainWitnessError,
    IntegerCorrelatedForbiddenRootConversionError, IntegerCorrelatedForbiddenRootWitnessError,
    MathematicalCoreDecision, ProofError, ProofNode, ProofRule, Proposition, PropositionContext,
    ValueId, accept_proof_evidence, accept_proof_evidence_with_machine_parameters,
    check_proof_evidence, lift_fixed_integer_relation,
};
use crate::IntegerAffineWitness;
use crate::{
    CorrelatedAffineBranchWitness, IntegerCastChainWitness, IntegerCorrelatedForbiddenRootWitness,
    PrimitiveJudgment, correlated_step, proof_node,
};
use semantic_vocabulary::PropositionId;

fn transport_proof_evidence() -> (PropositionContext, Vec<Proposition>, ProofNode) {
    let integer = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let scalar_type = ScalarType::Integer(integer);
    let source = ValueId::new(1).expect("source");
    let destination = ValueId::new(2).expect("destination");
    let context =
        PropositionContext::from_value_types([(source, scalar_type), (destination, scalar_type)])
            .expect("context");
    let source = ScalarTerm::value(source, scalar_type);
    let destination = ScalarTerm::value(destination, scalar_type);
    let ceiling = ScalarTerm::integer(integer, IntegerValue::Signed(100)).expect("ceiling");
    let axioms = vec![
        Proposition::LessOrEqual(source.clone(), ceiling.clone()),
        Proposition::Equal(destination.clone(), source),
    ];
    let proof = ProofNode {
        conclusion: Proposition::LessOrEqual(destination, ceiling),
        rule: ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(semantic_axiom_proof(axioms[0].clone(), 0)),
            equalities: vec![std::sync::Arc::new(semantic_axiom_proof(
                axioms[1].clone(),
                1,
            ))],
        },
    };
    (context, axioms, proof)
}

#[test]
fn shared_transport_diamond_dag_verifies_in_linear_time() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar_type = ScalarType::Integer(integer);
    let count: u64 = 32;
    let context = PropositionContext::from_value_types(
        (1..=count + 1).map(|id| (ValueId::new(id).unwrap(), scalar_type)),
    )
    .unwrap();
    let var = |id| ScalarTerm::value(ValueId::new(id).unwrap(), scalar_type);
    let zero = ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).unwrap();
    let mut assumptions = Vec::new();
    // Assumption 0: v1 == 0; assumption i (1..count): v_{i+1} == v_i.
    assumptions.push(Proposition::Equal(var(1), zero.clone()));
    for i in 1..count {
        assumptions.push(Proposition::Equal(var(i + 1), var(i)));
    }
    let mut current = std::sync::Arc::new(assumption_proof(assumptions[0].clone(), 0));
    let mut chain = vec![current.clone()];
    for i in 1..count {
        // Each step cites BOTH the direct step `v_{i+1} == v_i` AND every
        // earlier derived `v_j == 0` node via shared `Arc` — an exponential
        // 2^31 tree without DAG memoization.
        let step_eq = std::sync::Arc::new(assumption_proof(
            assumptions[usize::try_from(i).unwrap()].clone(),
            usize::try_from(i).unwrap(),
        ));
        let mut equalities = chain.clone();
        equalities.push(step_eq.clone());
        let next = std::sync::Arc::new(ProofNode {
            conclusion: Proposition::Equal(var(i + 1), zero.clone()),
            rule: ProofRule::ValueEqualityTransport {
                premise: current.clone(),
                equalities,
            },
        });
        chain.push(next.clone());
        current = next;
    }
    let goal = current.conclusion.clone();
    let accepted = accept_proof_evidence(&context, &goal, &assumptions, &[], &current).unwrap();
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
    assert_eq!(accepted.assumptions.len(), usize::try_from(count).unwrap());
}

#[test]
fn shared_ambient_dag_reused_across_disjunction_branches_and_isolates_local_assumptions() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_ty = ScalarType::Integer(integer);
    let levels = 12u64;
    let mut types = Vec::new();
    for i in 1..=(levels + 1) {
        types.push((ValueId::new(i).unwrap(), u64_ty));
    }
    let context = PropositionContext::from_value_types(types).unwrap();
    let var = |i: u64| ScalarTerm::value(ValueId::new(i).unwrap(), u64_ty);
    let zero = ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).unwrap();

    // Ambient assumptions: v1 == 0, v2 == v1, ..., v_{levels+1} == v_levels,
    // plus two disjunctions for sibling and nested branching.
    let mut assumptions = Vec::new();
    assumptions.push(Proposition::Equal(var(1), zero.clone()));
    for i in 1..=levels {
        assumptions.push(Proposition::Equal(var(i + 1), var(i)));
    }
    let disj_a = Proposition::Disjunction(vec![
        Proposition::Atom(PropositionId::new(1).unwrap()),
        Proposition::Atom(PropositionId::new(2).unwrap()),
    ]);
    let disj_b = Proposition::Disjunction(vec![
        Proposition::Atom(PropositionId::new(3).unwrap()),
        Proposition::Atom(PropositionId::new(4).unwrap()),
    ]);
    let disj_c = Proposition::Disjunction(vec![
        Proposition::Atom(PropositionId::new(5).unwrap()),
        Proposition::Atom(PropositionId::new(6).unwrap()),
    ]);
    let disj_d = Proposition::Disjunction(vec![
        Proposition::Atom(PropositionId::new(7).unwrap()),
        Proposition::Atom(PropositionId::new(8).unwrap()),
    ]);
    let tri_disj = Proposition::Disjunction(vec![
        Proposition::Atom(PropositionId::new(101).unwrap()),
        Proposition::Atom(PropositionId::new(102).unwrap()),
        Proposition::Atom(PropositionId::new(103).unwrap()),
    ]);
    let disj_indices: Vec<(Proposition, usize)> = [disj_a, disj_b, disj_c, disj_d]
        .into_iter()
        .map(|d| {
            let idx = assumptions.len();
            assumptions.push(d.clone());
            (d, idx)
        })
        .collect();
    let tri_index = assumptions.len();
    assumptions.push(tri_disj.clone());

    // Build one shared ambient transport diamond concluding v_{levels+1} == 0.
    let mut current = std::sync::Arc::new(assumption_proof(assumptions[0].clone(), 0));
    let mut chain = vec![current.clone()];
    for i in 1..=levels {
        let step_eq = std::sync::Arc::new(assumption_proof(
            assumptions[usize::try_from(i).unwrap()].clone(),
            usize::try_from(i).unwrap(),
        ));
        let mut equalities = chain.clone();
        equalities.push(step_eq);
        let next = std::sync::Arc::new(ProofNode {
            conclusion: Proposition::Equal(var(i + 1), zero.clone()),
            rule: ProofRule::ValueEqualityTransport {
                premise: current,
                equalities,
            },
        });
        chain.push(next.clone());
        current = next;
    }
    let goal = current.conclusion.clone();
    let single_denoted_slots =
        crate::denote_bounded_proof_evidence(&context, &goal, &assumptions, &[], &current)
            .unwrap()
            .arena
            .len();

    // Reuse the exact same shared `Arc<ProofNode>` across all 16 leaves of a
    // 4-level binary split (same de Bruijn depth -> zero shifts, O(1) slots).
    let wrap_ambient = || ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: current.clone(),
            equalities: vec![std::sync::Arc::new(assumption_proof(
                assumptions[0].clone(),
                0,
            ))],
        },
    };
    let mut split_proof = std::sync::Arc::new(wrap_ambient());
    for (disj, idx) in disj_indices.iter().rev() {
        split_proof = std::sync::Arc::new(ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::DisjunctionElimination {
                disjunction: std::sync::Arc::new(assumption_proof(disj.clone(), *idx)),
                branches: vec![split_proof.clone(), split_proof],
            },
        });
    }
    let split_denoted_slots =
        crate::denote_bounded_proof_evidence(&context, &goal, &assumptions, &[], &split_proof)
            .unwrap()
            .arena
            .len();
    assert!(
        split_denoted_slots < single_denoted_slots * 2,
        "ambient DAG should share elaborated arena slots across 16 same-depth leaves (single={}, split={})",
        single_denoted_slots,
        split_denoted_slots
    );
    accept_proof_evidence(&context, &goal, &assumptions, &[], &split_proof).unwrap();

    // Also verify cross-depth shift reuse across a 3-way disjunction (where
    // branch 0 is at depth +1 and branches 1..2 are at depth +2).
    let tri_proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::DisjunctionElimination {
            disjunction: std::sync::Arc::new(assumption_proof(tri_disj, tri_index)),
            branches: vec![
                std::sync::Arc::new(wrap_ambient()),
                std::sync::Arc::new(wrap_ambient()),
                std::sync::Arc::new(wrap_ambient()),
            ],
        },
    };
    accept_proof_evidence(&context, &goal, &assumptions, &[], &tri_proof).unwrap();

    // Negative twin: a shared `Arc<ProofNode>` citing the local branch
    // hypothesis (at index `assumptions.len()`) must NOT leak across sibling
    // branches whose local assumptions differ.
    let local_index = assumptions.len();
    let local_p0 = Proposition::Equal(
        var(1),
        ScalarTerm::integer(integer, IntegerValue::Unsigned(1)).unwrap(),
    );
    let local_p1 = Proposition::Equal(
        var(1),
        ScalarTerm::integer(integer, IntegerValue::Unsigned(2)).unwrap(),
    );
    let mut neg_assumptions = assumptions.clone();
    let neg_disj = Proposition::Disjunction(vec![local_p0.clone(), local_p1]);
    let neg_disj_index = neg_assumptions.len();
    neg_assumptions.push(neg_disj.clone());
    let shared_local = std::sync::Arc::new(assumption_proof(local_p0.clone(), local_index + 1));
    let forged_branch = || {
        std::sync::Arc::new(ProofNode {
            conclusion: local_p0.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: shared_local.clone(),
                equalities: vec![std::sync::Arc::new(assumption_proof(
                    neg_assumptions[0].clone(),
                    0,
                ))],
            },
        })
    };
    let forged = ProofNode {
        conclusion: local_p0.clone(),
        rule: ProofRule::DisjunctionElimination {
            disjunction: std::sync::Arc::new(assumption_proof(neg_disj, neg_disj_index)),
            branches: vec![forged_branch(), forged_branch()],
        },
    };
    assert!(matches!(
        accept_proof_evidence(&context, &local_p0, &neg_assumptions, &[], &forged),
        Err(ProofError::AssumptionConclusionMismatch(_, _))
    ));
    assert!(matches!(
        crate::denote_bounded_proof_evidence(&context, &local_p0, &neg_assumptions, &[], &forged),
        Err(crate::BoundedDenotationError::ProofEvidence(
            ProofError::AssumptionConclusionMismatch(_, _)
        ))
    ));
}

#[test]
fn exact_citations_use_the_current_local_premise() {
    let implication = |premise: Proposition| ProofNode {
        conclusion: Proposition::Implication {
            premise: Box::new(premise.clone()),
            conclusion: Box::new(premise.clone()),
        },
        rule: ProofRule::ImplicationIntroduction {
            body: std::sync::Arc::new(assumption_proof(premise, 0)),
        },
    };
    let first = implication(Proposition::Atom(PropositionId::new(1).unwrap()));
    let second = implication(Proposition::Atom(PropositionId::new(2).unwrap()));
    let goal = Proposition::Conjunction(vec![first.conclusion.clone(), second.conclusion.clone()]);
    let mut proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ConjunctionIntroduction(vec![
            std::sync::Arc::new(first),
            std::sync::Arc::new(second),
        ]),
    };
    let context = PropositionContext::default();
    let accepted = accept_proof_evidence(&context, &goal, &[], &[], &proof).unwrap();
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
    assert!(accepted.assumptions.is_empty());
    assert!(accepted.semantic_axioms.is_empty());

    let ProofRule::ConjunctionIntroduction(children) = &mut proof.rule else {
        unreachable!()
    };
    let ProofRule::ImplicationIntroduction { body } =
        &mut std::sync::Arc::make_mut(&mut children[1]).rule
    else {
        unreachable!()
    };
    std::sync::Arc::make_mut(body).conclusion = Proposition::Atom(PropositionId::new(1).unwrap());
    assert!(matches!(
        accept_proof_evidence(&context, &goal, &[], &[], &proof),
        Err(ProofError::AssumptionConclusionMismatch(0, _))
    ));
    assert!(matches!(
        crate::denote_bounded_proof_evidence(&context, &goal, &[], &[], &proof),
        Err(crate::BoundedDenotationError::ProofEvidence(
            ProofError::AssumptionConclusionMismatch(0, _)
        ))
    ));
}

#[test]
fn exact_citations_still_require_formed_headers_and_existing_indices() {
    let context = PropositionContext::default();
    let missing = ValueId::new(99).unwrap();
    let value = ScalarTerm::value(missing, ScalarType::Boolean);
    let malformed = Proposition::Equal(value.clone(), value);
    let truth = ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
    };
    for is_axiom in [false, true] {
        let assumptions = if is_axiom {
            &[][..]
        } else {
            from_ref(&malformed)
        };
        let axioms = if is_axiom {
            from_ref(&malformed)
        } else {
            &[][..]
        };
        let accepted =
            accept_proof_evidence(&context, &Proposition::Truth, assumptions, axioms, &truth);
        assert!(matches!(
            accepted,
            Err(ProofError::MalformedProposition(
                semantic_vocabulary::PropositionError::UnknownValue(id)
            )) if id == missing
        ));
        let denoted = crate::denote_bounded_proof_evidence(
            &context,
            &Proposition::Truth,
            assumptions,
            axioms,
            &truth,
        );
        assert!(matches!(
            denoted,
            Err(crate::BoundedDenotationError::ProofEvidence(
                ProofError::MalformedProposition(
                    semantic_vocabulary::PropositionError::UnknownValue(id)
                )
            )) if id == missing
        ));

        let proof = if is_axiom {
            semantic_axiom_proof(Proposition::Truth, 1)
        } else {
            assumption_proof(Proposition::Truth, 1)
        };
        let truth_prop = Proposition::Truth;
        let assumptions = if is_axiom {
            &[][..]
        } else {
            from_ref(&truth_prop)
        };
        let axioms = if is_axiom {
            from_ref(&truth_prop)
        } else {
            &[][..]
        };
        let expected = if is_axiom {
            ProofError::UnknownSemanticAxiom(1)
        } else {
            ProofError::UnknownAssumption(1)
        };
        assert_eq!(
            accept_proof_evidence(&context, &Proposition::Truth, assumptions, axioms, &proof),
            Err(expected.clone())
        );
        let denoted = crate::denote_bounded_proof_evidence(
            &context,
            &Proposition::Truth,
            assumptions,
            axioms,
            &proof,
        );
        assert!(matches!(
            denoted,
            Err(crate::BoundedDenotationError::ProofEvidence(error)) if error == expected
        ));
    }
}

#[test]
fn public_bounded_entrypoints_keep_callers_default_stack() {
    std::thread::spawn(|| {
        let (context, axioms, proof) = transport_proof_evidence();
        let before = bounded_verification_entries();
        let accepted = accept_proof_evidence(&context, &proof.conclusion, &[], &axioms, &proof)
            .expect("transport proof evidence");
        assert_eq!(bounded_verification_entries(), (before.0 + 1, before.1 + 1));
        let mut denoted =
            crate::denote_bounded_proof_evidence(&context, &proof.conclusion, &[], &axioms, &proof)
                .expect("independent public denotation");
        assert_eq!(bounded_verification_entries(), (before.0 + 1, before.1 + 2));
        crate::verify_mathematical_proof_evidence(
            &mut denoted.arena,
            &denoted.proof_evidence,
            &mut crate::Budget::default(),
        )
        .expect("independent raw judgment of the public denotation");
        assert_eq!(bounded_verification_entries(), (before.0 + 1, before.1 + 2));
        let verified = crate::verify_bounded_proof_evidence(
            &context,
            &proof.conclusion,
            &[],
            &axioms,
            &proof,
            &mut crate::Budget::default(),
        )
        .expect("independent public kernel judgment");
        assert_eq!(bounded_verification_entries(), (before.0 + 1, before.1 + 3));
        assert_eq!(accepted.semantic_axioms.len(), 2);
        assert_eq!(
            accepted.mathematical_core,
            MathematicalCoreDecision::Judged(verified.receipt())
        );
        assert_eq!(denoted.receipt(), verified.receipt());
        let wrong = Proposition::Falsehood;
        assert!(accept_proof_evidence(&context, &wrong, &[], &axioms, &proof).is_err());
        assert_eq!(bounded_verification_entries(), (before.0 + 2, before.1 + 3));
    })
    .join()
    .expect("all public bounded operations run on the caller's default stack");
}

#[test]
fn standalone_proof_evidence_receipt_uses_default_stack_and_matches_admission() {
    let (context, axioms, proof) = transport_proof_evidence();
    let accepted = accept_proof_evidence(&context, &proof.conclusion, &[], &axioms, &proof)
        .expect("transport proof evidence");
    let denoted = crate::verify_bounded_proof_evidence(
        &context,
        &proof.conclusion,
        &[],
        &axioms,
        &proof,
        &mut crate::Budget::default(),
    )
    .expect("independent denotation and kernel check");
    let before = bounded_verification_entries();
    let receipt = denoted.receipt();
    assert_eq!(bounded_verification_entries(), before);
    assert_eq!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(receipt)
    );
}

#[test]
#[ignore = "manual certificate admission timing; cargo test -- --ignored --nocapture"]
fn measure_repeated_transport_proof_evidence_admission() {
    let (context, axioms, proof) = transport_proof_evidence();
    let started = std::time::Instant::now();
    for _ in 0..1000 {
        let accepted = accept_proof_evidence(&context, &proof.conclusion, &[], &axioms, &proof)
            .expect("transport proof evidence");
        std::hint::black_box(accepted);
    }
    eprintln!("1000 transport admissions: {:?}", started.elapsed());
}

#[test]
fn existing_assumption_rule_checks_fixed_carrier_normalization_to_math() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 16).expect("i16");
    let value_id = ValueId::new(88).expect("value");
    let value = ScalarTerm::value(value_id, ScalarType::Integer(integer_type));
    let zero = ScalarTerm::integer(integer_type, IntegerValue::Signed(0)).expect("zero");
    let assumption = Proposition::LessOrEqual(zero, value);
    let goal = lift_fixed_integer_relation(&assumption).expect("mathematical carrier relation");
    let context = integer_context(integer_type, &[88]);
    let proof = assumption_proof(goal.clone(), 0);
    assert!(check_proof_evidence(&context, &goal, &[assumption], &[], &proof).is_ok());

    let wrong = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::literal(IntegerValue::Signed(1)),
        IntegerMathTerm::MathValue {
            source_type: integer_type,
            value: value_id,
        },
    );
    let tampered = assumption_proof(wrong.clone(), 0);
    assert!(
        check_proof_evidence(
            &context,
            &wrong,
            &[Proposition::LessOrEqual(
                ScalarTerm::integer(integer_type, IntegerValue::Signed(0)).expect("zero"),
                ScalarTerm::value(value_id, ScalarType::Integer(integer_type)),
            )],
            &[],
            &tampered
        )
        .is_err()
    );
}

#[test]
fn disjunction_introduction_checks_one_exact_selected_child() {
    let left = Proposition::Atom(PropositionId::new(1).expect("left atom"));
    let right = Proposition::Atom(PropositionId::new(2).expect("right atom"));
    let goal = Proposition::Disjunction(vec![left.clone(), right.clone()]);
    let branch = |proposition: Proposition, assumption: usize, index: usize| ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::DisjunctionIntroduction {
            disjunct: std::sync::Arc::new(assumption_proof(proposition, assumption)),
            index,
        },
    };
    let assumptions = vec![left.clone(), right.clone()];

    for (proof, expected) in [
        (branch(left.clone(), 0, 0), left.clone()),
        (branch(right.clone(), 1, 1), right.clone()),
    ] {
        let accepted = accept_proof_evidence(
            &PropositionContext::default(),
            &goal,
            &assumptions,
            &[],
            &proof,
        )
        .expect("selected disjunct is independently established");
        assert_eq!(
            accepted.rules,
            vec![
                AcceptedProofRule::Assumption,
                AcceptedProofRule::DisjunctionIntroduction,
            ]
        );
        assert_eq!(
            accepted.assumptions,
            vec![recorded_premise(usize::from(expected == right), &expected)]
        );
    }

    assert_eq!(
        check_proof_evidence(
            &PropositionContext::default(),
            &goal,
            &assumptions,
            &[],
            &branch(left.clone(), 0, 2),
        ),
        Err(ProofError::UnknownDisjunct(2))
    );
    assert_eq!(
        check_proof_evidence(
            &PropositionContext::default(),
            &goal,
            &assumptions,
            &[],
            &branch(left.clone(), 0, 1),
        ),
        Err(ProofError::DisjunctConclusionMismatch)
    );
    let non_disjunction = Proposition::Implication {
        premise: Box::new(left.clone()),
        conclusion: Box::new(left.clone()),
    };
    assert_eq!(
        check_proof_evidence(
            &PropositionContext::default(),
            &non_disjunction,
            &assumptions,
            &[],
            &ProofNode {
                conclusion: non_disjunction.clone(),
                rule: ProofRule::DisjunctionIntroduction {
                    disjunct: std::sync::Arc::new(assumption_proof(left, 0)),
                    index: 0,
                },
            },
        ),
        Err(ProofError::RuleConclusionMismatch(
            "disjunction introduction"
        ))
    );
}

#[test]
fn integer_order_transitivity_weakens_a_negative_bound_for_nonzero() {
    let integer = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let divisor = integer_value(integer, 1);
    let literal = |value| signed_literal(integer, value);
    let negative_two_bound = Proposition::LessOrEqual(divisor.clone(), literal(-2));
    let negative_one_bound = Proposition::LessOrEqual(divisor.clone(), literal(-1));
    let positive_bound = Proposition::LessOrEqual(literal(1), divisor.clone());
    let goal = Proposition::Disjunction(vec![negative_one_bound.clone(), positive_bound]);
    let weakened = ProofNode {
        conclusion: negative_one_bound,
        rule: ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: std::sync::Arc::new(semantic_axiom_proof(
                negative_two_bound.clone(),
                0,
            )),
            middle_less_or_equal_right: std::sync::Arc::new(
                proof_node!(Proposition::LessOrEqual(literal(-2), literal(-1)) => ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation)),
            ),
        },
    };
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::DisjunctionIntroduction {
            disjunct: std::sync::Arc::new(weakened),
            index: 0,
        },
    };
    let context = integer_context(integer, &[1]);
    let acceptance =
        accept_proof_evidence(&context, &goal, &[], from_ref(&negative_two_bound), &proof)
            .expect("the tighter negative bound proves the canonical negative arm");
    assert_eq!(
        acceptance.rules,
        vec![
            AcceptedProofRule::Primitive,
            AcceptedProofRule::SemanticAxiom,
            AcceptedProofRule::DisjunctionIntroduction,
            AcceptedProofRule::IntegerLessOrEqualTransitivity,
        ]
    );
    assert_eq!(
        acceptance.semantic_axioms,
        vec![recorded_premise(0, &negative_two_bound)]
    );
}

#[test]
fn integer_order_transitivity_requires_exact_middle_endpoints_and_relations() {
    let integer = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let left = ScalarTerm::value(ValueId::new(1).expect("left"), ScalarType::Integer(integer));
    let literal = |value| signed_literal(integer, value);
    let first = Proposition::LessOrEqual(left.clone(), literal(-2));
    let context = integer_context(integer, &[1]);
    let proof = |second: Proposition, conclusion: Proposition| ProofNode {
        conclusion,
        rule: ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: std::sync::Arc::new(assumption_proof(first.clone(), 0)),
            middle_less_or_equal_right: std::sync::Arc::new(
                proof_node!(second => ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation)),
            ),
        },
    };

    let expected = Proposition::LessOrEqual(left.clone(), literal(-1));
    assert_eq!(
        check_proof_evidence(
            &context,
            &expected,
            from_ref(&first),
            &[],
            &proof(
                Proposition::LessOrEqual(literal(-3), literal(-1)),
                expected.clone(),
            ),
        ),
        Err(ProofError::IntegerOrderMiddleMismatch),
    );

    let wider = IntegerType::new(IntegerSign::Signed, 16).expect("i16");
    let wider_literal =
        |value| ScalarTerm::integer(wider, IntegerValue::Signed(value)).expect("i16 literal");
    assert_eq!(
        check_proof_evidence(
            &context,
            &expected,
            from_ref(&first),
            &[],
            &proof(
                Proposition::LessOrEqual(wider_literal(-2), wider_literal(-1)),
                expected.clone(),
            ),
        ),
        Err(ProofError::IntegerOrderMiddleMismatch),
    );

    let wrong_conclusion = Proposition::LessOrEqual(left, literal(0));
    assert_eq!(
        check_proof_evidence(
            &context,
            &wrong_conclusion,
            from_ref(&first),
            &[],
            &proof(
                Proposition::LessOrEqual(literal(-2), literal(-1)),
                wrong_conclusion.clone(),
            ),
        ),
        Err(ProofError::IntegerOrderConclusionMismatch),
    );

    assert_eq!(
        check_proof_evidence(
            &context,
            &expected,
            from_ref(&first),
            &[],
            &proof(
                Proposition::Equal(literal(-2), literal(-2)),
                expected.clone(),
            ),
        ),
        Err(ProofError::RulePremiseMismatch("integer <= transitivity")),
    );
}

#[test]
fn integer_order_substitution_transports_either_endpoint_in_either_equality_orientation() {
    let integer = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let divisor = integer_value(integer, 1);
    let literal = |value| signed_literal(integer, value);
    let context = integer_context(integer, &[1]);

    let positive_literal = Proposition::LessOrEqual(literal(1), literal(5));
    let positive_equality = Proposition::Equal(divisor.clone(), literal(5));
    let positive = Proposition::LessOrEqual(literal(1), divisor.clone());
    let positive_proof = ProofNode {
        conclusion: positive.clone(),
        rule: ProofRule::IntegerOrderSubstitution {
            relation: std::sync::Arc::new(
                proof_node!(positive_literal => ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation)),
            ),
            equality: std::sync::Arc::new(semantic_axiom_proof(positive_equality.clone(), 0)),
            endpoint: 1,
        },
    };
    let accepted = accept_proof_evidence(
        &context,
        &positive,
        &[],
        from_ref(&positive_equality),
        &positive_proof,
    )
    .expect("a literal equality transports the right endpoint");
    assert_eq!(
        accepted.rules,
        vec![
            AcceptedProofRule::Primitive,
            AcceptedProofRule::SemanticAxiom,
            AcceptedProofRule::IntegerOrderSubstitution,
        ]
    );
    assert_eq!(
        accepted.semantic_axioms,
        vec![recorded_premise(0, &positive_equality)]
    );

    let negative_literal = Proposition::LessOrEqual(literal(-2), literal(-1));
    let reverse_negative_equality = Proposition::Equal(literal(-2), divisor.clone());
    let negative = Proposition::LessOrEqual(divisor, literal(-1));
    let negative_proof = ProofNode {
        conclusion: negative.clone(),
        rule: ProofRule::IntegerOrderSubstitution {
            relation: std::sync::Arc::new(
                proof_node!(negative_literal => ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation)),
            ),
            equality: std::sync::Arc::new(assumption_proof(reverse_negative_equality.clone(), 0)),
            endpoint: 0,
        },
    };
    let accepted = accept_proof_evidence(
        &context,
        &negative,
        from_ref(&reverse_negative_equality),
        &[],
        &negative_proof,
    )
    .expect("a reverse equality transports the left endpoint");
    assert_eq!(
        accepted.rules,
        vec![
            AcceptedProofRule::Primitive,
            AcceptedProofRule::Assumption,
            AcceptedProofRule::IntegerOrderSubstitution,
        ]
    );
}

#[test]
fn integer_order_substitution_rejects_every_shape_and_endpoint_mismatch() {
    let integer = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let divisor = integer_value(integer, 1);
    let literal = |value| signed_literal(integer, value);
    let context = integer_context(integer, &[1]);
    let relation = Proposition::LessOrEqual(literal(1), literal(5));
    let equality = Proposition::Equal(literal(5), divisor.clone());
    let conclusion = Proposition::LessOrEqual(literal(1), divisor.clone());
    let child = |conclusion: Proposition, rule: ProofRule| ProofNode { conclusion, rule };
    let proof = |relation: ProofNode,
                 equality: ProofNode,
                 endpoint: usize,
                 conclusion: Proposition| ProofNode {
        conclusion,
        rule: ProofRule::IntegerOrderSubstitution {
            relation: std::sync::Arc::new(relation),
            equality: std::sync::Arc::new(equality),
            endpoint,
        },
    };
    let relation_child = || {
        child(
            relation.clone(),
            ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
        )
    };
    let equality_child = || child(equality.clone(), ProofRule::SemanticAxiom { index: 0 });
    let check = |proof: &ProofNode, goal: &Proposition, axioms: &[Proposition]| {
        check_proof_evidence(&context, goal, &[], axioms, proof)
    };

    assert_eq!(
        check(
            &proof(relation_child(), equality_child(), 2, conclusion.clone()),
            &conclusion,
            from_ref(&equality),
        ),
        Err(ProofError::UnknownIntegerOrderEndpoint(2)),
    );

    let changed_other_endpoint = Proposition::LessOrEqual(literal(0), divisor.clone());
    assert_eq!(
        check(
            &proof(
                relation_child(),
                equality_child(),
                1,
                changed_other_endpoint.clone(),
            ),
            &changed_other_endpoint,
            from_ref(&equality),
        ),
        Err(ProofError::IntegerOrderUnchangedEndpointMismatch),
    );

    let unrelated = Proposition::Equal(literal(4), divisor);
    assert_eq!(
        check(
            &proof(
                relation_child(),
                child(unrelated.clone(), ProofRule::SemanticAxiom { index: 0 },),
                1,
                conclusion.clone(),
            ),
            &conclusion,
            from_ref(&unrelated),
        ),
        Err(ProofError::IntegerOrderSubstitutionMismatch),
    );

    let truth = child(
        Proposition::Truth,
        ProofRule::Primitive(PrimitiveJudgment::Truth),
    );
    assert_eq!(
        check(
            &proof(truth.clone(), equality_child(), 1, conclusion.clone()),
            &conclusion,
            from_ref(&equality),
        ),
        Err(ProofError::RulePremiseMismatch(
            "integer order substitution relation"
        )),
    );
    assert_eq!(
        check(
            &proof(relation_child(), truth.clone(), 1, conclusion.clone()),
            &conclusion,
            &[],
        ),
        Err(ProofError::RulePremiseMismatch(
            "integer order substitution equality"
        )),
    );
    assert_eq!(
        check(
            &proof(relation_child(), equality_child(), 1, Proposition::Truth),
            &Proposition::Truth,
            from_ref(&equality),
        ),
        Err(ProofError::RuleConclusionMismatch(
            "integer order substitution"
        )),
    );
    assert_eq!(
        check(
            &proof(
                child(relation, ProofRule::SemanticAxiom { index: 1 }),
                equality_child(),
                1,
                conclusion.clone(),
            ),
            &conclusion,
            from_ref(&equality),
        ),
        Err(ProofError::UnknownSemanticAxiom(1)),
    );
}

#[test]
fn integer_affine_bound_checks_root_proof_normalization_and_exact_custody() {
    let integer = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let root = integer_value(integer, 1);
    let target = integer_value(integer, 2);
    let sibling = integer_value(integer, 3);
    let literal = |value| signed_literal(integer, value);
    let context = integer_context(integer, &[1, 2, 3]);
    let root_bound = Proposition::LessOrEqual(literal(1), root.clone());
    let landing = Proposition::Equal(sibling.clone(), literal(2));
    let definition = Proposition::Equal(
        target.clone(),
        ScalarTerm::exact_integer_add(integer, root.clone(), sibling).expect("exact add"),
    );
    let semantic_axioms = [landing.clone(), definition.clone()];
    let conclusion = Proposition::LessOrEqual(literal(3), target.clone());
    let proof =
        |definition_axioms: Vec<usize>, literal_axioms, conclusion: Proposition| ProofNode {
            conclusion,
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(assumption_proof(root_bound.clone(), 0)),
                witness: std::sync::Arc::new(IntegerAffineWitness {
                    root: root.clone(),
                    target: target.clone(),
                    literal_axioms,
                    definition_axioms,
                }),
            },
        };

    let accepted = accept_proof_evidence(
        &context,
        &conclusion,
        from_ref(&root_bound),
        &semantic_axioms,
        &proof(vec![1], vec![Some(0)], conclusion.clone()),
    )
    .expect("root proof and exact affine definition prove the mapped bound");
    assert_eq!(
        accepted.rules,
        vec![
            AcceptedProofRule::Assumption,
            AcceptedProofRule::IntegerAffineBound,
        ]
    );
    assert_eq!(
        accepted.semantic_axioms,
        vec![
            recorded_premise(0, &landing),
            recorded_premise(1, &definition),
        ]
    );
    assert_eq!(
        check_proof_evidence(
            &context,
            &conclusion,
            from_ref(&root_bound),
            &semantic_axioms,
            &proof(vec![2], vec![Some(0)], conclusion.clone()),
        ),
        Err(ProofError::IntegerAffineWitness(
            IntegerAffineWitnessError::UnknownSemanticAxiom(2),
        )),
    );
    let wrong_conclusion = Proposition::LessOrEqual(literal(2), target.clone());
    assert_eq!(
        check_proof_evidence(
            &context,
            &wrong_conclusion,
            from_ref(&root_bound),
            &semantic_axioms,
            &proof(vec![1], vec![Some(0)], wrong_conclusion.clone()),
        ),
        Err(ProofError::IntegerAffineBoundConversion(
            IntegerAffineBoundConversionError::ConclusionMismatch,
        )),
    );
    let non_order_proof = ProofNode {
        conclusion: conclusion.clone(),
        rule: ProofRule::IntegerAffineBound {
            root_bound: std::sync::Arc::new(
                proof_node!(Proposition::Truth => ProofRule::Primitive(PrimitiveJudgment::Truth)),
            ),
            witness: std::sync::Arc::new(IntegerAffineWitness {
                root,
                target,
                definition_axioms: vec![1],
                literal_axioms: vec![Some(0)],
            }),
        },
    };
    assert_eq!(
        check_proof_evidence(
            &context,
            &conclusion,
            from_ref(&root_bound),
            &semantic_axioms,
            &non_order_proof,
        ),
        Err(ProofError::IntegerAffineBoundConversion(
            IntegerAffineBoundConversionError::TruthRootWithoutTotalImage,
        )),
    );
}

#[test]
fn integer_cast_bound_checks_complete_definition_word_and_exact_custody() {
    let i16_type = IntegerType::new(IntegerSign::Signed, 16).expect("i16");
    let u16_type = IntegerType::new(IntegerSign::Unsigned, 16).expect("u16");
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).expect("i8");
    let root = integer_value(i16_type, 1);
    let target = integer_value(i8_type, 2);
    let middle = integer_value(u16_type, 3);
    let context = values_context([
        (1, ScalarType::Integer(i16_type)),
        (2, ScalarType::Integer(i8_type)),
        (3, ScalarType::Integer(u16_type)),
    ]);
    let root_bound = Proposition::LessOrEqual(
        ScalarTerm::integer(i16_type, IntegerValue::Signed(1)).expect("i16 one"),
        root.clone(),
    );
    let definition = Proposition::Equal(
        target.clone(),
        ScalarTerm::integer_exact_cast(i16_type, i8_type, root.clone()).expect("partial cast"),
    );
    let conclusion = Proposition::LessOrEqual(
        ScalarTerm::integer(i8_type, IntegerValue::Signed(1)).expect("i8 one"),
        target.clone(),
    );
    let proof = |definition_axioms, conclusion: Proposition| ProofNode {
        conclusion,
        rule: ProofRule::IntegerCastBound {
            root_bound: std::sync::Arc::new(assumption_proof(root_bound.clone(), 0)),
            witness: std::sync::Arc::new(IntegerCastChainWitness {
                root: root.clone(),
                target: target.clone(),
                definition_axioms,
            }),
        },
    };

    let accepted = accept_proof_evidence(
        &context,
        &conclusion,
        from_ref(&root_bound),
        from_ref(&definition),
        &proof(vec![0], conclusion.clone()),
    )
    .expect("one cast maps the independently proved root bound");
    assert_eq!(
        accepted.rules,
        vec![
            AcceptedProofRule::Assumption,
            AcceptedProofRule::IntegerCastBound,
        ]
    );
    assert_eq!(
        accepted.semantic_axioms,
        vec![recorded_premise(0, &definition)]
    );
    let first_definition = Proposition::Equal(
        middle.clone(),
        ScalarTerm::integer_exact_cast(i16_type, u16_type, root.clone())
            .expect("first partial cast"),
    );
    let second_definition = Proposition::Equal(
        target.clone(),
        ScalarTerm::integer_exact_cast(u16_type, i8_type, middle).expect("second partial cast"),
    );
    let multi_axioms = [first_definition.clone(), second_definition.clone()];
    let accepted = accept_proof_evidence(
        &context,
        &conclusion,
        from_ref(&root_bound),
        &multi_axioms,
        &proof(vec![0, 1], conclusion.clone()),
    )
    .expect("the complete contiguous cast word maps the root bound");
    assert_eq!(
        accepted.semantic_axioms,
        vec![
            recorded_premise(0, &first_definition),
            recorded_premise(1, &second_definition),
        ],
    );
    assert_eq!(
        check_proof_evidence(
            &context,
            &conclusion,
            from_ref(&root_bound),
            from_ref(&definition),
            &proof(vec![1], conclusion.clone()),
        ),
        Err(ProofError::IntegerCastChainWitness(
            IntegerCastChainWitnessError::UnknownSemanticAxiom(1),
        )),
    );
    let wrong_conclusion = Proposition::LessOrEqual(
        target.clone(),
        ScalarTerm::integer(i8_type, IntegerValue::Signed(1)).expect("i8 one"),
    );
    assert_eq!(
        check_proof_evidence(
            &context,
            &wrong_conclusion,
            from_ref(&root_bound),
            from_ref(&definition),
            &proof(vec![0], wrong_conclusion.clone()),
        ),
        Err(ProofError::IntegerCastBoundConversion(
            IntegerCastBoundConversionError::ConclusionTargetMismatch,
        )),
    );
}

#[test]
fn implication_proof_evidence_is_checked_structurally() {
    let proposition = Proposition::Atom(PropositionId::new(1).expect("atom identity"));
    let goal = Proposition::Implication {
        premise: Box::new(proposition.clone()),
        conclusion: Box::new(proposition.clone()),
    };
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ImplicationIntroduction {
            body: std::sync::Arc::new(assumption_proof(proposition, 0)),
        },
    };
    let accepted = accept_proof_evidence(&PropositionContext::default(), &goal, &[], &[], &proof)
        .expect("P implies P");
    assert_eq!(
        accepted.rules,
        vec![
            AcceptedProofRule::Assumption,
            AcceptedProofRule::ImplicationIntroduction,
        ]
    );
    assert!(accepted.assumptions.is_empty());
}

#[test]
fn excluded_middle_is_expressible_and_a_cited_premise_stays_recorded() {
    let atom = Proposition::Atom(PropositionId::new(1).expect("undecided atom"));
    let goal = Proposition::Disjunction(vec![
        atom.clone(),
        Proposition::Implication {
            premise: Box::new(atom),
            conclusion: Box::new(Proposition::Falsehood),
        },
    ]);
    let context = PropositionContext::default();
    let proof = assumption_proof(goal.clone(), 0);

    assert_eq!(
        accept_proof_evidence(&context, &goal, &[], &[], &proof),
        Err(ProofError::UnknownAssumption(0))
    );

    let accepted = accept_proof_evidence(&context, &goal, from_ref(&goal), &[], &proof)
        .expect("excluded middle supplied as an exact scoped premise");
    assert_eq!(accepted.assumptions, vec![recorded_premise(0, &goal)]);
    assert_eq!(accepted.rules, vec![AcceptedProofRule::Assumption]);
    assert!(accepted.semantic_axioms.is_empty());
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
}

#[test]
fn accepted_trust_closure_binds_the_exact_cited_premise() {
    let cited = Proposition::Atom(PropositionId::new(1).expect("cited atom"));
    let replacement = Proposition::Atom(PropositionId::new(2).expect("replacement atom"));
    let proof = assumption_proof(cited.clone(), 0);
    let accepted = accept_proof_evidence(
        &PropositionContext::default(),
        &cited,
        from_ref(&cited),
        &[],
        &proof,
    )
    .expect("exact cited premise");
    assert_eq!(accepted.assumptions, vec![recorded_premise(0, &cited)]);
    assert!(matches!(
        accept_proof_evidence(
            &PropositionContext::default(),
            &cited,
            &[replacement],
            &[],
            &proof,
        ),
        Err(ProofError::AssumptionConclusionMismatch(0, _))
    ));
}

#[test]
fn nested_scopes_do_not_export_discharged_same_index_premises() {
    let first = Proposition::Atom(PropositionId::new(1).expect("first atom"));
    let second = Proposition::Atom(PropositionId::new(2).expect("second atom"));
    let implication = |proposition: &Proposition| Proposition::Implication {
        premise: Box::new(proposition.clone()),
        conclusion: Box::new(proposition.clone()),
    };
    let branch = |proposition: &Proposition| ProofNode {
        conclusion: implication(proposition),
        rule: ProofRule::ImplicationIntroduction {
            body: std::sync::Arc::new(assumption_proof(proposition.clone(), 0)),
        },
    };
    let goal = Proposition::Conjunction(vec![implication(&first), implication(&second)]);
    let proof = proof_node!(goal.clone() => ProofRule::ConjunctionIntroduction(vec![std::sync::Arc::new(branch(&first)), std::sync::Arc::new(branch(&second))]));
    let accepted = accept_proof_evidence(&PropositionContext::default(), &goal, &[], &[], &proof)
        .expect("both nested implication premises");
    assert!(accepted.assumptions.is_empty());
}

#[test]
fn semantic_equalities_compose_only_through_the_same_middle_term() {
    let integer = IntegerType::new(IntegerSign::Signed, 32).expect("i32");
    let a = ScalarTerm::value(ValueId::new(1).expect("a"), ScalarType::Integer(integer));
    let b = ScalarTerm::value(ValueId::new(2).expect("b"), ScalarType::Integer(integer));
    let seven = ScalarTerm::integer(integer, IntegerValue::Signed(7)).expect("seven");
    let axioms = vec![
        Proposition::Equal(a.clone(), b.clone()),
        Proposition::Equal(b.clone(), seven.clone()),
    ];
    let goal = Proposition::Equal(a.clone(), seven.clone());
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::EqualityTransitivity {
            left_equals_middle: std::sync::Arc::new(semantic_axiom_proof(axioms[0].clone(), 0)),
            middle_equals_right: std::sync::Arc::new(semantic_axiom_proof(axioms[1].clone(), 1)),
        },
    };
    let context = integer_context(integer, &[1, 2]);
    let accepted =
        accept_proof_evidence(&context, &goal, &[], &axioms, &proof).expect("transitive equality");
    assert_eq!(
        accepted.semantic_axioms,
        vec![
            recorded_premise(0, &axioms[0]),
            recorded_premise(1, &axioms[1]),
        ]
    );
}

#[test]
fn canonical_content_equalities_compose_through_either_orientation() {
    use semantic_vocabulary::{
        ContentAlgebra, ContentAlgebraKind, ContentConservation, ContentDomainId,
        ContentPlaceSegment, ContentPlaceVersion, ContentProjectionIdentity,
        ContentStructuralPlace, ContentTerm, PlaceId, StructuralPlaceKind,
    };

    let root = PlaceId::new(1).expect("place");
    let projection = ContentProjectionIdentity {
        domain: ContentDomainId::new(2).expect("domain"),
        projection_report_fingerprint: 3,
    };
    let term = |field: &str| ContentTerm::Projection {
        projection,
        subject: ContentStructuralPlace {
            version: ContentPlaceVersion::Current,
            root,
            segments: vec![ContentPlaceSegment::Field(field.into())],
        },
    };
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::Quantity,
        parameter: "Byte".into(),
    };
    let a = term("a");
    let b = term("b");
    let c = term("c");
    let axioms = vec![
        Proposition::ContentConservation(ContentConservation::new(
            algebra.clone(),
            a.clone(),
            c.clone(),
        )),
        Proposition::ContentConservation(ContentConservation::new(algebra.clone(), b.clone(), c)),
    ];
    let goal = Proposition::ContentConservation(ContentConservation::new(algebra, a, b));
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::EqualityTransitivity {
            left_equals_middle: std::sync::Arc::new(semantic_axiom_proof(axioms[0].clone(), 0)),
            middle_equals_right: std::sync::Arc::new(semantic_axiom_proof(axioms[1].clone(), 1)),
        },
    };
    let context = PropositionContext::from_value_types_and_places(
        [],
        [(root, StructuralPlaceKind::Parameter { position: 0 })],
    )
    .expect("context");

    check_proof_evidence(&context, &goal, &[], &axioms, &proof)
        .expect("canonical equality orientation must not erase transitivity");
}

fn correlated_division_fixture() -> (
    PropositionContext,
    Vec<Proposition>,
    Vec<Proposition>,
    Vec<ValueId>,
    ProofNode,
) {
    let integer_type = IntegerType::new(IntegerSign::Signed, 8).expect("signed carrier");
    let scalar_type = ScalarType::Integer(integer_type);
    let value = |raw| ScalarTerm::value(ValueId::new(raw).expect("value"), scalar_type);
    let integer =
        |raw| ScalarTerm::integer(integer_type, IntegerValue::Signed(raw)).expect("literal");
    let root = value(100);
    let dividend = value(101);
    let product = value(102);
    let divisor = value(103);
    let semantic_axioms = vec![
        Proposition::Equal(
            dividend.clone(),
            ScalarTerm::exact_integer_multiply(integer_type, root.clone(), integer(-2))
                .expect("multiply"),
        ),
        Proposition::Equal(
            product.clone(),
            ScalarTerm::exact_integer_multiply(integer_type, root.clone(), integer(2))
                .expect("multiply"),
        ),
        Proposition::Equal(
            divisor.clone(),
            ScalarTerm::exact_integer_add(integer_type, product, integer(1)).expect("add"),
        ),
    ];
    let requirements = vec![
        Proposition::LessOrEqual(integer(-1), root.clone()),
        Proposition::LessOrEqual(root.clone(), integer(0)),
    ];
    let goal = Proposition::Disjunction(vec![
        Proposition::LessOrEqual(divisor.clone(), integer(-2)),
        Proposition::LessOrEqual(integer(1), divisor.clone()),
        Proposition::Conjunction(vec![
            Proposition::LessOrEqual(divisor.clone(), integer(-1)),
            Proposition::LessOrEqual(integer(-127), dividend.clone()),
        ]),
    ]);
    let proof = ProofNode {
        conclusion: goal,
        rule: ProofRule::IntegerCorrelatedForbiddenRoots {
            witness: std::sync::Arc::new(IntegerCorrelatedForbiddenRootWitness {
                dividend: CorrelatedAffineBranchWitness {
                    root: root.clone(),
                    target: dividend,
                    steps: vec![correlated_step(0, None)],
                },
                divisor: CorrelatedAffineBranchWitness {
                    root: root.clone(),
                    target: divisor,
                    steps: vec![correlated_step(1, None), correlated_step(2, None)],
                },
                definition_axiom_count: 3,
                lower_bound_axiom: 3,
                upper_bound_axiom: 4,
                conclusion: Proposition::Conjunction(requirements.clone()),
            }),
        },
    };
    let context = integer_context(integer_type, &[100, 101, 102, 103]);
    (
        context,
        semantic_axioms,
        requirements,
        vec![ValueId::new(100).expect("root")],
        proof,
    )
}

#[test]
fn correlated_forbidden_root_rule_binds_parameter_and_exact_premise_closure() {
    let (context, axioms, requirements, parameters, proof) = correlated_division_fixture();
    let accepted = accept_proof_evidence_with_machine_parameters(
        &context,
        &proof.conclusion,
        &requirements,
        &axioms,
        &parameters,
        &proof,
    )
    .expect("safe same-parameter correlated division");

    assert_eq!(
        accepted.rules,
        vec![AcceptedProofRule::IntegerCorrelatedForbiddenRoots]
    );
    assert_eq!(
        accepted
            .semantic_axioms
            .iter()
            .map(|premise| premise.index)
            .collect::<Vec<_>>(),
        vec![0, 1, 2]
    );
    assert_eq!(
        accepted
            .assumptions
            .iter()
            .map(|premise| premise.index)
            .collect::<Vec<_>>(),
        vec![0, 1]
    );
}

#[test]
fn correlated_forbidden_root_rule_rejects_nonparameter_root_and_forged_conclusion() {
    let (context, axioms, requirements, _, proof) = correlated_division_fixture();
    assert!(matches!(
        accept_proof_evidence_with_machine_parameters(
            &context,
            &proof.conclusion,
            &requirements,
            &axioms,
            &[ValueId::new(999).expect("unrelated parameter")],
            &proof,
        ),
        Err(ProofError::IntegerCorrelatedForbiddenRootWitness(
            IntegerCorrelatedForbiddenRootWitnessError::RootNotSignedNative(_)
        ))
    ));

    let forged = proof_node!(Proposition::Truth => proof.rule);
    assert_eq!(
        accept_proof_evidence_with_machine_parameters(
            &context,
            &forged.conclusion,
            &requirements,
            &axioms,
            &[ValueId::new(100).expect("root")],
            &forged,
        ),
        Err(ProofError::IntegerCorrelatedForbiddenRootConversion(
            IntegerCorrelatedForbiddenRootConversionError::ConclusionMismatch,
        ))
    );
}

fn integer_context(integer: IntegerType, values: &[u64]) -> PropositionContext {
    values_context(
        values
            .iter()
            .map(|value| (*value, ScalarType::Integer(integer))),
    )
}

fn values_context(values: impl IntoIterator<Item = (u64, ScalarType)>) -> PropositionContext {
    PropositionContext::from_value_types(
        values
            .into_iter()
            .map(|(value, scalar_type)| (ValueId::new(value).expect("value"), scalar_type)),
    )
    .expect("context")
}

fn integer_value(integer: IntegerType, value: u64) -> ScalarTerm {
    ScalarTerm::value(
        ValueId::new(value).expect("value"),
        ScalarType::Integer(integer),
    )
}

fn signed_literal(integer: IntegerType, value: i128) -> ScalarTerm {
    ScalarTerm::integer(integer, IntegerValue::Signed(value)).expect("signed literal")
}

fn recorded_premise(index: usize, proposition: &Proposition) -> AcceptedPremise {
    AcceptedPremise {
        index,
        proposition: proposition.clone(),
    }
}

#[test]
fn deep_logical_assumption_admission_uses_default_stack_and_exact_premise() {
    std::thread::spawn(|| {
    fn nested(last: Proposition) -> Proposition {
        let mut proposition = last;
        for depth in 0..8192 {
            proposition = match depth % 3 {
                0 => Proposition::Implication { premise: Box::new(Proposition::Truth), conclusion: Box::new(proposition) },
                1 => Proposition::Conjunction(vec![Proposition::Truth, proposition]),
                _ => Proposition::Disjunction(vec![Proposition::Falsehood, proposition]),
            };
        }
        proposition
    }
    for valid in [true, false] {
        let goal = nested(Proposition::Truth);
        let assumptions = [nested(Proposition::Truth)];
        let proof = ProofNode { conclusion: nested(if valid { Proposition::Truth } else { Proposition::Falsehood }), rule: ProofRule::Assumption { index: 0 } };
        let context = PropositionContext::default();
        context.validate(&goal).expect("the whole source goal is admitted");
        eprintln!("8192-node assumption prepared; begin complete current-thread admission valid={valid}");
        let before = bounded_verification_entries();
        let result = super::accept_proof_evidence_with_machine_parameters(&context, &goal, &assumptions, &[], &[], &proof);
        if valid {
            let accepted = result.expect("exact logical assumption is independently kernel judged");
            assert_eq!(accepted.assumptions.len(), 1);
            assert_eq!(accepted.assumptions[0].index, 0);
            assert!(accepted.assumptions[0].proposition == goal, "the exact source premise remains in the receipt");
            let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
            assert_eq!(receipt.context_depth, 1);
            assert_eq!(receipt.declarations, 0);
            assert_eq!(receipt.assumption_closure, 0);
        } else {
            assert!(matches!(result, Err(ProofError::AssumptionConclusionMismatch(0, _))), "a changed leaf cannot cite the old complete premise");
        }
        assert_eq!(bounded_verification_entries(), (before.0 + 1, before.1 + usize::from(valid)), "public admission and denotation execute on the default-stack caller");
        eprintln!("complete current-thread admission returned valid={valid}");
    }
}).join().expect("complete logical admission and owned receipts stay on a default stack");
}

#[test]
fn deep_scalar_assumption_admission_uses_default_stack_and_exact_premise() {
    std::thread::spawn(|| {
    fn statement(depth: usize, right: bool) -> Proposition {
        fn value(depth: usize, seed: bool) -> ScalarTerm {
            let mut value = ScalarTerm::Boolean(seed);
            for _ in 0..depth { value = ScalarTerm::BooleanNot { operand: Box::new(value) }; }
            value
        }
        Proposition::Equal(value(depth, true), value(depth, right))
    }
    let mut arena = crate::TermArena::new();
    let two = arena.insert(crate::Term::Two);
    let zero = arena.insert(crate::Term::TwoZero);
    let one = arena.insert(crate::Term::TwoOne);
    let mut endpoints = [one, one];
    for endpoint in &mut endpoints {
        for _ in 0..8192 {
            let motive = arena.insert(crate::Term::Lambda { domain: two, body: two });
            *endpoint = arena.insert(crate::Term::CaseTwo {
                motive, zero_branch: one, one_branch: zero, scrutinee: *endpoint,
            });
        }
    }
    let expected = arena.insert(crate::Term::Id { ty: two, left: endpoints[0], right: endpoints[1] });
    let evidence = arena.insert(crate::Term::Variable(0));
    let proof_evidence = crate::MathematicalProofEvidence::closed(vec![expected], evidence, expected);
    let mut independent_budget = crate::Budget::default();
    crate::verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut independent_budget)
        .expect("sharing equal syntax lets the unchanged judgment fit the default allowance");
    let consumed = crate::DEFAULT_CONVERSION_STEPS - independent_budget.remaining();
    assert!(consumed > 0);
    crate::verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut crate::Budget::new(consumed))
        .expect("the complete judgment fits its measured reduction debit");
    assert!(matches!(
        crate::verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut crate::Budget::new(consumed - 1)),
        Err(crate::CoreError::StepCeiling)
    ));
    for (depth, valid) in [(8192, true), (64, true), (64, false)] {
        let goal = statement(depth, true);
        let context = PropositionContext::default();
        context.validate(&goal).expect("the complete scalar statement is well formed");
        eprintln!("{depth}-node scalar statement admitted; begin owned clone");
        let copied = goal.clone();
        eprintln!("owned clone returned; begin exact value operations");
        assert!(copied == goal);
        assert_eq!(copied.cmp(&goal), std::cmp::Ordering::Equal);
        use std::hash::{Hash, Hasher};
        let mut original_hash = std::collections::hash_map::DefaultHasher::new();
        let mut copy_hash = std::collections::hash_map::DefaultHasher::new();
        goal.hash(&mut original_hash);copied.hash(&mut copy_hash);
        assert_eq!(original_hash.finish(), copy_hash.finish());
        eprintln!("exact value operations returned; begin complete scalar admission valid={valid}");
        let assumptions = [statement(depth, true)];
        let proof = ProofNode { conclusion: statement(depth, valid), rule: ProofRule::Assumption { index: 0 } };
        let before = bounded_verification_entries();
        let result = super::accept_proof_evidence_with_machine_parameters(&context, &goal, &assumptions, &[], &[], &proof);
        if valid {
            let accepted = result.expect("within the kernel's existing allowance, the complete exact scalar premise is kernel judged");
            assert_eq!(accepted.assumptions.len(), 1);
            assert_eq!(accepted.assumptions[0].index, 0);
            assert!(accepted.assumptions[0].proposition == goal);
            let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
            assert_eq!(receipt.context_depth, 1);
            assert_eq!(receipt.declarations, 0);
            assert_eq!(receipt.assumption_closure, 0);
        } else {
            assert!(matches!(result, Err(ProofError::AssumptionConclusionMismatch(0, _))));
        }
        assert_eq!(bounded_verification_entries(), (before.0 + 1, before.1 + usize::from(valid)));
        eprintln!("complete scalar admission returned depth={depth} valid={valid}");
    }
}).join().expect("complete scalar admission and owned receipts stay on a default stack");
}

#[test]
fn deep_open_integer_admission_preserves_exact_premises_on_default_stack() {
    std::thread::spawn(|| {
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
        let scalar_type = ScalarType::Integer(integer);
        let id = ValueId::new(1).expect("source scalar");
        let context = PropositionContext::from_value_types([(id, scalar_type)]).expect("context");
        let statement = |depth, valid| {
            let mut value = if valid {
                ScalarTerm::value(id, scalar_type)
            } else {
                ScalarTerm::integer(integer, IntegerValue::Unsigned(1)).expect("changed leaf")
            };
            for _ in 0..depth {
                value = ScalarTerm::ExactIntegerAdd {
                    scalar_type: integer,
                    left: Box::new(
                        ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).expect("zero"),
                    ),
                    right: Box::new(value),
                };
            }
            Proposition::Equal(value, ScalarTerm::value(id, scalar_type))
        };
        for (depth, valid) in [(128, true), (8192, true), (8192, false)] {
            let goal = statement(depth, true);
            context
                .validate(&goal)
                .expect("the complete source question is admitted");
            let copied = goal.clone();
            assert!(copied == goal);
            use std::hash::{Hash, Hasher};
            let mut original_hash = std::collections::hash_map::DefaultHasher::new();
            let mut copied_hash = std::collections::hash_map::DefaultHasher::new();
            goal.hash(&mut original_hash);
            copied.hash(&mut copied_hash);
            assert_eq!(original_hash.finish(), copied_hash.finish());
            let assumptions = [statement(depth, true)];
            let proof = ProofNode {
                conclusion: statement(depth, valid),
                rule: ProofRule::Assumption { index: 0 },
            };
            let before = bounded_verification_entries();
            let result = super::accept_proof_evidence_with_machine_parameters(
                &context,
                &goal,
                &assumptions,
                &[],
                &[],
                &proof,
            );
            if valid {
                let accepted =
                    result.expect("the independent kernel judges this exact open-integer premise");
                assert_eq!(accepted.rules, vec![AcceptedProofRule::Assumption]);
                assert_eq!(accepted.assumptions.len(), 1);
                assert_eq!(accepted.assumptions[0].index, 0);
                assert!(accepted.assumptions[0].proposition == goal);
                assert!(accepted.semantic_axioms.is_empty());
                let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
                assert!(receipt.declarations > 1);
                assert_eq!(
                    (receipt.assumption_closure, receipt.context_depth),
                    (1, 1),
                    "only the single free integer value remains in the assumption closure"
                );
                assert!(receipt.arena_slots > depth as u32);
                eprintln!("complete open-integer admission depth={depth} {receipt:?}");
            } else {
                assert!(
                    matches!(result, Err(ProofError::AssumptionConclusionMismatch(0, _))),
                    "a changed deepest leaf cannot cite the original complete premise"
                );
            }
            assert_eq!(
                bounded_verification_entries(),
                (before.0 + 1, before.1 + usize::from(valid)),
                "public admission and denotation execute on the default-stack caller"
            );
        }
    })
    .join()
    .expect("open-integer admission and owned receipts use the platform default stack");
}
