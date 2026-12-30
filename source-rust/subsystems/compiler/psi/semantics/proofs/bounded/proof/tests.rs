// Integration and unit tests for bounded proof-evidence verification, DAG sharing, trust-closure recording, and default-stack deep derivations.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::slice::from_ref;
use std::sync::Arc;

use super::{
    AcceptedPremise, AcceptedProofRule, IntegerAffineBoundConversionError,
    IntegerAffineWitnessError, IntegerCastBoundConversionError, IntegerCastChainWitnessError,
    IntegerCorrelatedForbiddenRootConversionError, IntegerCorrelatedForbiddenRootWitnessError,
    MathematicalCoreDecision, ProofError, ProofNode, ProofRule, Proposition, PropositionContext,
    ValueId, accept_proof_evidence, accept_proof_evidence_with_machine_parameters,
    check_proof_evidence, lift_fixed_integer_relation,
};
use crate::bounded_observations::bounded_verification_entries;
use crate::proof::{assumption_proof, semantic_axiom_proof};
use crate::test_dsl::{
    affine_bound_proof, assume_arc, axiom_arc, bool_not, closed_int_proof, conjunction,
    disj_intro_proof, disjunction, eq_trans_proof, exact_add, exact_cast, exact_mul, implication,
    int_context, int_var, math_le, math_signed, math_var, order_subst_proof, proof_of, prop_eq,
    prop_le, signed_lit, signed_type, transport_proof, truth_proof, typed_context, unsigned_lit,
    unsigned_type, value_id,
};
use crate::{
    CorrelatedAffineBranchWitness, IntegerCastChainWitness, IntegerCorrelatedForbiddenRootWitness,
    affine_witness, correlated_step,
};
use semantic_vocabulary::{
    ContentAlgebra, ContentAlgebraKind, ContentConservation, ContentDomainId, ContentPlaceSegment,
    ContentPlaceVersion, ContentProjectionIdentity, ContentStructuralPlace, ContentTerm,
    IntegerType, PlaceId, PropositionId, ScalarTerm, ScalarType, StructuralPlaceKind,
};

fn atom(raw: u64) -> Proposition {
    Proposition::Atom(PropositionId::new(raw).expect("nonzero proposition atom"))
}

fn recorded_premise(index: usize, proposition: &Proposition) -> AcceptedPremise {
    AcceptedPremise {
        index,
        proposition: proposition.clone(),
    }
}

fn transport_proof_evidence() -> (PropositionContext, Vec<Proposition>, ProofNode) {
    let integer_type = signed_type(8);
    let source = int_var(1, integer_type);
    let destination = int_var(2, integer_type);
    let ceiling = signed_lit(integer_type, 100);
    let axioms = vec![
        prop_le(source.clone(), ceiling.clone()),
        prop_eq(destination.clone(), source),
    ];
    let proof = transport_proof(
        prop_le(destination, ceiling),
        semantic_axiom_proof(axioms[0].clone(), 0),
        vec![axiom_arc(axioms[1].clone(), 1)],
    );
    (int_context(2, integer_type), axioms, proof)
}

fn build_transport_diamond(
    step_count: u64,
    inclusive_end: bool,
) -> (PropositionContext, Vec<Proposition>, Arc<ProofNode>) {
    let integer_type = unsigned_type(64);
    let context = int_context(step_count + 1, integer_type);
    let var = |raw| int_var(raw, integer_type);
    let zero = unsigned_lit(integer_type, 0);
    let limit = if inclusive_end {
        step_count + 1
    } else {
        step_count
    };
    let mut assumptions = vec![prop_eq(var(1), zero.clone())];
    for step in 1..limit {
        assumptions.push(prop_eq(var(step + 1), var(step)));
    }
    let mut current = assume_arc(assumptions[0].clone(), 0);
    let mut chain = vec![current.clone()];
    for step in 1..limit {
        let index = usize::try_from(step).unwrap();
        // Each step cites BOTH the direct step `v_{step+1} == v_step` AND every
        // earlier derived `v_k == 0` node via shared `Arc` — an exponential tree without DAG memoization.
        let mut equalities = chain.clone();
        equalities.push(assume_arc(assumptions[index].clone(), index));
        let next = Arc::new(proof_of(
            prop_eq(var(step + 1), zero.clone()),
            ProofRule::ValueEqualityTransport {
                premise: current,
                equalities,
            },
        ));
        chain.push(next.clone());
        current = next;
    }
    (context, assumptions, current)
}

#[test]
fn shared_transport_diamond_dag_verifies_in_linear_time() {
    let count = 32;
    let (context, assumptions, current) = build_transport_diamond(count, false);
    let accepted =
        accept_proof_evidence(&context, &current.conclusion, &assumptions, &[], &current).unwrap();
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));
    assert_eq!(accepted.assumptions.len(), usize::try_from(count).unwrap());
}

#[test]
fn shared_ambient_dag_reused_across_disjunction_branches_and_isolates_local_assumptions() {
    let integer_type = unsigned_type(64);
    let (context, mut assumptions, current) = build_transport_diamond(12, true);
    let disj_indices: Vec<(Proposition, usize)> = [(1, 2), (3, 4), (5, 6), (7, 8)]
        .into_iter()
        .map(|(left, right)| {
            let disj = disjunction([atom(left), atom(right)]);
            let index = assumptions.len();
            assumptions.push(disj.clone());
            (disj, index)
        })
        .collect();
    let tri_disj = disjunction([atom(101), atom(102), atom(103)]);
    let tri_index = assumptions.len();
    assumptions.push(tri_disj.clone());

    let goal = current.conclusion.clone();
    let single_denoted_slots =
        crate::denote_bounded_proof_evidence(&context, &goal, &assumptions, &[], &current)
            .unwrap()
            .arena
            .len();

    // Reuse the exact same shared `Arc<ProofNode>` across all 16 leaves of a
    // 4-level binary split (same de Bruijn depth -> zero shifts, O(1) slots).
    let wrap_ambient = || {
        proof_of(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: current.clone(),
                equalities: vec![assume_arc(assumptions[0].clone(), 0)],
            },
        )
    };
    let mut split_proof = Arc::new(wrap_ambient());
    for (disj, index) in disj_indices.iter().rev() {
        split_proof = Arc::new(proof_of(
            goal.clone(),
            ProofRule::DisjunctionElimination {
                disjunction: assume_arc(disj.clone(), *index),
                branches: vec![split_proof.clone(), split_proof],
            },
        ));
    }
    let split_denoted_slots =
        crate::denote_bounded_proof_evidence(&context, &goal, &assumptions, &[], &split_proof)
            .unwrap()
            .arena
            .len();
    assert!(
        split_denoted_slots < single_denoted_slots * 2,
        "ambient DAG should share elaborated arena slots across 16 same-depth leaves (single={single_denoted_slots}, split={split_denoted_slots})",
    );
    accept_proof_evidence(&context, &goal, &assumptions, &[], &split_proof).unwrap();

    // Also verify cross-depth shift reuse across a 3-way disjunction (where
    // branch 0 is at depth +1 and branches 1..2 are at depth +2).
    let tri_proof = proof_of(
        goal.clone(),
        ProofRule::DisjunctionElimination {
            disjunction: assume_arc(tri_disj, tri_index),
            branches: vec![
                Arc::new(wrap_ambient()),
                Arc::new(wrap_ambient()),
                Arc::new(wrap_ambient()),
            ],
        },
    );
    accept_proof_evidence(&context, &goal, &assumptions, &[], &tri_proof).unwrap();

    // Negative twin: a shared `Arc<ProofNode>` citing the local branch
    // hypothesis (at index `assumptions.len()`) must NOT leak across sibling
    // branches whose local assumptions differ.
    let local_index = assumptions.len();
    let local_zero = prop_eq(int_var(1, integer_type), unsigned_lit(integer_type, 1));
    let local_one = prop_eq(int_var(1, integer_type), unsigned_lit(integer_type, 2));
    let mut neg_assumptions = assumptions;
    let neg_disj = disjunction([local_zero.clone(), local_one]);
    let neg_disj_index = neg_assumptions.len();
    neg_assumptions.push(neg_disj.clone());
    let shared_local = assume_arc(local_zero.clone(), local_index + 1);
    let forged_branch = || {
        Arc::new(proof_of(
            local_zero.clone(),
            ProofRule::ValueEqualityTransport {
                premise: shared_local.clone(),
                equalities: vec![assume_arc(neg_assumptions[0].clone(), 0)],
            },
        ))
    };
    let forged = proof_of(
        local_zero.clone(),
        ProofRule::DisjunctionElimination {
            disjunction: assume_arc(neg_disj, neg_disj_index),
            branches: vec![forged_branch(), forged_branch()],
        },
    );
    assert!(matches!(
        accept_proof_evidence(&context, &local_zero, &neg_assumptions, &[], &forged),
        Err(ProofError::AssumptionConclusionMismatch(_, _))
    ));
    assert!(matches!(
        crate::denote_bounded_proof_evidence(&context, &local_zero, &neg_assumptions, &[], &forged),
        Err(crate::BoundedDenotationError::ProofEvidence(
            ProofError::AssumptionConclusionMismatch(_, _)
        ))
    ));
}

fn identity_implication_proof(premise: Proposition) -> ProofNode {
    proof_of(
        implication(premise.clone(), premise.clone()),
        ProofRule::ImplicationIntroduction {
            body: assume_arc(premise, 0),
        },
    )
}

#[test]
fn exact_citations_use_the_current_local_premise() {
    let first = identity_implication_proof(atom(1));
    let second = identity_implication_proof(atom(2));
    let goal = conjunction([first.conclusion.clone(), second.conclusion.clone()]);
    let mut proof = proof_of(
        goal.clone(),
        ProofRule::ConjunctionIntroduction(vec![Arc::new(first), Arc::new(second)]),
    );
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
    let ProofRule::ImplicationIntroduction { body } = &mut Arc::make_mut(&mut children[1]).rule
    else {
        unreachable!()
    };
    Arc::make_mut(body).conclusion = atom(1);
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
    let missing = value_id(99);
    let value = ScalarTerm::value(
        missing,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let malformed = prop_eq(value.clone(), value);
    let truth = truth_proof();
    let truth_prop = Proposition::Truth;
    for is_axiom in [false, true] {
        let (assumptions, axioms) = if is_axiom {
            (&[][..], from_ref(&malformed))
        } else {
            (from_ref(&malformed), &[][..])
        };
        assert!(matches!(
            accept_proof_evidence(&context, &truth_prop, assumptions, axioms, &truth),
            Err(ProofError::MalformedProposition(
                semantic_vocabulary::PropositionError::UnknownValue(id)
            )) if id == missing
        ));
        assert!(matches!(
            crate::denote_bounded_proof_evidence(&context, &truth_prop, assumptions, axioms, &truth),
            Err(crate::BoundedDenotationError::ProofEvidence(
                ProofError::MalformedProposition(
                    semantic_vocabulary::PropositionError::UnknownValue(id)
                )
            )) if id == missing
        ));

        let (proof, assumptions, axioms, expected) = if is_axiom {
            (
                semantic_axiom_proof(Proposition::Truth, 1),
                &[][..],
                from_ref(&truth_prop),
                ProofError::UnknownSemanticAxiom(1),
            )
        } else {
            (
                assumption_proof(Proposition::Truth, 1),
                from_ref(&truth_prop),
                &[][..],
                ProofError::UnknownAssumption(1),
            )
        };
        assert_eq!(
            accept_proof_evidence(&context, &truth_prop, assumptions, axioms, &proof),
            Err(expected.clone())
        );
        assert!(matches!(
            crate::denote_bounded_proof_evidence(&context, &truth_prop, assumptions, axioms, &proof),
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
        assert!(
            accept_proof_evidence(&context, &Proposition::Falsehood, &[], &axioms, &proof).is_err()
        );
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
    let integer_type = signed_type(16);
    let assumption = prop_le(signed_lit(integer_type, 0), int_var(88, integer_type));
    let goal = lift_fixed_integer_relation(&assumption).expect("mathematical carrier relation");
    let context = typed_context(&[(88, ScalarType::Integer(integer_type))]);
    assert!(
        check_proof_evidence(
            &context,
            &goal,
            from_ref(&assumption),
            &[],
            &assumption_proof(goal.clone(), 0)
        )
        .is_ok()
    );
    let wrong = math_le(math_signed(1), math_var(88, integer_type));
    assert!(
        check_proof_evidence(
            &context,
            &wrong,
            from_ref(&assumption),
            &[],
            &assumption_proof(wrong.clone(), 0),
        )
        .is_err()
    );
}

#[test]
fn disjunction_introduction_checks_one_exact_selected_child() {
    let left = atom(1);
    let right = atom(2);
    let goal = disjunction([left.clone(), right.clone()]);
    let branch = |proposition: Proposition, assumption: usize, index: usize| {
        disj_intro_proof(
            goal.clone(),
            assumption_proof(proposition, assumption),
            index,
        )
    };
    let assumptions = [left.clone(), right.clone()];
    let context = PropositionContext::default();

    for (proof, expected) in [
        (branch(left.clone(), 0, 0), left.clone()),
        (branch(right.clone(), 1, 1), right.clone()),
    ] {
        let accepted = accept_proof_evidence(&context, &goal, &assumptions, &[], &proof)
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
            &context,
            &goal,
            &assumptions,
            &[],
            &branch(left.clone(), 0, 2)
        ),
        Err(ProofError::UnknownDisjunct(2))
    );
    assert_eq!(
        check_proof_evidence(
            &context,
            &goal,
            &assumptions,
            &[],
            &branch(left.clone(), 0, 1)
        ),
        Err(ProofError::DisjunctConclusionMismatch)
    );
    let non_disjunction = implication(left.clone(), left.clone());
    assert_eq!(
        check_proof_evidence(
            &context,
            &non_disjunction,
            &assumptions,
            &[],
            &disj_intro_proof(non_disjunction.clone(), assumption_proof(left, 0), 0),
        ),
        Err(ProofError::RuleConclusionMismatch(
            "disjunction introduction"
        ))
    );
}

#[test]
fn integer_order_transitivity_weakens_a_negative_bound_for_nonzero() {
    let integer_type = signed_type(8);
    let divisor = int_var(1, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let negative_two_bound = prop_le(divisor.clone(), lit(-2));
    let negative_one_bound = prop_le(divisor.clone(), lit(-1));
    let goal = disjunction([negative_one_bound.clone(), prop_le(lit(1), divisor)]);
    let weakened = proof_of(
        negative_one_bound,
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: axiom_arc(negative_two_bound.clone(), 0),
            middle_less_or_equal_right: Arc::new(closed_int_proof(prop_le(lit(-2), lit(-1)))),
        },
    );
    let proof = disj_intro_proof(goal.clone(), weakened, 0);
    let acceptance = accept_proof_evidence(
        &int_context(1, integer_type),
        &goal,
        &[],
        from_ref(&negative_two_bound),
        &proof,
    )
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
    let integer_type = signed_type(8);
    let left = int_var(1, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let first = prop_le(left.clone(), lit(-2));
    let context = int_context(1, integer_type);
    let make_proof = |second: Proposition, conclusion: Proposition| {
        proof_of(
            conclusion,
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: assume_arc(first.clone(), 0),
                middle_less_or_equal_right: Arc::new(closed_int_proof(second)),
            },
        )
    };
    let expected = prop_le(left.clone(), lit(-1));
    let wider = signed_type(16);
    for (second, conclusion, error) in [
        (
            prop_le(lit(-3), lit(-1)),
            expected.clone(),
            ProofError::IntegerOrderMiddleMismatch,
        ),
        (
            prop_le(signed_lit(wider, -2), signed_lit(wider, -1)),
            expected.clone(),
            ProofError::IntegerOrderMiddleMismatch,
        ),
        (
            prop_le(lit(-2), lit(-1)),
            prop_le(left, lit(0)),
            ProofError::IntegerOrderConclusionMismatch,
        ),
        (
            prop_eq(lit(-2), lit(-2)),
            expected,
            ProofError::RulePremiseMismatch("integer <= transitivity"),
        ),
    ] {
        assert_eq!(
            check_proof_evidence(
                &context,
                &conclusion,
                from_ref(&first),
                &[],
                &make_proof(second, conclusion.clone())
            ),
            Err(error)
        );
    }
}

#[test]
fn integer_order_substitution_transports_either_endpoint_in_either_equality_orientation() {
    let integer_type = signed_type(8);
    let divisor = int_var(1, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let context = int_context(1, integer_type);

    let positive_equality = prop_eq(divisor.clone(), lit(5));
    let positive = prop_le(lit(1), divisor.clone());
    let positive_proof = order_subst_proof(
        positive.clone(),
        closed_int_proof(prop_le(lit(1), lit(5))),
        semantic_axiom_proof(positive_equality.clone(), 0),
        1,
    );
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

    let reverse_negative_equality = prop_eq(lit(-2), divisor.clone());
    let negative = prop_le(divisor, lit(-1));
    let negative_proof = order_subst_proof(
        negative.clone(),
        closed_int_proof(prop_le(lit(-2), lit(-1))),
        assumption_proof(reverse_negative_equality.clone(), 0),
        0,
    );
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
    let integer_type = signed_type(8);
    let divisor = int_var(1, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let context = int_context(1, integer_type);
    let relation = prop_le(lit(1), lit(5));
    let equality = prop_eq(lit(5), divisor.clone());
    let conclusion = prop_le(lit(1), divisor.clone());
    let relation_child = || closed_int_proof(relation.clone());
    let equality_child = || semantic_axiom_proof(equality.clone(), 0);
    let unrelated = prop_eq(lit(4), divisor.clone());

    for (proof, goal, axioms, expected) in [
        (
            order_subst_proof(conclusion.clone(), relation_child(), equality_child(), 2),
            conclusion.clone(),
            vec![equality.clone()],
            ProofError::UnknownIntegerOrderEndpoint(2),
        ),
        (
            order_subst_proof(
                prop_le(lit(0), divisor.clone()),
                relation_child(),
                equality_child(),
                1,
            ),
            prop_le(lit(0), divisor),
            vec![equality.clone()],
            ProofError::IntegerOrderUnchangedEndpointMismatch,
        ),
        (
            order_subst_proof(
                conclusion.clone(),
                relation_child(),
                semantic_axiom_proof(unrelated.clone(), 0),
                1,
            ),
            conclusion.clone(),
            vec![unrelated],
            ProofError::IntegerOrderSubstitutionMismatch,
        ),
        (
            order_subst_proof(conclusion.clone(), truth_proof(), equality_child(), 1),
            conclusion.clone(),
            vec![equality.clone()],
            ProofError::RulePremiseMismatch("integer order substitution relation"),
        ),
        (
            order_subst_proof(conclusion.clone(), relation_child(), truth_proof(), 1),
            conclusion.clone(),
            vec![],
            ProofError::RulePremiseMismatch("integer order substitution equality"),
        ),
        (
            order_subst_proof(Proposition::Truth, relation_child(), equality_child(), 1),
            Proposition::Truth,
            vec![equality.clone()],
            ProofError::RuleConclusionMismatch("integer order substitution"),
        ),
        (
            order_subst_proof(
                conclusion.clone(),
                semantic_axiom_proof(relation, 1),
                equality_child(),
                1,
            ),
            conclusion,
            vec![equality],
            ProofError::UnknownSemanticAxiom(1),
        ),
    ] {
        assert_eq!(
            check_proof_evidence(&context, &goal, &[], &axioms, &proof),
            Err(expected)
        );
    }
}

#[test]
fn integer_affine_bound_checks_root_proof_normalization_and_exact_custody() {
    let integer_type = signed_type(8);
    let root = int_var(1, integer_type);
    let target = int_var(2, integer_type);
    let sibling = int_var(3, integer_type);
    let lit = |value| signed_lit(integer_type, value);
    let context = int_context(3, integer_type);
    let root_bound = prop_le(lit(1), root.clone());
    let landing = prop_eq(sibling.clone(), lit(2));
    let definition = prop_eq(
        target.clone(),
        exact_add(integer_type, root.clone(), sibling),
    );
    let semantic_axioms = [landing.clone(), definition.clone()];
    let conclusion = prop_le(lit(3), target.clone());
    let make_proof = |defs: Vec<usize>, lits: Vec<Option<usize>>, goal: &Proposition| {
        affine_bound_proof(
            goal,
            assumption_proof(root_bound.clone(), 0),
            affine_witness(root.clone(), target.clone(), defs, lits),
        )
    };

    let accepted = accept_proof_evidence(
        &context,
        &conclusion,
        from_ref(&root_bound),
        &semantic_axioms,
        &make_proof(vec![1], vec![Some(0)], &conclusion),
    )
    .expect("root proof and exact affine definition prove the mapped bound");
    assert_eq!(
        accepted.rules,
        vec![
            AcceptedProofRule::Assumption,
            AcceptedProofRule::IntegerAffineBound
        ]
    );
    assert_eq!(
        accepted.semantic_axioms,
        vec![
            recorded_premise(0, &landing),
            recorded_premise(1, &definition)
        ]
    );
    assert_eq!(
        check_proof_evidence(
            &context,
            &conclusion,
            from_ref(&root_bound),
            &semantic_axioms,
            &make_proof(vec![2], vec![Some(0)], &conclusion),
        ),
        Err(ProofError::IntegerAffineWitness(
            IntegerAffineWitnessError::UnknownSemanticAxiom(2),
        ))
    );
    let wrong_conclusion = prop_le(lit(2), target.clone());
    assert_eq!(
        check_proof_evidence(
            &context,
            &wrong_conclusion,
            from_ref(&root_bound),
            &semantic_axioms,
            &make_proof(vec![1], vec![Some(0)], &wrong_conclusion),
        ),
        Err(ProofError::IntegerAffineBoundConversion(
            IntegerAffineBoundConversionError::ConclusionMismatch,
        ))
    );
    let non_order_proof = affine_bound_proof(
        &conclusion,
        truth_proof(),
        affine_witness(root, target, vec![1], vec![Some(0)]),
    );
    assert_eq!(
        check_proof_evidence(
            &context,
            &conclusion,
            from_ref(&root_bound),
            &semantic_axioms,
            &non_order_proof
        ),
        Err(ProofError::IntegerAffineBoundConversion(
            IntegerAffineBoundConversionError::TruthRootWithoutTotalImage,
        ))
    );
}

#[test]
fn integer_cast_bound_checks_complete_definition_word_and_exact_custody() {
    let i16_type = signed_type(16);
    let u16_type = unsigned_type(16);
    let i8_type = signed_type(8);
    let root = int_var(1, i16_type);
    let target = int_var(2, i8_type);
    let middle = int_var(3, u16_type);
    let context = typed_context(&[
        (1, ScalarType::Integer(i16_type)),
        (2, ScalarType::Integer(i8_type)),
        (3, ScalarType::Integer(u16_type)),
    ]);
    let root_bound = prop_le(signed_lit(i16_type, 1), root.clone());
    let definition = prop_eq(target.clone(), exact_cast(i16_type, i8_type, root.clone()));
    let conclusion = prop_le(signed_lit(i8_type, 1), target.clone());
    let make_proof = |definition_axioms, goal: &Proposition| {
        proof_of(
            goal.clone(),
            ProofRule::IntegerCastBound {
                root_bound: assume_arc(root_bound.clone(), 0),
                witness: Arc::new(IntegerCastChainWitness {
                    root: root.clone(),
                    target: target.clone(),
                    definition_axioms,
                }),
            },
        )
    };

    let accepted = accept_proof_evidence(
        &context,
        &conclusion,
        from_ref(&root_bound),
        from_ref(&definition),
        &make_proof(vec![0], &conclusion),
    )
    .expect("one cast maps the independently proved root bound");
    assert_eq!(
        accepted.rules,
        vec![
            AcceptedProofRule::Assumption,
            AcceptedProofRule::IntegerCastBound
        ]
    );
    assert_eq!(
        accepted.semantic_axioms,
        vec![recorded_premise(0, &definition)]
    );

    let first_definition = prop_eq(middle.clone(), exact_cast(i16_type, u16_type, root.clone()));
    let second_definition = prop_eq(target.clone(), exact_cast(u16_type, i8_type, middle));
    let multi_axioms = [first_definition.clone(), second_definition.clone()];
    let accepted = accept_proof_evidence(
        &context,
        &conclusion,
        from_ref(&root_bound),
        &multi_axioms,
        &make_proof(vec![0, 1], &conclusion),
    )
    .expect("the complete contiguous cast word maps the root bound");
    assert_eq!(
        accepted.semantic_axioms,
        vec![
            recorded_premise(0, &first_definition),
            recorded_premise(1, &second_definition),
        ]
    );
    assert_eq!(
        check_proof_evidence(
            &context,
            &conclusion,
            from_ref(&root_bound),
            from_ref(&definition),
            &make_proof(vec![1], &conclusion),
        ),
        Err(ProofError::IntegerCastChainWitness(
            IntegerCastChainWitnessError::UnknownSemanticAxiom(1),
        ))
    );
    let wrong_conclusion = prop_le(target.clone(), signed_lit(i8_type, 1));
    assert_eq!(
        check_proof_evidence(
            &context,
            &wrong_conclusion,
            from_ref(&root_bound),
            from_ref(&definition),
            &make_proof(vec![0], &wrong_conclusion),
        ),
        Err(ProofError::IntegerCastBoundConversion(
            IntegerCastBoundConversionError::ConclusionTargetMismatch,
        ))
    );
}

#[test]
fn implication_proof_evidence_is_checked_structurally() {
    let proof = identity_implication_proof(atom(1));
    let accepted = accept_proof_evidence(
        &PropositionContext::default(),
        &proof.conclusion,
        &[],
        &[],
        &proof,
    )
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
    let proposition = atom(1);
    let goal = disjunction([
        proposition.clone(),
        implication(proposition, Proposition::Falsehood),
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
    let cited = atom(1);
    let replacement = atom(2);
    let proof = assumption_proof(cited.clone(), 0);
    let context = PropositionContext::default();
    let accepted = accept_proof_evidence(&context, &cited, from_ref(&cited), &[], &proof)
        .expect("exact cited premise");
    assert_eq!(accepted.assumptions, vec![recorded_premise(0, &cited)]);
    assert!(matches!(
        accept_proof_evidence(&context, &cited, &[replacement], &[], &proof),
        Err(ProofError::AssumptionConclusionMismatch(0, _))
    ));
}

#[test]
fn nested_scopes_do_not_export_discharged_same_index_premises() {
    let first = identity_implication_proof(atom(1));
    let second = identity_implication_proof(atom(2));
    let goal = conjunction([first.conclusion.clone(), second.conclusion.clone()]);
    let proof = proof_of(
        goal.clone(),
        ProofRule::ConjunctionIntroduction(vec![Arc::new(first), Arc::new(second)]),
    );
    let accepted = accept_proof_evidence(&PropositionContext::default(), &goal, &[], &[], &proof)
        .expect("both nested implication premises");
    assert!(accepted.assumptions.is_empty());
}

#[test]
fn semantic_equalities_compose_only_through_the_same_middle_term() {
    let integer_type = signed_type(32);
    let first = int_var(1, integer_type);
    let second = int_var(2, integer_type);
    let seven = signed_lit(integer_type, 7);
    let axioms = [
        prop_eq(first.clone(), second.clone()),
        prop_eq(second, seven.clone()),
    ];
    let goal = prop_eq(first, seven);
    let proof = eq_trans_proof(
        goal.clone(),
        semantic_axiom_proof(axioms[0].clone(), 0),
        semantic_axiom_proof(axioms[1].clone(), 1),
    );
    let accepted =
        accept_proof_evidence(&int_context(2, integer_type), &goal, &[], &axioms, &proof)
            .expect("transitive equality");
    assert_eq!(
        accepted.semantic_axioms,
        vec![
            recorded_premise(0, &axioms[0]),
            recorded_premise(1, &axioms[1])
        ]
    );
}

#[test]
fn canonical_content_equalities_compose_through_either_orientation() {
    let root = PlaceId::new(1).expect("place");
    let projection = ContentProjectionIdentity {
        domain: ContentDomainId::new(2).expect("domain"),
        projection_report_fingerprint: 3,
    };
    let field_term = |field: &str| ContentTerm::Projection {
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
    let first = field_term("a");
    let second = field_term("b");
    let third = field_term("c");
    let axioms = [
        Proposition::ContentConservation(ContentConservation::new(
            algebra.clone(),
            first.clone(),
            third.clone(),
        )),
        Proposition::ContentConservation(ContentConservation::new(
            algebra.clone(),
            second.clone(),
            third,
        )),
    ];
    let goal = Proposition::ContentConservation(ContentConservation::new(algebra, first, second));
    let proof = eq_trans_proof(
        goal.clone(),
        semantic_axiom_proof(axioms[0].clone(), 0),
        semantic_axiom_proof(axioms[1].clone(), 1),
    );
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
    let integer_type = signed_type(8);
    let lit = |raw| signed_lit(integer_type, raw);
    let root = int_var(100, integer_type);
    let dividend = int_var(101, integer_type);
    let product = int_var(102, integer_type);
    let divisor = int_var(103, integer_type);
    let semantic_axioms = vec![
        prop_eq(
            dividend.clone(),
            exact_mul(integer_type, root.clone(), lit(-2)),
        ),
        prop_eq(
            product.clone(),
            exact_mul(integer_type, root.clone(), lit(2)),
        ),
        prop_eq(divisor.clone(), exact_add(integer_type, product, lit(1))),
    ];
    let requirements = vec![
        prop_le(lit(-1), root.clone()),
        prop_le(root.clone(), lit(0)),
    ];
    let goal = disjunction([
        prop_le(divisor.clone(), lit(-2)),
        prop_le(lit(1), divisor.clone()),
        conjunction([
            prop_le(divisor.clone(), lit(-1)),
            prop_le(lit(-127), dividend.clone()),
        ]),
    ]);
    let proof = proof_of(
        goal,
        ProofRule::IntegerCorrelatedForbiddenRoots {
            witness: Arc::new(IntegerCorrelatedForbiddenRootWitness {
                dividend: CorrelatedAffineBranchWitness {
                    root: root.clone(),
                    target: dividend,
                    steps: vec![correlated_step(0, None)],
                },
                divisor: CorrelatedAffineBranchWitness {
                    root,
                    target: divisor,
                    steps: vec![correlated_step(1, None), correlated_step(2, None)],
                },
                definition_axiom_count: 3,
                lower_bound_axiom: 3,
                upper_bound_axiom: 4,
                conclusion: conjunction(requirements.clone()),
            }),
        },
    );
    let context = typed_context(&[
        (100, ScalarType::Integer(integer_type)),
        (101, ScalarType::Integer(integer_type)),
        (102, ScalarType::Integer(integer_type)),
        (103, ScalarType::Integer(integer_type)),
    ]);
    (
        context,
        semantic_axioms,
        requirements,
        vec![value_id(100)],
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
            &[value_id(999)],
            &proof,
        ),
        Err(ProofError::IntegerCorrelatedForbiddenRootWitness(
            IntegerCorrelatedForbiddenRootWitnessError::RootNotSignedNative(_)
        ))
    ));
    let forged = proof_of(Proposition::Truth, proof.rule);
    assert_eq!(
        accept_proof_evidence_with_machine_parameters(
            &context,
            &forged.conclusion,
            &requirements,
            &axioms,
            &[value_id(100)],
            &forged,
        ),
        Err(ProofError::IntegerCorrelatedForbiddenRootConversion(
            IntegerCorrelatedForbiddenRootConversionError::ConclusionMismatch,
        ))
    );
}

fn assert_proposition_clone_and_hash(proposition: &Proposition, check_ord: bool) {
    let copied = proposition.clone();
    assert!(copied == *proposition);
    if check_ord {
        assert_eq!(copied.cmp(proposition), std::cmp::Ordering::Equal);
    }
    let mut original_hash = DefaultHasher::new();
    let mut copy_hash = DefaultHasher::new();
    proposition.hash(&mut original_hash);
    copied.hash(&mut copy_hash);
    assert_eq!(original_hash.finish(), copy_hash.finish());
}

fn check_deep_assumption_case(
    context: &PropositionContext,
    goal: &Proposition,
    premise: Proposition,
    claimed: Proposition,
    valid: bool,
) -> Option<super::ProofEvidenceAcceptance> {
    let assumptions = [premise];
    let proof = assumption_proof(claimed, 0);
    let before = bounded_verification_entries();
    let result = accept_proof_evidence_with_machine_parameters(
        context,
        goal,
        &assumptions,
        &[],
        &[],
        &proof,
    );
    assert_eq!(
        bounded_verification_entries(),
        (before.0 + 1, before.1 + usize::from(valid)),
        "public admission and denotation execute on the default-stack caller"
    );
    if valid {
        let accepted = result.expect("exact assumption is independently kernel judged");
        assert_eq!(accepted.assumptions.len(), 1);
        assert_eq!(accepted.assumptions[0].index, 0);
        assert!(accepted.assumptions[0].proposition == *goal);
        Some(accepted)
    } else {
        assert!(
            matches!(result, Err(ProofError::AssumptionConclusionMismatch(0, _))),
            "a changed leaf cannot cite the old complete premise"
        );
        None
    }
}

#[test]
fn deep_logical_assumption_admission_uses_default_stack_and_exact_premise() {
    std::thread::spawn(|| {
        fn nested(last: Proposition) -> Proposition {
            let mut proposition = last;
            for depth in 0..8192 {
                proposition = match depth % 3 {
                    0 => implication(Proposition::Truth, proposition),
                    1 => conjunction([Proposition::Truth, proposition]),
                    _ => disjunction([Proposition::Falsehood, proposition]),
                };
            }
            proposition
        }
        let context = PropositionContext::default();
        for valid in [true, false] {
            let goal = nested(Proposition::Truth);
            context
                .validate(&goal)
                .expect("the whole source goal is admitted");
            let leaf = if valid {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            };
            if let Some(accepted) = check_deep_assumption_case(
                &context,
                &goal,
                nested(Proposition::Truth),
                nested(leaf),
                valid,
            ) {
                let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
                assert_eq!(
                    (
                        receipt.context_depth,
                        receipt.declarations,
                        receipt.assumption_closure
                    ),
                    (1, 0, 0)
                );
            }
        }
    })
    .join()
    .expect("complete logical admission and owned receipts stay on a default stack");
}

#[test]
fn deep_scalar_assumption_admission_uses_default_stack_and_exact_premise() {
    std::thread::spawn(|| {
        fn statement(depth: usize, right: bool) -> Proposition {
            let chain = |seed: bool| {
                let mut value = ScalarTerm::Boolean(seed);
                for _ in 0..depth {
                    value = bool_not(value);
                }
                value
            };
            prop_eq(chain(true), chain(right))
        }
        let mut arena = crate::TermArena::new();
        let two = arena.insert(crate::Term::Two);
        let zero = arena.insert(crate::Term::TwoZero);
        let one = arena.insert(crate::Term::TwoOne);
        let mut endpoints = [one, one];
        for endpoint in &mut endpoints {
            for _ in 0..8192 {
                let motive = arena.insert(crate::Term::Lambda {
                    domain: two,
                    body: two,
                });
                *endpoint = arena.insert(crate::Term::CaseTwo {
                    motive,
                    zero_branch: one,
                    one_branch: zero,
                    scrutinee: *endpoint,
                });
            }
        }
        let expected = arena.insert(crate::Term::Id {
            ty: two,
            left: endpoints[0],
            right: endpoints[1],
        });
        let evidence = arena.insert(crate::Term::Variable(0));
        let proof_evidence =
            crate::MathematicalProofEvidence::closed(vec![expected], evidence, expected);
        let mut independent_budget = crate::Budget::default();
        crate::verify_mathematical_proof_evidence(
            &mut arena,
            &proof_evidence,
            &mut independent_budget,
        )
        .expect("sharing equal syntax lets the unchanged judgment fit the default allowance");
        let consumed = crate::DEFAULT_CONVERSION_STEPS - independent_budget.remaining();
        assert!(consumed > 0);
        crate::verify_mathematical_proof_evidence(
            &mut arena,
            &proof_evidence,
            &mut crate::Budget::new(consumed),
        )
        .expect("the complete judgment fits its measured reduction debit");
        assert!(matches!(
            crate::verify_mathematical_proof_evidence(
                &mut arena,
                &proof_evidence,
                &mut crate::Budget::new(consumed - 1)
            ),
            Err(crate::CoreError::StepCeiling)
        ));
        let context = PropositionContext::default();
        for (depth, valid) in [(8192, true), (64, true), (64, false)] {
            let goal = statement(depth, true);
            context
                .validate(&goal)
                .expect("the complete scalar statement is well formed");
            assert_proposition_clone_and_hash(&goal, true);
            if let Some(accepted) = check_deep_assumption_case(
                &context,
                &goal,
                statement(depth, true),
                statement(depth, valid),
                valid,
            ) {
                let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
                assert_eq!(
                    (
                        receipt.context_depth,
                        receipt.declarations,
                        receipt.assumption_closure
                    ),
                    (1, 0, 0)
                );
            }
        }
    })
    .join()
    .expect("complete scalar admission and owned receipts stay on a default stack");
}

#[test]
fn deep_open_integer_admission_preserves_exact_premises_on_default_stack() {
    std::thread::spawn(|| {
        let integer_type: IntegerType = unsigned_type(8);
        let context = int_context(1, integer_type);
        let statement = |depth, valid| {
            let mut value = if valid {
                int_var(1, integer_type)
            } else {
                unsigned_lit(integer_type, 1)
            };
            for _ in 0..depth {
                value = exact_add(integer_type, unsigned_lit(integer_type, 0), value);
            }
            prop_eq(value, int_var(1, integer_type))
        };
        for (depth, valid) in [(128, true), (8192, true), (8192, false)] {
            let goal = statement(depth, true);
            context
                .validate(&goal)
                .expect("the complete source question is admitted");
            assert_proposition_clone_and_hash(&goal, false);
            if let Some(accepted) = check_deep_assumption_case(
                &context,
                &goal,
                statement(depth, true),
                statement(depth, valid),
                valid,
            ) {
                assert_eq!(accepted.rules, vec![AcceptedProofRule::Assumption]);
                assert!(accepted.semantic_axioms.is_empty());
                let MathematicalCoreDecision::Judged(receipt) = accepted.mathematical_core;
                assert!(receipt.declarations > 1);
                assert_eq!(
                    (receipt.assumption_closure, receipt.context_depth),
                    (1, 1),
                    "only the single free integer value remains in the assumption closure"
                );
                assert!(receipt.arena_slots > depth as u32);
            }
        }
    })
    .join()
    .expect("open-integer admission and owned receipts use the platform default stack");
}
