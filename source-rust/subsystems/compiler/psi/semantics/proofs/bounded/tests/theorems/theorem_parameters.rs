// Integration tests for bounded theorem parameter telescopes, carrier bounds,
// hypotheses, address subjects, and IEEE float order chains.

use proof_admission::{
    BoundedTheoremError, Budget, Context, PrimitiveJudgment, ProofNode, ProofRule, Signature, Term,
    denote_bounded_implication_type, infer_sort, verify_bounded_theorem,
};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId,
};

fn fixture() -> (IntegerType, ValueId, ScalarTerm, ScalarTerm) {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let id = ValueId::new(1).unwrap();
    (
        integer,
        id,
        ScalarTerm::value(id, ScalarType::Integer(integer)),
        ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).unwrap(),
    )
}

#[test]
fn the_expected_implication_is_formed_without_automatically_proving_it() {
    let (integer, id, subject, zero) = fixture();
    let conclusion = Proposition::LessThan(zero, subject);
    let expected = denote_bounded_implication_type(
        &[(id, ScalarType::Integer(integer))],
        &[],
        &[],
        &[],
        &conclusion,
        &mut Budget::default(),
    )
    .expect("nonnegativity does not prove strict positivity, but the requirement has a type");
    let mut body = expected.ty;
    let mut binders = 0;
    while let Term::Pi { codomain, .. } = expected.arena.get(body) {
        binders += 1;
        body = codomain;
    }
    assert_eq!(binders, 3, "the u8 subject and both carrier bounds");
    assert!(matches!(expected.arena.get(body), Term::Squash { .. }));
}

#[test]
fn fixed_subjects_carrier_bounds_and_even_unused_premises_are_bound() {
    let (integer, id, subject, zero) = fixture();
    let premise = Proposition::LessThan(zero.clone(), subject.clone());
    let goal = Proposition::LessOrEqual(zero, subject);
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
    };
    let mut theorem = verify_bounded_theorem(
        &[(id, ScalarType::Integer(integer))],
        &[],
        &[],
        &goal,
        std::slice::from_ref(&premise),
        &[],
        &proof,
        &mut Budget::default(),
    )
    .expect("the exact carrier supplies nonnegativity for arbitrary u8 inputs");
    let proof_evidence = &theorem.denotation.proof_evidence;
    assert!(proof_evidence.context.is_empty());
    assert!(
        theorem.denotation.assumptions.is_empty(),
        "the derivation did not use the authored premise"
    );
    let mut body = proof_evidence.expected;
    let mut domains = Vec::new();
    while let Term::Pi { domain, codomain } = theorem.denotation.arena.get(body) {
        domains.push(domain);
        body = codomain;
    }
    assert_eq!(
        domains.len(),
        4,
        "subject, two carrier bounds, and the full authored premise"
    );
    assert!(matches!(
        theorem.denotation.arena.get(domains[3]),
        Term::Squash { .. }
    ));
    assert!(matches!(
        theorem.denotation.arena.get(body),
        Term::Squash { .. }
    ));
    let context = Context::empty().with_signature(Signature::from_declarations(
        proof_evidence.signature.clone(),
    ));
    assert!(
        infer_sort(
            &mut theorem.denotation.arena,
            &context,
            proof_evidence.expected,
            &mut Budget::default()
        )
        .unwrap()
        .is_strict()
    );
}

#[test]
fn the_same_carrier_cannot_prove_the_next_stricter_bound() {
    let (integer, id, subject, zero) = fixture();
    let goal = Proposition::LessThan(zero, subject);
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
    };
    assert!(
        verify_bounded_theorem(
            &[(id, ScalarType::Integer(integer))],
            &[],
            &[],
            &goal,
            &[],
            &[],
            &proof,
            &mut Budget::default()
        )
        .is_err()
    );
}

#[test]
fn a_duplicated_or_omitted_subject_cannot_change_the_theorem_telescope() {
    let (integer, id, subject, zero) = fixture();
    let goal = Proposition::LessOrEqual(zero, subject);
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
    };
    let input = (id, ScalarType::Integer(integer));
    assert!(matches!(verify_bounded_theorem(
        &[input, input], &[], &[], &goal, &[], &[], &proof, &mut Budget::default()
    ), Err(BoundedTheoremError::DuplicateSubject(found)) if found == id));
    assert!(
        verify_bounded_theorem(
            &[],
            &[],
            &[],
            &goal,
            &[],
            &[],
            &proof,
            &mut Budget::default()
        )
        .is_err()
    );
}

#[test]
fn a_singleton_conjunction_is_not_a_canonical_contract_conclusion() {
    let (integer, id, subject, zero) = fixture();
    let premise = Proposition::Disjunction(vec![
        Proposition::LessThan(subject.clone(), zero.clone()),
        Proposition::LessThan(zero.clone(), subject.clone()),
    ]);
    let conclusion = Proposition::Conjunction(vec![Proposition::LessThan(zero, subject)]);
    let refused = denote_bounded_implication_type(
        &[(id, ScalarType::Integer(integer))],
        &[],
        &[],
        &[premise],
        &conclusion,
        &mut Budget::default(),
    )
    .err()
    .expect("the producer must preserve canonical proposition arity");
    assert!(format!("{refused:?}").contains("NonCanonicalConjunctionArity(1)"));
}

#[test]
fn a_hypothesis_binds_between_the_subjects_and_the_premises() {
    let (integer, id, subject, zero) = fixture();
    let inner = denote_bounded_implication_type(
        &[(id, ScalarType::Integer(integer))],
        &[],
        &[],
        &[],
        &Proposition::LessOrEqual(zero.clone(), subject.clone()),
        &mut Budget::default(),
    )
    .unwrap();
    let goal = Proposition::LessOrEqual(zero, subject);
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
    };
    let domains = |arena: &proof_admission::TermArena, mut body| {
        let mut domains = Vec::new();
        while let Term::Pi { domain, codomain } = arena.get(body) {
            domains.push(domain);
            body = codomain;
        }
        domains
    };
    let expected = denote_bounded_implication_type(
        &[(id, ScalarType::Integer(integer))],
        &[],
        std::slice::from_ref(&inner),
        &[],
        &goal,
        &mut Budget::default(),
    )
    .unwrap();
    let expected_domains = domains(&expected.arena, expected.ty);
    assert_eq!(
        expected_domains.len(),
        4,
        "the subject, its two bounds and the hypothesis"
    );
    assert!(matches!(
        expected.arena.get(expected_domains[3]),
        Term::Pi { .. }
    ));
    let mut theorem = verify_bounded_theorem(
        &[(id, ScalarType::Integer(integer))],
        &[],
        std::slice::from_ref(&inner),
        &goal,
        &[],
        &[],
        &proof,
        &mut Budget::default(),
    )
    .expect("the proof need not use its hypothesis");
    let proof_evidence = &theorem.denotation.proof_evidence;
    let proved = domains(&theorem.denotation.arena, proof_evidence.expected);
    assert_eq!(proved.len(), 4, "the proof binds the same hypothesis");
    assert!(matches!(
        theorem.denotation.arena.get(proved[3]),
        Term::Pi { .. }
    ));
    let context = Context::empty().with_signature(Signature::from_declarations(
        proof_evidence.signature.clone(),
    ));
    infer_sort(
        &mut theorem.denotation.arena,
        &context,
        proof_evidence.expected,
        &mut Budget::default(),
    )
    .expect("the hypothesis's declarations arrive with it");
}

/// `(λ (h : 0 < n). inr h) assumption`: the introduction sits inside an implication proof
/// that is applied on the spot, so the kernel infers the disjunction's pair rather than
/// checking it against the goal.
fn disjunction_under_an_applied_implication(index: usize) -> (Proposition, Proposition, ProofNode) {
    let (_, _, subject, zero) = fixture();
    let premise = Proposition::LessThan(zero.clone(), subject.clone());
    let goal =
        Proposition::Disjunction(vec![Proposition::LessThan(subject, zero), premise.clone()]);
    let node = |conclusion, rule| ProofNode { conclusion, rule };
    let introduced = node(
        goal.clone(),
        ProofRule::DisjunctionIntroduction {
            disjunct: std::sync::Arc::new(node(
                premise.clone(),
                ProofRule::Assumption { index: 1 },
            )),
            index,
        },
    );
    let implication = node(
        Proposition::Implication {
            premise: Box::new(premise.clone()),
            conclusion: Box::new(goal.clone()),
        },
        ProofRule::ImplicationIntroduction {
            body: std::sync::Arc::new(introduced),
        },
    );
    let proof = node(
        goal.clone(),
        ProofRule::ImplicationElimination {
            implication: std::sync::Arc::new(implication),
            premise: std::sync::Arc::new(node(premise.clone(), ProofRule::Assumption { index: 0 })),
        },
    );
    (premise, goal, proof)
}

#[test]
fn a_disjunction_introduced_inside_an_applied_implication_keeps_its_type() {
    let (integer, id, _, _) = fixture();
    let (premise, goal, proof) = disjunction_under_an_applied_implication(1);
    verify_bounded_theorem(
        &[(id, ScalarType::Integer(integer))],
        &[],
        &[],
        &goal,
        std::slice::from_ref(&premise),
        &[],
        &proof,
        &mut Budget::default(),
    )
    .expect("the pair is checked against the disjunction it introduces");
}

#[test]
fn a_disjunction_introduced_inside_an_applied_implication_still_names_its_disjunct() {
    let (integer, id, _, _) = fixture();
    let (premise, goal, proof) = disjunction_under_an_applied_implication(0);
    assert!(
        verify_bounded_theorem(
            &[(id, ScalarType::Integer(integer))],
            &[],
            &[],
            &goal,
            std::slice::from_ref(&premise),
            &[],
            &proof,
            &mut Budget::default(),
        )
        .is_err()
    );
}

fn address_fixture() -> (ScalarType, ValueId, ScalarTerm, ScalarTerm) {
    let address = IntegerType::address(64).unwrap();
    let id = ValueId::new(1).unwrap();
    (
        ScalarType::Integer(address),
        id,
        ScalarTerm::value(id, ScalarType::Integer(address)),
        ScalarTerm::integer(address, IntegerValue::Unsigned(0)).unwrap(),
    )
}

#[test]
fn an_address_subject_binds_only_its_lower_carrier_bound() {
    let (scalar, id, subject, zero) = address_fixture();
    let expected = denote_bounded_implication_type(
        &[(id, scalar)],
        &[],
        &[],
        &[],
        &Proposition::LessOrEqual(zero, subject),
        &mut Budget::default(),
    )
    .expect("an address subject has a logical type");
    let mut body = expected.ty;
    let mut binders = 0;
    while let Term::Pi { codomain, .. } = expected.arena.get(body) {
        binders += 1;
        body = codomain;
    }
    assert_eq!(
        binders, 2,
        "an address is zero or positive on every target; its upper endpoint is the target's"
    );
}

#[test]
fn an_address_theorem_is_proved_from_its_premise() {
    let (scalar, id, subject, zero) = address_fixture();
    let address = scalar.as_integer().unwrap();
    let one = ScalarTerm::integer(address, IntegerValue::Unsigned(1)).unwrap();
    let premise = Proposition::Equal(subject.clone(), one.clone());
    let goal = Proposition::LessThan(zero.clone(), subject.clone());
    let node = |conclusion, rule| ProofNode { conclusion, rule };
    let proof = node(
        goal.clone(),
        ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: std::sync::Arc::new(node(
                Proposition::LessThan(zero, one.clone()),
                ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            )),
            middle_to_right: std::sync::Arc::new(node(
                Proposition::LessOrEqual(one.clone(), subject.clone()),
                ProofRule::IntegerOrderWeakening {
                    relation: std::sync::Arc::new(node(
                        Proposition::Equal(one, subject),
                        ProofRule::EqualitySymmetry {
                            equality: std::sync::Arc::new(node(
                                premise.clone(),
                                ProofRule::Assumption { index: 0 },
                            )),
                        },
                    )),
                },
            )),
        },
    );
    verify_bounded_theorem(
        &[(id, scalar)],
        &[],
        &[],
        &goal,
        std::slice::from_ref(&premise),
        &[],
        &proof,
        &mut Budget::default(),
    )
    .expect("the premise alone establishes the conclusion");
}

#[test]
fn an_address_theorem_assumes_its_lower_carrier_bound() {
    let (scalar, id, subject, zero) = address_fixture();
    let goal = Proposition::LessOrEqual(zero, subject);
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
    };
    verify_bounded_theorem(
        &[(id, scalar)],
        &[],
        &[],
        &goal,
        &[],
        &[],
        &proof,
        &mut Budget::default(),
    )
    .expect("every numeric address is zero or positive");
}

#[test]
fn an_address_theorem_cannot_assume_an_upper_carrier_bound() {
    let (scalar, id, subject, _) = address_fixture();
    let address = scalar.as_integer().unwrap();
    let maximum = ScalarTerm::integer(address, address.maximum_value().unwrap()).unwrap();
    let goal = Proposition::LessOrEqual(subject, maximum);
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::Primitive(PrimitiveJudgment::IntegerCarrierBound),
    };
    assert!(
        verify_bounded_theorem(
            &[(id, scalar)],
            &[],
            &[],
            &goal,
            &[],
            &[],
            &proof,
            &mut Budget::default(),
        )
        .is_err()
    );
}

#[test]
fn an_ieee_float_order_chain_theorem_checks_within_default_budget() {
    use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue};

    let format = IeeeFloatFormat::Binary64;
    let scalar = ScalarType::IeeeFloat(format);
    let id = ValueId::new(1).unwrap();
    let parameter_term = ScalarTerm::value(id, scalar);
    let zero = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0.0f64.to_bits()));
    let one = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(1.0f64.to_bits()));
    let lt = |left, right| Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::LessThan,
        format,
        left,
        right,
    };
    let premise = lt(one.clone(), parameter_term.clone());
    let zero_lt_one = lt(zero.clone(), one);
    let goal = lt(zero, parameter_term.clone());
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::IeeeFloatOrderChain(vec![
            std::sync::Arc::new(ProofNode {
                conclusion: zero_lt_one,
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIeeeFloatRelation),
            }),
            std::sync::Arc::new(ProofNode {
                conclusion: premise.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
        ]),
    };
    let mut budget = Budget::default();
    let theorem = verify_bounded_theorem(
        &[(id, scalar)],
        &[],
        &[],
        &goal,
        std::slice::from_ref(&premise),
        &[],
        &proof,
        &mut budget,
    )
    .expect("IEEE float order chain theorem should verify within default budget");
    assert_eq!(
        theorem
            .denotation
            .assumptions
            .iter()
            .map(|row| row.index)
            .collect::<Vec<_>>(),
        vec![0]
    );

    // Negative twin: a stronger unproved goal (x > 2.0f64 from x > 1.0f64) is refused.
    let two = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(2.0f64.to_bits()));
    let stronger_goal = lt(two.clone(), parameter_term);
    let forged = ProofNode {
        conclusion: stronger_goal.clone(),
        rule: ProofRule::IeeeFloatOrderChain(vec![
            std::sync::Arc::new(ProofNode {
                conclusion: lt(
                    two,
                    ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(1.0f64.to_bits())),
                ),
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIeeeFloatRelation),
            }),
            std::sync::Arc::new(ProofNode {
                conclusion: premise.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
        ]),
    };
    assert!(
        verify_bounded_theorem(
            &[(id, scalar)],
            &[],
            &[],
            &stronger_goal,
            std::slice::from_ref(&premise),
            &[],
            &forged,
            &mut Budget::default(),
        )
        .is_err()
    );
}
