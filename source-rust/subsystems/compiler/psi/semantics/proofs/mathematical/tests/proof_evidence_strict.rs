// Integration tests for reinterpreting relevant proof-evidence contexts into `Strict` propositions and rejecting dependent escapes.

use mathematical_kernel::{
    Budget, Context, Declaration, MathematicalProofEvidence, Signature, StrictProofEvidenceError,
    Term, TermArena, abstract_proof_evidence_assumptions, check_type, infer_sort,
    strict_proof_evidence_context,
};

#[test]
fn an_implication_keeps_both_premises_inside_its_strict_conclusion() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let subject = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let first = arena.insert(Term::Id {
        ty: two,
        left: subject,
        right: zero,
    });
    let second = arena.insert(Term::Id {
        ty: two,
        left: subject,
        right: one,
    });
    let term = arena.insert(Term::Variable(0));
    let input = MathematicalProofEvidence::with_signature(
        vec![Declaration::assumption(0, two)],
        vec![first, second],
        term,
        second,
    );
    let strict = strict_proof_evidence_context(&mut arena, &input, &mut Budget::default())
        .expect("each relevant premise is used only inside Strict elimination");
    assert_eq!(strict.signature, input.signature);
    assert_eq!(strict.context.len(), 2);
    let context = strict.context.iter().fold(
        Context::empty().with_signature(Signature::from_declarations(strict.signature.clone())),
        |context, premise| context.extend(*premise),
    );
    assert!(
        infer_sort(
            &mut arena,
            &context,
            strict.expected,
            &mut Budget::default()
        )
        .unwrap()
        .is_strict()
    );
    assert!(
        check_type(
            &mut arena,
            &context,
            strict.term,
            second,
            &mut Budget::default()
        )
        .is_err(),
        "Strict proof evidence cannot produce a relevant identity witness"
    );
    let closed =
        abstract_proof_evidence_assumptions(&mut arena, &strict, &[0], &mut Budget::default())
            .unwrap();
    assert!(closed.proof_evidence.signature.is_empty());
    assert!(closed.proof_evidence.context.is_empty());
    assert!(
        infer_sort(
            &mut arena,
            &Context::empty(),
            closed.proof_evidence.expected,
            &mut Budget::default(),
        )
        .unwrap()
        .is_strict()
    );
}

#[test]
fn a_conclusion_that_observes_the_witness_is_not_reinterpreted_as_a_fact() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let witness = arena.insert(Term::Variable(0));
    let expected = arena.insert(Term::Id {
        ty: two,
        left: witness,
        right: witness,
    });
    let term = arena.insert(Term::Refl {
        ty: two,
        value: witness,
    });
    let input = MathematicalProofEvidence::closed(vec![two], term, expected);
    assert!(matches!(
        strict_proof_evidence_context(&mut arena, &input, &mut Budget::default()),
        Err(StrictProofEvidenceError::DependentConclusion)
    ));
}

#[test]
fn a_dependent_premise_requires_its_own_full_interpretation() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let witness = arena.insert(Term::Variable(0));
    let relation = arena.insert(Term::Id {
        ty: two,
        left: witness,
        right: witness,
    });
    let zero = arena.insert(Term::TwoZero);
    let expected = arena.insert(Term::Id {
        ty: two,
        left: zero,
        right: zero,
    });
    let term = arena.insert(Term::Refl {
        ty: two,
        value: zero,
    });
    let input = MathematicalProofEvidence::closed(vec![two, relation], term, expected);
    assert!(matches!(
        strict_proof_evidence_context(&mut arena, &input, &mut Budget::default()),
        Err(StrictProofEvidenceError::DependentPremise(1))
    ));
}

#[test]
fn a_proof_evidence_binding_is_checked_under_its_own_prefix() {
    use mathematical_kernel::{CoreError, Level, Sort, verify_mathematical_proof_evidence};

    let mut arena = TermArena::new();
    let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let latest = arena.insert(Term::Variable(0));
    let zero = arena.insert(Term::TwoZero);
    let two = arena.insert(Term::Two);
    // With A in scope, the second binding introduces x of type A. The same
    // variable now names x, which cannot serve as the type of a third binding.
    let accepted = MathematicalProofEvidence::closed(vec![universe, latest], zero, two);
    verify_mathematical_proof_evidence(&mut arena, &accepted, &mut Budget::default()).unwrap();
    let refused = MathematicalProofEvidence::closed(vec![universe, latest, latest], zero, two);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &refused, &mut Budget::default()),
        Err(CoreError::NotASort { .. })
    ));
}
