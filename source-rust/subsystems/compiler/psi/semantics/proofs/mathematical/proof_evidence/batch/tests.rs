use super::*;
use crate::Level;
use crate::{DEFAULT_CONVERSION_STEPS, Sort, verify_mathematical_proof_evidence};

fn judgment(padding: bool) -> (TermArena, MathematicalProofEvidence) {
    let mut arena = TermArena::new();
    if padding {
        arena.insert(Term::TwoOne);
    }
    let two = arena.insert(Term::Two);
    let variable = arena.insert(Term::Variable(0));
    let function = arena.insert(Term::Lambda {
        domain: two,
        body: variable,
    });
    let function_type = arena.insert(Term::Pi {
        domain: two,
        codomain: two,
    });
    let type_function = arena.insert(Term::Lambda {
        domain: two,
        body: function_type,
    });
    let zero = arena.insert(Term::TwoZero);
    let function_type = arena.insert(Term::Apply {
        function: type_function,
        argument: zero,
    });
    let constant = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let term = arena.insert(Term::Apply {
        function: constant,
        argument: zero,
    });
    let proof_evidence = MathematicalProofEvidence::with_signature(
        vec![Declaration::definition(0, function_type, function)],
        Vec::new(),
        term,
        two,
    );
    (arena, proof_evidence)
}

#[test]
fn batch_shares_exact_signature_across_distinct_arenas_and_checks_each_judgment() {
    let (mut first, proof_evidence) = judgment(false);
    let (second, other) = judgment(true);
    assert_ne!(proof_evidence.signature, other.signature);
    let mut single = Budget::new(DEFAULT_CONVERSION_STEPS);
    verify_mathematical_proof_evidence(&mut first, &proof_evidence, &mut single).unwrap();
    let single_steps = DEFAULT_CONVERSION_STEPS - single.remaining();
    let mut batch = Budget::new(DEFAULT_CONVERSION_STEPS);
    verify_mathematical_proof_evidence_batch(
        &[(&first, &proof_evidence), (&second, &other)],
        &mut batch,
    )
    .unwrap();
    let batch_steps = DEFAULT_CONVERSION_STEPS - batch.remaining();
    assert!(
        batch_steps > single_steps,
        "second judgment must still consume work"
    );
    assert!(
        batch_steps < 2 * single_steps,
        "identical checked signature must be shared"
    );
    verify_mathematical_proof_evidence_batch(
        &[(&first, &proof_evidence), (&second, &other)],
        &mut Budget::new(batch_steps),
    )
    .unwrap();
    let exhausted = verify_mathematical_proof_evidence_batch(
        &[(&first, &proof_evidence), (&second, &other)],
        &mut Budget::new(batch_steps - 1),
    )
    .unwrap_err();
    assert_eq!(exhausted.ordinal, 1);
    assert!(matches!(exhausted.error, CoreError::StepCeiling));
    let mut wrong = other.clone();
    let mut malformed = second.clone();
    wrong.term = malformed.insert(Term::Variable(0));
    let failure = verify_mathematical_proof_evidence_batch(
        &[(&first, &proof_evidence), (&malformed, &wrong)],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap_err();
    assert_eq!(failure.ordinal, 1);
    assert!(matches!(failure.error, CoreError::UnboundVariable { .. }));
}

#[test]
fn batch_rechecks_changed_signature_body_and_context_formation() {
    let (first, proof_evidence) = judgment(false);
    let (mut second, mut changed) = judgment(true);
    changed.signature[0].body = Some(second.insert(Term::Sort(Sort::Type(Level::Constant(0)))));
    let failure = verify_mathematical_proof_evidence_batch(
        &[(&first, &proof_evidence), (&second, &changed)],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap_err();
    assert_eq!(failure.ordinal, 1);
    let (_, mut context) = judgment(true);
    context.context.push(second.insert(Term::TwoZero));
    let failure = verify_mathematical_proof_evidence_batch(
        &[(&first, &proof_evidence), (&second, &context)],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap_err();
    assert_eq!(failure.ordinal, 1);
}

#[test]
fn batch_import_preserves_indices_levels_and_raw_dependency_closure() {
    use crate::{Level, proof_evidence_assumption_closure};
    let (mut arena, mut proof_evidence) = judgment(false);
    let two = arena.insert(Term::Two);
    let constant = arena.insert(Term::Constant {
        declaration: 1,
        levels: Vec::new(),
    });
    proof_evidence
        .signature
        .push(Declaration::assumption(0, two));
    proof_evidence.context = vec![two];
    proof_evidence.term = arena.insert(Term::Variable(0));
    proof_evidence.expected = two;
    let outer = arena.insert(Term::Variable(1));
    let ignored = arena.insert(Term::Lambda {
        domain: two,
        body: outer,
    });
    let raw = arena.insert(Term::Apply {
        function: ignored,
        argument: constant,
    });
    proof_evidence.term = raw;
    let before = proof_evidence_assumption_closure(&arena, &proof_evidence);
    let mut destination = TermArena::new();
    let mut imported = ImportedTerms::new(&mut destination);
    let copy = imported.proof_evidence(&arena, &proof_evidence).unwrap();
    assert_eq!(
        before,
        proof_evidence_assumption_closure(imported.arena, &copy)
    );
    verify_mathematical_proof_evidence_batch(
        &[(&arena, &proof_evidence)],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap();
    let sort = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    let mut polymorphic = proof_evidence.clone();
    polymorphic.level_arity = 1;
    polymorphic.signature.push(Declaration::assumption(1, sort));
    polymorphic.context = vec![sort];
    polymorphic.term = arena.insert(Term::Variable(0));
    polymorphic.expected = sort;
    verify_mathematical_proof_evidence_batch(
        &[(&arena, &polymorphic)],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap();
    let mut wrong_scope = polymorphic.clone();
    wrong_scope.signature.last_mut().unwrap().level_arity = 0;
    let failure = verify_mathematical_proof_evidence_batch(
        &[(&arena, &polymorphic), (&arena, &wrong_scope)],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap_err();
    assert_eq!(failure.ordinal, 1);
    assert!(matches!(
        failure.error,
        CoreError::UnboundLevelParameter { .. }
    ));
}
#[test]
fn deep_proof_evidence_import_preserves_judgment_on_default_stack() {
    std::thread::spawn(|| {
        let mut source = TermArena::new();
        let two = source.insert(Term::Two);
        let mut term = source.insert(Term::TwoZero);
        let mut expected = two;
        for _ in 0..8192 {
            term = source.insert(Term::Lambda {
                domain: two,
                body: term,
            });
            expected = source.insert(Term::Pi {
                domain: two,
                codomain: expected,
            });
        }
        let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), term, expected);
        let inferred = crate::infer_type(&mut source, &Context::empty(), term, &mut Budget::new(0))
            .expect("the source term independently has its complete type");
        assert!(source.structurally_equal(inferred, expected));
        eprintln!(
            "independent source inference admitted the complete 8192-binder type; begin import"
        );
        let mut destination = TermArena::new();
        let mut imported = ImportedTerms::new(&mut destination);
        let copied = imported
            .proof_evidence(&source, &proof_evidence)
            .expect("all finite source terms import");
        let inferred = crate::infer_type(
            imported.arena,
            &Context::empty(),
            copied.term,
            &mut Budget::new(0),
        )
        .expect("the imported term has its complete type");
        assert!(imported.arena.structurally_equal(inferred, copied.expected));
    })
    .join()
    .expect("term import uses default-stack handle worklists");
}
#[test]
fn single_and_batch_share_repeated_closed_applications() {
    let (mut arena, mut proof_evidence) = judgment(false);
    for _ in 1..64 {
        let function = arena.insert(Term::Constant {
            declaration: 0,
            levels: Vec::new(),
        });
        let argument = arena.insert(Term::TwoZero);
        let field = arena.insert(Term::Apply { function, argument });
        proof_evidence.term = arena.insert(Term::Pair {
            first: field,
            second: proof_evidence.term,
        });
        let domain = arena.insert(Term::Two);
        proof_evidence.expected = arena.insert(Term::Sigma {
            domain,
            codomain: proof_evidence.expected,
        });
    }
    let mut single_arena = arena.clone();
    let mut single = Budget::new(DEFAULT_CONVERSION_STEPS);
    verify_mathematical_proof_evidence(&mut single_arena, &proof_evidence, &mut single)
        .expect("every independently allocated field has its declared type");
    let mut batch = Budget::new(DEFAULT_CONVERSION_STEPS);
    verify_mathematical_proof_evidence_batch(&[(&arena, &proof_evidence)], &mut batch)
        .expect("sharing raw syntax preserves the complete judgment");
    assert_eq!(
        single.remaining(),
        batch.remaining(),
        "equal syntax should not repeat inference because its nodes were allocated separately"
    );
    assert!(batch.remaining() < DEFAULT_CONVERSION_STEPS);
    assert!(matches!(
        verify_mathematical_proof_evidence(
            &mut arena.clone(),
            &proof_evidence,
            &mut Budget::new(0),
        ),
        Err(CoreError::StepCeiling)
    ));

    let Term::Pair { second, .. } = arena.get(proof_evidence.term) else {
        unreachable!()
    };
    let function = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    proof_evidence.term = arena.insert(Term::Pair {
        first: function,
        second,
    });
    assert!(matches!(
        verify_mathematical_proof_evidence(
            &mut arena,
            &proof_evidence,
            &mut Budget::new(DEFAULT_CONVERSION_STEPS),
        ),
        Err(CoreError::TypeMismatch { .. })
    ));
}

#[test]
fn single_failure_terms_stay_in_the_callers_arena() {
    let mut arena = TermArena::new();
    arena.insert(Term::Empty);
    let two = arena.insert(Term::Two);
    let body = arena.insert(Term::Variable(0));
    let term = arena.insert(Term::Lambda { domain: two, body });
    let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), term, two);
    let failure = verify_mathematical_proof_evidence(
        &mut arena,
        &proof_evidence,
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .expect_err("a function does not have the scalar receiving type");
    let CoreError::TypeMismatch { expected, actual } = failure else {
        panic!("the result must name both sides of the type mismatch: {failure:?}")
    };
    assert_eq!(
        arena.get(expected),
        Term::Two,
        "the receiving type stays caller-owned"
    );
    let Term::Pi { domain, codomain } = arena.get(actual) else {
        panic!("the inferred function type stays caller-owned")
    };
    assert_eq!(arena.get(domain), Term::Two);
    assert_eq!(arena.get(codomain), Term::Two);
}

#[test]
fn single_import_refuses_handles_born_during_its_own_copy() {
    let mut arena = TermArena::new();
    let lower = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let higher = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
    let future = TermHandle::from_arena_index(u32::try_from(arena.len() + 1).unwrap());
    let stale = TermHandle::from_parts(lower.arena_index(), lower.generation() + 1);
    for invalid in [future, stale] {
        let proof_evidence = MathematicalProofEvidence::closed(vec![lower], invalid, higher);
        assert!(matches!(
            verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut Budget::new(0)),
            Err(CoreError::DummyTerm)
        ));
    }
}

#[test]
fn single_import_refuses_a_source_cycle() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let cycle = TermHandle::from_arena_index(u32::try_from(arena.len() + 1).unwrap());
    let term = arena.insert(Term::Lambda {
        domain: two,
        body: cycle,
    });
    assert_eq!(term, cycle);
    let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), term, two);
    assert!(matches!(
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut Budget::new(0)),
        Err(CoreError::DummyTerm)
    ));
}

#[test]
fn public_mathematical_verification_keeps_its_callers_default_stack() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let two = arena.insert(Term::Two);
        let zero = arena.insert(Term::TwoZero);
        let mut term = zero;
        let mut expected = two;
        for _ in 0..512 {
            term = arena.insert(Term::Lambda {
                domain: two,
                body: term,
            });
            expected = arena.insert(Term::Pi {
                domain: two,
                codomain: expected,
            });
        }
        let proof_evidence = MathematicalProofEvidence::closed(Vec::new(), term, expected);
        verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut Budget::new(0))
            .expect("single verification uses complete handle judgments");
        let source_nodes = arena.len();
        verify_mathematical_proof_evidence_batch(&[(&arena, &proof_evidence)], &mut Budget::new(0))
            .expect("batch verification imports and checks the same complete judgment");
        assert_eq!(
            arena.len(),
            source_nodes,
            "batch import owns its destination arena"
        );
        let invalid = MathematicalProofEvidence {
            context: vec![zero],
            ..proof_evidence
        };
        assert!(matches!(
            verify_mathematical_proof_evidence(&mut arena, &invalid, &mut Budget::new(0)),
            Err(CoreError::NotASort { .. })
        ));
    })
    .join()
    .expect("public mathematical verification stays on the caller's default stack");
}
