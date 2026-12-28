// Tests batch proof verification, cross-arena term import, prefix-trie sharing, inductive block boundaries, and stack safety.

use super::*;
use crate::Context;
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

#[test]
fn mark3_batch_prefix_caching_benchmark() {
    // Build a shared 40-declaration signature prefix where each declaration performs
    // a beta-reduction in its type, then 40 proofs sharing that prefix with distinct tails.
    let prefix_len = 40usize;
    let batch_len = 40usize;
    let mut shared_arena = TermArena::new();
    let two = shared_arena.insert(Term::Two);
    let zero = shared_arena.insert(Term::TwoZero);
    let one = shared_arena.insert(Term::TwoOne);
    let v0 = shared_arena.insert(Term::Variable(0));
    let identity = shared_arena.insert(Term::Lambda {
        domain: two,
        body: v0,
    });
    let fn_type = shared_arena.insert(Term::Pi {
        domain: two,
        codomain: two,
    });
    let type_fn = shared_arena.insert(Term::Lambda {
        domain: two,
        body: fn_type,
    });

    // Seed background terms so source.len() is realistically large (10,000+ nodes).
    let mut filler = zero;
    for step in 0..10_000u32 {
        let leaf = if step % 2 == 0 { zero } else { one };
        filler = shared_arena.insert(Term::Pair {
            first: filler,
            second: leaf,
        });
    }
    let _ = filler;

    let mut base_signature = Vec::with_capacity(prefix_len);
    for index in 0..prefix_len {
        let arg = if index % 2 == 0 { zero } else { one };
        let reduced_type = shared_arena.insert(Term::Apply {
            function: type_fn,
            argument: arg,
        });
        base_signature.push(Declaration::definition(0, reduced_type, identity));
    }

    let mut proofs = Vec::with_capacity(batch_len);
    for proof_index in 0..batch_len {
        let mut signature = base_signature.clone();
        // Distinct tail declaration per proof referencing a different prefix constant.
        let target_declaration = (proof_index % prefix_len) as u32;
        let head = shared_arena.insert(Term::Constant {
            declaration: target_declaration,
            levels: Vec::new(),
        });
        let tail_body = shared_arena.insert(Term::Apply {
            function: head,
            argument: if proof_index % 2 == 0 { zero } else { one },
        });
        signature.push(Declaration::definition(0, two, tail_body));
        let tail_const = shared_arena.insert(Term::Constant {
            declaration: prefix_len as u32,
            levels: Vec::new(),
        });
        proofs.push(MathematicalProofEvidence::with_signature(
            signature,
            Vec::new(),
            tail_const,
            two,
        ));
    }
    let items: Vec<(&TermArena, &MathematicalProofEvidence)> = proofs
        .iter()
        .map(|evidence| (&shared_arena, evidence))
        .collect();

    let start = std::time::Instant::now();
    let mut budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    verify_mathematical_proof_evidence_batch(&items, &mut budget)
        .expect("all prefix-sharing batch proofs verify");
    let elapsed_us = start.elapsed().as_micros();
    let steps_used = DEFAULT_CONVERSION_STEPS - budget.remaining();
    eprintln!(
        "MARK3_BATCH_BENCH prefix_len={prefix_len} batch_len={batch_len} elapsed_us={elapsed_us} steps_used={steps_used}"
    );
}

#[test]
fn batch_shares_signature_prefix_and_attributes_suffix_errors() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let v0 = arena.insert(Term::Variable(0));
    let identity = arena.insert(Term::Lambda {
        domain: two,
        body: v0,
    });
    let fn_type = arena.insert(Term::Pi {
        domain: two,
        codomain: two,
    });
    let type_fn = arena.insert(Term::Lambda {
        domain: two,
        body: fn_type,
    });

    let mut prefix = Vec::new();
    for index in 0..20usize {
        let reduced_ty = arena.insert(Term::Apply {
            function: type_fn,
            argument: if index % 2 == 0 { zero } else { one },
        });
        prefix.push(Declaration::definition(0, reduced_ty, identity));
    }

    let c0 = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    let c1 = arena.insert(Term::Constant {
        declaration: 1,
        levels: Vec::new(),
    });
    let app0 = arena.insert(Term::Apply {
        function: c0,
        argument: zero,
    });
    let app1 = arena.insert(Term::Apply {
        function: c1,
        argument: one,
    });

    let mut sig_a = prefix.clone();
    sig_a.push(Declaration::definition(0, two, app0));
    let mut sig_b = prefix.clone();
    sig_b.push(Declaration::definition(0, two, app1));
    let tail_const = arena.insert(Term::Constant {
        declaration: 20,
        levels: Vec::new(),
    });

    let proof_a = MathematicalProofEvidence::with_signature(sig_a, Vec::new(), tail_const, two);
    let proof_b = MathematicalProofEvidence::with_signature(sig_b, Vec::new(), tail_const, two);
    // Shorter prefix proof: shares prefix[..10] of proof_a with 0 new declaration checks.
    let proof_short =
        MathematicalProofEvidence::with_signature(prefix[..10].to_vec(), Vec::new(), app0, two);

    let mut single_budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    verify_mathematical_proof_evidence_batch(&[(&arena, &proof_a)], &mut single_budget).unwrap();
    let single_steps = DEFAULT_CONVERSION_STEPS - single_budget.remaining();

    let mut batch_budget = Budget::new(DEFAULT_CONVERSION_STEPS);
    verify_mathematical_proof_evidence_batch(
        &[
            (&arena, &proof_a),
            (&arena, &proof_b),
            (&arena, &proof_short),
        ],
        &mut batch_budget,
    )
    .unwrap();
    let batch_steps = DEFAULT_CONVERSION_STEPS - batch_budget.remaining();
    assert!(
        batch_steps < single_steps + 10,
        "shared 20-declaration prefix must be checked once (single={single_steps}, batch={batch_steps})"
    );

    // Invalid suffix declaration after a valid shared prefix must still fail at ordinal 1.
    let mut signature_bad = prefix;
    signature_bad.push(Declaration::definition(0, two, identity));
    let proof_bad =
        MathematicalProofEvidence::with_signature(signature_bad, Vec::new(), tail_const, two);
    let failure = verify_mathematical_proof_evidence_batch(
        &[(&arena, &proof_a), (&arena, &proof_bad)],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap_err();
    assert_eq!(failure.ordinal, 1);
    assert!(matches!(failure.error, CoreError::TypeMismatch { .. }));
}

#[test]
fn batch_never_splits_inductive_block_on_prefix_reuse() {
    let mut arena = TermArena::new();
    let type0 = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let ind_const = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    // Declare a simple inductive type `UnitInd : Type 0` with one constructor `mk : UnitInd`.
    let full_declarations =
        crate::declare_inductive_family(&mut arena, 0, 0, 0, type0, &[ind_const]);
    assert!(
        full_declarations.len() >= 3,
        "inductive block must have inductive, constructor, and recursor declarations"
    );

    let full_proof =
        MathematicalProofEvidence::with_signature(full_declarations.clone(), Vec::new(), zero, two);
    // Truncated signature cutting right after the inductive header (missing constructor & recursor).
    let truncated_proof = MathematicalProofEvidence::with_signature(
        full_declarations[..1].to_vec(),
        Vec::new(),
        zero,
        two,
    );

    let failure = verify_mathematical_proof_evidence_batch(
        &[(&arena, &full_proof), (&arena, &truncated_proof)],
        &mut Budget::new(DEFAULT_CONVERSION_STEPS),
    )
    .unwrap_err();
    assert_eq!(failure.ordinal, 1);
    assert!(matches!(
        failure.error,
        CoreError::InvalidInductiveDeclaration
    ));
}
