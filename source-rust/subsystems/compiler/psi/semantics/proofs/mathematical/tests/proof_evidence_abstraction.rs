// Integration tests for abstracting global assumptions and definition parameters into explicit binders on proof evidence.

use mathematical_kernel::{
    Budget, Context, Declaration, Level, MathematicalJudgmentType, MathematicalProofEvidence,
    ProofEvidenceAbstractionError, Sort, Term, TermArena, TermHandle, abstract_judgment_type,
    abstract_proof_evidence_assumptions, check_type, proof_evidence_assumption_closure,
};

fn constant(arena: &mut TermArena, declaration: u32) -> TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels: Vec::new(),
    })
}

fn equality(
    arena: &mut TermArena,
    ty: TermHandle,
    left: TermHandle,
    right: TermHandle,
) -> TermHandle {
    arena.insert(Term::Id { ty, left, right })
}

#[test]
fn forming_a_required_type_does_not_supply_its_unproved_conclusion() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let subject = constant(&mut arena, 0);
    let one = arena.insert(Term::TwoOne);
    let conclusion = equality(&mut arena, two, subject, one);
    let expected = abstract_judgment_type(
        &mut arena,
        MathematicalJudgmentType {
            signature: &[Declaration::assumption(0, two)],
            level_arity: 0,
            context: &[],
            ty: conclusion,
        },
        &[0],
        &mut Budget::default(),
    )
    .expect("the whole implication has a type without an inhabitant");
    assert!(expected.signature.is_empty());
    let bound = arena.insert(Term::Variable(0));
    let reflexivity = arena.insert(Term::Refl {
        ty: two,
        value: bound,
    });
    let wrong = arena.insert(Term::Lambda {
        domain: two,
        body: reflexivity,
    });
    assert!(
        check_type(
            &mut arena,
            &Context::empty(),
            wrong,
            expected.ty,
            &mut Budget::default()
        )
        .is_err(),
        "a subject need not equal One"
    );
}

#[test]
fn arbitrary_subjects_and_their_premise_become_explicit_binders() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let left = constant(&mut arena, 0);
    let right = constant(&mut arena, 1);
    let relation = equality(&mut arena, two, left, right);
    let proof = arena.insert(Term::Variable(0));
    let input = MathematicalProofEvidence::with_signature(
        vec![
            Declaration::assumption(0, two),
            Declaration::assumption(0, two),
        ],
        vec![relation],
        proof,
        relation,
    );
    let output =
        abstract_proof_evidence_assumptions(&mut arena, &input, &[0, 1], &mut Budget::default())
            .unwrap();
    assert!(output.proof_evidence.signature.is_empty());
    assert!(output.proof_evidence.context.is_empty());
    assert_eq!(output.retained_declarations, [None, None]);
    let Term::Pi { domain, codomain } = arena.get(output.proof_evidence.expected) else {
        panic!("first subject")
    };
    assert!(matches!(arena.get(domain), Term::Two));
    let Term::Pi { codomain, .. } = arena.get(codomain) else {
        panic!("second subject")
    };
    let Term::Pi { domain, codomain } = arena.get(codomain) else {
        panic!("the exact premise")
    };
    assert!(matches!(arena.get(domain), Term::Id { .. }));
    assert!(arena.structurally_equal_shifted(domain, codomain, 1));
}

#[test]
fn independent_theory_keeps_its_assumption_identity() {
    let mut arena = TermArena::new();
    let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let carrier = constant(&mut arena, 0);
    let subject = constant(&mut arena, 1);
    let relation = equality(&mut arena, carrier, subject, subject);
    let proof = arena.insert(Term::Refl {
        ty: carrier,
        value: subject,
    });
    let input = MathematicalProofEvidence::with_signature(
        vec![
            Declaration::assumption(0, universe),
            Declaration::assumption(0, carrier),
        ],
        Vec::new(),
        proof,
        relation,
    );
    let output =
        abstract_proof_evidence_assumptions(&mut arena, &input, &[1], &mut Budget::default())
            .unwrap();
    assert_eq!(output.retained_declarations, [Some(0), None]);
    assert_eq!(
        proof_evidence_assumption_closure(&arena, &output.proof_evidence)
            .into_iter()
            .collect::<Vec<_>>(),
        [0]
    );
}

#[test]
fn a_dependent_definition_follows_its_subject_without_a_new_grant() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let subject = constant(&mut arena, 0);
    let copied = constant(&mut arena, 1);
    let relation = equality(&mut arena, two, copied, copied);
    let proof = arena.insert(Term::Refl {
        ty: two,
        value: copied,
    });
    let input = MathematicalProofEvidence::with_signature(
        vec![
            Declaration::assumption(0, two),
            Declaration::definition(0, two, subject),
        ],
        Vec::new(),
        proof,
        relation,
    );
    let output =
        abstract_proof_evidence_assumptions(&mut arena, &input, &[0], &mut Budget::default())
            .unwrap();
    assert!(output.proof_evidence.signature.is_empty());
    assert!(proof_evidence_assumption_closure(&arena, &output.proof_evidence).is_empty());
}

#[test]
fn a_dependent_assumption_cannot_stay_global_after_its_subject_is_bound() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let subject = constant(&mut arena, 0);
    let relation = equality(&mut arena, two, subject, subject);
    let claim = constant(&mut arena, 1);
    let input = MathematicalProofEvidence::with_signature(
        vec![
            Declaration::assumption(0, two),
            Declaration::assumption(0, relation),
        ],
        Vec::new(),
        claim,
        relation,
    );
    assert!(matches!(
        abstract_proof_evidence_assumptions(&mut arena, &input, &[0], &mut Budget::default()),
        Err(ProofEvidenceAbstractionError::DependentAssumption(1))
    ));
    assert!(matches!(
        abstract_proof_evidence_assumptions(&mut arena, &input, &[1, 0], &mut Budget::default()),
        Err(ProofEvidenceAbstractionError::LaterBinder(0))
    ));
    let explicit =
        abstract_proof_evidence_assumptions(&mut arena, &input, &[0, 1], &mut Budget::default())
            .unwrap();
    assert!(explicit.proof_evidence.signature.is_empty());
}

#[test]
fn a_wrong_proof_is_not_repaired_by_quantifying_its_subject() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let subject = constant(&mut arena, 0);
    let relation = equality(&mut arena, two, subject, subject);
    let input = MathematicalProofEvidence::with_signature(
        vec![Declaration::assumption(0, two)],
        Vec::new(),
        subject,
        relation,
    );
    assert!(matches!(
        abstract_proof_evidence_assumptions(&mut arena, &input, &[0], &mut Budget::default()),
        Err(ProofEvidenceAbstractionError::Kernel(_))
    ));
}

#[test]
fn a_definition_can_abstract_its_carrier_through_a_type_alias() {
    let mut arena = TermArena::new();
    let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let carrier = constant(&mut arena, 0);
    let alias = constant(&mut arena, 1);
    let variable = arena.insert(Term::Variable(0));
    let identity_type = arena.insert(Term::Pi {
        domain: alias,
        codomain: alias,
    });
    let identity = arena.insert(Term::Lambda {
        domain: alias,
        body: variable,
    });
    let mut signature = vec![
        Declaration::assumption(0, universe),
        Declaration::definition(0, universe, carrier),
        Declaration::definition(0, identity_type, identity),
    ];
    let generic = mathematical_kernel::abstract_definition_parameters(
        &mut arena,
        &signature,
        &[0],
        2,
        &mut Budget::default(),
    )
    .unwrap();
    signature.push(generic);
    let checked =
        mathematical_kernel::check_signature(&mut arena, &signature, &mut Budget::default())
            .unwrap();
    let function = constant(&mut arena, 3);
    let two = arena.insert(Term::Two);
    let one = arena.insert(Term::TwoOne);
    let applied = arena.apply_arguments(function, &[two, one]);
    check_type(
        &mut arena,
        &Context::empty().with_signature(checked),
        applied,
        two,
        &mut Budget::default(),
    )
    .unwrap();

    // An independent value of the carrier cannot escape generalization as
    // a global assumption; it would manufacture a value of every type.
    let signature = [
        Declaration::assumption(0, universe),
        Declaration::assumption(0, carrier),
        Declaration::definition(0, carrier, alias),
    ];
    assert!(matches!(
        mathematical_kernel::abstract_definition_parameters(
            &mut arena,
            &signature,
            &[0],
            2,
            &mut Budget::default()
        ),
        Err(ProofEvidenceAbstractionError::DependentAssumption(1))
    ));
}

#[test]
fn abstracting_a_carrier_preserves_a_nested_definitions_universe_arguments() {
    let mut arena = TermArena::new();
    let universe = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let carrier = constant(&mut arena, 0);
    let variable = arena.insert(Term::Variable(0));
    let identity_type = arena.insert(Term::Pi {
        domain: carrier,
        codomain: carrier,
    });
    let identity = arena.insert(Term::Lambda {
        domain: carrier,
        body: variable,
    });
    let parameter_universe = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    let polymorphic_type = arena.insert(Term::Pi {
        domain: parameter_universe,
        codomain: identity_type,
    });
    let polymorphic = arena.insert(Term::Lambda {
        domain: parameter_universe,
        body: identity,
    });
    // The first argument is Type<0>, so the explicit universe must be 1.
    let head = arena.insert(Term::Constant {
        declaration: 1,
        levels: vec![Level::Constant(1)],
    });
    let applied = arena.apply_arguments(head, &[universe, variable]);
    let body = arena.insert(Term::Lambda {
        domain: carrier,
        body: applied,
    });
    let mut signature = vec![
        Declaration::assumption(0, universe),
        Declaration::definition(1, polymorphic_type, polymorphic),
        Declaration::definition(0, identity_type, body),
    ];
    let generalized = mathematical_kernel::abstract_definition_parameters(
        &mut arena,
        &signature,
        &[0],
        2,
        &mut Budget::default(),
    )
    .unwrap();
    signature.push(generalized);
    let checked =
        mathematical_kernel::check_signature(&mut arena, &signature, &mut Budget::default())
            .unwrap();
    let function = constant(&mut arena, 3);
    let two = arena.insert(Term::Two);
    let one = arena.insert(Term::TwoOne);
    let applied = arena.apply_arguments(function, &[two, one]);
    check_type(
        &mut arena,
        &Context::empty().with_signature(checked),
        applied,
        two,
        &mut Budget::default(),
    )
    .unwrap();

    let missing_levels = constant(&mut arena, 1);
    let malformed = arena.apply_arguments(missing_levels, &[universe, variable]);
    signature[2].body = Some(arena.insert(Term::Lambda {
        domain: carrier,
        body: malformed,
    }));
    assert!(matches!(
        mathematical_kernel::abstract_definition_parameters(
            &mut arena,
            &signature[..3],
            &[0],
            2,
            &mut Budget::default()
        ),
        Err(ProofEvidenceAbstractionError::Kernel(
            mathematical_kernel::CoreError::DeclarationArityMismatch { .. }
        ))
    ));
}
