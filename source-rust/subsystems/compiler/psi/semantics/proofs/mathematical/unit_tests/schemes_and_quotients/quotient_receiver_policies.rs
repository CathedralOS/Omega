// Unit tests for squashed quotient relations, effectivity equivalence premises, and receiver assumption-closure policies.

use std::collections::BTreeSet;

use crate::unit_tests::{
    apply, box_elim, box_intro, boxed, constant, default_budget, equivalence_hypotheses,
    equivalence_proofs, id, lambda, quotient_signature, refl, sigma, squash, squash_elim,
    squash_intro, two, two_identity, two_one, two_quotient, two_quotient_over, two_zero, variable,
};
use crate::{
    Context, CoreError, Level, MathematicalProofEvidence, QUOTIENT, QUOTIENT_BETA,
    QUOTIENT_EFFECTIVE, QUOTIENT_ELIM, QUOTIENT_ID_SYM, QUOTIENT_PROJECT, QUOTIENT_SET,
    QUOTIENT_SOUND, QuotientFamily, Signature, TermArena, assumption_closure, check_type,
    infer_type, proof_evidence_assumption_closure, quotient_scheme,
    verify_mathematical_proof_evidence,
};

fn squashed_two_quotient(arena: &mut TermArena) -> QuotientFamily {
    two_quotient_over(arena, |arena| {
        let identity = two_identity(arena, 1, 0);
        let squashed = squash(arena, identity);
        boxed(arena, squashed)
    })
}

#[test]
fn a_squashed_relation_yields_only_squashed_evidence() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let family = squashed_two_quotient(&mut arena);
    let signature = quotient_signature(&mut arena);

    let identity_ab = two_identity(&mut arena, 1, 0);
    let squashed_evidence = {
        let body = two_identity(&mut arena, 2, 1);
        let body = squash(&mut arena, body);
        boxed(&mut arena, body)
    };
    let projection_identity = {
        let a = variable(&mut arena, 3);
        let left = family.project(&mut arena, a);
        let b = variable(&mut arena, 2);
        let right = family.project(&mut arena, b);
        let ty = family.quotient(&mut arena);
        id(&mut arena, ty, left, right)
    };
    let [propositional, reflexive, symmetric, transitive] =
        equivalence_hypotheses(&mut arena, &family);
    let context = Context::empty()
        .with_signature(signature)
        .extend(propositional)
        .extend(reflexive)
        .extend(symmetric)
        .extend(transitive)
        .extend(two(&mut arena))
        .extend(two(&mut arena))
        .extend(identity_ab)
        .extend(squashed_evidence)
        .extend(projection_identity);
    let laws = equivalence_proofs(&mut arena, 5);

    let congruence = {
        let a = variable(&mut arena, 4);
        let b = variable(&mut arena, 3);
        let r = variable(&mut arena, 1);
        family.sound(&mut arena, a, b, r)
    };
    let ambient_projection_identity = {
        let a = variable(&mut arena, 4);
        let left = family.project(&mut arena, a);
        let b = variable(&mut arena, 3);
        let right = family.project(&mut arena, b);
        let ty = family.quotient(&mut arena);
        id(&mut arena, ty, left, right)
    };
    check_type(
        &mut arena,
        &context,
        congruence,
        ambient_projection_identity,
        &mut budget,
    )
    .unwrap();

    let effectivity = {
        let a = variable(&mut arena, 4);
        let b = variable(&mut arena, 3);
        let p = variable(&mut arena, 0);
        family.effective(&mut arena, &laws, a, b, p)
    };
    let ambient_squashed_identity = {
        let body = two_identity(&mut arena, 4, 3);
        let body = squash(&mut arena, body);
        boxed(&mut arena, body)
    };
    check_type(
        &mut arena,
        &context,
        effectivity,
        ambient_squashed_identity,
        &mut budget,
    )
    .unwrap();

    let unboxed = {
        let motive = {
            let body = {
                let body = two_identity(&mut arena, 5, 4);
                squash(&mut arena, body)
            };
            lambda(&mut arena, ambient_squashed_identity, body)
        };
        let body = {
            let domain = {
                let body = two_identity(&mut arena, 4, 3);
                squash(&mut arena, body)
            };
            let bound = variable(&mut arena, 0);
            lambda(&mut arena, domain, bound)
        };
        let scrutinee = {
            let a = variable(&mut arena, 4);
            let b = variable(&mut arena, 3);
            let p = variable(&mut arena, 0);
            family.effective(&mut arena, &laws, a, b, p)
        };
        box_elim(&mut arena, motive, body, scrutinee)
    };
    let strict_evidence = {
        let body = two_identity(&mut arena, 4, 3);
        squash(&mut arena, body)
    };
    check_type(&mut arena, &context, unboxed, strict_evidence, &mut budget).unwrap();

    let extraction = {
        let proposition = two_identity(&mut arena, 4, 3);
        let function = {
            let domain = two_identity(&mut arena, 4, 3);
            let bound = variable(&mut arena, 0);
            lambda(&mut arena, domain, bound)
        };
        squash_elim(&mut arena, proposition, function, unboxed)
    };
    let error = infer_type(&mut arena, &context, extraction, &mut budget).unwrap_err();
    assert!(
        matches!(error, CoreError::SquashTargetNotStrict { .. }),
        "squashed relation evidence never opens to the relevant witness: {error:?}"
    );

    let raw_congruence = {
        let a = variable(&mut arena, 4);
        let b = variable(&mut arena, 3);
        let q = variable(&mut arena, 2);
        family.sound(&mut arena, a, b, q)
    };
    let error = infer_type(&mut arena, &context, raw_congruence, &mut budget).unwrap_err();
    assert!(
        matches!(error, CoreError::ArgumentTypeMismatch { .. }),
        "a relevant identity witness is not evidence of the squashed relation: {error:?}"
    );
    let selected = {
        let identity = two_identity(&mut arena, 4, 3);
        let q = variable(&mut arena, 2);
        let squashed = squash_intro(&mut arena, identity, q);
        let strict = {
            let body = two_identity(&mut arena, 4, 3);
            squash(&mut arena, body)
        };
        box_intro(&mut arena, strict, squashed)
    };
    let selected_congruence = {
        let a = variable(&mut arena, 4);
        let b = variable(&mut arena, 3);
        family.sound(&mut arena, a, b, selected)
    };
    check_type(
        &mut arena,
        &context,
        selected_congruence,
        ambient_projection_identity,
        &mut budget,
    )
    .unwrap();

    let proof_evidence = {
        let projection_identity = {
            let a = variable(&mut arena, 1);
            let left = family.project(&mut arena, a);
            let b = variable(&mut arena, 0);
            let right = family.project(&mut arena, b);
            let ty = family.quotient(&mut arena);
            id(&mut arena, ty, left, right)
        };
        let term = {
            let laws = equivalence_proofs(&mut arena, 3);
            let a = variable(&mut arena, 2);
            let b = variable(&mut arena, 1);
            let p = variable(&mut arena, 0);
            family.effective(&mut arena, &laws, a, b, p)
        };
        let expected = {
            let body = two_identity(&mut arena, 2, 1);
            let body = squash(&mut arena, body);
            boxed(&mut arena, body)
        };
        MathematicalProofEvidence {
            signature: quotient_scheme(&mut arena),
            level_arity: 0,
            context: vec![
                propositional,
                reflexive,
                symmetric,
                transitive,
                two(&mut arena),
                two(&mut arena),
                projection_identity,
            ],
            term,
            expected,
        }
    };
    verify_mathematical_proof_evidence(&mut arena, &proof_evidence, &mut budget).unwrap();
    let closure = proof_evidence_assumption_closure(&arena, &proof_evidence);
    let mut expected_closure = vec![QUOTIENT, QUOTIENT_PROJECT, QUOTIENT_EFFECTIVE];
    expected_closure.sort_unstable();
    assert_eq!(
        closure, expected_closure,
        "the squashed effectivity judgment commits to exactly the interface it cites"
    );
}

/// A relation that is not an equivalence must not reach `Id Two zero one`
/// through effectivity. With `R := λ_ _. Id Two zero one`, the bare
/// `effective(x, x, refl)` the kernel once admitted is refused, and the
/// same conclusion checks only under a context that assumes `R` is an
/// equivalence, so the proof evidence commits to that unprovable premise.
#[test]
fn effectivity_requires_the_relation_to_be_a_propositional_equivalence() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let family = two_quotient_over(&mut arena, |arena| {
        let carrier = two(arena);
        let zero = two_zero(arena);
        let one = two_one(arena);
        id(arena, carrier, zero, one)
    });
    let absurd = {
        let carrier = two(&mut arena);
        let zero = two_zero(&mut arena);
        let one = two_one(&mut arena);
        id(&mut arena, carrier, zero, one)
    };
    let self_identity = |arena: &mut TermArena, x: u32| {
        let element = variable(arena, x);
        let projected = family.project(arena, element);
        let ty = family.quotient(arena);
        refl(arena, ty, projected)
    };

    let unhypothesized = {
        let x = variable(&mut arena, 0);
        let p = self_identity(&mut arena, 0);
        let effective = constant(
            &mut arena,
            QUOTIENT_EFFECTIVE,
            vec![Level::Constant(0), Level::Constant(0)],
        );
        let unchecked = [family.carrier, family.relation, x, x, p]
            .into_iter()
            .fold(effective, |function, argument| {
                apply(&mut arena, function, argument)
            });
        MathematicalProofEvidence {
            signature: quotient_scheme(&mut arena),
            level_arity: 0,
            context: vec![two(&mut arena)],
            term: unchecked,
            expected: absurd,
        }
    };
    let error =
        verify_mathematical_proof_evidence(&mut arena, &unhypothesized, &mut budget).unwrap_err();
    assert!(
        matches!(error, CoreError::ArgumentTypeMismatch { .. }),
        "effectivity without equivalence proofs proves nothing: {error:?}"
    );

    let [propositional, reflexive, symmetric, transitive] =
        equivalence_hypotheses(&mut arena, &family);
    let hypothesized = {
        let laws = equivalence_proofs(&mut arena, 1);
        let x = variable(&mut arena, 0);
        let p = self_identity(&mut arena, 0);
        MathematicalProofEvidence {
            signature: quotient_scheme(&mut arena),
            level_arity: 0,
            context: vec![
                propositional,
                reflexive,
                symmetric,
                transitive,
                two(&mut arena),
            ],
            term: family.effective(&mut arena, &laws, x, x, p),
            expected: absurd,
        }
    };
    verify_mathematical_proof_evidence(&mut arena, &hypothesized, &mut budget).unwrap();
}

#[test]
fn a_quotient_refusing_policy_distinguishes_the_same_proof_evidence() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let family = two_quotient(&mut arena);
    let declarations = quotient_scheme(&mut arena);
    let signature = Signature::from_declarations(declarations.clone());

    let element = family.quotient(&mut arena);
    let covered = {
        let z = variable(&mut arena, 0);
        family.coverage(&mut arena, z)
    };
    let covered_type = {
        let a_domain = two(&mut arena);
        let codomain = {
            let a = variable(&mut arena, 0);
            let projected = family.project(&mut arena, a);
            let z = variable(&mut arena, 1);
            let ty = family.quotient(&mut arena);
            id(&mut arena, ty, projected, z)
        };
        let packed = sigma(&mut arena, a_domain, codomain);
        squash(&mut arena, packed)
    };
    let quotient_proof_evidence = MathematicalProofEvidence::with_signature(
        declarations.clone(),
        vec![element],
        covered,
        covered_type,
    );
    verify_mathematical_proof_evidence(&mut arena, &quotient_proof_evidence, &mut budget).unwrap();

    let identity_ab = two_identity(&mut arena, 1, 0);
    let symmetrized = {
        let ty = two(&mut arena);
        let a = variable(&mut arena, 2);
        let b = variable(&mut arena, 1);
        let p = variable(&mut arena, 0);
        family.identity_law(
            &mut arena,
            QUOTIENT_ID_SYM,
            Level::Constant(0),
            &[ty, a, b, p],
        )
    };
    let symmetrized_type = two_identity(&mut arena, 1, 2);
    let representative_proof_evidence = MathematicalProofEvidence::with_signature(
        declarations.clone(),
        vec![two(&mut arena), two(&mut arena), identity_ab],
        symmetrized,
        symmetrized_type,
    );
    verify_mathematical_proof_evidence(&mut arena, &representative_proof_evidence, &mut budget)
        .unwrap();

    let forged = MathematicalProofEvidence::with_signature(declarations, vec![element], covered, {
        let carrier = two(&mut arena);
        squash(&mut arena, carrier)
    });
    let error =
        verify_mathematical_proof_evidence(&mut arena, &forged, &mut default_budget()).unwrap_err();
    assert!(
        matches!(error, CoreError::TypeMismatch { .. }),
        "a forged proof evidence record is refused before any policy runs: {error:?}"
    );

    let quotient_closure = proof_evidence_assumption_closure(&arena, &quotient_proof_evidence);
    let mut expected_quotient_closure =
        vec![QUOTIENT, QUOTIENT_PROJECT, QUOTIENT_SOUND, QUOTIENT_ELIM];
    expected_quotient_closure.sort_unstable();
    assert_eq!(quotient_closure, expected_quotient_closure);
    let representative_closure =
        proof_evidence_assumption_closure(&arena, &representative_proof_evidence);
    assert!(
        representative_closure.is_empty(),
        "a checked definition drags no admitted assumption into the closure"
    );

    let quotient_refusing: BTreeSet<u32> = BTreeSet::new();
    let quotient_admitting: BTreeSet<u32> = [
        QUOTIENT,
        QUOTIENT_PROJECT,
        QUOTIENT_SET,
        QUOTIENT_SOUND,
        QUOTIENT_EFFECTIVE,
        QUOTIENT_ELIM,
        QUOTIENT_BETA,
    ]
    .into_iter()
    .collect();
    assert!(
        representative_closure
            .iter()
            .all(|id| quotient_refusing.contains(id))
    );
    assert!(
        !quotient_closure
            .iter()
            .all(|id| quotient_refusing.contains(id))
    );
    assert!(
        representative_closure
            .iter()
            .all(|id| quotient_admitting.contains(id))
    );
    assert!(
        quotient_closure
            .iter()
            .all(|id| quotient_admitting.contains(id))
    );

    let effectivity_closure = assumption_closure(&arena, &signature, &[QUOTIENT_EFFECTIVE]);
    let mut expected_effectivity_closure = vec![QUOTIENT, QUOTIENT_PROJECT, QUOTIENT_EFFECTIVE];
    expected_effectivity_closure.sort_unstable();
    assert_eq!(effectivity_closure, expected_effectivity_closure);
    let elim_refusing: BTreeSet<u32> = [QUOTIENT, QUOTIENT_PROJECT, QUOTIENT_EFFECTIVE]
        .into_iter()
        .collect();
    assert!(
        effectivity_closure
            .iter()
            .all(|id| elim_refusing.contains(id))
    );
    assert!(!quotient_closure.iter().all(|id| elim_refusing.contains(id)));
}
