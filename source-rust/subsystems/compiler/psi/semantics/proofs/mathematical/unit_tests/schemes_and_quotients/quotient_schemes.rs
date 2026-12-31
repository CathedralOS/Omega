// Unit tests for the quotient scheme declarations, propositional beta, lift congruences, relocated theory composition, and admitted assumption set.

use crate::unit_tests::{
    apply, constant, default_budget, id, is_set_zero, lambda, pi, quotient_signature, two,
    two_identity, two_quotient, type_sort, variable,
};
use crate::{
    Context, CoreError, Declaration, Level, PlainData, QuotientScheme, TermArena,
    assumption_closure, check_signature, check_type, infer_type,
};

#[test]
fn quotient_beta_is_propositional_evidence_not_conversion() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let (scheme, signature) = quotient_signature(&mut arena);
    let family = two_quotient(&mut arena, scheme);
    let zero = Level::Constant(0);

    let family_type = {
        let domain = family.quotient(&mut arena);
        let codomain = type_sort(&mut arena, 0);
        pi(&mut arena, domain, codomain)
    };
    let sets_type = {
        let domain = family.quotient(&mut arena);
        let bound = variable(&mut arena, 0);
        let family_ref = variable(&mut arena, 1);
        let applied = apply(&mut arena, family_ref, bound);
        let codomain = {
            let is_set = constant(&mut arena, scheme.is_set, vec![Level::Constant(0)]);
            apply(&mut arena, is_set, applied)
        };
        pi(&mut arena, domain, codomain)
    };
    let case_type = {
        let domain = two(&mut arena);
        let bound = variable(&mut arena, 0);
        let projected = family.project(&mut arena, bound);
        let family_ref = variable(&mut arena, 2);
        let codomain = apply(&mut arena, family_ref, projected);
        pi(&mut arena, domain, codomain)
    };
    let coherence_type = {
        let a_domain = two(&mut arena);
        let b_domain = two(&mut arena);
        let r_domain = two_identity(&mut arena, 1, 0);
        let codomain = {
            let b = variable(&mut arena, 1);
            let projected_b = family.project(&mut arena, b);
            let p = variable(&mut arena, 5);
            let p_at_b = apply(&mut arena, p, projected_b);
            let a = variable(&mut arena, 2);
            let b = variable(&mut arena, 1);
            let r = variable(&mut arena, 0);
            let d = variable(&mut arena, 3);
            let a2 = variable(&mut arena, 2);
            let case_at_a = apply(&mut arena, d, a2);
            let p = variable(&mut arena, 5);
            let transported = family.law(
                &mut arena,
                scheme.transport,
                vec![zero.clone()],
                &[p, a, b, r, case_at_a],
            );
            let d = variable(&mut arena, 3);
            let b = variable(&mut arena, 1);
            let case_at_b = apply(&mut arena, d, b);
            id(&mut arena, p_at_b, transported, case_at_b)
        };
        let inner = pi(&mut arena, r_domain, codomain);
        let middle = pi(&mut arena, b_domain, inner);
        pi(&mut arena, a_domain, middle)
    };
    let representative_binding = two(&mut arena);
    let context = Context::empty()
        .with_signature(signature)
        .extend(family_type)
        .extend(sets_type)
        .extend(case_type)
        .extend(coherence_type)
        .extend(representative_binding);

    let p = variable(&mut arena, 4);
    let sets = variable(&mut arena, 3);
    let d = variable(&mut arena, 2);
    let c = variable(&mut arena, 1);
    let a = variable(&mut arena, 0);
    let point = family.law(
        &mut arena,
        scheme.beta,
        vec![zero.clone()],
        &[p, sets, d, c, a],
    );
    let expected = {
        let a = variable(&mut arena, 0);
        let projected_a = family.project(&mut arena, a);
        let p = variable(&mut arena, 4);
        let left_type = apply(&mut arena, p, projected_a);
        let p = variable(&mut arena, 4);
        let sets = variable(&mut arena, 3);
        let d = variable(&mut arena, 2);
        let c = variable(&mut arena, 1);
        let a = variable(&mut arena, 0);
        let projected = family.project(&mut arena, a);
        let section = family.law(
            &mut arena,
            scheme.elim,
            vec![zero],
            &[p, sets, d, c, projected],
        );
        let d = variable(&mut arena, 2);
        let a = variable(&mut arena, 0);
        let case = apply(&mut arena, d, a);
        id(&mut arena, left_type, section, case)
    };
    check_type(&mut arena, &context, point, expected, &mut budget).unwrap();
}

#[test]
fn quotient_lift_rejects_a_malformed_congruence() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let (scheme, signature) = quotient_signature(&mut arena);
    let family = two_quotient(&mut arena, scheme);
    let zero = Level::Constant(0);

    let two_type = two(&mut arena);
    let set_b = is_set_zero(&mut arena, scheme, two_type);
    let operation = {
        let domain = two(&mut arena);
        let codomain = two(&mut arena);
        pi(&mut arena, domain, codomain)
    };
    let flipped = {
        let domain = two(&mut arena);
        let inner_domain = two(&mut arena);
        let related = two_identity(&mut arena, 1, 0);
        let type_term = two(&mut arena);
        let f = variable(&mut arena, 3);
        let b = variable(&mut arena, 1);
        let left = apply(&mut arena, f, b);
        let f = variable(&mut arena, 3);
        let a = variable(&mut arena, 2);
        let right = apply(&mut arena, f, a);
        let conclusion = id(&mut arena, type_term, left, right);
        let inner = pi(&mut arena, related, conclusion);
        let middle = pi(&mut arena, inner_domain, inner);
        pi(&mut arena, domain, middle)
    };
    let element = family.quotient(&mut arena);
    let context = Context::empty()
        .with_signature(signature)
        .extend(set_b)
        .extend(operation)
        .extend(flipped)
        .extend(element);

    let set_b = variable(&mut arena, 3);
    let operation = variable(&mut arena, 2);
    let flipped = variable(&mut arena, 1);
    let element = variable(&mut arena, 0);
    let result_type = two(&mut arena);
    let wrong = family.law(
        &mut arena,
        scheme.lift,
        vec![zero.clone()],
        &[result_type, set_b, operation, flipped, element],
    );
    let error = infer_type(&mut arena, &context, wrong, &mut budget).unwrap_err();
    assert!(
        matches!(error, CoreError::ArgumentTypeMismatch { .. }),
        "a flipped congruence is a different theorem: {error:?}"
    );

    let lift = constant(&mut arena, scheme.lift, vec![zero.clone(); 3]);
    let applied = apply(&mut arena, lift, family.carrier);
    let applied = apply(&mut arena, applied, family.relation);
    let result_type = two(&mut arena);
    let applied = apply(&mut arena, applied, result_type);
    let set_b = variable(&mut arena, 3);
    let applied = apply(&mut arena, applied, set_b);
    let operation = variable(&mut arena, 2);
    let applied = apply(&mut arena, applied, operation);
    let element = variable(&mut arena, 0);
    let missing_theorem = apply(&mut arena, applied, element);
    let error = infer_type(&mut arena, &context, missing_theorem, &mut budget).unwrap_err();
    assert!(
        matches!(error, CoreError::ArgumentTypeMismatch { .. }),
        "the section value is not the congruence theorem: {error:?}"
    );
}

#[test]
fn quotient_assumption_closure_records_the_admitted_interface() {
    // quotients.md and classicality.md admit exactly seven named
    // assumptions; every other quotient declaration must carry a
    // checked body, so the kernel cannot grow an unlisted axiom.
    let mut arena = TermArena::new();
    let mut declarations = Vec::new();
    let scheme = QuotientScheme::declare(&mut arena, &mut declarations).unwrap();
    let assumed: Vec<u32> = declarations
        .iter()
        .enumerate()
        .filter(|(_, declaration)| declaration.is_assumption())
        .map(|(index, _)| u32::try_from(index).unwrap())
        .collect();
    let mut admitted: Vec<u32> = scheme.assumptions().to_vec();
    admitted.sort_unstable();
    assert_eq!(assumed, admitted);
    assert_eq!(declarations.len(), QuotientScheme::COUNT as usize);
}

#[test]
fn lift_computes_at_a_class_only_by_beta() {
    // The derived point computation of `lift` checks: its body cites
    // `beta` at the section `lift` unfolds to. The same statement
    // proved by reflexivity is refused, because `elim` is an
    // assumption and does not compute at a class.
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let mut declarations = Vec::new();
    let scheme = QuotientScheme::declare(&mut arena, &mut declarations).unwrap();
    check_signature(&mut arena, &declarations, &mut budget).unwrap();

    let mut forged = declarations.clone();
    let beta = &declarations[scheme.lift_beta as usize];
    let (arity, ty) = (beta.level_arity, beta.ty);
    // Under `A R B setB f respect a`, `refl B (f a)`.
    let mut body = {
        let b = variable(&mut arena, 4);
        let f = variable(&mut arena, 2);
        let a = variable(&mut arena, 0);
        let applied = apply(&mut arena, f, a);
        arena.insert(crate::Term::Refl {
            ty: b,
            value: applied,
        })
    };
    let mut binder_types = Vec::new();
    let mut cursor = ty;
    while let crate::Term::Pi { domain, codomain } = arena.get(cursor) {
        binder_types.push(domain);
        cursor = codomain;
    }
    for domain in binder_types.into_iter().rev() {
        body = lambda(&mut arena, domain, body);
    }
    forged[scheme.lift_beta as usize] = Declaration::definition(arity, ty, body);
    assert!(
        check_signature(&mut arena, &forged, &mut budget).is_err(),
        "lift has no definitional computation at a class"
    );
}

#[test]
fn quotient_scheme_rejects_a_wrong_derived_body() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let mut declarations = Vec::new();
    let scheme = QuotientScheme::declare(&mut arena, &mut declarations).unwrap();

    let sound_arity = declarations[scheme.sound as usize].level_arity;
    let sound_type = declarations[scheme.sound as usize].ty;
    let wrong_body = {
        let a_ty = type_sort(&mut arena, 0);
        let rel_type = {
            let a = variable(&mut arena, 0);
            let codomain = type_sort(&mut arena, 1);
            let a_inner = variable(&mut arena, 1);
            let inner = pi(&mut arena, a_inner, codomain);
            pi(&mut arena, a, inner)
        };
        let r_var = variable(&mut arena, 0);
        let r_dom = {
            let relation = variable(&mut arena, 2);
            let a = variable(&mut arena, 1);
            let applied = apply(&mut arena, relation, a);
            let b = variable(&mut arena, 0);
            apply(&mut arena, applied, b)
        };
        let inner = lambda(&mut arena, r_dom, r_var);
        let b_ty = variable(&mut arena, 2);
        let inner = lambda(&mut arena, b_ty, inner);
        let a_ty2 = variable(&mut arena, 1);
        let inner = lambda(&mut arena, a_ty2, inner);
        let inner = lambda(&mut arena, rel_type, inner);
        lambda(&mut arena, a_ty, inner)
    };
    declarations[scheme.sound as usize] =
        Declaration::definition(sound_arity, sound_type, wrong_body);
    let error = check_signature(&mut arena, &declarations, &mut budget).unwrap_err();
    assert!(
        matches!(error, crate::argument_error_pair_pattern!()),
        "a wrong body never passes as the law: {error:?}"
    );
}

#[test]
fn quotient_elim_rejects_missing_set_evidence() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let (scheme, signature) = quotient_signature(&mut arena);
    let family = two_quotient(&mut arena, scheme);
    let zero = Level::Constant(0);

    let context = Context::empty()
        .with_signature(signature)
        .extend(two(&mut arena));

    let premise_family = {
        let domain = family.quotient(&mut arena);
        let codomain = two(&mut arena);
        lambda(&mut arena, domain, codomain)
    };
    let elim = constant(&mut arena, scheme.elim, vec![zero; 3]);
    let applied = apply(&mut arena, elim, family.carrier);
    let applied = apply(&mut arena, applied, family.relation);
    let applied = apply(&mut arena, applied, premise_family);
    let not_sets = variable(&mut arena, 0);
    let missing = apply(&mut arena, applied, not_sets);
    let error = infer_type(&mut arena, &context, missing, &mut budget).unwrap_err();
    assert!(
        matches!(error, CoreError::ArgumentTypeMismatch { .. }),
        "elimination without the setness obligation rejects: {error:?}"
    );
}

#[test]
fn relocated_quotient_scheme_composes_after_prior_theories_and_rejects_unrelated_handles() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    // Install a prior recursive plain-data theory (`Nat`: slots 0..4) before
    // declaring the set-quotient scheme, so the quotient scheme sits at 4..24.
    let nat = PlainData::recursive(vec![0, 1]).unwrap();
    let mut declarations = nat.declarations(&mut arena, 0);
    let base = u32::try_from(declarations.len()).unwrap();
    assert!(base > 0, "prior theory must occupy non-zero prefix");

    let scheme = QuotientScheme::declare(&mut arena, &mut declarations).unwrap();
    assert_eq!(scheme.is_set, base);
    assert_eq!(scheme.quotient, base + 1);
    assert_eq!(scheme.lift_beta, base + 19);

    let signature = check_signature(&mut arena, &declarations, &mut budget).unwrap();
    assert!(scheme.verify(&mut arena, &declarations));
    assert_eq!(
        QuotientScheme::locate(&mut arena, &declarations),
        Some(scheme)
    );

    // A handle pointing at slot 0 (the unrelated `Nat` theory) must fail closed.
    let unrelated = QuotientScheme::at(0).unwrap();
    assert!(
        !unrelated.verify(&mut arena, &declarations),
        "unrelated theory at slot 0 must not verify as a quotient scheme"
    );

    // Derived theorems (`coverage`, `lift_beta`) work through the relocated handles
    // and report relocated assumption closures.
    let family = two_quotient(&mut arena, scheme);
    let element = family.quotient(&mut arena);
    let context = Context::empty()
        .with_signature(signature.clone())
        .extend(element);
    let z = variable(&mut arena, 0);
    let covered = family.coverage(&mut arena, z);
    infer_type(&mut arena, &context, covered, &mut budget).unwrap();

    let mut coverage_closure = assumption_closure(&arena, &signature, &[scheme.coverage]);
    coverage_closure.sort_unstable();
    let mut expected_closure = vec![scheme.quotient, scheme.project, scheme.sound, scheme.elim];
    expected_closure.sort_unstable();
    assert_eq!(coverage_closure, expected_closure);

    // An independent declaration in the same signature (`Nat` at slot 0) keeps
    // an empty assumption closure.
    assert!(assumption_closure(&arena, &signature, &[0]).is_empty());

    // Negative twin 1: applying an unrelated-theory slot as a quotient former fails.
    let wrong_family = two_quotient(&mut arena, unrelated);
    let bogus_quotient = wrong_family.quotient(&mut arena);
    assert!(
        infer_type(&mut arena, &context, bogus_quotient, &mut budget).is_err(),
        "applying an unrelated theory handle as quotient must fail closed"
    );

    // Negative twin 2: mismatched universe level arity on a relocated handle fails.
    let bad_levels = constant(&mut arena, scheme.quotient, vec![Level::Constant(0)]);
    assert!(
        matches!(
            infer_type(&mut arena, &context, bad_levels, &mut budget),
            Err(CoreError::DeclarationArityMismatch {
                declaration,
                expected: 2,
                supplied: 1
            }) if declaration == scheme.quotient
        ),
        "mismatched level application on relocated quotient scheme must fail closed"
    );
}
