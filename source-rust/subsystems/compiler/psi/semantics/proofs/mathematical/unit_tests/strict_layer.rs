// Unit tests for the strict proposition layer: `Empty`, `Squash`, and `Box` formation, irrelevance, and elimination boundaries.

use super::{
    apply, box_eliminate, box_intro, boxed, default_budget, empty, empty_eliminate, lambda, pi,
    sigma, squash, squash_eliminate, squash_intro, strict_sort, two, type_sort, variable,
};
use crate::{
    Budget, Context, CoreError, Signature, TermArena, check_type, convertible, infer_type,
    weak_head_normalize,
};

macro_rules! conv {
    ($a:expr => $b:expr => $c:expr => $d:expr => $e:expr => $f:expr) => {
        convertible($a, $b, $c, $d, $e, $f)
    };
}

#[test]
fn empty_elimination_rejects_non_type_targets_and_foreign_scrutinees() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let strict_zero = strict_sort(&mut arena, 0);
    let type_zero = type_sort(&mut arena, 0);
    let empty_binding = empty(&mut arena);
    let x_binding = variable(&mut arena, 1);
    let context = Context::empty()
        .extend(strict_zero)
        .extend(type_zero)
        .extend(empty_binding)
        .extend(x_binding);

    let scrutinee = variable(&mut arena, 1);
    let bad = empty_eliminate(&mut arena, scrutinee, scrutinee);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotASort { .. }));

    let target = variable(&mut arena, 2);
    let wrong = variable(&mut arena, 0);
    let bad = empty_eliminate(&mut arena, target, wrong);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));

    let two_target = two(&mut arena);
    let scrutinee = variable(&mut arena, 1);
    let elimination = empty_eliminate(&mut arena, two_target, scrutinee);
    let inferred = infer_type(&mut arena, &context, elimination, &mut budget).unwrap();
    let expected = two(&mut arena);
    assert!(arena.structurally_equal(inferred, expected));

    let target = variable(&mut arena, 2);
    let scrutinee = variable(&mut arena, 1);
    let elimination = empty_eliminate(&mut arena, target, scrutinee);
    let wrong_claim = variable(&mut arena, 3);
    let error =
        check_type(&mut arena, &context, elimination, wrong_claim, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}

#[test]
fn stuck_empty_eliminations_collapse_under_scrutinee_irrelevance() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let other_type = type_sort(&mut arena, 0);
    let e_binding = empty(&mut arena);
    let f_binding = empty(&mut arena);
    let context = Context::empty()
        .extend(type_zero)
        .extend(other_type)
        .extend(e_binding)
        .extend(f_binding);

    let target = variable(&mut arena, 3);
    let first_empty_proof = variable(&mut arena, 1);
    let left = empty_eliminate(&mut arena, target, first_empty_proof);
    let target = variable(&mut arena, 3);
    let second_empty_proof = variable(&mut arena, 0);
    let right = empty_eliminate(&mut arena, target, second_empty_proof);
    let shared = variable(&mut arena, 3);
    assert!(convertible(&mut arena, &context, left, right, shared, &mut budget).unwrap());

    let other_target = variable(&mut arena, 2);
    let first_empty_proof = variable(&mut arena, 1);
    let other = empty_eliminate(&mut arena, other_target, first_empty_proof);
    let shared = variable(&mut arena, 3);
    assert!(matches!(
        convertible(&mut arena, &context, left, other, shared, &mut budget),
        Err(CoreError::TypeMismatch { .. })
    ));
}

#[test]
fn squash_rejects_strict_carriers_and_mismatched_annotations() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let strict_zero = strict_sort(&mut arena, 0);
    let type_zero = type_sort(&mut arena, 0);
    let a_binding = variable(&mut arena, 0);
    let context = Context::empty()
        .extend(strict_zero)
        .extend(type_zero)
        .extend(a_binding);

    let carrier = variable(&mut arena, 2);
    let bad = squash(&mut arena, carrier);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::StrictSquashDomain { .. }));

    let carrier = variable(&mut arena, 2);
    let value = variable(&mut arena, 0);
    let bad = squash_intro(&mut arena, carrier, value);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::StrictSquashDomain { .. }));

    let carrier = variable(&mut arena, 0);
    let bad = squash(&mut arena, carrier);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotASort { .. }));

    let carrier = type_sort(&mut arena, 0);
    let value = variable(&mut arena, 0);
    let bad = squash_intro(&mut arena, carrier, value);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));

    let carrier = variable(&mut arena, 1);
    let value = variable(&mut arena, 0);
    let witness = squash_intro(&mut arena, carrier, value);
    let carrier = type_sort(&mut arena, 0);
    let wrong = squash(&mut arena, carrier);
    let error = check_type(&mut arena, &context, witness, wrong, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}

#[test]
fn squashed_proofs_are_irrelevant_but_never_extract_to_relevant_data() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let a_binding = variable(&mut arena, 0);
    let b_binding = variable(&mut arena, 1);
    let s_binding = {
        let carrier = variable(&mut arena, 2);
        squash(&mut arena, carrier)
    };
    let t_binding = {
        let carrier = variable(&mut arena, 3);
        squash(&mut arena, carrier)
    };
    let strict_zero = strict_sort(&mut arena, 0);
    let f_binding = {
        let domain = variable(&mut arena, 5);
        let codomain = variable(&mut arena, 1);
        pi(&mut arena, domain, codomain)
    };
    let g_binding = {
        let domain = variable(&mut arena, 6);
        let codomain = variable(&mut arena, 2);
        pi(&mut arena, domain, codomain)
    };
    let context = Context::empty()
        .extend(type_zero)
        .extend(a_binding)
        .extend(b_binding)
        .extend(s_binding)
        .extend(t_binding)
        .extend(strict_zero)
        .extend(f_binding)
        .extend(g_binding);

    let carrier = variable(&mut arena, 7);
    let shared = squash(&mut arena, carrier);
    let carrier = variable(&mut arena, 7);
    let value = variable(&mut arena, 6);
    let left = squash_intro(&mut arena, carrier, value);
    let carrier = variable(&mut arena, 7);
    let value = variable(&mut arena, 5);
    let right = squash_intro(&mut arena, carrier, value);
    assert!(convertible(&mut arena, &context, left, right, shared, &mut budget).unwrap());
    let neutral_left = variable(&mut arena, 4);
    let neutral_right = variable(&mut arena, 3);
    assert!(
        conv!(&mut arena => &context => neutral_left => neutral_right => shared => &mut budget)
            .unwrap()
    );
    assert!(
        conv!(&mut arena => &context => neutral_left => right => shared => &mut budget).unwrap()
    );

    let first_relevant_value = variable(&mut arena, 6);
    let second_relevant_value = variable(&mut arena, 5);
    let relevant_shared = variable(&mut arena, 7);
    assert!(
        !convertible(
            &mut arena,
            &context,
            first_relevant_value,
            second_relevant_value,
            relevant_shared,
            &mut budget
        )
        .unwrap()
    );

    let proposition = variable(&mut arena, 2);
    let function = variable(&mut arena, 1);
    let scrutinee = variable(&mut arena, 4);
    let elimination = squash_eliminate(&mut arena, proposition, function, scrutinee);
    let expected = variable(&mut arena, 2);
    check_type(&mut arena, &context, elimination, expected, &mut budget).unwrap();

    let proposition = variable(&mut arena, 2);
    let function = variable(&mut arena, 1);
    let scrutinee = variable(&mut arena, 4);
    let left = squash_eliminate(&mut arena, proposition, function, scrutinee);
    let proposition = variable(&mut arena, 2);
    let function = variable(&mut arena, 0);
    let scrutinee = variable(&mut arena, 4);
    let right = squash_eliminate(&mut arena, proposition, function, scrutinee);
    let shared = variable(&mut arena, 2);
    assert!(convertible(&mut arena, &context, left, right, shared, &mut budget).unwrap());

    let proposition = two(&mut arena);
    let function = variable(&mut arena, 1);
    let scrutinee = variable(&mut arena, 4);
    let bad = squash_eliminate(&mut arena, proposition, function, scrutinee);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::SquashTargetNotStrict { .. }));

    let proposition = variable(&mut arena, 2);
    let function = variable(&mut arena, 1);
    let scrutinee = variable(&mut arena, 6);
    let bad = squash_eliminate(&mut arena, proposition, function, scrutinee);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotASquash { .. }));

    let proposition = variable(&mut arena, 2);
    let function = variable(&mut arena, 6);
    let scrutinee = variable(&mut arena, 4);
    let bad = squash_eliminate(&mut arena, proposition, function, scrutinee);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}

#[test]
fn squash_elimination_computes_on_canonical_witnesses() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let a_binding = variable(&mut arena, 0);
    let strict_zero = strict_sort(&mut arena, 0);
    let f_binding = {
        let domain = variable(&mut arena, 2);
        let codomain = variable(&mut arena, 1);
        pi(&mut arena, domain, codomain)
    };
    let context = Context::empty()
        .extend(type_zero)
        .extend(a_binding)
        .extend(strict_zero)
        .extend(f_binding);

    let carrier = variable(&mut arena, 3);
    let value = variable(&mut arena, 2);
    let witness = squash_intro(&mut arena, carrier, value);
    let proposition = variable(&mut arena, 1);
    let function = variable(&mut arena, 0);
    let elimination = squash_eliminate(&mut arena, proposition, function, witness);
    let expected = variable(&mut arena, 1);
    check_type(&mut arena, &context, elimination, expected, &mut budget).unwrap();

    let normalized =
        weak_head_normalize(&mut arena, &Signature::new(), elimination, &mut budget).unwrap();
    let function = variable(&mut arena, 0);
    let value = variable(&mut arena, 2);
    let expected = apply(&mut arena, function, value);
    assert!(arena.structurally_equal(normalized, expected));

    let mut empty_budget = Budget::new(0);
    let error = weak_head_normalize(
        &mut arena,
        &Signature::new(),
        elimination,
        &mut empty_budget,
    )
    .unwrap_err();
    assert_eq!(error, CoreError::StepCeiling);

    let carrier = variable(&mut arena, 3);
    let s_binding = squash(&mut arena, carrier);
    let context = context.extend(s_binding);
    let proposition = variable(&mut arena, 2);
    let function = variable(&mut arena, 1);
    let scrutinee = variable(&mut arena, 0);
    let stuck = squash_eliminate(&mut arena, proposition, function, scrutinee);
    let expected = variable(&mut arena, 2);
    check_type(&mut arena, &context, stuck, expected, &mut budget).unwrap();
    let normalized =
        weak_head_normalize(&mut arena, &Signature::new(), stuck, &mut budget).unwrap();
    assert!(arena.structurally_equal(normalized, stuck));
}

#[test]
fn box_formation_and_introduction_reject_relevant_domains() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let strict_zero = strict_sort(&mut arena, 0);
    let type_zero = type_sort(&mut arena, 0);
    let a_binding = variable(&mut arena, 0);
    let context = Context::empty()
        .extend(strict_zero)
        .extend(type_zero)
        .extend(a_binding);

    let payload = variable(&mut arena, 1);
    let bad = boxed(&mut arena, payload);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NonStrictBoxDomain { .. }));

    let payload = variable(&mut arena, 1);
    let value = variable(&mut arena, 0);
    let bad = box_intro(&mut arena, payload, value);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NonStrictBoxDomain { .. }));

    let payload = variable(&mut arena, 0);
    let bad = boxed(&mut arena, payload);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotASort { .. }));

    let payload = variable(&mut arena, 2);
    let value = variable(&mut arena, 0);
    let bad = box_intro(&mut arena, payload, value);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}

#[test]
fn unbox_computes_and_its_motive_may_land_at_either_sort() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let strict_zero = strict_sort(&mut arena, 0);
    let p_binding = variable(&mut arena, 0);
    let type_zero = type_sort(&mut arena, 0);
    let c_binding = {
        let payload = variable(&mut arena, 2);
        let domain = boxed(&mut arena, payload);
        let codomain = type_sort(&mut arena, 0);
        pi(&mut arena, domain, codomain)
    };
    let g_binding = {
        let domain = variable(&mut arena, 3);
        let codomain = {
            let payload = variable(&mut arena, 4);
            let bound = variable(&mut arena, 0);
            let boxed_a = box_intro(&mut arena, payload, bound);
            let family = variable(&mut arena, 1);
            apply(&mut arena, family, boxed_a)
        };
        pi(&mut arena, domain, codomain)
    };
    let b_binding = {
        let payload = variable(&mut arena, 4);
        boxed(&mut arena, payload)
    };
    let context = Context::empty()
        .extend(strict_zero)
        .extend(p_binding)
        .extend(type_zero)
        .extend(c_binding)
        .extend(g_binding)
        .extend(b_binding);

    let payload = variable(&mut arena, 5);
    let value = variable(&mut arena, 4);
    let scrutinee = box_intro(&mut arena, payload, value);
    let motive = variable(&mut arena, 2);
    let body = variable(&mut arena, 1);
    let elimination = box_eliminate(&mut arena, motive, body, scrutinee);
    let motive = variable(&mut arena, 2);
    let payload = variable(&mut arena, 5);
    let value = variable(&mut arena, 4);
    let argument = box_intro(&mut arena, payload, value);
    let expected = apply(&mut arena, motive, argument);
    check_type(&mut arena, &context, elimination, expected, &mut budget).unwrap();

    let normalized =
        weak_head_normalize(&mut arena, &Signature::new(), elimination, &mut budget).unwrap();
    let function = variable(&mut arena, 1);
    let value = variable(&mut arena, 4);
    let expected = apply(&mut arena, function, value);
    assert!(arena.structurally_equal(normalized, expected));

    let mut empty_budget = Budget::new(0);
    let error = weak_head_normalize(
        &mut arena,
        &Signature::new(),
        elimination,
        &mut empty_budget,
    )
    .unwrap_err();
    assert_eq!(error, CoreError::StepCeiling);

    let projection_motive = {
        let payload = variable(&mut arena, 5);
        let domain = boxed(&mut arena, payload);
        let body = variable(&mut arena, 6);
        lambda(&mut arena, domain, body)
    };
    let domain = variable(&mut arena, 5);
    let bound = variable(&mut arena, 0);
    let projection_body = lambda(&mut arena, domain, bound);
    let scrutinee = variable(&mut arena, 0);
    let projection = box_eliminate(&mut arena, projection_motive, projection_body, scrutinee);
    let expected = variable(&mut arena, 5);
    check_type(&mut arena, &context, projection, expected, &mut budget).unwrap();

    let motive = variable(&mut arena, 2);
    let body = variable(&mut arena, 1);
    let scrutinee = variable(&mut arena, 4);
    let bad = box_eliminate(&mut arena, motive, body, scrutinee);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotABox { .. }));

    let bad_motive = {
        let payload = variable(&mut arena, 5);
        let domain = boxed(&mut arena, payload);
        let body = variable(&mut arena, 5);
        lambda(&mut arena, domain, body)
    };
    let body = variable(&mut arena, 1);
    let scrutinee = variable(&mut arena, 0);
    let bad = box_eliminate(&mut arena, bad_motive, body, scrutinee);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(
        error,
        CoreError::BoxMotiveCodomainNotAUniverse { .. }
    ));

    let domain = two(&mut arena);
    let body = type_sort(&mut arena, 0);
    let wrong_domain = lambda(&mut arena, domain, body);
    let body = variable(&mut arena, 1);
    let scrutinee = variable(&mut arena, 0);
    let bad = box_eliminate(&mut arena, wrong_domain, body, scrutinee);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));

    let motive = variable(&mut arena, 2);
    let body = variable(&mut arena, 4);
    let scrutinee = variable(&mut arena, 0);
    let bad = box_eliminate(&mut arena, motive, body, scrutinee);
    let error = infer_type(&mut arena, &context, bad, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}

#[test]
fn stuck_unbox_eliminations_compare_componentwise() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let strict_zero = strict_sort(&mut arena, 0);
    let c_binding = {
        let payload = variable(&mut arena, 0);
        let domain = boxed(&mut arena, payload);
        let codomain = type_sort(&mut arena, 0);
        pi(&mut arena, domain, codomain)
    };
    let d_binding = {
        let payload = variable(&mut arena, 1);
        let domain = boxed(&mut arena, payload);
        let codomain = type_sort(&mut arena, 0);
        pi(&mut arena, domain, codomain)
    };
    let g_binding = {
        let domain = variable(&mut arena, 2);
        let codomain = {
            let payload = variable(&mut arena, 3);
            let bound = variable(&mut arena, 0);
            let boxed_a = box_intro(&mut arena, payload, bound);
            let family = variable(&mut arena, 2);
            apply(&mut arena, family, boxed_a)
        };
        pi(&mut arena, domain, codomain)
    };
    let h_binding = {
        let domain = variable(&mut arena, 3);
        let codomain = {
            let payload = variable(&mut arena, 4);
            let bound = variable(&mut arena, 0);
            let boxed_a = box_intro(&mut arena, payload, bound);
            let family = variable(&mut arena, 3);
            apply(&mut arena, family, boxed_a)
        };
        pi(&mut arena, domain, codomain)
    };
    let g_d_binding = {
        let domain = variable(&mut arena, 4);
        let codomain = {
            let payload = variable(&mut arena, 5);
            let bound = variable(&mut arena, 0);
            let boxed_a = box_intro(&mut arena, payload, bound);
            let family = variable(&mut arena, 3);
            apply(&mut arena, family, boxed_a)
        };
        pi(&mut arena, domain, codomain)
    };
    let b_binding = {
        let payload = variable(&mut arena, 5);
        boxed(&mut arena, payload)
    };
    let other_binding = {
        let payload = variable(&mut arena, 6);
        boxed(&mut arena, payload)
    };
    let context = Context::empty()
        .extend(strict_zero)
        .extend(c_binding)
        .extend(d_binding)
        .extend(g_binding)
        .extend(h_binding)
        .extend(g_d_binding)
        .extend(b_binding)
        .extend(other_binding);

    let motive = variable(&mut arena, 6);
    let body = variable(&mut arena, 4);
    let scrutinee = variable(&mut arena, 1);
    let left = box_eliminate(&mut arena, motive, body, scrutinee);
    let motive = variable(&mut arena, 6);
    let body = variable(&mut arena, 4);
    let scrutinee = variable(&mut arena, 1);
    let again = box_eliminate(&mut arena, motive, body, scrutinee);
    let family = variable(&mut arena, 6);
    let argument = variable(&mut arena, 1);
    let shared = apply(&mut arena, family, argument);
    assert!(convertible(&mut arena, &context, left, again, shared, &mut budget).unwrap());

    let motive = variable(&mut arena, 6);
    let body = variable(&mut arena, 3);
    let scrutinee = variable(&mut arena, 1);
    let other_body = box_eliminate(&mut arena, motive, body, scrutinee);
    assert!(!convertible(&mut arena, &context, left, other_body, shared, &mut budget).unwrap());

    let motive = variable(&mut arena, 6);
    let body = variable(&mut arena, 4);
    let scrutinee = variable(&mut arena, 0);
    let other_scrutinee = box_eliminate(&mut arena, motive, body, scrutinee);
    assert!(matches!(
        conv!(&mut arena => &context => left => other_scrutinee => shared => &mut budget),
        Err(CoreError::TypeMismatch { .. })
    ));

    let motive = variable(&mut arena, 5);
    let body = variable(&mut arena, 2);
    let scrutinee = variable(&mut arena, 1);
    let other_motive = box_eliminate(&mut arena, motive, body, scrutinee);
    assert!(matches!(
        conv!(&mut arena => &context => left => other_motive => shared => &mut budget),
        Err(CoreError::TypeMismatch { .. })
    ));
}

#[test]
fn empty_proposition_is_typed_only_at_strict_level_zero() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let context = Context::empty();
    let proposition = empty(&mut arena);
    let inferred = infer_type(&mut arena, &context, proposition, &mut budget).unwrap();
    let strict_zero = strict_sort(&mut arena, 0);
    assert!(arena.structurally_equal(inferred, strict_zero));

    let strict_one = strict_sort(&mut arena, 1);
    let error = check_type(&mut arena, &context, proposition, strict_one, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}

#[test]
fn a_sigma_is_strict_only_when_both_components_are_strict() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let context = Context::empty();
    let cases = [
        (true, true, strict_sort(&mut arena, 0)),
        (false, true, type_sort(&mut arena, 0)),
        (true, false, type_sort(&mut arena, 0)),
        (false, false, type_sort(&mut arena, 0)),
    ];
    for (strict_domain, strict_codomain, expected) in cases {
        let domain = if strict_domain {
            empty(&mut arena)
        } else {
            two(&mut arena)
        };
        let codomain = if strict_codomain {
            empty(&mut arena)
        } else {
            two(&mut arena)
        };
        let pair_type = sigma(&mut arena, domain, codomain);
        let inferred = infer_type(&mut arena, &context, pair_type, &mut budget).unwrap();
        assert!(
            arena.structurally_equal(inferred, expected),
            "domain strict: {strict_domain}, codomain strict: {strict_codomain}"
        );
    }
}
