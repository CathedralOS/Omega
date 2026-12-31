// Unit tests for `Id`, `Refl`, and `IdEliminate` formation, computation on `Refl`, stuck conversion, and motive/endpoint rejections.

use super::{
    apply, default_budget, id, id_eliminate, lambda, pi, refl, strict_sort, symmetry_motive, two,
    two_zero, type_sort, variable,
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
fn identity_forms_at_the_carrier_level_and_refl_introduces() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let a_binding = variable(&mut arena, 0);
    let b_binding = variable(&mut arena, 1);
    let context = Context::empty()
        .extend(type_zero)
        .extend(a_binding)
        .extend(b_binding);

    let carrier = variable(&mut arena, 2);
    let first_endpoint = variable(&mut arena, 1);
    let second_endpoint = variable(&mut arena, 0);
    let identity = id(&mut arena, carrier, first_endpoint, second_endpoint);
    let inferred = infer_type(&mut arena, &context, identity, &mut budget).unwrap();
    let expected = type_sort(&mut arena, 0);
    assert!(arena.structurally_equal(inferred, expected));

    let type_zero = type_sort(&mut arena, 0);
    let other_binding = type_sort(&mut arena, 0);
    let type_context = Context::empty().extend(type_zero).extend(other_binding);
    let type_carrier = type_sort(&mut arena, 0);
    let a_type = variable(&mut arena, 1);
    let b_type = variable(&mut arena, 0);
    let over_types = id(&mut arena, type_carrier, a_type, b_type);
    let inferred = infer_type(&mut arena, &type_context, over_types, &mut budget).unwrap();
    let expected = type_sort(&mut arena, 1);
    assert!(arena.structurally_equal(inferred, expected));

    let carrier = variable(&mut arena, 2);
    let first_endpoint = variable(&mut arena, 1);
    let reflexive = refl(&mut arena, carrier, first_endpoint);
    let inferred = infer_type(&mut arena, &context, reflexive, &mut budget).unwrap();
    let carrier = variable(&mut arena, 2);
    let first_endpoint = variable(&mut arena, 1);
    let expected = id(&mut arena, carrier, first_endpoint, first_endpoint);
    assert!(arena.structurally_equal(inferred, expected));
    check_type(&mut arena, &context, reflexive, expected, &mut budget).unwrap();

    let carrier = variable(&mut arena, 2);
    let first_endpoint = variable(&mut arena, 1);
    let second_endpoint = variable(&mut arena, 0);
    let off_endpoint = id(&mut arena, carrier, first_endpoint, second_endpoint);
    let carrier = variable(&mut arena, 2);
    let first_endpoint = variable(&mut arena, 1);
    let reflexive = refl(&mut arena, carrier, first_endpoint);
    let error = check_type(&mut arena, &context, reflexive, off_endpoint, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));

    let strict_zero = strict_sort(&mut arena, 0);
    let p_binding = variable(&mut arena, 0);
    let strict_context = Context::empty().extend(strict_zero).extend(p_binding);
    let strict_carrier = variable(&mut arena, 1);
    let strict_witness = variable(&mut arena, 0);
    let strict_identity = id(&mut arena, strict_carrier, strict_witness, strict_witness);
    let error = infer_type(&mut arena, &strict_context, strict_identity, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::StrictIdentityDomain { .. }));
    let strict_carrier = variable(&mut arena, 1);
    let strict_witness = variable(&mut arena, 0);
    let strict_refl = refl(&mut arena, strict_carrier, strict_witness);
    let error = infer_type(&mut arena, &strict_context, strict_refl, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::StrictIdentityDomain { .. }));

    let first_endpoint = variable(&mut arena, 1);
    let second_endpoint = variable(&mut arena, 0);
    let not_a_type = id(&mut arena, first_endpoint, second_endpoint, second_endpoint);
    let error = infer_type(&mut arena, &context, not_a_type, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotASort { .. }));

    let strict_zero = strict_sort(&mut arena, 0);
    let type_zero = type_sort(&mut arena, 0);
    let a_binding = variable(&mut arena, 1);
    let p_binding = variable(&mut arena, 2);
    let context = Context::empty()
        .extend(strict_zero)
        .extend(type_zero)
        .extend(a_binding)
        .extend(p_binding);
    let carrier = variable(&mut arena, 2);
    let first_endpoint = variable(&mut arena, 1);
    let strict_witness = variable(&mut arena, 0);
    let bad_endpoint = id(&mut arena, carrier, first_endpoint, strict_witness);
    let error = infer_type(&mut arena, &context, bad_endpoint, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}

#[test]
fn identity_elimination_computes_on_refl_and_respects_the_ceiling() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let x_binding = variable(&mut arena, 0);
    let context = Context::empty().extend(type_zero).extend(x_binding);

    let motive = symmetry_motive(&mut arena, 1, 0);
    let base = {
        let ty = variable(&mut arena, 1);
        let reflexive_endpoint = variable(&mut arena, 0);
        refl(&mut arena, ty, reflexive_endpoint)
    };
    let endpoint = variable(&mut arena, 0);
    let proof = {
        let ty = variable(&mut arena, 1);
        let reflexive_endpoint = variable(&mut arena, 0);
        refl(&mut arena, ty, reflexive_endpoint)
    };
    let elimination = id_eliminate(&mut arena, motive, base, endpoint, proof);

    let ty = variable(&mut arena, 1);
    let reflexive_endpoint = variable(&mut arena, 0);
    let expected = id(&mut arena, ty, reflexive_endpoint, reflexive_endpoint);
    check_type(&mut arena, &context, elimination, expected, &mut budget).unwrap();

    let normalized =
        weak_head_normalize(&mut arena, &Signature::new(), elimination, &mut budget).unwrap();
    assert_eq!(normalized, base);

    let mut empty_budget = Budget::new(0);
    let error = weak_head_normalize(
        &mut arena,
        &Signature::new(),
        elimination,
        &mut empty_budget,
    )
    .unwrap_err();
    assert_eq!(error, CoreError::StepCeiling);

    let result_type = {
        let motive = symmetry_motive(&mut arena, 1, 0);
        let at_fixed_argument = variable(&mut arena, 0);
        let at_fixed = apply(&mut arena, motive, at_fixed_argument);
        let ty = variable(&mut arena, 1);
        let reflexive_endpoint = variable(&mut arena, 0);
        let refl_proof = refl(&mut arena, ty, reflexive_endpoint);
        apply(&mut arena, at_fixed, refl_proof)
    };
    let same_refl = {
        let ty = variable(&mut arena, 1);
        let reflexive_endpoint = variable(&mut arena, 0);
        refl(&mut arena, ty, reflexive_endpoint)
    };
    assert!(
        conv!(&mut arena => &context => elimination => same_refl => result_type => &mut budget)
            .unwrap()
    );
}

#[test]
fn stuck_identity_eliminations_compare_componentwise() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let x_binding = variable(&mut arena, 0);
    let y_binding = variable(&mut arena, 1);
    let p_binding = {
        let ty = variable(&mut arena, 2);
        let start_point = variable(&mut arena, 1);
        let end_point = variable(&mut arena, 0);
        id(&mut arena, ty, start_point, end_point)
    };
    let q_binding = {
        let ty = variable(&mut arena, 3);
        let start_point = variable(&mut arena, 2);
        let end_point = variable(&mut arena, 1);
        id(&mut arena, ty, start_point, end_point)
    };
    let context = Context::empty()
        .extend(type_zero)
        .extend(x_binding)
        .extend(y_binding)
        .extend(p_binding)
        .extend(q_binding);

    let motive = {
        let domain = variable(&mut arena, 4);
        let inner_domain = {
            let ty = variable(&mut arena, 5);
            let start_point = variable(&mut arena, 4);
            let bound = variable(&mut arena, 0);
            id(&mut arena, ty, start_point, bound)
        };
        let body = type_sort(&mut arena, 0);
        let inner = lambda(&mut arena, inner_domain, body);
        lambda(&mut arena, domain, inner)
    };
    let two_base = two(&mut arena);
    let function_base = {
        let domain = two(&mut arena);
        let codomain = two(&mut arena);
        pi(&mut arena, domain, codomain)
    };

    let endpoint = variable(&mut arena, 2);
    let identity_proof = variable(&mut arena, 1);
    let left = id_eliminate(&mut arena, motive, two_base, endpoint, identity_proof);
    let endpoint = variable(&mut arena, 2);
    let identity_proof = variable(&mut arena, 1);
    let left_again = id_eliminate(&mut arena, motive, two_base, endpoint, identity_proof);
    let endpoint = variable(&mut arena, 2);
    let alternate_proof = variable(&mut arena, 0);
    let other_proof = id_eliminate(&mut arena, motive, two_base, endpoint, alternate_proof);
    let endpoint = variable(&mut arena, 2);
    let identity_proof = variable(&mut arena, 1);
    let other_base = id_eliminate(&mut arena, motive, function_base, endpoint, identity_proof);
    let shared_type = type_sort(&mut arena, 0);

    assert!(
        conv!(&mut arena => &context => left => left_again => shared_type => &mut budget).unwrap()
    );
    assert!(
        !conv!(&mut arena => &context => left => other_proof => shared_type => &mut budget)
            .unwrap()
    );
    assert!(
        !conv!(&mut arena => &context => left => other_base => shared_type => &mut budget).unwrap()
    );
}

#[test]
fn identity_elimination_rejects_malformed_motives_and_endpoints() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let strict_zero = strict_sort(&mut arena, 0);
    let type_zero = type_sort(&mut arena, 0);
    let x_binding = variable(&mut arena, 0);
    let y_binding = variable(&mut arena, 1);
    let p_binding = {
        let ty = variable(&mut arena, 2);
        let start_point = variable(&mut arena, 1);
        let end_point = variable(&mut arena, 0);
        id(&mut arena, ty, start_point, end_point)
    };
    let context = Context::empty()
        .extend(strict_zero)
        .extend(type_zero)
        .extend(x_binding)
        .extend(y_binding)
        .extend(p_binding);
    let end_point = variable(&mut arena, 1);
    let identity_proof = variable(&mut arena, 0);

    let strict_motive = {
        let domain = variable(&mut arena, 3);
        let inner_domain = {
            let ty = variable(&mut arena, 4);
            let start_point = variable(&mut arena, 3);
            let bound = variable(&mut arena, 0);
            id(&mut arena, ty, start_point, bound)
        };
        let body = variable(&mut arena, 6);
        let inner = lambda(&mut arena, inner_domain, body);
        lambda(&mut arena, domain, inner)
    };
    let base = {
        let ty = variable(&mut arena, 3);
        let start_point = variable(&mut arena, 2);
        refl(&mut arena, ty, start_point)
    };
    let elimination = id_eliminate(&mut arena, strict_motive, base, end_point, identity_proof);
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(
        error,
        CoreError::StrictIdentityMotiveCodomain { .. }
    ));

    let term_motive = {
        let domain = variable(&mut arena, 3);
        let inner_domain = {
            let ty = variable(&mut arena, 4);
            let start_point = variable(&mut arena, 3);
            let bound = variable(&mut arena, 0);
            id(&mut arena, ty, start_point, bound)
        };
        let body = variable(&mut arena, 1);
        let inner = lambda(&mut arena, inner_domain, body);
        lambda(&mut arena, domain, inner)
    };
    let elimination = id_eliminate(&mut arena, term_motive, base, end_point, identity_proof);
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(
        error,
        CoreError::IdentityMotiveCodomainNotAUniverse { .. }
    ));

    let short_motive = {
        let domain = variable(&mut arena, 3);
        let body = type_sort(&mut arena, 0);
        lambda(&mut arena, domain, body)
    };
    let elimination = id_eliminate(&mut arena, short_motive, base, end_point, identity_proof);
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(
        error,
        CoreError::IdentityMotiveCodomainNotAFunction { .. }
    ));

    let not_a_function = two_zero(&mut arena);
    let elimination = id_eliminate(&mut arena, not_a_function, base, end_point, identity_proof);
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotAFunction { .. }));

    let wrong_domain_motive = {
        let domain = two(&mut arena);
        let inner_domain = {
            let ty = variable(&mut arena, 4);
            let start_point = variable(&mut arena, 3);
            let bound = variable(&mut arena, 0);
            id(&mut arena, ty, start_point, bound)
        };
        let body = type_sort(&mut arena, 0);
        let inner = lambda(&mut arena, inner_domain, body);
        lambda(&mut arena, domain, inner)
    };
    let elimination = id_eliminate(
        &mut arena,
        wrong_domain_motive,
        base,
        end_point,
        identity_proof,
    );
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));

    let wrong_inner_motive = {
        let domain = variable(&mut arena, 3);
        let inner_domain = variable(&mut arena, 4);
        let body = type_sort(&mut arena, 0);
        let inner = lambda(&mut arena, inner_domain, body);
        lambda(&mut arena, domain, inner)
    };
    let elimination = id_eliminate(
        &mut arena,
        wrong_inner_motive,
        base,
        end_point,
        identity_proof,
    );
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));

    let motive = symmetry_motive(&mut arena, 3, 2);
    let start_point = variable(&mut arena, 2);
    let elimination = id_eliminate(&mut arena, motive, base, start_point, identity_proof);
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));

    let motive = symmetry_motive(&mut arena, 3, 2);
    let start_point = variable(&mut arena, 2);
    let elimination = id_eliminate(&mut arena, motive, base, end_point, start_point);
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotAnIdentity { .. }));
}
