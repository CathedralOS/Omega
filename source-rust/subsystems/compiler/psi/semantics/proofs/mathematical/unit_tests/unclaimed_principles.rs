// Negative-control unit tests confirming the kernel rejects equality reflection, K/UIP, and function extensionality.

use super::{apply, default_budget, id, lambda, pi, refl, type_sort, variable};
use crate::{Context, CoreError, TermArena, check_type, convertible};

/// Identity evidence in the context does not make its endpoints
/// convertible: there is no equality reflection.
#[test]
fn identity_evidence_does_not_reflect_into_conversion() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    // A : Type 0, x : A, y : A, p : Id A x y
    let type_zero = type_sort(&mut arena, 0);
    let x_type = variable(&mut arena, 0);
    let y_type = variable(&mut arena, 1);
    let p_type = {
        let carrier = variable(&mut arena, 2);
        let first_endpoint = variable(&mut arena, 1);
        let second_endpoint = variable(&mut arena, 0);
        id(&mut arena, carrier, first_endpoint, second_endpoint)
    };
    let context = Context::empty()
        .extend(type_zero)
        .extend(x_type)
        .extend(y_type)
        .extend(p_type);
    let (carrier, first_endpoint, second_endpoint, identity_proof) = (
        variable(&mut arena, 3),
        variable(&mut arena, 2),
        variable(&mut arena, 1),
        variable(&mut arena, 0),
    );
    let x_to_y = id(&mut arena, carrier, first_endpoint, second_endpoint);
    check_type(&mut arena, &context, identity_proof, x_to_y, &mut budget).unwrap();
    let x_to_x = id(&mut arena, carrier, first_endpoint, first_endpoint);
    let reflexive = refl(&mut arena, carrier, first_endpoint);
    check_type(&mut arena, &context, reflexive, x_to_x, &mut budget).unwrap();

    assert!(
        !convertible(
            &mut arena,
            &context,
            first_endpoint,
            second_endpoint,
            carrier,
            &mut budget
        )
        .unwrap()
    );
    let error = check_type(&mut arena, &context, reflexive, x_to_y, &mut budget).unwrap_err();
    assert!(
        matches!(error, CoreError::TypeMismatch { .. }),
        "a premise p : x = y must not let refl x prove x = y: {error:?}"
    );
}

/// A loop p : x = x is not definitionally refl x (no identity eta), and
/// refl cannot prove p = refl x (no K or UIP for an arbitrary carrier).
#[test]
fn a_loop_is_neither_convertible_nor_provably_equal_to_refl() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    // A : Type 0, x : A, p : Id A x x
    let type_zero = type_sort(&mut arena, 0);
    let x_type = variable(&mut arena, 0);
    let p_type = {
        let carrier = variable(&mut arena, 1);
        let endpoint = variable(&mut arena, 0);
        id(&mut arena, carrier, endpoint, endpoint)
    };
    let context = Context::empty()
        .extend(type_zero)
        .extend(x_type)
        .extend(p_type);
    let (carrier, endpoint, identity_proof) = (
        variable(&mut arena, 2),
        variable(&mut arena, 1),
        variable(&mut arena, 0),
    );
    let loop_type = id(&mut arena, carrier, endpoint, endpoint);
    let base = refl(&mut arena, carrier, endpoint);
    check_type(&mut arena, &context, identity_proof, loop_type, &mut budget).unwrap();

    assert!(
        !convertible(
            &mut arena,
            &context,
            identity_proof,
            base,
            loop_type,
            &mut budget
        )
        .unwrap()
    );
    assert!(
        !convertible(
            &mut arena,
            &context,
            base,
            identity_proof,
            loop_type,
            &mut budget
        )
        .unwrap()
    );

    let base_is_base = id(&mut arena, loop_type, base, base);
    let base_refl = refl(&mut arena, loop_type, base);
    check_type(&mut arena, &context, base_refl, base_is_base, &mut budget).unwrap();

    let p_is_base = id(&mut arena, loop_type, identity_proof, base);
    for witness in [refl(&mut arena, loop_type, identity_proof), base_refl] {
        let error = check_type(&mut arena, &context, witness, p_is_base, &mut budget).unwrap_err();
        assert!(
            matches!(error, CoreError::TypeMismatch { .. }),
            "refl must not prove an arbitrary loop equal to refl: {error:?}"
        );
    }
}

/// Pointwise identity evidence does not make two functions convertible
/// or let refl prove them identical (no function extensionality), while
/// typed eta still identifies a function with its expansion.
#[test]
fn pointwise_evidence_does_not_identify_functions() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    // A : Type 0, B : Type 0, f : A -> B, g : A -> B,
    // h : (x : A) -> Id B (f x) (g x)
    let a_type = type_sort(&mut arena, 0);
    let b_type = type_sort(&mut arena, 0);
    let f_type = {
        let domain = variable(&mut arena, 1);
        let codomain = variable(&mut arena, 1);
        pi(&mut arena, domain, codomain)
    };
    let g_type = {
        let domain = variable(&mut arena, 2);
        let codomain = variable(&mut arena, 2);
        pi(&mut arena, domain, codomain)
    };
    let h_type = {
        let domain = variable(&mut arena, 3);
        let codomain = variable(&mut arena, 3);
        let (first_function, second_function, argument) = (
            variable(&mut arena, 2),
            variable(&mut arena, 1),
            variable(&mut arena, 0),
        );
        let fx = apply(&mut arena, first_function, argument);
        let gx = apply(&mut arena, second_function, argument);
        let pointwise = id(&mut arena, codomain, fx, gx);
        pi(&mut arena, domain, pointwise)
    };
    let context = Context::empty()
        .extend(a_type)
        .extend(b_type)
        .extend(f_type)
        .extend(g_type)
        .extend(h_type);
    let function_type = {
        let domain = variable(&mut arena, 4);
        let codomain = variable(&mut arena, 4);
        pi(&mut arena, domain, codomain)
    };
    let (first_function, second_function) = (variable(&mut arena, 2), variable(&mut arena, 1));

    let expanded = {
        let domain = variable(&mut arena, 4);
        let first_function = variable(&mut arena, 3);
        let argument = variable(&mut arena, 0);
        let body = apply(&mut arena, first_function, argument);
        lambda(&mut arena, domain, body)
    };
    assert!(
        convertible(
            &mut arena,
            &context,
            expanded,
            first_function,
            function_type,
            &mut budget
        )
        .unwrap()
    );
    let eta_identity = id(&mut arena, function_type, expanded, first_function);
    let f_refl = refl(&mut arena, function_type, first_function);
    check_type(&mut arena, &context, f_refl, eta_identity, &mut budget).unwrap();

    assert!(
        !convertible(
            &mut arena,
            &context,
            first_function,
            second_function,
            function_type,
            &mut budget
        )
        .unwrap()
    );
    let f_is_g = id(&mut arena, function_type, first_function, second_function);
    let error = check_type(&mut arena, &context, f_refl, f_is_g, &mut budget).unwrap_err();
    assert!(
        matches!(error, CoreError::TypeMismatch { .. }),
        "pointwise identity must not let refl f prove f = g: {error:?}"
    );
}
