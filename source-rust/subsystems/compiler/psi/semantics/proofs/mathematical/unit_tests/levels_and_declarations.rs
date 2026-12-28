// Unit tests for universe-polymorphic declarations, forward-reference rejection, unfolding, and retained-alias conversion.

use super::{
    constant, default_budget, lambda, pi, polymorphic_identity_declaration, sort_level, type_sort,
    variable,
};
use crate::{
    Budget, Context, CoreError, Declaration, Level, Term, TermArena, check_signature, check_type,
    convertible, infer_type, weak_head_normalize,
};

#[test]
fn a_universe_polymorphic_identity_checks_parametrically() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let context = Context::with_level_arity(1);
    let type_u = sort_level(&mut arena, Level::Parameter(0));
    let bound = variable(&mut arena, 0);
    let inner = lambda(&mut arena, bound, bound);
    let identity = lambda(&mut arena, type_u, inner);
    let codomain_domain = variable(&mut arena, 0);
    let codomain_body = variable(&mut arena, 1);
    let codomain = pi(&mut arena, codomain_domain, codomain_body);
    let expected = pi(&mut arena, type_u, codomain);
    check_type(&mut arena, &context, identity, expected, &mut budget).unwrap();

    let inferred = infer_type(&mut arena, &context, expected, &mut budget).unwrap();
    let claimed_sort = sort_level(&mut arena, Level::Parameter(0).successor().unwrap());
    let wrong_shared = type_sort(&mut arena, 0);
    assert!(matches!(
        convertible(
            &mut arena,
            &context,
            inferred,
            claimed_sort,
            wrong_shared,
            &mut budget,
        ),
        Err(CoreError::TypeMismatch { .. })
    ));
    // Both compared Type(u+1) universes inhabit Type(u+2).
    let relevant = sort_level(
        &mut arena,
        Level::Parameter(0)
            .successor()
            .unwrap()
            .successor()
            .unwrap(),
    );
    assert!(
        convertible(
            &mut arena,
            &context,
            inferred,
            claimed_sort,
            relevant,
            &mut budget
        )
        .unwrap()
    );
}

#[test]
fn check_signature_rejects_self_and_forward_references() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let self_index = constant(&mut arena, 0, Vec::new());
    let self_reference = Declaration::assumption(0, pi(&mut arena, type_zero, self_index));
    let error = check_signature(&mut arena, &[self_reference], &mut budget).unwrap_err();
    assert_eq!(
        error,
        CoreError::UnknownDeclaration {
            declaration: 0,
            signature_len: 0,
        }
    );

    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let type_zero = type_sort(&mut arena, 0);
    let forward_index = constant(&mut arena, 1, Vec::new());
    let forward = Declaration::assumption(0, pi(&mut arena, type_zero, forward_index));
    let type_zero = type_sort(&mut arena, 0);
    let later = Declaration::assumption(0, type_zero);
    let error = check_signature(&mut arena, &[forward, later], &mut budget).unwrap_err();
    assert_eq!(
        error,
        CoreError::UnknownDeclaration {
            declaration: 1,
            signature_len: 0,
        }
    );
}

#[test]
fn a_declaration_whose_statement_is_not_a_type_rejects() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let two_zero = arena.insert(Term::TwoZero);
    let malformed = Declaration::assumption(0, two_zero);
    let error = check_signature(&mut arena, &[malformed], &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotASort { .. }));
}

#[test]
fn a_definition_constant_unfolds_and_an_assumption_stays_neutral() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let type_u = sort_level(&mut arena, Level::Parameter(0));
    let axiom = Declaration::assumption(1, type_u);
    let identity = polymorphic_identity_declaration(&mut arena);
    let signature = check_signature(&mut arena, &[axiom, identity], &mut budget).unwrap();
    let context = Context::with_level_arity(1).with_signature(signature);

    let defined = constant(&mut arena, 1, vec![Level::Parameter(0)]);
    let normalized =
        weak_head_normalize(&mut arena, context.signature(), defined, &mut budget).unwrap();
    let expected_body = {
        let type_u = sort_level(&mut arena, Level::Parameter(0));
        let bound_a = variable(&mut arena, 0);
        let inner_x = variable(&mut arena, 0);
        let inner = lambda(&mut arena, bound_a, inner_x);
        lambda(&mut arena, type_u, inner)
    };
    assert!(arena.structurally_equal(normalized, expected_body));

    let mut empty_budget = Budget::new(0);
    let error = weak_head_normalize(&mut arena, context.signature(), defined, &mut empty_budget)
        .unwrap_err();
    assert_eq!(error, CoreError::StepCeiling);

    let neutral = constant(&mut arena, 0, vec![Level::Parameter(0)]);
    let mut budget = default_budget();
    let normalized =
        weak_head_normalize(&mut arena, context.signature(), neutral, &mut budget).unwrap();
    assert_eq!(normalized, neutral);
}

#[test]
fn stuck_constants_convert_at_semantically_equal_instantiations() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let type_u = sort_level(&mut arena, Level::Parameter(0));
    // One level argument combines the context's two independent levels.
    let axiom = Declaration::assumption(1, type_u);
    let signature = check_signature(&mut arena, &[axiom], &mut budget).unwrap();
    let context = Context::with_level_arity(2).with_signature(signature);
    let first_level = Level::Parameter(0);
    let second_level = Level::Parameter(1);

    let left = constant(
        &mut arena,
        0,
        vec![first_level.clone().maximum(second_level.clone())],
    );
    let right = constant(
        &mut arena,
        0,
        vec![second_level.clone().maximum(first_level.clone())],
    );
    let shared = sort_level(
        &mut arena,
        first_level.clone().maximum(second_level.clone()),
    );
    assert!(
        convertible(&mut arena, &context, left, right, shared, &mut budget).unwrap(),
        "the same assumption at equal levels must convert"
    );

    let other = constant(&mut arena, 0, vec![first_level.clone()]);
    assert!(matches!(
        convertible(&mut arena, &context, left, other, shared, &mut budget),
        Err(CoreError::TypeMismatch { .. })
    ));

    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let type_u = sort_level(&mut arena, Level::Parameter(0));
    let first = Declaration::assumption(1, type_u);
    let type_u = sort_level(&mut arena, Level::Parameter(0));
    let second = Declaration::assumption(1, type_u);
    let signature = check_signature(&mut arena, &[first, second], &mut budget).unwrap();
    let context = Context::with_level_arity(1).with_signature(signature);
    let left = constant(&mut arena, 0, vec![Level::Parameter(0)]);
    let right = constant(&mut arena, 1, vec![Level::Parameter(0)]);
    let shared = sort_level(&mut arena, Level::Parameter(0));
    assert!(!convertible(&mut arena, &context, left, right, shared, &mut budget).unwrap());
}

#[test]
fn retained_carrier_aliases_survive_dependent_type_conversion() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let universe = type_sort(&mut arena, 0);
    let carrier = arena.insert(Term::Two);
    let narrow = Declaration::definition(0, universe, carrier);
    let wide = Declaration::definition(0, universe, carrier);
    let family_type = pi(&mut arena, universe, universe);
    let family = Declaration::assumption(0, family_type);
    let signature = check_signature(&mut arena, &[narrow, wide, family], &mut budget).unwrap();
    let context = Context::empty().with_signature(signature);
    let narrow = constant(&mut arena, 0, vec![]);
    let wide = constant(&mut arena, 1, vec![]);
    let family = constant(&mut arena, 2, vec![]);
    let left = arena.insert(Term::Apply {
        function: family,
        argument: narrow,
    });
    let right = arena.insert(Term::Apply {
        function: family,
        argument: wide,
    });
    let retained = |declaration| declaration < 2;

    assert!(convertible(&mut arena, &context, left, right, universe, &mut budget).unwrap());
    assert!(
        !crate::convertible_retaining(
            &mut arena,
            &context,
            left,
            right,
            universe,
            &mut budget,
            &retained,
        )
        .unwrap()
    );

    let left_function = pi(&mut arena, narrow, carrier);
    let right_function = pi(&mut arena, wide, carrier);
    assert!(
        convertible(
            &mut arena,
            &context,
            left_function,
            right_function,
            universe,
            &mut budget
        )
        .unwrap()
    );
    assert!(
        !crate::convertible_retaining(
            &mut arena,
            &context,
            left_function,
            right_function,
            universe,
            &mut budget,
            &retained,
        )
        .unwrap()
    );

    let bound = variable(&mut arena, 0);
    let identity = lambda(&mut arena, universe, bound);
    let application = arena.insert(Term::Apply {
        function: identity,
        argument: narrow,
    });
    let same_family = arena.insert(Term::Apply {
        function: family,
        argument: application,
    });
    assert!(
        crate::convertible_retaining(
            &mut arena,
            &context,
            left,
            same_family,
            universe,
            &mut budget,
            &retained,
        )
        .unwrap()
    );
}
