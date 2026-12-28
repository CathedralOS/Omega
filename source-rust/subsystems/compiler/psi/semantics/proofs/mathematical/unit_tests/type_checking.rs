// Unit tests for core typing, conversion budgets, dependent pairs, typed eta, and `CaseTwo` elimination.

use super::{
    apply, branching_family, case_two, default_budget, fst, lambda, pair, pi, sigma, snd,
    strict_sort, two, two_one, two_zero, type_sort, universe_motive, variable,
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
fn unbound_variable_rejects() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let type_zero = type_sort(&mut arena, 0);
    let context = Context::empty().extend(type_zero).extend(type_zero);
    let unbound = variable(&mut arena, 3);
    let error = infer_type(&mut arena, &context, unbound, &mut budget).unwrap_err();
    assert_eq!(
        error,
        CoreError::UnboundVariable {
            index: 3,
            context_depth: 2,
        }
    );
}

#[test]
fn conversion_refuses_at_the_step_ceiling() {
    let mut arena = TermArena::new();

    let fake_domain = type_sort(&mut arena, 0);
    let self_argument = variable(&mut arena, 0);
    let self_function = variable(&mut arena, 0);
    let self_apply = apply(&mut arena, self_function, self_argument);
    let delta = lambda(&mut arena, fake_domain, self_apply);
    let omega = apply(&mut arena, delta, delta);

    let mut budget = Budget::new(8);
    let error = weak_head_normalize(&mut arena, &Signature::new(), omega, &mut budget).unwrap_err();
    assert_eq!(error, CoreError::StepCeiling);
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn dependent_pair_type_tracks_component_sorts() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let empty = Context::empty();
    let type_zero = type_sort(&mut arena, 0);

    let body = variable(&mut arena, 0);
    let pair_type = sigma(&mut arena, type_zero, body);
    let inferred = infer_type(&mut arena, &empty, pair_type, &mut budget).unwrap();
    let expected = type_sort(&mut arena, 1);
    assert!(arena.structurally_equal(inferred, expected));

    let strict_zero = strict_sort(&mut arena, 0);
    let context = Context::empty()
        .extend(type_zero)
        .extend(strict_zero)
        .extend(strict_zero);

    let domain = variable(&mut arena, 2);
    let codomain = variable(&mut arena, 1);
    let mixed = sigma(&mut arena, domain, codomain);
    let inferred = infer_type(&mut arena, &context, mixed, &mut budget).unwrap();
    let expected = type_sort(&mut arena, 0);
    assert!(arena.structurally_equal(inferred, expected));

    let strict_domain = variable(&mut arena, 1);
    let strict_codomain = variable(&mut arena, 1);
    let conjunction = sigma(&mut arena, strict_domain, strict_codomain);
    let inferred = infer_type(&mut arena, &context, conjunction, &mut budget).unwrap();
    let expected = strict_sort(&mut arena, 0);
    assert!(arena.structurally_equal(inferred, expected));
}

#[test]
fn pair_eta_converts_a_neutral_with_its_projections() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let a_domain = variable(&mut arena, 0);
    let a_codomain = variable(&mut arena, 1);
    let sigma_type = sigma(&mut arena, a_domain, a_codomain);
    let context = Context::empty().extend(type_zero).extend(sigma_type);

    let shared_domain = variable(&mut arena, 1);
    let shared_codomain = variable(&mut arena, 2);
    let shared_type = sigma(&mut arena, shared_domain, shared_codomain);
    let pair_value = variable(&mut arena, 0);
    let first_projection = fst(&mut arena, pair_value);
    let second_projection = snd(&mut arena, pair_value);
    let reconstructed = pair(&mut arena, first_projection, second_projection);
    assert!(
        conv!(&mut arena => &context => pair_value => reconstructed => shared_type => &mut budget)
            .unwrap()
    );
    assert!(
        conv!(&mut arena => &context => reconstructed => pair_value => shared_type => &mut budget)
            .unwrap()
    );

    let domain_again = variable(&mut arena, 1);
    let codomain_again = variable(&mut arena, 2);
    let sigma_again = sigma(&mut arena, domain_again, codomain_again);
    let context = context.extend(sigma_again);
    let w_other = variable(&mut arena, 0);
    let w_inner = variable(&mut arena, 1);
    let shared_domain = variable(&mut arena, 2);
    let shared_codomain = variable(&mut arena, 3);
    let shared_type = sigma(&mut arena, shared_domain, shared_codomain);
    assert!(
        !conv!(&mut arena => &context => w_inner => w_other => shared_type => &mut budget).unwrap()
    );
}

#[test]
fn projections_and_pairs_reject_ill_typed_uses() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let a_type = variable(&mut arena, 0);
    let context = Context::empty().extend(type_zero).extend(a_type);

    let a_term = variable(&mut arena, 0);
    let bad_projection = fst(&mut arena, a_term);
    let error = infer_type(&mut arena, &context, bad_projection, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotAPair { .. }));

    let a_first = variable(&mut arena, 0);
    let a_second = variable(&mut arena, 0);
    let misplaced = pair(&mut arena, a_first, a_second);
    let a_expected = variable(&mut arena, 1);
    let error = check_type(&mut arena, &context, misplaced, a_expected, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}

#[test]
fn function_eta_never_deletes_an_untyped_wrapper() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let type_zero = type_sort(&mut arena, 0);
    let domain_in_prefix = variable(&mut arena, 0);
    let codomain_in_prefix = variable(&mut arena, 1);
    let function_type = pi(&mut arena, domain_in_prefix, codomain_in_prefix);
    let context = Context::empty().extend(type_zero).extend(function_type);

    let lambda_domain = variable(&mut arena, 1);
    let f_under = variable(&mut arena, 1);
    let bound = variable(&mut arena, 0);
    let body = apply(&mut arena, f_under, bound);
    let wrapped = lambda(&mut arena, lambda_domain, body);
    let function_value = variable(&mut arena, 0);
    let neutral_type = variable(&mut arena, 1);
    assert!(matches!(
        convertible(
            &mut arena,
            &context,
            wrapped,
            function_value,
            neutral_type,
            &mut budget
        ),
        Err(CoreError::TypeMismatch { .. })
    ));

    assert!(matches!(
        convertible(
            &mut arena,
            &context,
            function_value,
            wrapped,
            neutral_type,
            &mut budget
        ),
        Err(CoreError::TypeMismatch { .. })
    ));
}

#[test]
fn dependent_two_elimination_checks_at_branch_specific_types() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let two_type = two(&mut arena);
    let context = Context::empty().extend(two_type);
    let family = branching_family(&mut arena);
    let function_body = two_zero(&mut arena);
    let function_domain = two(&mut arena);
    let function_witness = lambda(&mut arena, function_domain, function_body);
    let one_witness = two_zero(&mut arena);
    let scrutinee = variable(&mut arena, 0);
    let elimination = case_two(&mut arena, family, function_witness, one_witness, scrutinee);

    let expected = apply(&mut arena, family, scrutinee);
    check_type(&mut arena, &context, elimination, expected, &mut budget).unwrap();

    let wrong_zero = two_zero(&mut arena);
    let wrong_one_domain = two(&mut arena);
    let wrong_one_body = two_zero(&mut arena);
    let wrong_one = lambda(&mut arena, wrong_one_domain, wrong_one_body);
    let swapped = case_two(&mut arena, family, wrong_zero, one_witness, scrutinee);
    let error = infer_type(&mut arena, &context, swapped, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
    let swapped = case_two(&mut arena, family, function_witness, wrong_one, scrutinee);
    let error = infer_type(&mut arena, &context, swapped, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}

#[test]
fn case_two_computes_on_each_constructor_and_stays_stuck_on_neutrals() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let two_type = two(&mut arena);
    let context = Context::empty().extend(two_type).extend(two_type);
    let family = branching_family(&mut arena);
    let function_body = two_zero(&mut arena);
    let function_domain = two(&mut arena);
    let function_witness = lambda(&mut arena, function_domain, function_body);
    let one_witness = two_zero(&mut arena);

    let zero = two_zero(&mut arena);
    let on_zero = case_two(&mut arena, family, function_witness, one_witness, zero);
    let normalized =
        weak_head_normalize(&mut arena, &Signature::new(), on_zero, &mut budget).unwrap();
    assert_eq!(normalized, function_witness);
    let one = two_one(&mut arena);
    let on_one = case_two(&mut arena, family, function_witness, one_witness, one);
    let normalized =
        weak_head_normalize(&mut arena, &Signature::new(), on_one, &mut budget).unwrap();
    assert_eq!(normalized, one_witness);

    let result_type = infer_type(&mut arena, &context, on_zero, &mut budget).unwrap();
    let normalized_type =
        weak_head_normalize(&mut arena, &Signature::new(), result_type, &mut budget).unwrap();
    let function_domain = two(&mut arena);
    let function_codomain = two(&mut arena);
    let expected_type = pi(&mut arena, function_domain, function_codomain);
    assert!(arena.structurally_equal(normalized_type, expected_type));
    let result_type = infer_type(&mut arena, &context, on_one, &mut budget).unwrap();
    let normalized_type =
        weak_head_normalize(&mut arena, &Signature::new(), result_type, &mut budget).unwrap();
    let expected_type = two(&mut arena);
    assert!(arena.structurally_equal(normalized_type, expected_type));

    let first_scrutinee = variable(&mut arena, 1);
    let stuck = case_two(
        &mut arena,
        family,
        function_witness,
        one_witness,
        first_scrutinee,
    );
    let normalized =
        weak_head_normalize(&mut arena, &Signature::new(), stuck, &mut budget).unwrap();
    assert_eq!(normalized, stuck);

    let constant_domain = two(&mut arena);
    let constant_body = two(&mut arena);
    let constant = lambda(&mut arena, constant_domain, constant_body);
    let first_scrutinee = variable(&mut arena, 1);
    let second_scrutinee = variable(&mut arena, 0);
    let left = case_two(&mut arena, constant, zero, one, first_scrutinee);
    let left_again = case_two(&mut arena, constant, zero, one, first_scrutinee);
    let right = case_two(&mut arena, constant, zero, one, second_scrutinee);
    assert!(
        conv!(&mut arena => &context => left => left_again => two_type => &mut budget).unwrap()
    );
    assert!(!convertible(&mut arena, &context, left, right, two_type, &mut budget).unwrap());

    let mut empty_budget = Budget::new(0);
    let error =
        weak_head_normalize(&mut arena, &Signature::new(), on_zero, &mut empty_budget).unwrap_err();
    assert_eq!(error, CoreError::StepCeiling);
}

#[test]
fn case_two_rejects_motive_and_scrutinee_violations() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let strict_zero = strict_sort(&mut arena, 0);
    let type_zero = type_sort(&mut arena, 0);
    let a_type = variable(&mut arena, 1);
    let two_type = two(&mut arena);
    let context = Context::empty()
        .extend(strict_zero)
        .extend(type_zero)
        .extend(a_type)
        .extend(two_type);
    let scrutinee = variable(&mut arena, 0);
    let branch_value = variable(&mut arena, 1);

    let strict_body = variable(&mut arena, 4);
    let strict_motive_domain = two(&mut arena);
    let strict_motive = lambda(&mut arena, strict_motive_domain, strict_body);
    let elimination = case_two(
        &mut arena,
        strict_motive,
        branch_value,
        branch_value,
        scrutinee,
    );
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::StrictCaseMotiveCodomain { .. }));

    let term_body = variable(&mut arena, 2);
    let term_motive_domain = two(&mut arena);
    let term_motive = lambda(&mut arena, term_motive_domain, term_body);
    let elimination = case_two(
        &mut arena,
        term_motive,
        branch_value,
        branch_value,
        scrutinee,
    );
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(
        error,
        CoreError::CaseMotiveCodomainNotAUniverse { .. }
    ));

    let wrong_domain = variable(&mut arena, 2);
    let wrong_body = type_sort(&mut arena, 0);
    let wrong_motive = lambda(&mut arena, wrong_domain, wrong_body);
    let elimination = case_two(
        &mut arena,
        wrong_motive,
        branch_value,
        branch_value,
        scrutinee,
    );
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));

    let not_a_function = two_zero(&mut arena);
    let elimination = case_two(
        &mut arena,
        not_a_function,
        branch_value,
        branch_value,
        scrutinee,
    );
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::NotAFunction { .. }));

    let motive = universe_motive(&mut arena);
    let branch_type = type_sort(&mut arena, 0);
    let elimination = case_two(&mut arena, motive, branch_type, branch_type, branch_value);
    let error = infer_type(&mut arena, &context, elimination, &mut budget).unwrap_err();
    assert!(matches!(error, CoreError::TypeMismatch { .. }));
}
