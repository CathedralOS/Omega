// Unit tests verifying that deep lambda, pair, application, projection, case, and binder spines type-check off the call stack.

use super::{apply, default_budget, lambda, pair, pi, sigma, snd, two, two_zero, variable};
use crate::{Context, CoreError, Term, TermArena, TermHandle, check_type, infer_type};

// Deep enough to blow a default OS thread stack if traversal recursed on Rust frames instead of the heap worklist.
const DEEP: usize = 131_072;
const SHALLOW: usize = 4_096;

fn two_telescope(arena: &mut TermArena, n: usize) -> TermHandle {
    let mut tail = two(arena);
    for _ in 0..n {
        let domain = two(arena);
        tail = pi(arena, domain, tail);
    }
    tail
}

#[test]
fn long_lambda_spine_infers_off_the_call_stack() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let context = Context::empty();

    let mut term = two_zero(&mut arena);
    for _ in 0..DEEP {
        let domain = two(&mut arena);
        term = lambda(&mut arena, domain, term);
    }
    let inferred = infer_type(&mut arena, &context, term, &mut budget).unwrap();

    let mut cursor = inferred;
    for _ in 0..DEEP {
        match arena.get(cursor) {
            Term::Pi { domain, codomain } => {
                assert!(matches!(arena.get(domain), Term::Two));
                cursor = codomain;
            }
            other => panic!("expected a Pi link, found {other:?}"),
        }
    }
    assert!(matches!(arena.get(cursor), Term::Two));
}

#[test]
fn long_pair_witness_checks_against_a_sigma_chain() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let context = Context::empty();

    let mut witness = two_zero(&mut arena);
    for _ in 0..SHALLOW {
        let first = two_zero(&mut arena);
        witness = pair(&mut arena, first, witness);
    }
    let mut expected = two(&mut arena);
    for _ in 0..SHALLOW {
        let domain = two(&mut arena);
        expected = sigma(&mut arena, domain, expected);
    }
    check_type(&mut arena, &context, witness, expected, &mut budget).unwrap();

    let inferred = infer_type(&mut arena, &context, witness, &mut budget).unwrap();
    let mut cursor = inferred;
    for _ in 0..SHALLOW {
        match arena.get(cursor) {
            Term::Sigma { domain, codomain } => {
                assert!(matches!(arena.get(domain), Term::Two));
                cursor = codomain;
            }
            other => panic!("expected a Sigma link, found {other:?}"),
        }
    }
    assert!(matches!(arena.get(cursor), Term::Two));
}

#[test]
fn left_nested_pair_witness_checks_on_the_default_stack() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let two = two(&mut arena);
        let zero = two_zero(&mut arena);
        let mut witness = zero;
        let mut expected = two;
        for _ in 0..SHALLOW {
            witness = pair(&mut arena, witness, zero);
            expected = sigma(&mut arena, expected, two);
        }
        check_type(
            &mut arena,
            &Context::empty(),
            witness,
            expected,
            &mut default_budget(),
        )
        .unwrap();
        let inferred = infer_type(
            &mut arena,
            &Context::empty(),
            witness,
            &mut default_budget(),
        )
        .unwrap();
        assert!(arena.structurally_equal(inferred, expected));
        assert!(matches!(
            check_type(
                &mut arena,
                &Context::empty(),
                witness,
                two,
                &mut default_budget(),
            ),
            Err(CoreError::TypeMismatch { expected, .. }) if expected == two
        ));
    })
    .join()
    .expect("both pair components use the default stack");
}

#[test]
fn pair_checking_restores_binders_and_substitutes_only_checked_components() {
    let mut arena = TermArena::new();
    let universe = super::type_sort(&mut arena, 0);
    let a_in_prefix = variable(&mut arena, 0);
    let context = Context::empty().extend(universe).extend(a_in_prefix);
    let two = two(&mut arena);
    let zero = two_zero(&mut arena);
    let bound = variable(&mut arena, 0);
    let identity = lambda(&mut arena, two, bound);
    let identity_type = pi(&mut arena, two, two);
    let ambient_a = variable(&mut arena, 0);
    let a_under_pair = variable(&mut arena, 2);
    let expected = sigma(&mut arena, identity_type, a_under_pair);
    let witness = pair(&mut arena, identity, ambient_a);
    check_type(
        &mut arena,
        &context,
        witness,
        expected,
        &mut default_budget(),
    )
    .unwrap();

    let family = variable(&mut arena, 0);
    let dependent = sigma(&mut arena, universe, family);
    let witness = pair(&mut arena, two, zero);
    check_type(
        &mut arena,
        &Context::empty(),
        witness,
        dependent,
        &mut default_budget(),
    )
    .unwrap();
    let invalid = pair(&mut arena, two, two);
    assert!(matches!(
        check_type(
            &mut arena,
            &Context::empty(),
            invalid,
            dependent,
            &mut default_budget(),
        ),
        Err(CoreError::TypeMismatch { expected, .. }) if expected == two
    ));

    let unbound = variable(&mut arena, 0);
    let expected = sigma(&mut arena, identity_type, two);
    let invalid = pair(&mut arena, identity, unbound);
    assert_eq!(
        check_type(
            &mut arena,
            &Context::empty(),
            invalid,
            expected,
            &mut default_budget(),
        ),
        Err(CoreError::UnboundVariable {
            index: 0,
            context_depth: 0
        })
    );
}

#[test]
fn pair_judgments_refuse_the_first_component_before_visiting_the_second() {
    let mut arena = TermArena::new();
    let dummy = arena.insert(Term::Dummy);
    let unbound = variable(&mut arena, 0);
    let witness = pair(&mut arena, dummy, unbound);
    let two = two(&mut arena);
    let expected = sigma(&mut arena, two, two);
    assert_eq!(
        infer_type(
            &mut arena,
            &Context::empty(),
            witness,
            &mut default_budget()
        ),
        Err(CoreError::DummyTerm)
    );
    assert_eq!(
        check_type(
            &mut arena,
            &Context::empty(),
            witness,
            expected,
            &mut default_budget(),
        ),
        Err(CoreError::DummyTerm)
    );
}

#[test]
fn mixed_constructor_inference_stays_on_the_default_stack() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let two = two(&mut arena);
        let zero = two_zero(&mut arena);
        let mut witness = zero;
        let mut expected = two;
        for _ in 0..SHALLOW {
            let function = lambda(&mut arena, two, witness);
            witness = pair(&mut arena, function, zero);
            let function_type = pi(&mut arena, two, expected);
            expected = sigma(&mut arena, function_type, two);
        }
        let inferred = infer_type(
            &mut arena,
            &Context::empty(),
            witness,
            &mut default_budget(),
        )
        .unwrap();
        assert!(arena.structurally_equal(inferred, expected));
    })
    .join()
    .expect("constructor boundaries use one handle judgment worklist");
}

#[test]
fn mixed_constructor_children_rejoin_their_own_binder_prefix() {
    let mut arena = TermArena::new();
    let two = two(&mut arena);
    let universe = super::type_sort(&mut arena, 0);
    let bound = variable(&mut arena, 0);
    let body = lambda(&mut arena, bound, bound);
    let polymorphic = lambda(&mut arena, universe, body);
    let a_under_x = variable(&mut arena, 1);
    let body_type = pi(&mut arena, bound, a_under_x);
    let polymorphic_type = pi(&mut arena, universe, body_type);
    let expected = sigma(&mut arena, polymorphic_type, two);
    let context = Context::empty().extend(two);
    let witness = pair(&mut arena, polymorphic, bound);
    let inferred = infer_type(&mut arena, &context, witness, &mut default_budget()).unwrap();
    assert!(arena.structurally_equal(inferred, expected));

    let invalid_domain = pi(&mut arena, bound, two);
    let invalid = pair(&mut arena, polymorphic, invalid_domain);
    assert_eq!(
        infer_type(&mut arena, &context, invalid, &mut default_budget()),
        Err(CoreError::NotASort {
            term: bound,
            actual_type: two
        })
    );
    let unbound = variable(&mut arena, 1);
    let invalid = pair(&mut arena, polymorphic, unbound);
    assert_eq!(
        infer_type(&mut arena, &context, invalid, &mut default_budget()),
        Err(CoreError::UnboundVariable {
            index: 1,
            context_depth: 1
        })
    );
}

#[test]
fn mixed_application_and_projection_preserve_order_and_reduction_budget() {
    let mut arena = TermArena::new();
    let two = two(&mut arena);
    let bound = variable(&mut arena, 0);
    let identity = lambda(&mut arena, two, bound);
    let zero = two_zero(&mut arena);
    let one = arena.insert(Term::TwoOne);
    let argument = pair(&mut arena, zero, one);
    let first = arena.insert(Term::Fst { pair: argument });
    let applied = apply(&mut arena, identity, first);
    let mut budget = crate::Budget::new(0);
    assert_eq!(
        infer_type(&mut arena, &Context::empty(), applied, &mut budget),
        Ok(two)
    );
    assert_eq!(
        budget.remaining(),
        0,
        "inference does not evaluate the lambda body"
    );

    let dummy = arena.insert(Term::Dummy);
    let invalid = apply(&mut arena, dummy, bound);
    assert_eq!(
        infer_type(
            &mut arena,
            &Context::empty(),
            invalid,
            &mut default_budget()
        ),
        Err(CoreError::DummyTerm)
    );
}

#[test]
fn dependent_pair_arguments_reenter_inference_on_the_default_stack() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let two = two(&mut arena);
        let zero = two_zero(&mut arena);
        let universe = super::type_sort(&mut arena, 0);
        let family = variable(&mut arena, 0);
        let argument_type = sigma(&mut arena, universe, family);
        let function = lambda(&mut arena, argument_type, zero);
        for (seed, valid) in [(zero, true), (two, false)] {
            let mut term = seed;
            for _ in 0..SHALLOW {
                let argument = pair(&mut arena, two, term);
                term = apply(&mut arena, function, argument);
            }
            let mut budget = crate::Budget::new(0);
            let result = infer_type(&mut arena, &Context::empty(), term, &mut budget);
            if valid {
                let inferred =
                    result.expect("the complete dependent application tree is well typed");
                assert!(arena.structurally_equal(inferred, two));
            } else {
                let CoreError::TypeMismatch { expected, actual } = result.unwrap_err() else {
                    panic!("the wrong inner payload must fail its Two obligation");
                };
                assert_eq!(arena.get(expected), Term::Two);
                assert_eq!(
                    arena.get(actual),
                    Term::Sort(crate::Sort::Type(crate::Level::Constant(0)))
                );
            }
            assert_eq!(budget.remaining(), 0);
        }
    })
    .join()
    .expect("inference and dependent argument checking share the default stack");
}

#[test]
fn nested_case_branches_check_on_the_default_stack_including_the_unselected_branch() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let two = two(&mut arena);
        let zero = two_zero(&mut arena);
        let one = arena.insert(Term::TwoOne);
        let motive = lambda(&mut arena, two, two);
        let expected = apply(&mut arena, motive, zero);
        let mut term = zero;
        for _ in 0..SHALLOW {
            term = arena.insert(Term::CaseTwo {
                motive,
                zero_branch: term,
                one_branch: one,
                scrutinee: zero,
            });
        }
        let inferred =
            infer_type(&mut arena, &Context::empty(), term, &mut default_budget()).unwrap();
        assert!(arena.structurally_equal(inferred, expected));

        let mut invalid = arena.insert(Term::CaseTwo {
            motive,
            zero_branch: zero,
            one_branch: two,
            scrutinee: zero,
        });
        for _ in 0..SHALLOW {
            invalid = arena.insert(Term::CaseTwo {
                motive,
                zero_branch: invalid,
                one_branch: one,
                scrutinee: zero,
            });
        }
        let CoreError::TypeMismatch { expected, actual } = infer_type(
            &mut arena,
            &Context::empty(),
            invalid,
            &mut default_budget(),
        )
        .unwrap_err() else {
            panic!("the unselected branch still owes its motive application");
        };
        let Term::Apply { function, argument } = arena.get(expected) else {
            panic!("branch obligation keeps the original motive application");
        };
        assert_eq!(function, motive);
        assert_eq!(arena.get(argument), Term::TwoOne);
        assert_eq!(
            arena.get(actual),
            Term::Sort(crate::Sort::Type(crate::Level::Constant(0)))
        );
    })
    .join()
    .expect("all case premises use default-stack judgment continuations");
}

#[test]
fn long_application_spine_consumes_arguments_in_order() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let function_type = two_telescope(&mut arena, SHALLOW);
    let context = Context::empty().extend(function_type);
    let mut term = variable(&mut arena, 0);
    for _ in 0..SHALLOW {
        let argument = two_zero(&mut arena);
        term = apply(&mut arena, term, argument);
    }
    let inferred = infer_type(&mut arena, &context, term, &mut budget).unwrap();
    assert!(matches!(arena.get(inferred), Term::Two));

    let mut over_applied = term;
    for _ in 0..2 {
        let argument = two_zero(&mut arena);
        over_applied = apply(&mut arena, over_applied, argument);
    }
    let error = infer_type(&mut arena, &context, over_applied, &mut budget).unwrap_err();
    match error {
        CoreError::NotAFunction {
            function,
            actual_type,
        } => {
            assert_eq!(function, term);
            assert!(matches!(arena.get(actual_type), Term::Two));
        }
        other => panic!("expected NotAFunction, found {other:?}"),
    }
}

#[test]
fn long_snd_chain_projects_off_the_call_stack() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();

    let mut w_type = two(&mut arena);
    for _ in 0..SHALLOW {
        let domain = two(&mut arena);
        w_type = sigma(&mut arena, domain, w_type);
    }
    let context = Context::empty().extend(w_type);
    let mut term = variable(&mut arena, 0);
    for _ in 0..SHALLOW {
        term = snd(&mut arena, term);
    }
    let inferred = infer_type(&mut arena, &context, term, &mut budget).unwrap();
    assert!(matches!(arena.get(inferred), Term::Two));
}

#[test]
fn a_chain_rejects_at_its_end() {
    let mut arena = TermArena::new();
    let mut budget = default_budget();
    let context = Context::empty();

    let out_of_scope = u32::try_from(SHALLOW).unwrap();
    let mut term = variable(&mut arena, out_of_scope);
    for _ in 0..SHALLOW {
        let domain = two(&mut arena);
        term = lambda(&mut arena, domain, term);
    }
    let error = infer_type(&mut arena, &context, term, &mut budget).unwrap_err();
    assert_eq!(
        error,
        CoreError::UnboundVariable {
            index: out_of_scope,
            context_depth: SHALLOW,
        }
    );
}

#[test]
fn deep_binder_domains_form_on_the_default_stack() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let two = two(&mut arena);
        let mut term = two;
        for _ in 0..DEEP {
            term = pi(&mut arena, term, two);
        }
        let inferred = infer_type(&mut arena, &Context::empty(), term, &mut default_budget())
            .expect("the complete left-nested binder tree is a valid relevant type");
        assert_eq!(
            arena.get(inferred),
            Term::Sort(crate::Sort::Type(crate::Level::Constant(0)))
        );
    })
    .join()
    .expect("binder-domain formation uses the default stack");
}

#[test]
fn binder_formation_restores_the_exact_prefix_between_children() {
    let mut arena = TermArena::new();
    let universe = super::type_sort(&mut arena, 0);
    let a = variable(&mut arena, 0);
    let a_under_x = variable(&mut arena, 1);
    let inner = pi(&mut arena, a, a_under_x);
    let term = pi(&mut arena, universe, inner);
    let inferred = infer_type(&mut arena, &Context::empty(), term, &mut default_budget()).unwrap();
    assert_eq!(
        arena.get(inferred),
        Term::Sort(crate::Sort::Type(crate::Level::Constant(1)))
    );
    let proposition = arena.insert(Term::Squash { ty: a });
    let boxed = arena.insert(Term::Box { ty: proposition });
    let inner = pi(&mut arena, boxed, a_under_x);
    let composed = pi(&mut arena, universe, inner);
    let inferred = infer_type(
        &mut arena,
        &Context::empty(),
        composed,
        &mut default_budget(),
    )
    .unwrap();
    assert_eq!(
        arena.get(inferred),
        Term::Sort(crate::Sort::Type(crate::Level::Constant(1)))
    );
    let invalid = pi(&mut arena, a, universe);
    assert_eq!(
        infer_type(
            &mut arena,
            &Context::empty(),
            invalid,
            &mut default_budget()
        ),
        Err(CoreError::UnboundVariable {
            index: 0,
            context_depth: 0
        })
    );
    let two = super::two(&mut arena);
    let invalid_sort = pi(&mut arena, two, a);
    assert!(
        matches!(
            infer_type(
                &mut arena,
                &Context::empty(),
                invalid_sort,
                &mut default_budget()
            ),
            Err(CoreError::NotASort { .. })
        ),
        "a bound value does not become a type"
    );
}

#[test]
fn deep_relevant_and_strict_formations_preserve_layer_refusals() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let two = two(&mut arena);
        let mut term = two;
        for _ in 0..DEEP / 2 {
            let proposition = arena.insert(Term::Squash { ty: term });
            term = arena.insert(Term::Box { ty: proposition });
        }
        let inferred =
            infer_type(&mut arena, &Context::empty(), term, &mut default_budget()).unwrap();
        assert_eq!(
            arena.get(inferred),
            Term::Sort(crate::Sort::Type(crate::Level::Constant(0)))
        );
        let invalid = arena.insert(Term::Box { ty: two });
        let mut nested_invalid = invalid;
        for _ in 0..DEEP / 2 {
            let proposition = arena.insert(Term::Squash { ty: nested_invalid });
            nested_invalid = arena.insert(Term::Box { ty: proposition });
        }
        assert_eq!(
            infer_type(
                &mut arena,
                &Context::empty(),
                nested_invalid,
                &mut default_budget()
            ),
            Err(CoreError::NonStrictBoxDomain { domain: two })
        );
        let empty = arena.insert(Term::Empty);
        let invalid = arena.insert(Term::Squash { ty: empty });
        assert_eq!(
            infer_type(
                &mut arena,
                &Context::empty(),
                invalid,
                &mut default_budget()
            ),
            Err(CoreError::StrictSquashDomain { domain: empty })
        );
    })
    .join()
    .expect("relevant and strict formation uses the default stack");
}
