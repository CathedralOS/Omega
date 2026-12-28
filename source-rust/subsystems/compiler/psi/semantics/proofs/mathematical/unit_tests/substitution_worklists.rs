// Unit tests for arena binding summaries, worklist shifting and substitution, universe instantiation, and DAG cache isolation.

use super::{default_budget, pi, two, type_sort, variable};
use crate::substitution::{instantiate_levels, shift, substitute};
use crate::{Context, Level, Sort, Term, TermArena, TermHandle, check_type};

#[test]
fn binding_summaries_authenticate_handles_and_preserve_open_scopes() {
    let mut arena = TermArena::new();
    let two = two(&mut arena);
    let zero = variable(&mut arena, 0);
    let one = variable(&mut arena, 1);
    let closed = arena.insert(Term::Lambda {
        domain: two,
        body: zero,
    });
    let open = arena.insert(Term::Lambda {
        domain: two,
        body: one,
    });
    assert_eq!(arena.required_bindings(zero), Some(1));
    assert_eq!(arena.required_bindings(closed), Some(0));
    assert_eq!(arena.required_bindings(open), Some(1));
    assert_eq!(shift(&mut arena, open, 1, 3), open);
    let shifted = shift(&mut arena, open, 0, 1);
    let Term::Lambda { body, .. } = arena.get(shifted) else {
        panic!("lambda")
    };
    assert_eq!(arena.get(body), Term::Variable(2));

    let stale = TermHandle::from_parts(closed.arena_index(), closed.generation() + 1);
    assert_eq!(arena.required_bindings(stale), None);
    let invalid = arena.insert(Term::Lambda {
        domain: two,
        body: stale,
    });
    assert_eq!(arena.required_bindings(invalid), None);
    let future = TermHandle::from_arena_index(u32::try_from(arena.len() + 1).unwrap());
    let cycle = arena.insert(Term::Pair {
        first: future,
        second: two,
    });
    assert_eq!(cycle, future);
    assert_eq!(arena.required_bindings(cycle), None);
    assert_eq!(
        arena.required_bindings(TermHandle::from_arena_index(u32::MAX)),
        None
    );

    let maximum = variable(&mut arena, u32::MAX);
    assert_eq!(arena.required_bindings(maximum), None);
    let lowered = substitute(&mut arena, maximum, two);
    assert_eq!(arena.get(lowered), Term::Variable(u32::MAX - 1));

    let universe = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
    assert_eq!(arena.required_bindings(universe), Some(0));
    assert_eq!(instantiate_levels(&mut arena, universe, &[]), Err(0));
    let instance = instantiate_levels(&mut arena, universe, &[Level::Constant(2)]).unwrap();
    assert_eq!(
        arena.get(instance),
        Term::Sort(Sort::Type(Level::Constant(2)))
    );
}

#[test]
fn binding_summaries_are_not_stored_or_part_of_arena_equality() {
    let mut arena = TermArena::new();
    let two = two(&mut arena);
    let zero = variable(&mut arena, 0);
    let closed = arena.insert(Term::Lambda {
        domain: two,
        body: zero,
    });
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&arena, limits).unwrap();
    let mut restored: TermArena = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(arena, restored);
    assert_eq!(restored.required_bindings(closed), None);
    assert!(arena.contains_free_variable(zero, 0));
    assert!(!arena.contains_free_variable(closed, 0));
    assert!(restored.contains_free_variable(zero, 0));
    assert!(!restored.contains_free_variable(closed, 0));
    let before = crate::substitution::remapped_nodes();
    assert_eq!(shift(&mut restored, closed, 0, 1), closed);
    assert!(crate::substitution::remapped_nodes() > before);
    assert_eq!(record_storage::encode(&restored, limits).unwrap(), bytes);
}

#[test]
fn deep_closed_telescope_remapping_stays_on_default_stack() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let domain = two(&mut arena);
        let mut term = domain;
        for _ in 0..131_072 {
            term = pi(&mut arena, domain, term);
        }
        let expected = type_sort(&mut arena, 0);
        check_type(
            &mut arena,
            &Context::empty(),
            term,
            expected,
            &mut default_budget(),
        )
        .expect("closed telescope is a valid type before remapping");
        let before = crate::substitution::remapped_nodes();
        assert_eq!(shift(&mut arena, term, 0, 1), term);
        assert_eq!(substitute(&mut arena, term, domain), term);
        assert_eq!(
            crate::substitution::remapped_nodes(),
            before,
            "closed syntax needs no variable-remapping traversal"
        );
        assert_eq!(instantiate_levels(&mut arena, term, &[]), Ok(term));
    })
    .join()
    .expect("term remapping uses a default-stack handle worklist");
}

#[test]
fn shared_variables_keep_their_exact_binder_scope() {
    let mut arena = TermArena::new();
    let zero = variable(&mut arena, 0);
    let two = two(&mut arena);
    let lambda = arena.insert(Term::Lambda {
        domain: two,
        body: zero,
    });
    let term = arena.insert(Term::Pair {
        first: zero,
        second: lambda,
    });
    let shifted = shift(&mut arena, term, 0, 1);
    let Term::Pair { first, second } = arena.get(shifted) else {
        panic!("pair")
    };
    assert!(matches!(arena.get(first), Term::Variable(1)));
    assert_eq!(
        second, lambda,
        "bound zero is unchanged despite sharing its handle with the free zero"
    );
    let replacement = variable(&mut arena, 4);
    let substituted = substitute(&mut arena, term, replacement);
    let Term::Pair { first, second } = arena.get(substituted) else {
        panic!("pair")
    };
    assert_eq!(first, replacement);
    assert_eq!(second, lambda);
    let free_under_binder = variable(&mut arena, 1);
    let body = arena.insert(Term::Lambda {
        domain: two,
        body: free_under_binder,
    });
    let result = substitute(&mut arena, body, replacement);
    let Term::Lambda { body, .. } = arena.get(result) else {
        panic!("lambda")
    };
    assert!(
        matches!(arena.get(body), Term::Variable(5)),
        "argument stays free under the new binder"
    );
    let higher = variable(&mut arena, 2);
    let decremented = substitute(&mut arena, higher, replacement);
    assert!(matches!(arena.get(decremented), Term::Variable(1)));
}

#[test]
fn repeated_subterms_are_remapped_once_per_scope_and_query() {
    std::thread::spawn(|| {
        let mut arena = TermArena::new();
        let leaf = variable(&mut arena, 0);
        let mut term = leaf;
        for _ in 0..131_072 {
            term = arena.insert(Term::Pair {
                first: term,
                second: term,
            });
        }
        let before = arena.len();
        let mut result = shift(&mut arena, term, 0, 1);
        assert_eq!(
            arena.len() - before,
            131_073,
            "one remapped node per shared input, not one per path"
        );
        for _ in 0..131_072 {
            let Term::Pair { first, second } = arena.get(result) else {
                panic!("pair")
            };
            assert_eq!(first, second);
            result = first;
        }
        assert!(matches!(arena.get(result), Term::Variable(1)));
        let result = substitute(&mut arena, leaf, result);
        assert!(
            matches!(arena.get(result), Term::Variable(1)),
            "query-local mappings cannot reuse another operation's result"
        );
    })
    .join()
    .expect("shared term remapping");
}

#[test]
fn universe_instantiation_preserves_scope_and_refuses_missing_parameters() {
    let mut arena = TermArena::new();
    let level = Level::Maximum(
        Box::new(Level::Parameter(0)),
        Box::new(Level::Successor(Box::new(Level::Parameter(1)))),
    );
    let sort = arena.insert(Term::Sort(Sort::Type(level.clone())));
    let constant = arena.insert(Term::Constant {
        declaration: 17,
        levels: vec![level],
    });
    let term = arena.insert(Term::Pi {
        domain: sort,
        codomain: constant,
    });
    assert_eq!(
        instantiate_levels(&mut arena, term, &[Level::Constant(2)]),
        Err(1)
    );
    let result =
        instantiate_levels(&mut arena, term, &[Level::Constant(2), Level::Constant(4)]).unwrap();
    let Term::Pi { domain, codomain } = arena.get(result) else {
        panic!("pi")
    };
    let expected = Level::Maximum(
        Box::new(Level::Constant(2)),
        Box::new(Level::Successor(Box::new(Level::Constant(4)))),
    );
    assert_eq!(arena.get(domain), Term::Sort(Sort::Type(expected.clone())));
    assert_eq!(
        arena.get(codomain),
        Term::Constant {
            declaration: 17,
            levels: vec![expected]
        }
    );
}

#[test]
fn simultaneous_instantiate_matches_iterated_shift_and_substitute() {
    use crate::substitution::instantiate;

    let mut arena = TermArena::new();
    let two = two(&mut arena);
    let v0 = variable(&mut arena, 0);
    let v1 = variable(&mut arena, 1);
    let v2 = variable(&mut arena, 2);
    let v3 = variable(&mut arena, 3);
    let v4 = variable(&mut arena, 4);

    // Body has bound var 0, outer args at 1..=3 under lambda, and extra free var 4.
    let inner_a = arena.insert(Term::Pair {
        first: v0,
        second: v1,
    });
    let inner_b = arena.insert(Term::Pair {
        first: v2,
        second: v3,
    });
    let inner_c = arena.insert(Term::Pair {
        first: inner_a,
        second: v4,
    });
    let inner_body = arena.insert(Term::Pair {
        first: inner_c,
        second: inner_b,
    });
    let body_under_lambda = arena.insert(Term::Lambda {
        domain: two,
        body: inner_body,
    });
    // Share the same pair both at scope 0 and under a binder (scope 1).
    let root = arena.insert(Term::Pair {
        first: inner_b,
        second: body_under_lambda,
    });

    assert_eq!(instantiate(&mut arena, root, &[]), root);

    let v5 = variable(&mut arena, 5);
    let arg0 = arena.insert(Term::Pair {
        first: v5,
        second: two,
    });
    let arg1 = variable(&mut arena, 2);
    let arg2_body = variable(&mut arena, 1);
    let arg2 = arena.insert(Term::Lambda {
        domain: two,
        body: arg2_body,
    });

    let arguments = [arg0, arg1, arg2];
    let simultaneous = instantiate(&mut arena, root, &arguments);

    let mut iterated = root;
    for (outer, &argument) in arguments.iter().enumerate().rev() {
        let lifted = shift(&mut arena, argument, 0, outer as u32);
        iterated = substitute(&mut arena, iterated, lifted);
    }
    assert_eq!(simultaneous, iterated);
}

#[test]
fn open_argument_substitution_across_multiple_depths_reuses_and_preserves_scope() {
    let mut arena = TermArena::new();
    let two = two(&mut arena);
    let v0 = variable(&mut arena, 0);
    let v1 = variable(&mut arena, 1);
    let v2 = variable(&mut arena, 2);

    // Build a shared node referenced at depth 1 and depth 2 inside the same term.
    let shared = arena.insert(Term::Pair {
        first: v1,
        second: v2,
    });
    let lam2_body = arena.insert(Term::Pair {
        first: shared,
        second: v2,
    });
    let lam2 = arena.insert(Term::Lambda {
        domain: two,
        body: lam2_body,
    });
    let lam1_body = arena.insert(Term::Pair {
        first: shared,
        second: lam2,
    });
    let lam1 = arena.insert(Term::Lambda {
        domain: two,
        body: lam1_body,
    });
    let root = arena.insert(Term::Pair {
        first: v0,
        second: lam1,
    });

    let v7 = variable(&mut arena, 7);
    let open_argument = arena.insert(Term::Pair {
        first: v7,
        second: two,
    });
    let substituted = substitute(&mut arena, root, open_argument);

    let Term::Pair { first, second } = arena.get(substituted) else {
        panic!("root pair");
    };
    assert_eq!(first, open_argument);
    let Term::Lambda { body: body1, .. } = arena.get(second) else {
        panic!("lam1");
    };
    let Term::Pair {
        first: depth1_pair,
        second: lam2_out,
    } = arena.get(body1)
    else {
        panic!("body1 pair");
    };
    let expected_arg_d1 = shift(&mut arena, open_argument, 0, 1);
    let expected_arg_d2 = shift(&mut arena, open_argument, 0, 2);
    assert_eq!(
        arena.get(depth1_pair),
        Term::Pair {
            first: expected_arg_d1,
            second: v1,
        }
    );
    let Term::Lambda { body: body2, .. } = arena.get(lam2_out) else {
        panic!("lam2");
    };
    let Term::Pair {
        first: depth2_pair,
        second: depth2_v2,
    } = arena.get(body2)
    else {
        panic!("body2 pair");
    };
    assert_eq!(depth2_v2, expected_arg_d2);
    assert_eq!(
        arena.get(depth2_pair),
        Term::Pair {
            first: v1,
            second: expected_arg_d2,
        }
    );
}

#[test]
fn mark3_dag_substitution_and_summaries_benchmark() {
    let mut arena = TermArena::new();
    let two_term = two(&mut arena);
    let zero_term = arena.insert(Term::TwoZero);
    // Seed a realistic 20,000-node background environment so arena_index is large.
    let mut filler = zero_term;
    for index in 0..20_000u32 {
        let leaf = arena.insert(Term::Variable(index % 16));
        filler = arena.insert(Term::Pair {
            first: filler,
            second: leaf,
        });
    }
    let _ = filler;

    // Build a shared multi-scope DAG (height 12 = 4096 paths, ~26 interior nodes)
    // embedded under 3 binder depths so the same DAG nodes are visited at scopes 0..3.
    let v0 = variable(&mut arena, 0);
    let v1 = variable(&mut arena, 1);
    let v2 = variable(&mut arena, 2);
    let v3 = variable(&mut arena, 3);
    let mut shared = arena.insert(Term::Pair {
        first: v0,
        second: v1,
    });
    shared = arena.insert(Term::Pair {
        first: shared,
        second: v2,
    });
    shared = arena.insert(Term::Pair {
        first: shared,
        second: v3,
    });
    for _ in 0..12 {
        shared = arena.insert(Term::Pair {
            first: shared,
            second: shared,
        });
    }
    let lam2 = arena.insert(Term::Lambda {
        domain: two_term,
        body: shared,
    });
    let lam1_body = arena.insert(Term::Pair {
        first: shared,
        second: lam2,
    });
    let lam1 = arena.insert(Term::Lambda {
        domain: two_term,
        body: lam1_body,
    });
    let root = arena.insert(Term::Pair {
        first: shared,
        second: lam1,
    });
    let open_argument = arena.insert(Term::Pair {
        first: v0,
        second: two_term,
    });

    // Warm up once.
    let _ = substitute(&mut arena, root, open_argument);

    let iterations = 4_000usize;
    let start_subst = std::time::Instant::now();
    let mut last_subst = root;
    for _ in 0..iterations {
        last_subst = substitute(&mut arena, root, open_argument);
    }
    let subst_us = start_subst.elapsed().as_micros();

    let start_closure = std::time::Instant::now();
    let mut last_has_constants = true;
    for _ in 0..iterations {
        last_has_constants = arena.has_constants(root) != Some(false);
    }
    let closure_us = start_closure.elapsed().as_micros();

    let start_levels = std::time::Instant::now();
    let mut last_levels = root;
    for _ in 0..iterations {
        last_levels = instantiate_levels(&mut arena, root, &[Level::Constant(1)]).unwrap();
    }
    let levels_us = start_levels.elapsed().as_micros();

    assert_ne!(last_subst, root);
    assert!(!last_has_constants);
    assert_eq!(last_levels, root);
    eprintln!(
        "MARK3_SUBST_BENCH iterations={iterations} subst_us={subst_us} has_const_us={closure_us} levels_us={levels_us}"
    );
}

#[test]
fn constant_summary_tracks_constants_and_skips_constant_free_subtrees() {
    let mut arena = TermArena::new();
    let two_term = two(&mut arena);
    let v0 = variable(&mut arena, 0);
    let constant_free = arena.insert(Term::Lambda {
        domain: two_term,
        body: v0,
    });
    assert_eq!(arena.has_constants(constant_free), Some(false));
    assert_eq!(arena.has_level_params(constant_free), Some(false));

    let declaration_zero = arena.insert(Term::Constant {
        declaration: 0,
        levels: Vec::new(),
    });
    assert_eq!(arena.has_constants(declaration_zero), Some(true));
    let mixed = arena.insert(Term::Pair {
        first: constant_free,
        second: declaration_zero,
    });
    assert_eq!(arena.has_constants(mixed), Some(true));
    let signature =
        crate::Signature::from_declarations(vec![crate::Declaration::assumption(0, two_term)]);
    let closure = crate::assumption_closure(&arena, &signature, &[0]);
    assert_eq!(closure, vec![0]);
    let empty_closure = crate::judgment_assumption_closure(&arena, &signature, &[constant_free]);
    assert!(empty_closure.is_empty());
    let non_empty_closure = crate::judgment_assumption_closure(&arena, &signature, &[mixed]);
    assert_eq!(non_empty_closure, vec![0]);
}

#[test]
fn dirty_dag_table_grows_past_initial_capacity_and_isolates_queries() {
    let mut arena = TermArena::new();
    let two_term = two(&mut arena);
    let v0 = variable(&mut arena, 0);
    let zero_term = arena.insert(Term::TwoZero);
    let one_term = arena.insert(Term::TwoOne);

    // Build 1,500 distinct interior nodes referencing v0 so DirtyDagCache must
    // grow past INITIAL_DAG_CACHE_SLOTS (1024) with zero hard cap.
    let mut chain = v0;
    for index in 0..1_500u32 {
        let tag = if index % 2 == 0 { zero_term } else { one_term };
        chain = arena.insert(Term::Pair {
            first: chain,
            second: tag,
        });
    }
    let first_result = substitute(&mut arena, chain, zero_term);
    let second_result = substitute(&mut arena, chain, one_term);
    let third_result = substitute(&mut arena, chain, two_term);
    assert_ne!(first_result, second_result);
    assert_ne!(second_result, third_result);

    // Walk down to the leaf of each result to verify dirty-reset isolation.
    let mut cursor_first = first_result;
    let mut cursor_second = second_result;
    let mut cursor_third = third_result;
    for _ in 0..1_500 {
        let Term::Pair { first, .. } = arena.get(cursor_first) else {
            panic!("pair expected in first_result");
        };
        cursor_first = first;
        let Term::Pair { first, .. } = arena.get(cursor_second) else {
            panic!("pair expected in second_result");
        };
        cursor_second = first;
        let Term::Pair { first, .. } = arena.get(cursor_third) else {
            panic!("pair expected in third_result");
        };
        cursor_third = first;
    }
    assert_eq!(cursor_first, zero_term);
    assert_eq!(cursor_second, one_term);
    assert_eq!(cursor_third, two_term);
}

#[test]
fn substitution_reuses_exact_prefix_only_at_the_same_scope() {
    let mut arena = TermArena::new();
    let bound = variable(&mut arena, 0);
    let outer = variable(&mut arena, 1);
    let argument = arena.insert_two_zero();
    let mut prefix = arena.insert_pair(bound, outer);
    for _ in 0..32 {
        prefix = arena.insert_apply(prefix, prefix);
    }
    let mapped = substitute(&mut arena, prefix, argument);
    let before = crate::substitution::remapped_nodes();
    assert_eq!(
        crate::substitution::instantiate(&mut arena, prefix, &[argument]),
        mapped
    );
    assert_eq!(crate::substitution::remapped_nodes(), before);

    let extended = arena.insert_apply(prefix, argument);
    let result = substitute(&mut arena, extended, argument);
    assert_eq!(result, arena.insert_apply(mapped, argument));
    assert_eq!(crate::substitution::remapped_nodes() - before, 1);

    let nested = arena.insert_lambda(argument, extended);
    let result = substitute(&mut arena, nested, argument);
    let mut expected = arena.insert_pair(bound, argument);
    for _ in 0..32 {
        expected = arena.insert_apply(expected, expected);
    }
    let expected_body = arena.insert_apply(expected, argument);
    assert_eq!(result, arena.insert_lambda(argument, expected_body));
}

#[test]
fn substitution_prefix_expires_before_arena_handles_are_reused() {
    let mut arena = TermArena::new();
    let bound = variable(&mut arena, 0);
    let argument = arena.insert_two_zero();
    let body = arena.insert_pair(bound, argument);
    let previous = substitute(&mut arena, body, argument);
    arena.reset_empty();
    assert_eq!(variable(&mut arena, 0), bound);
    assert_eq!(arena.insert_two_one(), argument);
    assert_eq!(arena.insert_apply(bound, argument), body);
    assert_eq!(arena.insert_two(), previous);
    let result = substitute(&mut arena, body, argument);
    assert_eq!(result, arena.insert_apply(argument, argument));
    assert_ne!(result, previous);
}
