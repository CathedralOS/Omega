use super::*;

#[test]
fn compact_intern_table_deduplicates_across_growth_and_frozen_prefix() {
    let mut arena = TermArena::new();
    let base_var = arena.insert(Term::Variable(0));
    let mut prefix_chain = base_var;
    let mut prefix_handles = Vec::with_capacity(256);
    for declaration_index in 0..256u32 {
        let arg = arena.insert(Term::Constant {
            declaration: declaration_index,
            levels: Vec::new(),
        });
        prefix_chain = arena.insert(Term::Apply {
            function: prefix_chain,
            argument: arg,
        });
        prefix_handles.push((arg, prefix_chain));
    }

    // Re-inserting every prefix node deduplicates identically.
    let mut check_chain = arena.insert(Term::Variable(0));
    for &(arg, expected) in &prefix_handles {
        check_chain = arena.insert(Term::Apply {
            function: check_chain,
            argument: arg,
        });
        assert_eq!(check_chain, expected);
    }

    // Seal into a FrozenTermPrefix and verify delta-over-prefix behavior:
    // prefix hits return the exact prefix handle; local-child terms grow
    // the delta table past multiple resizes and still deduplicate cleanly.
    let sealed = arena.seal_frozen_prefix();
    let mut delta = TermArena::from_frozen_prefix(Arc::clone(&sealed));
    let mut recheck = delta.insert(Term::Variable(0));
    for &(arg, expected) in &prefix_handles {
        recheck = delta.insert(Term::Apply {
            function: recheck,
            argument: arg,
        });
        assert_eq!(recheck, expected);
    }
    assert_eq!(delta.local_terms.len(), 0);

    let local_root = delta.insert(Term::Pi {
        domain: prefix_chain,
        codomain: base_var,
    });
    let mut local_chain = local_root;
    let mut local_handles = Vec::with_capacity(256);
    for declaration_index in 0..256u32 {
        let arg = delta.insert(Term::Constant {
            declaration: 512 + declaration_index,
            levels: Vec::new(),
        });
        local_chain = delta.insert(Term::Apply {
            function: local_chain,
            argument: arg,
        });
        local_handles.push((arg, local_chain));
    }
    let mut recheck_local = delta.insert(Term::Pi {
        domain: prefix_chain,
        codomain: base_var,
    });
    assert_eq!(recheck_local, local_root);
    for &(arg, expected) in &local_handles {
        recheck_local = delta.insert(Term::Apply {
            function: recheck_local,
            argument: arg,
        });
        assert_eq!(recheck_local, expected);
    }

    // Invalid children still flip `all_valid_and_interned` off without panicking.
    let invalid = delta.insert(Term::Fst {
        pair: TermHandle::invalid(),
    });
    assert!(!delta.is_all_valid_and_interned());
    assert_eq!(
        delta.try_node(invalid).map(|node| node.owned(&delta)),
        Some(Term::Fst {
            pair: TermHandle::invalid()
        })
    );
}

#[test]
fn binary_intern_table_distinguishes_all_six_constructors_and_invalid_children() {
    let mut arena = TermArena::new();
    let first_var = arena.insert(Term::Variable(0));
    let second_var = arena.insert(Term::Variable(1));

    let all_six = [
        arena.insert_apply(first_var, second_var),
        arena.insert_pi(first_var, second_var),
        arena.insert_lambda(first_var, second_var),
        arena.insert_refl(first_var, second_var),
        arena.insert_sigma(first_var, second_var),
        arena.insert_pair(first_var, second_var),
    ];
    // Every constructor kind with identical `(a, b)` operands must get a distinct handle.
    for first_kind in 0..all_six.len() {
        for second_kind in (first_kind + 1)..all_six.len() {
            assert_ne!(
                all_six[first_kind], all_six[second_kind],
                "kinds {first_kind} and {second_kind} collided"
            );
        }
    }
    // Re-inserting via `TermArena::insert` returns the exact same handles.
    assert_eq!(
        arena.insert(Term::Apply {
            function: first_var,
            argument: second_var
        }),
        all_six[0]
    );
    assert_eq!(
        arena.insert(Term::Pi {
            domain: first_var,
            codomain: second_var
        }),
        all_six[1]
    );
    assert_eq!(
        arena.insert(Term::Lambda {
            domain: first_var,
            body: second_var
        }),
        all_six[2]
    );
    assert_eq!(
        arena.insert(Term::Refl {
            ty: first_var,
            value: second_var
        }),
        all_six[3]
    );
    assert_eq!(
        arena.insert(Term::Sigma {
            domain: first_var,
            codomain: second_var
        }),
        all_six[4]
    );
    assert_eq!(
        arena.insert(Term::Pair {
            first: first_var,
            second: second_var
        }),
        all_six[5]
    );

    // Sealing and opening a delta arena retains all six without allocating local terms.
    let sealed = arena.seal_frozen_prefix();
    let mut delta = TermArena::from_frozen_prefix(sealed);
    assert_eq!(delta.insert_apply(first_var, second_var), all_six[0]);
    assert_eq!(delta.insert_pi(first_var, second_var), all_six[1]);
    assert_eq!(delta.insert_lambda(first_var, second_var), all_six[2]);
    assert_eq!(delta.insert_refl(first_var, second_var), all_six[3]);
    assert_eq!(delta.insert_sigma(first_var, second_var), all_six[4]);
    assert_eq!(delta.insert_pair(first_var, second_var), all_six[5]);
    assert_eq!(delta.local_terms.len(), 0);

    // Negative twin: invalid binary child disables interning cleanly.
    let invalid = delta.insert_apply(TermHandle::invalid(), second_var);
    assert!(!delta.is_all_valid_and_interned());
    assert_eq!(
        delta.try_node(invalid).map(|node| node.owned(&delta)),
        Some(Term::Apply {
            function: TermHandle::invalid(),
            argument: second_var,
        })
    );
}

#[test]
fn stale_and_out_of_prefix_roots_are_rejected() {
    use crate::{Budget, CoreError, MathematicalProofEvidence, verify_mathematical_proof_evidence};
    let mut base = TermArena::new();
    let expected = base.insert_two();
    let mut delta = TermArena::from_frozen_prefix(base.seal_frozen_prefix());
    let foreign = base.insert_two_zero();
    let stale = TermHandle::from_parts(expected.arena_index(), 2);
    for invalid in [TermHandle::invalid(), stale, foreign] {
        let evidence = MathematicalProofEvidence::closed(Vec::new(), invalid, expected);
        assert_eq!(
            verify_mathematical_proof_evidence(&mut delta, &evidence, &mut Budget::default()),
            Err(CoreError::DummyTerm)
        );
    }
}

#[test]
fn level_columns_survive_freezing_and_reset() {
    let mut base = TermArena::new();
    let successor = Level::Parameter(0).successor().expect("successor");
    let maximum = successor.clone().maximum(Level::Parameter(1));
    let base_sort = Term::Sort(Sort::Type(successor.clone()));
    let local_sort = Term::Sort(Sort::Strict(maximum.clone()));
    let base_constant = Term::Constant {
        declaration: 3,
        levels: vec![successor.clone(), maximum.clone()],
    };
    let local_constant = Term::Constant {
        declaration: 3,
        levels: vec![maximum, successor],
    };
    let type_handle = base.insert(base_sort.clone());
    let first = base.insert(base_constant.clone());
    let prefix = base.into_frozen_prefix();
    let mut delta = TermArena::from_frozen_prefix(prefix.clone());
    let strict_handle = delta.insert(local_sort.clone());
    let second = delta.insert(local_constant.clone());
    let mut sealed = TermArena::from_frozen_prefix(delta.seal_frozen_prefix());
    for (handle, term) in [
        (type_handle, &base_sort),
        (strict_handle, &local_sort),
        (first, &base_constant),
        (second, &local_constant),
    ] {
        assert_eq!(delta.get(handle), *term);
        assert_eq!(sealed.get(handle), *term);
        assert_eq!(sealed.insert(term.clone()), handle);
    }
    delta.reset_to_frozen_prefix(prefix);
    assert!(delta.try_node(second).is_none());
    assert_eq!(delta.get(first), base_constant);
    assert_eq!(delta.insert(local_constant.clone()), strict_handle);
    assert_eq!(delta.get(strict_handle), local_constant);
}

#[test]
fn static_prefix_reset_keeps_medium_buffers_and_forgets_local_leaves() {
    static BASE: std::sync::OnceLock<Arc<FrozenTermPrefix>> = std::sync::OnceLock::new();
    let base = BASE.get_or_init(|| {
        let mut arena = TermArena::new();
        arena.insert_two();
        arena.into_frozen_prefix()
    });
    let mut delta = TermArena::new();
    delta.reset_to_static_frozen_prefix(base);
    let old = delta.insert_two_one();
    let mut chain = old;
    for _ in 0..4096 {
        chain = delta.insert_apply(chain, old);
    }
    let capacity = delta.local_terms.capacity();
    let slots = delta.binary_intern.slots.len();
    delta.clear_local_terms_retain_capacity();
    assert_eq!(delta.local_terms.capacity(), capacity);
    assert_eq!(delta.binary_intern.slots.len(), slots);
    assert!(delta.try_node(old).is_none());
    let zero = delta.insert_two_zero();
    assert_ne!(delta.insert_two_one(), zero);
    assert_eq!(Arc::strong_count(base), 1);
}
