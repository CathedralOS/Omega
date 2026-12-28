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
    assert_eq!(delta.terms.len(), 0);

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
        delta.try_node(invalid),
        Some(&Term::Fst {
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
    assert_eq!(delta.terms.len(), 0);

    // Negative twin: invalid binary child disables interning cleanly.
    let invalid = delta.insert_apply(TermHandle::invalid(), second_var);
    assert!(!delta.is_all_valid_and_interned());
    assert_eq!(
        delta.try_node(invalid),
        Some(&Term::Apply {
            function: TermHandle::invalid(),
            argument: second_var,
        })
    );
}
