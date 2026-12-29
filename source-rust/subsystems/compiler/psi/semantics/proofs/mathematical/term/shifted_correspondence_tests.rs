// Unit tests verifying shifted structural correspondence, binder-cycle rejection, and `FlatSmallSet` inline-to-spilled transitions.

use super::{Term, TermArena};

#[test]
fn shifted_comparison_matches_capture_avoiding_shift_on_shared_scopes() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::Variable(0));
    let one = arena.insert(Term::Variable(1));
    let relation = arena.insert(Term::Id {
        ty: two,
        left: zero,
        right: one,
    });
    let lambda = arena.insert(Term::Lambda {
        domain: two,
        body: relation,
    });
    let source = arena.insert(Term::Sigma {
        domain: relation,
        codomain: lambda,
    });
    for amount in [0, 1, 3] {
        let shifted = crate::shift(&mut arena, source, 0, amount);
        assert!(arena.structurally_equal_shifted(source, shifted, amount));
        assert!(!arena.structurally_equal_shifted(source, shifted, amount + 1));
    }
}

#[test]
fn a_binder_cycle_is_not_correspondence_at_any_offset() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let cyclic = arena.insert(Term::Dummy);
    arena.local_terms[cyclic.arena_index() as usize - 1] = super::KernelTerm::Lambda {
        domain: two.into(),
        body: cyclic.into(),
    };
    for amount in [0, 1] {
        assert!(!arena.structurally_equal_shifted(cyclic, cyclic, amount));
    }
}

#[test]
fn shifted_and_dag_equality_spill_beyond_inline_limit() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let mut left_chain = arena.insert(Term::Variable(30));
    // Build a 24-binder chain exceeding FLAT_SMALL_SET_INLINE (16) so both
    // `active` (with LIFO backward-shift pops) and `complete` spill and rehash.
    for depth in 0..24u32 {
        // Alternate locally bound (`0`) and free (`30 + depth`) variables.
        let arg = arena.insert(Term::Variable(if depth % 2 == 0 { 0 } else { 30 + depth }));
        left_chain = arena.insert(Term::Apply {
            function: left_chain,
            argument: arg,
        });
        left_chain = arena.insert(Term::Lambda {
            domain: two,
            body: left_chain,
        });
    }
    let right_chain = crate::shift(&mut arena, left_chain, 0, 2);
    // Disable interning short-circuit so both DAG and shifted traversals walk every pair.
    let _dummy = arena.insert(Term::Dummy);
    assert!(arena.structurally_equal_shifted(left_chain, right_chain, 2));
    assert!(!arena.structurally_equal_shifted(left_chain, right_chain, 3));
    let left_clone = crate::shift(&mut arena, left_chain, 0, 0);
    assert!(arena.structurally_equal_dag(left_chain, left_clone));
    assert!(!arena.structurally_equal_dag(left_chain, right_chain));

    // A cycle reachable past depth 20 must also be rejected cleanly after spilling `active`.
    let cyclic = arena.insert(Term::Dummy);
    let mut deep_cycle = cyclic;
    for _ in 0..20 {
        deep_cycle = arena.insert(Term::Lambda {
            domain: two,
            body: deep_cycle,
        });
    }
    arena.local_terms[cyclic.arena_index() as usize - 1] = super::KernelTerm::Lambda {
        domain: two.into(),
        body: deep_cycle.into(),
    };
    assert!(!arena.structurally_equal_shifted(deep_cycle, deep_cycle, 0));
    assert!(!arena.structurally_equal_shifted(deep_cycle, deep_cycle, 1));
}
