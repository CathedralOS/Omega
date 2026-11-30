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
    *arena.terms.get_mut(cyclic) = Term::Lambda {
        domain: two,
        body: cyclic,
    };
    for amount in [0, 1] {
        assert!(!arena.structurally_equal_shifted(cyclic, cyclic, amount));
    }
}
