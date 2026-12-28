// Unit tests for `Context::lookup` De Bruijn shifting and `binding_position` overflow bounds.

use super::*;

#[test]
fn a_context_lookup_selects_and_shifts_the_stored_domain() {
    let mut arena = TermArena::new();
    let type_term = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let previous = arena.insert(Term::Variable(0));
    let context = Context::empty()
        .extend(type_term)
        .extend(previous)
        .extend(type_term);
    let selected = context.lookup(&mut arena, 1).unwrap();
    assert_eq!(arena.get(selected), Term::Variable(2));
    assert_eq!(context.lookup(&mut arena, 2), Some(type_term));
    assert_eq!(context.lookup(&mut arena, 3), None);
}

#[test]
fn a_context_lookup_requires_a_representable_shift_distance() {
    assert_eq!(binding_position(usize::MAX, u32::MAX), None);
    let largest = usize::try_from(u32::MAX).unwrap();
    assert_eq!(binding_position(largest, u32::MAX - 1), Some((0, u32::MAX)));
    assert_eq!(binding_position(largest - 1, u32::MAX - 1), None);
}
