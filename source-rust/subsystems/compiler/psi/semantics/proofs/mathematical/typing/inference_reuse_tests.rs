// Unit tests verifying scope-aware inference reuse, binder isolation, and non-caching of failed judgments.

use super::*;

fn equalities(
    arena: &mut TermArena,
    count: u32,
    outer_index: u32,
    last_is_zero: bool,
) -> TermHandle {
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let mut tail = None;
    for position in (0..count).rev() {
        let value = arena.insert(Term::Variable(outer_index + position));
        let atom = arena.insert(Term::Id {
            ty: two,
            left: value,
            right: if last_is_zero && position + 1 == count {
                zero
            } else {
                value
            },
        });
        tail = Some(if let Some(codomain) = tail {
            arena.insert(Term::Sigma {
                domain: atom,
                codomain,
            })
        } else {
            atom
        });
    }
    tail.expect("the fixture has at least one field")
}

fn copied_fields(arena: &mut TermArena, count: u32) -> TermHandle {
    let mut remaining = arena.insert(Term::Variable(0));
    let mut fields = Vec::new();
    for _ in 1..count {
        fields.push(arena.insert(Term::Fst { pair: remaining }));
        remaining = arena.insert(Term::Snd { pair: remaining });
    }
    while let Some(first) = fields.pop() {
        remaining = arena.insert(Term::Pair {
            first,
            second: remaining,
        });
    }
    remaining
}

#[test]
fn shared_tuple_fields_do_not_rebuild_projection_types() {
    const FIELDS: u32 = 64;
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let input = equalities(&mut arena, FIELDS, 0, false);
    let context = Context::empty().extend(two).extend(input);
    let expected = equalities(&mut arena, FIELDS, 1, false);
    let term = copied_fields(&mut arena, FIELDS);
    let before = arena.len();
    check_type(&mut arena, &context, term, expected, &mut Budget::default()).unwrap();
    let growth = arena.len() - before;
    assert!(
        growth <= 32 * usize::try_from(FIELDS * FIELDS).unwrap(),
        "checking {FIELDS} shared fields allocated {growth} extra terms"
    );

    let changed = equalities(&mut arena, FIELDS, 1, true);
    assert!(matches!(
        check_type(&mut arena, &context, term, changed, &mut Budget::default()),
        Err(CoreError::TypeMismatch { .. })
    ));
}

#[test]
fn shared_variables_keep_their_exact_binding_scope() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let empty = arena.insert(Term::Empty);
    let value = arena.insert(Term::Variable(0));
    let first = arena.insert(Term::Lambda {
        domain: two,
        body: value,
    });
    let second = arena.insert(Term::Lambda {
        domain: empty,
        body: value,
    });
    let term = arena.insert(Term::Pair { first, second });
    let domain = arena.insert(Term::Pi {
        domain: two,
        codomain: two,
    });
    for (result, accepted) in [(empty, true), (two, false)] {
        let codomain = arena.insert(Term::Pi {
            domain: empty,
            codomain: result,
        });
        let expected = arena.insert(Term::Sigma { domain, codomain });
        let checked = check_type(
            &mut arena,
            &Context::empty(),
            term,
            expected,
            &mut Budget::default(),
        );
        if accepted {
            checked.unwrap();
        } else {
            assert!(matches!(checked, Err(CoreError::TypeMismatch { .. })));
        }
    }
}

#[test]
fn failed_inference_and_checking_do_not_supply_reusable_success() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let empty = arena.insert(Term::Empty);
    let function = arena.insert(Term::Lambda {
        domain: empty,
        body: zero,
    });
    let invalid = arena.insert(Term::Apply {
        function,
        argument: zero,
    });
    let context = Context::empty();
    for _ in 0..2 {
        assert!(matches!(
            infer_type(&mut arena, &context, invalid, &mut Budget::default()),
            Err(CoreError::ArgumentTypeMismatch { .. })
        ));
        assert!(matches!(
            check_type(&mut arena, &context, invalid, two, &mut Budget::default()),
            Err(CoreError::ArgumentTypeMismatch { .. })
        ));
        check_type(&mut arena, &context, zero, two, &mut Budget::default()).unwrap();
    }
}
