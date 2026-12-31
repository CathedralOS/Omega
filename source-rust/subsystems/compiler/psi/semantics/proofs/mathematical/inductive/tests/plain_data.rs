// Tests plain, generic, mutual, and function-branching inductive declarations, iota computation, and Hedberg set proofs.

use super::*;
use crate::conversion::{Budget, convertible};
use crate::signature::{check_signature, judgment_assumption_closure};
use crate::typing::{Context, CoreError, check_type};

fn constant(arena: &mut TermArena, declaration: u32) -> TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels: vec![],
    })
}

fn call(arena: &mut TermArena, function: u32, arguments: &[TermHandle]) -> TermHandle {
    let function = constant(arena, function);
    arena.apply_arguments(function, arguments)
}

const PEANO: u32 = 0;
const ZERO: u32 = 1;
const SUCC: u32 = 2;
const PLUS: u32 = 4;

/// `Peano`'s declarations and `plus`, defined by cases on its first
/// parameter with the other parameter quantified in the motive.
fn peano(arena: &mut TermArena) -> (PlainData, Vec<Declaration>) {
    let data = PlainData::recursive(vec![0, 1]).unwrap();
    let mut declarations = data.declarations(arena, 0);
    assert_eq!(PlainData::data_entry(0), PEANO);
    assert_eq!(data.constructor_entry(PEANO, 1), SUCC);
    assert_eq!(declarations.len() as u32, PLUS);
    let type_term = constant(arena, PEANO);
    let plus_type = {
        let inner = pi(arena, type_term, type_term);
        pi(arena, type_term, inner)
    };
    let plus = {
        let rest = pi(arena, type_term, type_term);
        let motive = lambda(arena, type_term, rest);
        let other = variable(arena, 0);
        let zero = lambda(arena, type_term, other);
        let hypothesis = data.hypothesis(arena, 1, 0, 1).unwrap();
        let other = variable(arena, 0);
        let smaller = apply(arena, hypothesis, other);
        let next = call(arena, SUCC, &[smaller]);
        let body = lambda(arena, type_term, next);
        let successor = data.branch(arena, PEANO, motive, 1, body);
        let subject = variable(arena, 1);
        let recursion = data.induct(arena, PEANO, motive, &[zero, successor], subject);
        let other = variable(arena, 0);
        let body = apply(arena, recursion, other);
        let inner = lambda(arena, type_term, body);
        lambda(arena, type_term, inner)
    };
    declarations.push(Declaration::definition(0, plus_type, plus));
    (data, declarations)
}

fn checked(arena: &mut TermArena, declarations: &[Declaration], budget: &mut Budget) -> Context {
    let signature =
        check_signature(arena, declarations, budget).unwrap_or_else(|error| panic!("{error:?}"));
    Context::empty().with_signature(signature)
}

#[test]
fn a_function_by_cases_computes_on_a_constructor_over_any_fields() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let (_, declarations) = peano(&mut arena);
    let type_term = constant(&mut arena, PEANO);
    let context = checked(&mut arena, &declarations, &mut budget)
        .extend(type_term)
        .extend(type_term);
    let (m, b) = (variable(&mut arena, 1), variable(&mut arena, 0));
    let successor = call(&mut arena, SUCC, &[m]);
    let unfolded = call(&mut arena, PLUS, &[successor, b]);
    let smaller = call(&mut arena, PLUS, &[m, b]);
    let expected = call(&mut arena, SUCC, &[smaller]);
    assert!(
        convertible(
            &mut arena,
            &context,
            unfolded,
            expected,
            type_term,
            &mut budget
        )
        .unwrap()
    );
    let zero = constant(&mut arena, ZERO);
    let from_zero = call(&mut arena, PLUS, &[zero, b]);
    assert!(convertible(&mut arena, &context, from_zero, b, type_term, &mut budget).unwrap());
    assert!(!convertible(&mut arena, &context, from_zero, m, type_term, &mut budget).unwrap());
    let stuck = call(&mut arena, PLUS, &[m, zero]);
    assert!(!convertible(&mut arena, &context, stuck, m, type_term, &mut budget).unwrap());
}

/// `Seq<T> { Empty; Cons(head: T, tail: Seq<T>) }` at 0..4 and its
/// application to `Two` at 4..8, then `append` over the application,
/// defined by cases on its first formal.
fn sequences(arena: &mut TermArena) -> (PlainData, Vec<Declaration>) {
    let generic = GenericPlainData::new(
        1,
        vec![
            vec![],
            vec![
                GenericPlainField::Parameter(0),
                GenericPlainField::Recursive,
            ],
        ],
    )
    .unwrap();
    let mut declarations = generic.declarations(arena, 0);
    assert_eq!(declarations.len() as u32, generic.width());
    let recursor_type = declarations[3].ty;
    let two = arena.insert(Term::Two);
    let (data, instance) = generic
        .instance(arena, 0, recursor_type, 4, &[two], &[Level::Constant(0)])
        .unwrap();
    declarations.extend(instance);
    assert_eq!(
        data.fields(1),
        [PlainField::Payload(two), PlainField::Recursive]
    );
    assert_eq!(data.hypotheses(1), 1);
    // append(s, t): Empty -> t, Cons(h, rest) -> Cons(h, append(rest, t)).
    let type_term = constant(arena, 4);
    let append_type = {
        let inner = pi(arena, type_term, type_term);
        pi(arena, type_term, inner)
    };
    let append = {
        let rest = pi(arena, type_term, type_term);
        let motive = lambda(arena, type_term, rest);
        let other = variable(arena, 0);
        let empty = lambda(arena, type_term, other);
        let head = data.field(arena, 1, 0, 1);
        let hypothesis = data.hypothesis(arena, 1, 1, 1).unwrap();
        assert!(data.hypothesis(arena, 1, 0, 1).is_none());
        let other = variable(arena, 0);
        let appended = apply(arena, hypothesis, other);
        let next = call(arena, 6, &[head, appended]);
        let body = lambda(arena, type_term, next);
        let cons = data.branch(arena, 4, motive, 1, body);
        let subject = variable(arena, 1);
        let recursion = data.induct(arena, 4, motive, &[empty, cons], subject);
        let other = variable(arena, 0);
        let body = apply(arena, recursion, other);
        let inner = lambda(arena, type_term, body);
        lambda(arena, type_term, inner)
    };
    declarations.push(Declaration::definition(0, append_type, append));
    (data, declarations)
}

#[test]
fn an_application_of_generic_data_computes_through_the_generic_block() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let (_, declarations) = sequences(&mut arena);
    let type_term = constant(&mut arena, 4);
    let context = checked(&mut arena, &declarations, &mut budget)
        .extend(type_term)
        .extend(type_term);
    let (s, t) = (variable(&mut arena, 1), variable(&mut arena, 0));
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    // append(Cons(0, s), t) = Cons(0, append(s, t)): one step of the
    // recursor at the generic block's constructor.
    let consed = call(&mut arena, 6, &[zero, s]);
    let unfolded = call(&mut arena, 8, &[consed, t]);
    let smaller = call(&mut arena, 8, &[s, t]);
    let expected = call(&mut arena, 6, &[zero, smaller]);
    assert!(
        convertible(
            &mut arena,
            &context,
            unfolded,
            expected,
            type_term,
            &mut budget
        )
        .unwrap()
    );
    // The payload is kept: the head is not `1`.
    let wrong = call(&mut arena, 6, &[one, smaller]);
    assert!(
        !convertible(
            &mut arena,
            &context,
            unfolded,
            wrong,
            type_term,
            &mut budget
        )
        .unwrap()
    );
    // The application's constructor is the generic one at `Two`.
    let generic_cons = {
        let head = arena.insert(Term::Constant {
            declaration: 2,
            levels: vec![Level::Constant(0)],
        });
        let two = arena.insert(Term::Two);
        let applied = apply(&mut arena, head, two);
        arena.apply_arguments(applied, &[zero, s])
    };
    assert!(
        convertible(
            &mut arena,
            &context,
            consed,
            generic_cons,
            type_term,
            &mut budget
        )
        .unwrap()
    );
    let empty = constant(&mut arena, 5);
    let from_empty = call(&mut arena, 8, &[empty, t]);
    assert!(convertible(&mut arena, &context, from_empty, t, type_term, &mut budget).unwrap());
}

/// `Peano` at 0..4, then the block `Even { Zero; Next(odd: Odd) }`,
/// `Odd { Next(even: Even) }` at 4..11 (`Even`, `Odd`, `Even::Zero`,
/// `Even::Next`, `Odd::Next`, `Even.rec`, `Odd.rec`), then
/// `half: Even -> Peano` at 11 by mutual recursion: `Zero` to zero,
/// `Even::Next(o)` to the successor of `o`'s half, `Odd::Next(e)` to
/// `e`'s half.
fn parity(arena: &mut TermArena) -> (Vec<PlainData>, Vec<Declaration>) {
    let peano = PlainData::recursive(vec![0, 1]).unwrap();
    let mut declarations = peano.declarations(arena, 0);
    let block = PlainData::block(vec![
        vec![vec![], vec![PlainField::Member(1)]],
        vec![vec![PlainField::Member(0)]],
    ])
    .unwrap();
    let (even, odd) = (&block[0], &block[1]);
    assert!(even.is_mutual());
    assert_eq!((even.member_entry(4, 1), odd.member_entry(5, 0)), (5, 4));
    assert_eq!(
        (
            even.constructor_entry(4, 0),
            even.constructor_entry(4, 1),
            odd.constructor_entry(5, 0)
        ),
        (6, 7, 8)
    );
    assert_eq!((even.induction_entry(4), odd.induction_entry(5)), (9, 10));
    assert_eq!(even.field_member(1, 0), Some(1));
    declarations.extend(even.declarations(arena, 4));
    assert_eq!(declarations.len(), 11);
    let nat = constant(arena, 0);
    let (even_type, odd_type) = (constant(arena, 4), constant(arena, 5));
    let motives = [lambda(arena, even_type, nat), lambda(arena, odd_type, nat)];
    let zero = constant(arena, 1);
    let at_zero = even.branch_in(arena, 4, &motives, 0, zero);
    let hypothesis = even.hypothesis(arena, 1, 0, 0).unwrap();
    let successor = call(arena, 2, &[hypothesis]);
    let at_even_next = even.branch_in(arena, 4, &motives, 1, successor);
    let hypothesis = odd.hypothesis(arena, 0, 0, 0).unwrap();
    let at_odd_next = odd.branch_in(arena, 5, &motives, 0, hypothesis);
    let subject = variable(arena, 0);
    let half = even.induct_in(
        arena,
        4,
        Level::Constant(0),
        &motives,
        &[at_zero, at_even_next, at_odd_next],
        subject,
    );
    let half = lambda(arena, even_type, half);
    let half_type = pi(arena, even_type, nat);
    declarations.push(Declaration::definition(0, half_type, half));
    (block, declarations)
}

#[test]
fn a_mutual_block_computes_through_each_members_recursor() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let (_, declarations) = parity(&mut arena);
    let context = checked(&mut arena, &declarations, &mut budget);
    let nat = constant(&mut arena, 0);
    // half(Even::Next(Odd::Next(Even::Zero))) = Succ(Zero).
    let even_zero = constant(&mut arena, 6);
    let odd_next = call(&mut arena, 8, &[even_zero]);
    let two = call(&mut arena, 7, &[odd_next]);
    let halved = call(&mut arena, 11, &[two]);
    let zero = constant(&mut arena, 1);
    let one = call(&mut arena, 2, &[zero]);
    assert!(convertible(&mut arena, &context, halved, one, nat, &mut budget).unwrap());
    assert!(!convertible(&mut arena, &context, halved, zero, nat, &mut budget).unwrap());
    let at_zero = call(&mut arena, 11, &[even_zero]);
    assert!(convertible(&mut arena, &context, at_zero, zero, nat, &mut budget).unwrap());
}

/// `Nat` at 0..4, then `Tree { Leaf; Node(children: Nat -> Tree) }` at
/// 4..8, and `leftmost : Tree -> Nat` at 8: zero at a leaf, one more than
/// the leftmost of the child at zero at a node.
fn branching(arena: &mut TermArena) -> (PlainData, Vec<Declaration>) {
    let peano = PlainData::recursive(vec![0, 1]).unwrap();
    let mut declarations = peano.declarations(arena, 0);
    let nat = constant(arena, 0);
    let tree = PlainData::new(vec![
        vec![],
        vec![PlainField::Function {
            argument: nat,
            member: 0,
        }],
    ])
    .unwrap();
    assert!(tree.has_payload() && tree.is_set(arena, 4).is_none());
    declarations.extend(tree.declarations(arena, 4));
    let tree_type = constant(arena, 4);
    let motive = lambda(arena, tree_type, nat);
    let zero = constant(arena, 1);
    let at_leaf = tree.branch(arena, 4, motive, 0, zero);
    // The hypothesis is a function: the motive at every child.
    let hypothesis = tree.hypothesis(arena, 1, 0, 0).unwrap();
    let at_zero = arena.apply_arguments(hypothesis, &[zero]);
    let successor = call(arena, 2, &[at_zero]);
    let at_node = tree.branch(arena, 4, motive, 1, successor);
    let subject = variable(arena, 0);
    let leftmost = tree.induct(arena, 4, motive, &[at_leaf, at_node], subject);
    let leftmost = lambda(arena, tree_type, leftmost);
    let leftmost_type = pi(arena, tree_type, nat);
    declarations.push(Declaration::definition(0, leftmost_type, leftmost));
    (tree, declarations)
}

#[test]
fn data_with_a_function_to_itself_computes_through_its_recursor() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let (_, declarations) = branching(&mut arena);
    let context = checked(&mut arena, &declarations, &mut budget);
    let nat = constant(&mut arena, 0);
    let zero = constant(&mut arena, 1);
    let one = call(&mut arena, 2, &[zero]);
    // leftmost(Node(λ_. Node(λ_. Leaf))) = 2.
    let leaf = constant(&mut arena, 5);
    let only_leaf = lambda(&mut arena, nat, leaf);
    let inner = call(&mut arena, 6, &[only_leaf]);
    let only_inner = lambda(&mut arena, nat, inner);
    let outer = call(&mut arena, 6, &[only_inner]);
    let depth = call(&mut arena, 8, &[outer]);
    let two = call(&mut arena, 2, &[one]);
    assert!(convertible(&mut arena, &context, depth, two, nat, &mut budget).unwrap());
    assert!(!convertible(&mut arena, &context, depth, one, nat, &mut budget).unwrap());
}

#[test]
fn data_with_a_function_from_itself_is_refused() {
    // `Node(children: Tree -> Nat)`: the data as a function's input is a
    // negative occurrence.
    let mut arena = TermArena::new();
    let peano = PlainData::recursive(vec![0, 1]).unwrap();
    let mut declarations = peano.declarations(&mut arena, 0);
    let nat = constant(&mut arena, 0);
    let tree_type = constant(&mut arena, 4);
    let from_tree = pi(&mut arena, tree_type, nat);
    let tree = PlainData::new(vec![vec![], vec![PlainField::Payload(from_tree)]]).unwrap();
    declarations.extend(tree.declarations(&mut arena, 4));
    let refused = check_signature(&mut arena, &declarations, &mut Budget::default());
    assert_eq!(
        refused.unwrap_err(),
        CoreError::NonStrictlyPositiveOccurrence
    );
}

#[test]
fn a_mutual_block_with_a_member_field_at_its_own_position_or_out_of_range_is_refused() {
    assert!(PlainData::block(vec![vec![vec![PlainField::Member(0)]]]).is_none());
    assert!(PlainData::block(vec![vec![vec![]], vec![vec![PlainField::Member(2)]]]).is_none());
    assert!(PlainData::block(vec![vec![vec![]], vec![]]).is_none());
}

#[test]
fn a_mutual_block_whose_odd_recursor_is_forged_is_refused() {
    let mut arena = TermArena::new();
    let (_, mut declarations) = parity(&mut arena);
    // `Odd.rec` stated at `Even.rec`'s type.
    declarations[10] = Declaration::recursor(1, 5, declarations[9].ty);
    let refused = check_signature(&mut arena, &declarations, &mut Budget::default());
    assert_eq!(refused.unwrap_err(), CoreError::InvalidRecursorType);
}

#[test]
fn an_application_with_its_constructors_exchanged_is_refused() {
    let mut arena = TermArena::new();
    let (_, mut declarations) = sequences(&mut arena);
    // A forged application: `Empty` is said to be the generic `Cons`.
    let cons_value = declarations[6].body.unwrap();
    declarations[5] = Declaration::definition(0, declarations[5].ty, cons_value);
    assert!(check_signature(&mut arena, &declarations, &mut Budget::default()).is_err());
}

#[test]
fn generic_sum_parameters_can_inhabit_different_universes() {
    let mut arena = TermArena::new();
    let choice = GenericPlainData::new(
        2,
        vec![
            vec![GenericPlainField::Parameter(0)],
            vec![GenericPlainField::Parameter(1)],
        ],
    )
    .unwrap();
    let two = arena.insert(Term::Two);
    let small_types = type_zero(&mut arena);
    let block = choice.declarations(&mut arena, 0);
    // The second payload is itself a small type, so it lives one level
    // higher than the Boolean payload of the first constructor.
    for (level, accepted) in [(1, true), (0, false)] {
        let (_, instance) = choice
            .instance(
                &mut arena,
                0,
                block[3].ty,
                4,
                &[two, small_types],
                &[Level::Constant(0), Level::Constant(level)],
            )
            .unwrap();
        let mut declarations = block.clone();
        declarations.extend(instance);
        assert_eq!(
            check_signature(&mut arena, &declarations, &mut Budget::default()).is_ok(),
            accepted,
        );
    }
}

#[test]
fn generic_data_with_an_unknown_parameter_or_arguments_is_refused() {
    assert!(GenericPlainData::new(1, vec![vec![GenericPlainField::Parameter(1)]]).is_none());
    assert!(GenericPlainData::new(0, vec![vec![]]).is_none());
    let mut arena = TermArena::new();
    let generic = GenericPlainData::new(1, vec![vec![]]).unwrap();
    let declarations = generic.declarations(&mut arena, 0);
    let two = arena.insert(Term::Two);
    assert!(
        generic
            .instance(
                &mut arena,
                0,
                declarations[2].ty,
                3,
                &[two, two],
                &[Level::Constant(0), Level::Constant(0)]
            )
            .is_none()
    );
}

/// `Succ(from) = Succ(to)` from a proof of `from = to`, in the proof's
/// own context.
fn under_successor(
    arena: &mut TermArena,
    from: TermHandle,
    to: TermHandle,
    equality: TermHandle,
) -> TermHandle {
    let ty = constant(arena, PEANO);
    let from_one = shift(arena, from, 0, 1);
    let from_two = shift(arena, from, 0, 2);
    let bound = variable(arena, 0);
    let domain = arena.insert(Term::Id {
        ty,
        left: from_one,
        right: bound,
    });
    let left = call(arena, SUCC, &[from_two]);
    let bound = variable(arena, 1);
    let right = call(arena, SUCC, &[bound]);
    let conclusion = arena.insert(Term::Id { ty, left, right });
    let inner = lambda(arena, domain, conclusion);
    let motive = lambda(arena, ty, inner);
    let value = call(arena, SUCC, &[from]);
    let base = arena.insert(Term::Refl { ty, value });
    arena.insert(Term::IdEliminate {
        motive,
        base,
        endpoint: to,
        proof: equality,
    })
}

#[test]
fn a_law_that_returns_its_own_argument_is_proved_by_induction() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let (data, mut declarations) = peano(&mut arena);
    let ty = constant(&mut arena, PEANO);
    let law = |arena: &mut TermArena, subject: u32| {
        let subject = variable(arena, subject);
        let zero = constant(arena, ZERO);
        let left = call(arena, PLUS, &[subject, zero]);
        arena.insert(Term::Id {
            ty,
            left,
            right: subject,
        })
    };
    let statement = {
        let body = law(&mut arena, 0);
        pi(&mut arena, ty, body)
    };
    let proof = {
        let body = law(&mut arena, 0);
        let motive = lambda(&mut arena, ty, body);
        let zero = constant(&mut arena, ZERO);
        let base = arena.insert(Term::Refl { ty, value: zero });
        let successor = {
            let smaller = data.field(&mut arena, 1, 0, 0);
            let zero = constant(&mut arena, ZERO);
            let from = call(&mut arena, PLUS, &[smaller, zero]);
            let hypothesis = data.hypothesis(&mut arena, 1, 0, 0).unwrap();
            let body = under_successor(&mut arena, from, smaller, hypothesis);
            data.branch(&mut arena, PEANO, motive, 1, body)
        };
        let subject = variable(&mut arena, 0);
        let body = data.induct(&mut arena, PEANO, motive, &[base, successor], subject);
        lambda(&mut arena, ty, body)
    };
    declarations.push(Declaration::definition(0, statement, proof));
    let before = budget.remaining();
    let signature = check_signature(&mut arena, &declarations, &mut budget)
        .unwrap_or_else(|error| panic!("{error:?}"));
    assert!(judgment_assumption_closure(&arena, &signature, &[statement, proof]).is_empty());
    eprintln!(
        "peano declarations and right identity: {} conversion steps, {} terms",
        before - budget.remaining(),
        arena.len()
    );
}

fn associativity(arena: &mut TermArena, tree: u32, left: u32, right: u32) -> TermHandle {
    let ty = constant(arena, PEANO);
    let (tree, left, right) = (
        variable(arena, tree),
        variable(arena, left),
        variable(arena, right),
    );
    let inner = call(arena, PLUS, &[tree, left]);
    let left_term = call(arena, PLUS, &[inner, right]);
    let inner = call(arena, PLUS, &[left, right]);
    let right_term = call(arena, PLUS, &[tree, inner]);
    arena.insert(Term::Id {
        ty,
        left: left_term,
        right: right_term,
    })
}

#[test]
fn peano_addition_is_associative_by_induction_without_assumptions() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let (data, mut declarations) = peano(&mut arena);
    let ty = constant(&mut arena, PEANO);
    let statement = {
        let body = associativity(&mut arena, 2, 1, 0);
        let c = pi(&mut arena, ty, body);
        let b = pi(&mut arena, ty, c);
        pi(&mut arena, ty, b)
    };
    let proof = {
        let body = associativity(&mut arena, 2, 1, 0);
        let c = pi(&mut arena, ty, body);
        let b = pi(&mut arena, ty, c);
        let motive = lambda(&mut arena, ty, b);
        let base = {
            let (b, c) = (variable(&mut arena, 1), variable(&mut arena, 0));
            let value = call(&mut arena, PLUS, &[b, c]);
            let refl = arena.insert(Term::Refl { ty, value });
            let c = lambda(&mut arena, ty, refl);
            lambda(&mut arena, ty, c)
        };
        let successor = {
            let smaller = data.field(&mut arena, 1, 0, 2);
            let (b, c) = (variable(&mut arena, 1), variable(&mut arena, 0));
            let inner = call(&mut arena, PLUS, &[smaller, b]);
            let from = call(&mut arena, PLUS, &[inner, c]);
            let inner = call(&mut arena, PLUS, &[b, c]);
            let to = call(&mut arena, PLUS, &[smaller, inner]);
            let hypothesis = data.hypothesis(&mut arena, 1, 0, 2).unwrap();
            let equality = arena.apply_arguments(hypothesis, &[b, c]);
            let step = under_successor(&mut arena, from, to, equality);
            let c = lambda(&mut arena, ty, step);
            let body = lambda(&mut arena, ty, c);
            data.branch(&mut arena, PEANO, motive, 1, body)
        };
        let tree = variable(&mut arena, 2);
        let induction = data.induct(&mut arena, PEANO, motive, &[base, successor], tree);
        let (b, c) = (variable(&mut arena, 1), variable(&mut arena, 0));
        let body = arena.apply_arguments(induction, &[b, c]);
        let c = lambda(&mut arena, ty, body);
        let b = lambda(&mut arena, ty, c);
        lambda(&mut arena, ty, b)
    };
    declarations.push(Declaration::definition(0, statement, proof));
    let before = budget.remaining();
    let signature = check_signature(&mut arena, &declarations, &mut budget)
        .unwrap_or_else(|error| panic!("{error:?}"));
    assert!(judgment_assumption_closure(&arena, &signature, &[statement, proof]).is_empty());
    eprintln!(
        "peano associativity: {} conversion steps, {} terms",
        before - budget.remaining(),
        arena.len()
    );

    let context = Context::empty().with_signature(signature);
    let zero = constant(&mut arena, ZERO);
    let one = call(&mut arena, SUCC, &[zero]);
    let two = call(&mut arena, SUCC, &[one]);
    let three = call(&mut arena, SUCC, &[two]);
    let sum = call(&mut arena, PLUS, &[two, one]);
    assert!(convertible(&mut arena, &context, sum, three, ty, &mut budget).unwrap());
    assert!(!convertible(&mut arena, &context, sum, two, ty, &mut budget).unwrap());
    let reflexivity = arena.insert(Term::Refl { ty, value: three });
    let equation = arena.insert(Term::Id {
        ty,
        left: sum,
        right: three,
    });
    check_type(&mut arena, &context, reflexivity, equation, &mut budget).unwrap();
}

#[test]
fn wider_declarations_form_and_select_each_field() {
    let mut arena = TermArena::new();
    let mut budget = Budget::default();
    let data = PlainData::recursive(vec![0, 2, 3]).unwrap();
    let mut declarations = data.declarations(&mut arena, 0);
    let tree = PlainData::data_entry(0);
    let type_term = constant(&mut arena, tree);
    let (leaf, two, three) = (tree + 1, tree + 2, tree + 3);
    let pick = declarations.len() as u32;
    let pick_type = pi(&mut arena, type_term, type_term);
    let body = {
        let motive = lambda(&mut arena, type_term, type_term);
        let leaf_branch = constant(&mut arena, leaf);
        let first = data.field(&mut arena, 1, 0, 0);
        let first = data.branch(&mut arena, tree, motive, 1, first);
        let last = data.hypothesis(&mut arena, 2, 2, 0).unwrap();
        let last = data.branch(&mut arena, tree, motive, 2, last);
        let subject = variable(&mut arena, 0);
        let recursion = data.induct(
            &mut arena,
            tree,
            motive,
            &[leaf_branch, first, last],
            subject,
        );
        lambda(&mut arena, type_term, recursion)
    };
    declarations.push(Declaration::definition(0, pick_type, body));
    let context = checked(&mut arena, &declarations, &mut budget)
        .extend(type_term)
        .extend(type_term);
    let (x, y) = (variable(&mut arena, 1), variable(&mut arena, 0));
    let pair = call(&mut arena, two, &[x, y]);
    let picked = call(&mut arena, pick, &[pair]);
    assert!(convertible(&mut arena, &context, picked, x, type_term, &mut budget).unwrap());
    assert!(!convertible(&mut arena, &context, picked, y, type_term, &mut budget).unwrap());
    let triple = call(&mut arena, three, &[x, y, pair]);
    let picked = call(&mut arena, pick, &[triple]);
    assert!(convertible(&mut arena, &context, picked, x, type_term, &mut budget).unwrap());
    let leaf_value = constant(&mut arena, leaf);
    let picked = call(&mut arena, pick, &[leaf_value]);
    assert!(
        convertible(
            &mut arena,
            &context,
            picked,
            leaf_value,
            type_term,
            &mut budget
        )
        .unwrap()
    );
}

#[test]
fn a_declaration_checks_within_one_default_budget() {
    for arities in [
        vec![0, 1],
        vec![0, 2],
        vec![0, 1, 1],
        vec![0, 2, 3],
        vec![1, 1, 1, 1],
        vec![0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3],
    ] {
        let mut arena = TermArena::new();
        let data = PlainData::recursive(arities.clone()).unwrap();
        let declarations = data.declarations(&mut arena, 0);
        let mut budget = Budget::default();
        let before = budget.remaining();
        check_signature(&mut arena, &declarations, &mut budget)
            .unwrap_or_else(|error| panic!("{arities:?}: {error:?}"));
        let spent = before - budget.remaining();
        assert_eq!(
            spent, 0,
            "{arities:?}: native inductive decl should take 0 steps"
        );
    }
}

#[test]
fn a_declaration_with_one_case_forms() {
    for arities in [vec![0], vec![1], vec![2]] {
        let mut arena = TermArena::new();
        let data = PlainData::recursive(arities.clone()).unwrap();
        let declarations = data.declarations(&mut arena, 0);
        check_signature(&mut arena, &declarations, &mut Budget::default())
            .unwrap_or_else(|error| panic!("{arities:?}: {error:?}"));
    }
}

#[test]
fn plain_data_is_set_without_uip() {
    for arities in [vec![0], vec![0, 0], vec![0, 1], vec![0, 2]] {
        let mut arena = TermArena::new();
        let data = PlainData::recursive(arities.clone()).unwrap();
        let declarations = data.declarations(&mut arena, 0);
        let type_term = constant(&mut arena, 0);
        let v1 = variable(&mut arena, 1);
        let v0 = variable(&mut arena, 0);
        let eq_xy = id_term(&mut arena, type_term, v1, v0);
        let v3 = variable(&mut arena, 3);
        let v2 = variable(&mut arena, 2);
        let eq_xy_2 = id_term(&mut arena, type_term, v3, v2);
        let goal = id_term(&mut arena, eq_xy_2, v1, v0);
        let shifted_term_1 = shift(&mut arena, eq_xy, 0, 1);
        let pi_q = pi(&mut arena, shifted_term_1, goal);
        let pi_p = pi(&mut arena, eq_xy, pi_q);
        let pi_y = pi(&mut arena, type_term, pi_p);
        let statement = pi(&mut arena, type_term, pi_y);

        let proof = data.is_set(&mut arena, 0).unwrap();
        let mut budget = Budget::new(100_000);
        let signature = check_signature(&mut arena, &declarations, &mut budget).unwrap();
        let context = Context::empty().with_signature(signature.clone());
        check_type(&mut arena, &context, proof, statement, &mut budget)
            .unwrap_or_else(|error| panic!("{arities:?}: {error:?}"));
        let closure = judgment_assumption_closure(&arena, &signature, &[proof, statement]);
        assert!(
            closure.is_empty(),
            "{arities:?}: Hedberg set proof must use zero assumptions, got {closure:?}"
        );
    }
}

#[test]
fn plain_data_and_generic_flat_csr_sharing_and_fail_closed() {
    let mut arena = TermArena::new();
    let payload = arena.insert(Term::Two);
    let members = PlainData::block(vec![
        vec![vec![], vec![PlainField::Member(1), PlainField::Recursive]],
        vec![vec![PlainField::Payload(payload), PlainField::Member(0)]],
    ])
    .expect("valid two-member mutual block");
    assert_eq!(members.len(), 2);
    assert!(Arc::ptr_eq(&members[0].block, &members[1].block));
    let peer = members[0].at_member(1).expect("member 1 exists");
    assert!(Arc::ptr_eq(&members[0].block, &peer.block));
    assert_eq!(peer, members[1]);
    assert_eq!(members[0].cases(), 2);
    assert_eq!(members[1].cases(), 1);
    assert_eq!(members[0].constructor_count(), 3);
    assert_eq!(members[0].constructor_entry(10, 0), 12);
    assert_eq!(members[0].constructor_entry(10, 1), 13);
    assert_eq!(members[1].constructor_entry(11, 0), 14);
    assert_eq!(
        members[1].fields(0),
        &[PlainField::Payload(payload), PlainField::Member(0)]
    );
    assert!(members[0].has_payload());
    assert!(members[0].at_member(2).is_none());

    // Fail-closed rejections: empty block, empty member, self Member ref, out-of-range Member/Function.
    assert!(PlainData::block(vec![]).is_none());
    assert!(PlainData::block(vec![vec![]]).is_none());
    assert!(PlainData::new(vec![vec![PlainField::Member(0)]]).is_none());
    assert!(
        PlainData::block(vec![vec![vec![PlainField::Function {
            argument: payload,
            member: 1,
        }]]])
        .is_none()
    );

    // GenericPlainData flat CSR slices and fail-closed parameter bounds.
    let generic = GenericPlainData::new(
        2,
        vec![
            vec![],
            vec![
                GenericPlainField::Parameter(1),
                GenericPlainField::Closed(payload),
                GenericPlainField::Recursive,
            ],
        ],
    )
    .expect("valid generic plain data");
    assert_eq!(generic.cases(), 2);
    assert_eq!(generic.fields(0), Some(&[][..]));
    assert_eq!(
        generic.fields(1),
        Some(
            &[
                GenericPlainField::Parameter(1),
                GenericPlainField::Closed(payload),
                GenericPlainField::Recursive,
            ][..]
        )
    );
    assert_eq!(generic.fields(2), None);
    assert!(GenericPlainData::new(0, vec![vec![]]).is_none());
    assert!(GenericPlainData::new(1, vec![]).is_none());
    assert!(GenericPlainData::new(1, vec![vec![GenericPlainField::Parameter(1)]]).is_none());
}
