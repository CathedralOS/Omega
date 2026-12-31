// Anchor for the mathematical proof-kernel unit test suite. We wire up the
// per-topic test submodules here and share thin `TermArena` builders, default
// conversion budgets, and quotient-family fixtures (`two_quotient`,
// `equivalence_hypotheses`, `quotient_signature`) so individual tests can
// assemble de Bruijn terms without repeating boilerplate.
//
// We intentionally construct terms directly in `TermArena` rather than parsing
// or lowering Omega source: that keeps every test focused on a single kernel
// judgment (typing, conversion, strict-layer separation, worklist traversal,
// or assumption closure) without coupling failures to frontend stages.

mod extended_signatures;

mod conversion_judgments;

mod assumption_closure;
mod identity_and_w_types;
mod level_worklists;
mod levels_and_declarations;
mod normalization_worklists;
#[path = "schemes_and_quotients/schemes_and_quotients.rs"]
mod schemes_and_quotients;
mod spine_chains;
mod strict_layer;
mod substitution_worklists;
mod type_checking;

use crate::{
    Budget, DEFAULT_CONVERSION_STEPS, Declaration, EquivalenceProofs, Level, QuotientFamily,
    QuotientScheme, Signature, Sort, Term, TermArena, TermHandle, check_signature,
};

/// Rejection controls for what the kernel metatheory does not claim
/// (`wiki/spec/proofs/kernel_metatheory.md`). Each refusal is paired with the
/// nearest judgment the kernel does admit, so a control fails if the rule it
/// guards is either missing or widened.
mod unclaimed_principles;

pub(crate) fn type_sort(arena: &mut TermArena, level: u32) -> TermHandle {
    arena.insert(Term::Sort(Sort::Type(Level::Constant(level))))
}

pub(crate) fn strict_sort(arena: &mut TermArena, level: u32) -> TermHandle {
    arena.insert(Term::Sort(Sort::Strict(Level::Constant(level))))
}

pub(crate) fn variable(arena: &mut TermArena, index: u32) -> TermHandle {
    arena.insert(Term::Variable(index))
}

pub(crate) fn pi(arena: &mut TermArena, domain: TermHandle, codomain: TermHandle) -> TermHandle {
    arena.insert(Term::Pi { domain, codomain })
}

pub(crate) fn lambda(arena: &mut TermArena, domain: TermHandle, body: TermHandle) -> TermHandle {
    arena.insert(Term::Lambda { domain, body })
}

fn apply(arena: &mut TermArena, function: TermHandle, argument: TermHandle) -> TermHandle {
    arena.insert(Term::Apply { function, argument })
}

pub(crate) fn sigma(arena: &mut TermArena, domain: TermHandle, codomain: TermHandle) -> TermHandle {
    arena.insert(Term::Sigma { domain, codomain })
}

fn pair(arena: &mut TermArena, first: TermHandle, second: TermHandle) -> TermHandle {
    arena.insert(Term::Pair { first, second })
}

fn fst(arena: &mut TermArena, pair: TermHandle) -> TermHandle {
    arena.insert(Term::Fst { pair })
}

fn snd(arena: &mut TermArena, pair: TermHandle) -> TermHandle {
    arena.insert(Term::Snd { pair })
}

fn two(arena: &mut TermArena) -> TermHandle {
    arena.insert(Term::Two)
}

fn two_zero(arena: &mut TermArena) -> TermHandle {
    arena.insert(Term::TwoZero)
}

fn two_one(arena: &mut TermArena) -> TermHandle {
    arena.insert(Term::TwoOne)
}

fn two_identity(arena: &mut TermArena, a: u32, b: u32) -> TermHandle {
    let type_term = two(arena);
    let left = variable(arena, a);
    let right = variable(arena, b);
    id(arena, type_term, left, right)
}

fn case_two(
    arena: &mut TermArena,
    motive: TermHandle,
    zero_branch: TermHandle,
    one_branch: TermHandle,
    scrutinee: TermHandle,
) -> TermHandle {
    arena.insert(Term::CaseTwo {
        motive,
        zero_branch,
        one_branch,
        scrutinee,
    })
}

fn id(arena: &mut TermArena, ty: TermHandle, left: TermHandle, right: TermHandle) -> TermHandle {
    arena.insert(Term::Id { ty, left, right })
}

fn refl(arena: &mut TermArena, ty: TermHandle, value: TermHandle) -> TermHandle {
    arena.insert(Term::Refl { ty, value })
}

fn id_eliminate(
    arena: &mut TermArena,
    motive: TermHandle,
    base: TermHandle,
    endpoint: TermHandle,
    proof: TermHandle,
) -> TermHandle {
    arena.insert(Term::IdEliminate {
        motive,
        base,
        endpoint,
        proof,
    })
}

fn empty(arena: &mut TermArena) -> TermHandle {
    arena.insert(Term::Empty)
}

fn empty_eliminate(arena: &mut TermArena, ty: TermHandle, scrutinee: TermHandle) -> TermHandle {
    arena.insert(Term::EmptyEliminate { ty, scrutinee })
}

fn squash(arena: &mut TermArena, ty: TermHandle) -> TermHandle {
    arena.insert(Term::Squash { ty })
}

fn squash_intro(arena: &mut TermArena, ty: TermHandle, value: TermHandle) -> TermHandle {
    arena.insert(Term::SquashIntro { ty, value })
}

fn squash_eliminate(
    arena: &mut TermArena,
    proposition: TermHandle,
    function: TermHandle,
    scrutinee: TermHandle,
) -> TermHandle {
    arena.insert(Term::SquashEliminate {
        proposition,
        function,
        scrutinee,
    })
}

fn boxed(arena: &mut TermArena, ty: TermHandle) -> TermHandle {
    arena.insert(Term::Box { ty })
}

fn box_intro(arena: &mut TermArena, ty: TermHandle, value: TermHandle) -> TermHandle {
    arena.insert(Term::BoxIntro { ty, value })
}

fn box_eliminate(
    arena: &mut TermArena,
    motive: TermHandle,
    body: TermHandle,
    scrutinee: TermHandle,
) -> TermHandle {
    arena.insert(Term::BoxEliminate {
        motive,
        body,
        scrutinee,
    })
}

pub(crate) fn default_budget() -> Budget {
    Budget::new(DEFAULT_CONVERSION_STEPS)
}

fn universe_motive(arena: &mut TermArena) -> TermHandle {
    let domain = two(arena);
    let body = type_sort(arena, 0);
    lambda(arena, domain, body)
}

fn branching_family(arena: &mut TermArena) -> TermHandle {
    let motive = universe_motive(arena);
    let domain = two(arena);
    let codomain = two(arena);
    let function_type = pi(arena, domain, codomain);
    let one_landing = two(arena);
    let bound = variable(arena, 0);
    let body = case_two(arena, motive, function_type, one_landing, bound);
    let domain = two(arena);
    lambda(arena, domain, body)
}

fn symmetry_motive(arena: &mut TermArena, a: u32, x: u32) -> TermHandle {
    let domain = variable(arena, a);
    let inner = {
        let ty = variable(arena, a + 1);
        let fixed = variable(arena, x + 1);
        let bound = variable(arena, 0);
        let proof_domain = id(arena, ty, fixed, bound);
        let ty = variable(arena, a + 2);
        let bound_y = variable(arena, 1);
        let fixed = variable(arena, x + 2);
        let body = id(arena, ty, bound_y, fixed);
        lambda(arena, proof_domain, body)
    };
    lambda(arena, domain, inner)
}

fn sort_level(arena: &mut TermArena, level: Level) -> TermHandle {
    arena.insert(Term::Sort(Sort::Type(level)))
}

fn constant(arena: &mut TermArena, declaration: u32, levels: Vec<Level>) -> TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels,
    })
}

pub(crate) fn polymorphic_identity_declaration(arena: &mut TermArena) -> Declaration {
    let type_u = sort_level(arena, Level::Parameter(0));
    let bound_a = variable(arena, 0);
    let inner_a = variable(arena, 1);
    let inner_pi = pi(arena, bound_a, inner_a);
    let type_term = pi(arena, type_u, inner_pi);
    let type_u = sort_level(arena, Level::Parameter(0));
    let bound_a = variable(arena, 0);
    let inner_x = variable(arena, 0);
    let inner = lambda(arena, bound_a, inner_x);
    let body = lambda(arena, type_u, inner);
    Declaration::definition(1, type_term, body)
}

fn two_quotient_over(
    arena: &mut TermArena,
    scheme: QuotientScheme,
    body: impl FnOnce(&mut TermArena) -> TermHandle,
) -> QuotientFamily {
    let carrier = two(arena);
    let relation = {
        let domain = two(arena);
        let inner_domain = two(arena);
        let body = body(arena);
        let inner = lambda(arena, inner_domain, body);
        lambda(arena, domain, inner)
    };
    QuotientFamily {
        scheme,
        levels: [Level::Constant(0), Level::Constant(0)],
        carrier,
        relation,
    }
}

fn two_quotient(arena: &mut TermArena, scheme: QuotientScheme) -> QuotientFamily {
    two_quotient_over(arena, scheme, |arena| two_identity(arena, 1, 0))
}

/// The four hypothesis types `effective` requires of `family`'s relation,
/// in binding order: propositional, reflexive, symmetric, transitive.
/// Each is closed, so a test can place them anywhere in a context.
fn equivalence_hypotheses(arena: &mut TermArena, family: &QuotientFamily) -> [TermHandle; 4] {
    let carrier = family.carrier;
    let relation = family.relation;
    let related = |arena: &mut TermArena, left: u32, right: u32| {
        let left = variable(arena, left);
        let right = variable(arena, right);
        let partial = apply(arena, relation, left);
        apply(arena, partial, right)
    };
    let propositional = {
        let ty = related(arena, 3, 2);
        let r = variable(arena, 1);
        let s = variable(arena, 0);
        let mut body = id(arena, ty, r, s);
        for domain in [related(arena, 2, 1), related(arena, 1, 0), carrier, carrier] {
            body = pi(arena, domain, body);
        }
        body
    };
    let reflexive = {
        let body = related(arena, 0, 0);
        pi(arena, carrier, body)
    };
    let symmetric = {
        let mut body = related(arena, 1, 2);
        for domain in [related(arena, 1, 0), carrier, carrier] {
            body = pi(arena, domain, body);
        }
        body
    };
    let transitive = {
        let mut body = related(arena, 4, 2);
        for domain in [
            related(arena, 2, 1),
            related(arena, 2, 1),
            carrier,
            carrier,
            carrier,
        ] {
            body = pi(arena, domain, body);
        }
        body
    };
    [propositional, reflexive, symmetric, transitive]
}

/// References to the hypotheses from `equivalence_hypotheses` when they
/// sit at the start of a context and `transitive` is de Bruijn index
/// `transitive_index` from the term being checked.
fn equivalence_proofs(arena: &mut TermArena, transitive_index: u32) -> EquivalenceProofs {
    EquivalenceProofs {
        propositional: variable(arena, transitive_index + 3),
        reflexive: variable(arena, transitive_index + 2),
        symmetric: variable(arena, transitive_index + 1),
        transitive: variable(arena, transitive_index),
    }
}

fn quotient_signature(arena: &mut TermArena) -> (QuotientScheme, Signature) {
    let mut budget = default_budget();
    let mut declarations = Vec::new();
    let scheme = QuotientScheme::declare(arena, &mut declarations).unwrap();
    let signature = check_signature(arena, &declarations, &mut budget).unwrap();
    (scheme, signature)
}

fn is_set_zero(arena: &mut TermArena, scheme: QuotientScheme, type_term: TermHandle) -> TermHandle {
    let is_set = constant(arena, scheme.is_set, vec![Level::Constant(0)]);
    apply(arena, is_set, type_term)
}
