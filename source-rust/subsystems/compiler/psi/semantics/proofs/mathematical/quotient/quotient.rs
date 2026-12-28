// Defines the 20-declaration set-quotient scheme and concrete `QuotientFamily` application helpers.
//
// `declarations::quotient_scheme` emits 7 primitive set-quotient assumptions
// (`QUOTIENT`, `QUOTIENT_PROJECT`, `QUOTIENT_SET`, `QUOTIENT_SOUND`,
// `QUOTIENT_EFFECTIVE`, `QUOTIENT_ELIM`, `QUOTIENT_BETA`) and 13 kernel-checked
// derived definitions (`is_set`, transport, lifting, propositional induction,
// coverage, uniqueness, and lift-beta). `QuotientFamily` instantiates those
// declaration slots at a concrete carrier `A`, relation `R`, and universe levels.

use super::scheme_dsl::{Syntax, SyntaxArena};
use super::signature::Declaration;
use super::term::{Level, Term, TermArena, TermHandle};

mod declarations;
pub use declarations::quotient_scheme;

// @Volatile: indices must stay in lockstep with the vector order in `declarations::quotient_scheme`.
pub const QUOTIENT_IS_SET: u32 = 0;
pub const QUOTIENT: u32 = 1;
pub const QUOTIENT_PROJECT: u32 = 2;
pub const QUOTIENT_SET: u32 = 3;
pub const QUOTIENT_SOUND: u32 = 4;
pub const QUOTIENT_EFFECTIVE: u32 = 5;
pub const QUOTIENT_TRANSPORT: u32 = 6;
pub const QUOTIENT_ELIM: u32 = 7;
pub const QUOTIENT_BETA: u32 = 8;
pub const QUOTIENT_ID_TRANS: u32 = 9;
pub const QUOTIENT_TRANSPORT_CONST: u32 = 10;
pub const QUOTIENT_LIFT: u32 = 11;
pub const QUOTIENT_ID_SYM: u32 = 12;
pub const QUOTIENT_ID_CANCEL: u32 = 13;
pub const QUOTIENT_PROP_IS_SET: u32 = 14;
pub const QUOTIENT_BOX_PROP: u32 = 15;
pub const QUOTIENT_IND_PROP: u32 = 16;
pub const QUOTIENT_COVERAGE: u32 = 17;
pub const QUOTIENT_UNIQUE: u32 = 18;
pub const QUOTIENT_LIFT_BETA: u32 = 19;

fn carrier_level() -> Level {
    Level::Maximum(Box::new(Level::Parameter(0)), Box::new(Level::Parameter(1)))
}

fn uv() -> [Level; 2] {
    [Level::Parameter(0), Level::Parameter(1)]
}

fn uvw() -> [Level; 3] {
    [
        Level::Parameter(0),
        Level::Parameter(1),
        Level::Parameter(2),
    ]
}

fn carrier_scheme(syntax_arena: &mut SyntaxArena, declaration: u32) -> Syntax {
    syntax_arena.scheme_at(declaration, uv())
}

fn motive_scheme(syntax_arena: &mut SyntaxArena, declaration: u32) -> Syntax {
    syntax_arena.scheme_at(declaration, uvw())
}

fn quotient_of(syntax_arena: &mut SyntaxArena) -> Syntax {
    let head = carrier_scheme(syntax_arena, QUOTIENT);
    let a = syntax_arena.v("A");
    let r = syntax_arena.v("R");
    syntax_arena.apps(head, [a, r])
}

fn project_of(syntax_arena: &mut SyntaxArena, representative: Syntax) -> Syntax {
    let head = carrier_scheme(syntax_arena, QUOTIENT_PROJECT);
    let a = syntax_arena.v("A");
    let r = syntax_arena.v("R");
    syntax_arena.apps(head, [a, r, representative])
}

fn related(syntax_arena: &mut SyntaxArena, left: Syntax, right: Syntax) -> Syntax {
    let r = syntax_arena.v("R");
    let r_left = syntax_arena.app(r, left);
    syntax_arena.app(r_left, right)
}

fn is_set(syntax_arena: &mut SyntaxArena, level: Level, type_term: Syntax) -> Syntax {
    let head = syntax_arena.scheme_at(QUOTIENT_IS_SET, [level]);
    syntax_arena.app(head, type_term)
}

fn sound_of(
    syntax_arena: &mut SyntaxArena,
    left: Syntax,
    right: Syntax,
    evidence: Syntax,
) -> Syntax {
    let head = carrier_scheme(syntax_arena, QUOTIENT_SOUND);
    let a = syntax_arena.v("A");
    let r = syntax_arena.v("R");
    syntax_arena.apps(head, [a, r, left, right, evidence])
}

/// The carrier `A` and relation `R` every quotient law binds first,
/// followed by `rest`.
fn described(
    syntax_arena: &mut SyntaxArena,
    rest: &[(&'static str, Syntax)],
) -> Vec<(&'static str, Syntax)> {
    let a = syntax_arena.v("A");
    let u1 = syntax_arena.ty(1);
    let inner = syntax_arena.pi("_", a, u1);
    let relation = syntax_arena.pi("_", a, inner);
    let u0 = syntax_arena.ty(0);
    let mut parameters = Vec::with_capacity(2 + rest.len());
    parameters.push(("A", u0));
    parameters.push(("R", relation));
    parameters.extend_from_slice(rest);
    parameters
}

fn pi_description(syntax_arena: &mut SyntaxArena, rest: Syntax) -> Syntax {
    let binders = described(syntax_arena, &[]);
    syntax_arena.pis(binders, rest)
}

fn motive_type(syntax_arena: &mut SyntaxArena) -> Syntax {
    let q = quotient_of(syntax_arena);
    let u2 = syntax_arena.ty(2);
    syntax_arena.pi("_", q, u2)
}

/// Proofs that a quotient's relation `R` is a mere proposition at every
/// pair and an equivalence relation, in the order `effective` binds them.
#[derive(Clone, Copy, Debug)]
pub struct EquivalenceProofs {
    /// `(a b : A) → (r s : R a b) → Id (R a b) r s`
    pub propositional: TermHandle,
    /// `(a : A) → R a a`
    pub reflexive: TermHandle,
    /// `(a b : A) → R a b → R b a`
    pub symmetric: TermHandle,
    /// `(a b c : A) → R a b → R b c → R a c`
    pub transitive: TermHandle,
}

#[derive(Clone, Debug)]
pub struct QuotientFamily {
    pub levels: [Level; 2], // `[carrier_level, relation_level]` matching scheme parameters 0 and 1
    pub carrier: TermHandle, // carrier type `A : Type levels[0]`
    pub relation: TermHandle, // relation `R : A -> A -> Type levels[1]`
}

impl QuotientFamily {
    /// Applies an identity lemma (`QUOTIENT_ID_TRANS`, `QUOTIENT_ID_SYM`,
    /// `QUOTIENT_ID_CANCEL`, `QUOTIENT_PROP_IS_SET`, `QUOTIENT_BOX_PROP`) at
    /// one universe `level`; these laws do not take the quotient's carrier.
    pub fn identity_law(
        &self,
        arena: &mut TermArena,
        declaration: u32,
        level: Level,
        arguments: &[TermHandle],
    ) -> TermHandle {
        let constant = arena.insert(Term::Constant {
            declaration,
            levels: vec![level],
        });
        arena.apply_arguments(constant, arguments)
    }

    /// Applies quotient law `declaration` to this carrier and relation, then
    /// to `arguments` in the order its scheme binds them. `motive_levels`
    /// follow the carrier levels: one motive level for the eliminators and
    /// transports, none for the quotient's own formers.
    pub fn law(
        &self,
        arena: &mut TermArena,
        declaration: u32,
        motive_levels: Vec<Level>,
        arguments: &[TermHandle],
    ) -> TermHandle {
        let mut levels = Vec::with_capacity(self.levels.len() + motive_levels.len());
        levels.extend(self.levels.iter().cloned());
        levels.extend(motive_levels);
        let constant = arena.insert(Term::Constant {
            declaration,
            levels,
        });
        let related = arena.apply_arguments(constant, &[self.carrier, self.relation]);
        arena.apply_arguments(related, arguments)
    }

    pub fn quotient(&self, arena: &mut TermArena) -> TermHandle {
        self.law(arena, QUOTIENT, Vec::new(), &[])
    }

    pub fn project(&self, arena: &mut TermArena, representative: TermHandle) -> TermHandle {
        self.law(arena, QUOTIENT_PROJECT, Vec::new(), &[representative])
    }

    pub fn sound(
        &self,
        arena: &mut TermArena,
        left: TermHandle,
        right: TermHandle,
        evidence: TermHandle,
    ) -> TermHandle {
        self.law(arena, QUOTIENT_SOUND, Vec::new(), &[left, right, evidence])
    }

    /// Effectivity cites the relation's equivalence and proposition proofs
    /// before the two representatives and their projection identity.
    pub fn effective(
        &self,
        arena: &mut TermArena,
        relation_laws: &EquivalenceProofs,
        left: TermHandle,
        right: TermHandle,
        proof: TermHandle,
    ) -> TermHandle {
        let EquivalenceProofs {
            propositional,
            reflexive,
            symmetric,
            transitive,
        } = *relation_laws;
        let arguments = [
            propositional,
            reflexive,
            symmetric,
            transitive,
            left,
            right,
            proof,
        ];
        self.law(arena, QUOTIENT_EFFECTIVE, Vec::new(), &arguments)
    }

    pub fn coverage(&self, arena: &mut TermArena, element: TermHandle) -> TermHandle {
        self.law(arena, QUOTIENT_COVERAGE, Vec::new(), &[element])
    }
}
