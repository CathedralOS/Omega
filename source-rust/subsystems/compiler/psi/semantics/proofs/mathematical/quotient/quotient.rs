// Defines the 20-declaration set-quotient scheme, relocatable `QuotientScheme`
// handles, and concrete `QuotientFamily` application helpers.
//
// `declarations::quotient_scheme_at` emits 7 primitive set-quotient assumptions
// (`quotient`, `project`, `set`, `sound`, `effective`, `elim`, `beta`) and 13
// kernel-checked derived definitions (`is_set`, `transport`, `lift`,
// propositional induction, `coverage`, `unique`, and `lift_beta`) anchored at
// any base declaration slot. `QuotientFamily` instantiates those handles at a
// concrete carrier `A`, relation `R`, and universe levels.

use super::scheme_dsl::{Syntax, SyntaxArena};
use super::signature::{Declaration, DeclarationKind};
use super::term::{Level, Term, TermArena, TermHandle};

mod declarations;
pub use declarations::{quotient_scheme, quotient_scheme_at};

/// Declaration positions of the 20-declaration set-quotient scheme inside one
/// mathematical signature.
///
/// The 7 primitive assumptions are `quotient`, `project`, `set`, `sound`,
/// `effective`, `elim`, and `beta`; the remaining 13 declarations are
/// kernel-checked theorems derived from them. All internal references inside
/// derived declarations address these allocated slots so the scheme composes
/// cleanly after any prior theories or declarations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuotientScheme {
    pub is_set: u32,
    pub quotient: u32,
    pub project: u32,
    pub set: u32,
    pub sound: u32,
    pub effective: u32,
    pub transport: u32,
    pub elim: u32,
    pub beta: u32,
    pub id_trans: u32,
    pub transport_const: u32,
    pub lift: u32,
    pub id_sym: u32,
    pub id_cancel: u32,
    pub prop_is_set: u32,
    pub box_prop: u32,
    pub ind_prop: u32,
    pub coverage: u32,
    pub unique: u32,
    pub lift_beta: u32,
}

impl QuotientScheme {
    pub const COUNT: u32 = 20;

    /// Constructs the 20 contiguous handles starting at `base`, returning
    /// `None` if `base + 19` would overflow `u32`.
    pub fn at(base: u32) -> Option<Self> {
        let lift_beta = base.checked_add(Self::COUNT - 1)?;
        Some(Self {
            is_set: base,
            quotient: base + 1,
            project: base + 2,
            set: base + 3,
            sound: base + 4,
            effective: base + 5,
            transport: base + 6,
            elim: base + 7,
            beta: base + 8,
            id_trans: base + 9,
            transport_const: base + 10,
            lift: base + 11,
            id_sym: base + 12,
            id_cancel: base + 13,
            prop_is_set: base + 14,
            box_prop: base + 15,
            ind_prop: base + 16,
            coverage: base + 17,
            unique: base + 18,
            lift_beta,
        })
    }

    /// Appends the 20 set-quotient scheme declarations to `declarations` at
    /// their allocated positions and returns their typed handles.
    pub fn declare(arena: &mut TermArena, declarations: &mut Vec<Declaration>) -> Option<Self> {
        let base = u32::try_from(declarations.len()).ok()?;
        let (scheme, built) = quotient_scheme_at(arena, base)?;
        declarations.extend(built);
        Some(scheme)
    }

    /// The 7 primitive set-quotient assumption handles in declaration order.
    pub const fn assumptions(self) -> [u32; 7] {
        [
            self.quotient,
            self.project,
            self.set,
            self.sound,
            self.effective,
            self.elim,
            self.beta,
        ]
    }

    /// Whether `declaration` is one of this scheme's 20 allocated handles.
    pub const fn contains(self, declaration: u32) -> bool {
        declaration >= self.is_set && declaration <= self.lift_beta
    }

    /// Verifies that `declarations` actually holds the canonical 20
    /// set-quotient declarations at these handles, failing closed if the
    /// handles point to an unrelated theory or out-of-range slots.
    pub fn verify(self, arena: &mut TermArena, declarations: &[Declaration]) -> bool {
        if Self::at(self.is_set) != Some(self) {
            return false;
        }
        let start = self.is_set as usize;
        let Some(end) = start.checked_add(Self::COUNT as usize) else {
            return false;
        };
        let Some(actual) = declarations.get(start..end) else {
            return false;
        };
        let expected = declarations::quotient_scheme_declarations(arena, self);
        actual.iter().zip(&expected).all(|(row, expected_row)| {
            row.kind == expected_row.kind
                && row.level_arity == expected_row.level_arity
                && arena.structurally_equal(row.ty, expected_row.ty)
                && match (row.body, expected_row.body) {
                    (Some(actual_body), Some(expected_body)) => {
                        arena.structurally_equal(actual_body, expected_body)
                    }
                    (None, None) => true,
                    (Some(_), None) | (None, Some(_)) => false,
                }
        })
    }

    /// Locates the canonical 20-declaration set-quotient scheme anywhere in
    /// `declarations`, returning `None` if no valid scheme is present.
    pub fn locate(arena: &mut TermArena, declarations: &[Declaration]) -> Option<Self> {
        let count = Self::COUNT as usize;
        if declarations.len() < count {
            return None;
        }
        for base in 0..=declarations.len() - count {
            let first = &declarations[base];
            let second = &declarations[base + 1];
            if first.kind != DeclarationKind::Ordinary
                || first.level_arity != 1
                || first.body.is_none()
                || second.kind != DeclarationKind::Ordinary
                || second.level_arity != 2
                || second.body.is_some()
            {
                continue;
            }
            let candidate = Self::at(u32::try_from(base).ok()?)?;
            if candidate.verify(arena, declarations) {
                return Some(candidate);
            }
        }
        None
    }
}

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

fn carrier_scheme(syntax: &mut SyntaxArena, declaration: u32) -> Syntax {
    syntax.scheme_at(declaration, uv())
}

fn motive_scheme(syntax: &mut SyntaxArena, declaration: u32) -> Syntax {
    syntax.scheme_at(declaration, uvw())
}

fn quotient_of(syntax: &mut SyntaxArena, scheme: QuotientScheme) -> Syntax {
    let head = carrier_scheme(syntax, scheme.quotient);
    let carrier = syntax.v("A");
    let relation = syntax.v("R");
    syntax.apps(head, [carrier, relation])
}

fn project_of(syntax: &mut SyntaxArena, scheme: QuotientScheme, representative: Syntax) -> Syntax {
    let head = carrier_scheme(syntax, scheme.project);
    let carrier = syntax.v("A");
    let relation = syntax.v("R");
    syntax.apps(head, [carrier, relation, representative])
}

fn related(syntax: &mut SyntaxArena, left: Syntax, right: Syntax) -> Syntax {
    let relation = syntax.v("R");
    let applied_left = syntax.app(relation, left);
    syntax.app(applied_left, right)
}

fn is_set(
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
    level: Level,
    carrier: Syntax,
) -> Syntax {
    let head = syntax.scheme_at(scheme.is_set, [level]);
    syntax.app(head, carrier)
}

fn sound_of(
    syntax: &mut SyntaxArena,
    scheme: QuotientScheme,
    left: Syntax,
    right: Syntax,
    evidence: Syntax,
) -> Syntax {
    let head = carrier_scheme(syntax, scheme.sound);
    let carrier = syntax.v("A");
    let relation = syntax.v("R");
    syntax.apps(head, [carrier, relation, left, right, evidence])
}

/// The carrier `A` and relation `R` every quotient law binds first,
/// followed by `rest`.
fn described(
    syntax: &mut SyntaxArena,
    rest: &[(&'static str, Syntax)],
) -> Vec<(&'static str, Syntax)> {
    let carrier = syntax.v("A");
    let level_one = syntax.ty(1);
    let inner = syntax.pi("_", carrier, level_one);
    let relation = syntax.pi("_", carrier, inner);
    let level_zero = syntax.ty(0);
    let mut parameters = Vec::with_capacity(2 + rest.len());
    parameters.push(("A", level_zero));
    parameters.push(("R", relation));
    parameters.extend_from_slice(rest);
    parameters
}

fn pi_description(syntax: &mut SyntaxArena, rest: Syntax) -> Syntax {
    let binders = described(syntax, &[]);
    syntax.pis(binders, rest)
}

fn motive_type(syntax: &mut SyntaxArena, scheme: QuotientScheme) -> Syntax {
    let quotient = quotient_of(syntax, scheme);
    let level_two = syntax.ty(2);
    syntax.pi("_", quotient, level_two)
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
    pub scheme: QuotientScheme,
    pub levels: [Level; 2], // `[carrier_level, relation_level]` matching scheme parameters 0 and 1
    pub carrier: TermHandle, // carrier type `A : Type levels[0]`
    pub relation: TermHandle, // relation `R : A -> A -> Type levels[1]`
}

impl QuotientFamily {
    /// Applies an identity lemma (`id_trans`, `id_sym`, `id_cancel`,
    /// `prop_is_set`, `box_prop`) at one universe `level`; these laws do not
    /// take the quotient's carrier.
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
        self.law(arena, self.scheme.quotient, Vec::new(), &[])
    }

    pub fn project(&self, arena: &mut TermArena, representative: TermHandle) -> TermHandle {
        self.law(arena, self.scheme.project, Vec::new(), &[representative])
    }

    pub fn sound(
        &self,
        arena: &mut TermArena,
        left: TermHandle,
        right: TermHandle,
        evidence: TermHandle,
    ) -> TermHandle {
        self.law(
            arena,
            self.scheme.sound,
            Vec::new(),
            &[left, right, evidence],
        )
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
        self.law(arena, self.scheme.effective, Vec::new(), &arguments)
    }

    pub fn coverage(&self, arena: &mut TermArena, element: TermHandle) -> TermHandle {
        self.law(arena, self.scheme.coverage, Vec::new(), &[element])
    }
}
