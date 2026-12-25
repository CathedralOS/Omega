use std::hash::{Hash, Hasher};

use crate::substitution::FastHasher;

use super::{Level, Sort, Term, TermHandle};

#[inline]
pub(super) fn mix64(accumulator: u64, value: u64) -> u64 {
    (accumulator.rotate_left(5) ^ value).wrapping_mul(0x517cc1b727220a95)
}

#[inline]
pub(super) fn finalize_hash(mut hash_state: u64) -> u64 {
    hash_state ^= hash_state >> 33;
    hash_state = hash_state.wrapping_mul(0xff51afd7ed558ccd);
    hash_state ^= hash_state >> 33;
    hash_state
}

#[inline]
pub(super) fn handle_bits(handle: TermHandle) -> u64 {
    u64::from(handle.arena_index()) | (u64::from(handle.generation()) << 32)
}

impl Term {
    #[inline]
    pub(crate) fn fast_hash(&self) -> u64 {
        let raw = match self {
            Term::Apply { function, argument } => {
                mix64(mix64(5, handle_bits(*function)), handle_bits(*argument))
            }
            Term::Pi { domain, codomain } => {
                mix64(mix64(3, handle_bits(*domain)), handle_bits(*codomain))
            }
            Term::Lambda { domain, body } => {
                mix64(mix64(4, handle_bits(*domain)), handle_bits(*body))
            }
            Term::Sigma { domain, codomain } => {
                mix64(mix64(6, handle_bits(*domain)), handle_bits(*codomain))
            }
            Term::Pair { first, second } => {
                mix64(mix64(7, handle_bits(*first)), handle_bits(*second))
            }
            Term::Fst { pair } => mix64(8, handle_bits(*pair)),
            Term::Snd { pair } => mix64(9, handle_bits(*pair)),
            Term::Id { ty, left, right } => mix64(
                mix64(mix64(14, handle_bits(*ty)), handle_bits(*left)),
                handle_bits(*right),
            ),
            Term::Refl { ty, value } => mix64(mix64(15, handle_bits(*ty)), handle_bits(*value)),
            Term::IdElim {
                motive,
                base,
                endpoint,
                proof,
            } => mix64(
                mix64(
                    mix64(mix64(16, handle_bits(*motive)), handle_bits(*base)),
                    handle_bits(*endpoint),
                ),
                handle_bits(*proof),
            ),
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => mix64(
                mix64(
                    mix64(mix64(13, handle_bits(*motive)), handle_bits(*zero_branch)),
                    handle_bits(*one_branch),
                ),
                handle_bits(*scrutinee),
            ),
            Term::EmptyElim { ty, scrutinee } => {
                mix64(mix64(18, handle_bits(*ty)), handle_bits(*scrutinee))
            }
            Term::Squash { ty } => mix64(19, handle_bits(*ty)),
            Term::SquashIntro { ty, value } => {
                mix64(mix64(20, handle_bits(*ty)), handle_bits(*value))
            }
            Term::SquashElim {
                proposition,
                function,
                scrutinee,
            } => mix64(
                mix64(mix64(21, handle_bits(*proposition)), handle_bits(*function)),
                handle_bits(*scrutinee),
            ),
            Term::Box { ty } => mix64(22, handle_bits(*ty)),
            Term::BoxIntro { ty, value } => mix64(mix64(23, handle_bits(*ty)), handle_bits(*value)),
            Term::BoxElim {
                motive,
                body,
                scrutinee,
            } => mix64(
                mix64(mix64(24, handle_bits(*motive)), handle_bits(*body)),
                handle_bits(*scrutinee),
            ),
            Term::Variable(index) => mix64(1, u64::from(*index)),
            Term::Sort(Sort::Type(Level::Constant(level))) => mix64(2, u64::from(*level)),
            Term::Sort(Sort::Strict(Level::Constant(level))) => mix64(26, u64::from(*level)),
            Term::Constant {
                declaration,
                levels,
            } if levels.is_empty() => mix64(25, u64::from(*declaration)),
            Term::Dummy
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::Empty
            | Term::Sort(Sort::Type(_) | Sort::Strict(_))
            | Term::Constant { .. } => self.fast_hash_slow(),
        };
        finalize_hash(raw)
    }

    #[inline(never)]
    fn fast_hash_slow(&self) -> u64 {
        let mut hasher = FastHasher::default();
        self.hash(&mut hasher);
        hasher.finish()
    }

    #[inline]
    pub(crate) fn fast_eq(&self, other: &Term) -> bool {
        match (self, other) {
            (
                Term::Apply {
                    function: f1,
                    argument: a1,
                },
                Term::Apply {
                    function: f2,
                    argument: a2,
                },
            ) => f1 == f2 && a1 == a2,
            (
                Term::Pi {
                    domain: d1,
                    codomain: c1,
                },
                Term::Pi {
                    domain: d2,
                    codomain: c2,
                },
            ) => d1 == d2 && c1 == c2,
            (
                Term::Lambda {
                    domain: d1,
                    body: b1,
                },
                Term::Lambda {
                    domain: d2,
                    body: b2,
                },
            ) => d1 == d2 && b1 == b2,
            (
                Term::Sigma {
                    domain: d1,
                    codomain: c1,
                },
                Term::Sigma {
                    domain: d2,
                    codomain: c2,
                },
            ) => d1 == d2 && c1 == c2,
            (
                Term::Pair {
                    first: f1,
                    second: s1,
                },
                Term::Pair {
                    first: f2,
                    second: s2,
                },
            ) => f1 == f2 && s1 == s2,
            (
                Term::Id {
                    ty: t1,
                    left: l1,
                    right: r1,
                },
                Term::Id {
                    ty: t2,
                    left: l2,
                    right: r2,
                },
            ) => t1 == t2 && l1 == l2 && r1 == r2,
            (Term::Refl { ty: t1, value: v1 }, Term::Refl { ty: t2, value: v2 }) => {
                t1 == t2 && v1 == v2
            }
            (
                Term::Constant {
                    declaration: d1,
                    levels: l1,
                },
                Term::Constant {
                    declaration: d2,
                    levels: l2,
                },
            ) if l1.is_empty() && l2.is_empty() => d1 == d2,
            _ => self == other,
        }
    }

    /// True when every child `TermHandle` has `arena_index() <= limit`.
    /// When `false`, this term cannot exist inside a frozen prefix of length `limit`.
    #[inline]
    pub(super) fn all_children_within(&self, limit: u32) -> bool {
        match self {
            Term::Apply { function, argument } => {
                function.arena_index() <= limit && argument.arena_index() <= limit
            }
            Term::Pi { domain, codomain } | Term::Sigma { domain, codomain } => {
                domain.arena_index() <= limit && codomain.arena_index() <= limit
            }
            Term::Lambda { domain, body } => {
                domain.arena_index() <= limit && body.arena_index() <= limit
            }
            Term::Pair { first, second } => {
                first.arena_index() <= limit && second.arena_index() <= limit
            }
            Term::Fst { pair } | Term::Snd { pair } => pair.arena_index() <= limit,
            Term::Squash { ty } | Term::Box { ty } => ty.arena_index() <= limit,
            Term::Refl { ty, value }
            | Term::SquashIntro { ty, value }
            | Term::BoxIntro { ty, value } => {
                ty.arena_index() <= limit && value.arena_index() <= limit
            }
            Term::EmptyElim { ty, scrutinee } => {
                ty.arena_index() <= limit && scrutinee.arena_index() <= limit
            }
            Term::Id { ty, left, right } => {
                ty.arena_index() <= limit
                    && left.arena_index() <= limit
                    && right.arena_index() <= limit
            }
            Term::SquashElim {
                proposition,
                function,
                scrutinee,
            } => {
                proposition.arena_index() <= limit
                    && function.arena_index() <= limit
                    && scrutinee.arena_index() <= limit
            }
            Term::BoxElim {
                motive,
                body,
                scrutinee,
            } => {
                motive.arena_index() <= limit
                    && body.arena_index() <= limit
                    && scrutinee.arena_index() <= limit
            }
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => {
                motive.arena_index() <= limit
                    && zero_branch.arena_index() <= limit
                    && one_branch.arena_index() <= limit
                    && scrutinee.arena_index() <= limit
            }
            Term::IdElim {
                motive,
                base,
                endpoint,
                proof,
            } => {
                motive.arena_index() <= limit
                    && base.arena_index() <= limit
                    && endpoint.arena_index() <= limit
                    && proof.arena_index() <= limit
            }
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::Empty
            | Term::Constant { .. } => true,
        }
    }
}
