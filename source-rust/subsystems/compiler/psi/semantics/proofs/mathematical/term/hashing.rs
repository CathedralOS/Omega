use std::hash::{Hash, Hasher};

use crate::substitution::FastHasher;

use super::{Level, Term, TermHandle};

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

// Hash the syntax, never a side-table offset. In particular, a newly inserted
// constant and its frozen copy must probe the same bucket after rehashing.
pub(super) fn constant_hash(declaration: u32, levels: &[Level]) -> u64 {
    let seed = mix64(25, u64::from(declaration));
    if levels.is_empty() {
        return seed;
    }
    let mut hasher = FastHasher::default();
    levels.hash(&mut hasher);
    mix64(seed, hasher.finish())
}

pub(super) fn sort_hash(strict: bool, level: &Level) -> u64 {
    let tag = if strict { 26 } else { 2 };
    if let Level::Constant(value) = level {
        return mix64(tag, u64::from(*value));
    }
    let mut hasher = FastHasher::default();
    level.hash(&mut hasher);
    mix64(tag, hasher.finish())
}

macro_rules! syntax_hash {
    ($($tag:literal $variant:ident { $($field:ident => $packed:ident : $binders:expr),* $(,)? })+) => {
        impl Term {
            #[inline]
            pub(crate) fn fast_hash(&self) -> u64 {
                hashing::finalize_hash(match self {
                    $(Self::$variant { $($field),* } => {
                        let hash = $tag;
                        $(let hash = hashing::mix64(hash, hashing::handle_bits(*$field));)*
                        hash
                    },)+
                    Self::Variable(index) => hashing::mix64(1, u64::from(*index)),
                    Self::Sort(sort) => hashing::sort_hash(sort.is_strict(), sort.level_ref()),
                    Self::Constant { declaration, levels } => hashing::constant_hash(*declaration, levels),
                    Self::Dummy => 0,
                    Self::Two => 10,
                    Self::TwoZero => 11,
                    Self::TwoOne => 12,
                    Self::Empty => 17,
                })
            }
        }

        impl KernelTerm {
            #[inline]
            pub(crate) fn stored_hash(self, columns: arena_prefix::LevelColumns) -> u64 {
                hashing::finalize_hash(match self {
                    $(Self::$variant { $($packed),* } => {
                        let hash = $tag;
                        $(let hash = hashing::mix64(hash, hashing::handle_bits($packed.handle()));)*
                        hash
                    },)+
                    Self::Variable(index) => hashing::mix64(1, u64::from(index)),
                    Self::Sort(sort) => columns.with_level(sort, |level| hashing::sort_hash(sort.is_strict(), level)),
                    Self::Constant { declaration, levels_start, levels_len } =>
                        hashing::constant_hash(declaration, columns.constant_levels(levels_start, levels_len)),
                    Self::Dummy => 0,
                    Self::Two => 10,
                    Self::TwoZero => 11,
                    Self::TwoOne => 12,
                    Self::Empty => 17,
                })
            }
        }
    };
}
pub(super) use syntax_hash;

impl Term {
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
            Term::EmptyEliminate { ty, scrutinee } => {
                ty.arena_index() <= limit && scrutinee.arena_index() <= limit
            }
            Term::Id { ty, left, right } => {
                ty.arena_index() <= limit
                    && left.arena_index() <= limit
                    && right.arena_index() <= limit
            }
            Term::SquashEliminate {
                proposition,
                function,
                scrutinee,
            } => {
                proposition.arena_index() <= limit
                    && function.arena_index() <= limit
                    && scrutinee.arena_index() <= limit
            }
            Term::BoxEliminate {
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
            Term::IdEliminate {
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
