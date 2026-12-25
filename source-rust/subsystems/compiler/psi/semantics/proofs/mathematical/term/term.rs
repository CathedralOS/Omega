// Core syntax (`Level`, `Sort`, `Term`) and hash-consed arena (`TermArena`) for
// the mathematical proof kernel.
//
// `TermArena` stores terms in two tiers: an optional immutable `FrozenTermPrefix`
// occupying 1-based generation-1 handles `1..=base_len`, followed by a local
// `Arena<Term>` delta whose handles are offset by `base_len`. Forking a delta
// over a sealed prefix shares all prefix terms, binding summaries, and intern
// tables in O(1) without copying per proof.
//
// While `all_valid_and_interned` holds, every inserted term is deduplicated
// through three specialized layers: direct leaf caches (`cached_*` and
// `zero_level_constants`), `BinaryInternTable` (12-byte `[first, second,
// kind|result]` slots for the six hot binary constructors so hits never touch
// the 40-byte `Term` vector), and `TermInternTable` (8-byte `[tag, index]`
// slots for all other constructors). Each slot also records a packed
// `BindingSummary` (`required_bindings` plus `has_level_params` and
// `has_constants` bits) so `shift`, `substitute`, `contains_free_variable`, and
// assumption-closure walks skip closed or constant-free subtrees in O(1).

// Scope boundary: `TermArena` owns term storage, hash-consing, binding
// summaries, and structural/shifted equality only. It does not enforce typing,
// universe scoping, or conversion (those live in `typing/` and `conversion/`).
// Inserting `Term::Dummy` or a term with an unresolved child permanently clears
// `all_valid_and_interned` and `prefix_id` on that arena, forcing structural
// equality and lookup paths to fall back to full DAG walks rather than trusting
// handle identity.

// Companion files: `levels.rs` implements iterative `Level` traits and normal
// forms; `substitution.rs` implements shifting, substitution, and instantiation;
// `shifted_correspondence_tests.rs` and the inline `intern_table_tests` module
// at the bottom of this file cover shifted equality, cycle rejection, and
// delta-over-prefix interning.

use std::hash::{Hash, Hasher};
use std::sync::Arc;

use arena::Arena;

use crate::substitution::FastHasher;

#[derive(record_storage::Record)]
pub enum Level {
    Constant(u32),
    Parameter(u32),
    Successor(Box<Level>),
    Maximum(Box<Level>, Box<Level>),
}

mod levels;
pub(crate) use levels::{instantiate_level, level_leq, levels_equal};

pub fn sorts_equal(left: &Sort, right: &Sort) -> bool {
    match (left, right) {
        (Sort::Type(left), Sort::Type(right)) | (Sort::Strict(left), Sort::Strict(right)) => {
            levels_equal(left, right)
        }
        _ => false,
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, record_storage::Record)]
pub enum Sort {
    Type(Level),
    Strict(Level),
}

impl Sort {
    #[inline]
    pub fn level_ref(&self) -> &Level {
        match self {
            Sort::Type(level) | Sort::Strict(level) => level,
        }
    }

    pub fn level(&self) -> Level {
        self.level_ref().clone()
    }

    pub fn is_strict(&self) -> bool {
        matches!(self, Sort::Strict(_))
    }
}

pub type TermHandle = arena::Handle<Term>;

#[derive(Clone, Debug, PartialEq, Eq, Hash, Default, record_storage::Record)]
pub enum Term {
    #[default]
    Dummy,
    Variable(u32),
    Sort(Sort),
    Pi {
        domain: TermHandle,
        codomain: TermHandle,
    },
    Lambda {
        domain: TermHandle,
        body: TermHandle,
    },
    Apply {
        function: TermHandle,
        argument: TermHandle,
    },
    Sigma {
        domain: TermHandle,
        codomain: TermHandle,
    },
    Pair {
        first: TermHandle,
        second: TermHandle,
    },
    Fst {
        pair: TermHandle,
    },
    Snd {
        pair: TermHandle,
    },
    Two,
    TwoZero,
    TwoOne,
    CaseTwo {
        motive: TermHandle,
        zero_branch: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
    },
    Id {
        ty: TermHandle,
        left: TermHandle,
        right: TermHandle,
    },
    Refl {
        ty: TermHandle,
        value: TermHandle,
    },
    IdElim {
        motive: TermHandle,
        base: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
    },
    Empty,
    EmptyElim {
        ty: TermHandle,
        scrutinee: TermHandle,
    },
    Squash {
        ty: TermHandle,
    },
    SquashIntro {
        ty: TermHandle,
        value: TermHandle,
    },
    SquashElim {
        proposition: TermHandle,
        function: TermHandle,
        scrutinee: TermHandle,
    },
    Box {
        ty: TermHandle,
    },
    BoxIntro {
        ty: TermHandle,
        value: TermHandle,
    },
    BoxElim {
        motive: TermHandle,
        body: TermHandle,
        scrutinee: TermHandle,
    },
    Constant {
        declaration: u32,
        levels: Vec<Level>,
    },
}

pub(crate) const MAX_SUBTERMS: usize = 4;

pub(crate) struct Subterms {
    handles: [TermHandle; MAX_SUBTERMS],
    binders: [u8; MAX_SUBTERMS],
    count: u8,
}

impl Subterms {
    #[inline]
    const fn empty() -> Self {
        Self {
            handles: [TermHandle::invalid(); MAX_SUBTERMS],
            binders: [0; MAX_SUBTERMS],
            count: 0,
        }
    }

    #[inline]
    const fn one(first: (TermHandle, u8)) -> Self {
        Self {
            handles: [
                first.0,
                TermHandle::invalid(),
                TermHandle::invalid(),
                TermHandle::invalid(),
            ],
            binders: [first.1, 0, 0, 0],
            count: 1,
        }
    }

    #[inline]
    const fn two(first: (TermHandle, u8), second: (TermHandle, u8)) -> Self {
        Self {
            handles: [
                first.0,
                second.0,
                TermHandle::invalid(),
                TermHandle::invalid(),
            ],
            binders: [first.1, second.1, 0, 0],
            count: 2,
        }
    }

    #[inline]
    const fn three(
        first: (TermHandle, u8),
        second: (TermHandle, u8),
        third: (TermHandle, u8),
    ) -> Self {
        Self {
            handles: [first.0, second.0, third.0, TermHandle::invalid()],
            binders: [first.1, second.1, third.1, 0],
            count: 3,
        }
    }

    #[inline]
    const fn four(
        first: (TermHandle, u8),
        second: (TermHandle, u8),
        third: (TermHandle, u8),
        fourth: (TermHandle, u8),
    ) -> Self {
        Self {
            handles: [first.0, second.0, third.0, fourth.0],
            binders: [first.1, second.1, third.1, fourth.1],
            count: 4,
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.count as usize
    }

    #[inline]
    pub(crate) fn handle(&self, index: usize) -> TermHandle {
        self.handles[index]
    }

    #[inline]
    pub(crate) fn binders(&self, index: usize) -> u32 {
        u32::from(self.binders[index])
    }

    #[inline]
    pub(crate) fn iter(
        &self,
    ) -> impl DoubleEndedIterator<Item = (TermHandle, u32)> + ExactSizeIterator + '_ {
        let len = self.count as usize;
        self.handles[..len]
            .iter()
            .zip(self.binders[..len].iter())
            .map(|(&handle, &binders)| (handle, u32::from(binders)))
    }
}

impl Term {
    /// Visit the immediate subterms in their constructor's order.
    pub fn children(&self) -> impl Iterator<Item = TermHandle> {
        let subterms = self.subterms();
        (0..subterms.len()).map(move |index| subterms.handles[index])
    }

    #[inline]
    pub(crate) fn is_leaf(&self) -> bool {
        matches!(
            self,
            Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::Empty
                | Term::Constant { .. }
        )
    }

    /// Each immediate subterm with the number of binders this term puts
    /// around it, in the constructor's order.
    pub fn bound_children(&self) -> impl Iterator<Item = (TermHandle, u32)> {
        let subterms = self.subterms();
        (0..subterms.len())
            .map(move |index| (subterms.handles[index], u32::from(subterms.binders[index])))
    }

    /// The same term former around other subterms, one per slot in order.
    pub fn rebuilt(&self, children: &[TermHandle]) -> Term {
        self.with_children(children)
    }
}

macro_rules! subterms_tuple {
    ($a:expr) => {
        Subterms::one($a)
    };
    ($a:expr, $b:expr) => {
        Subterms::two($a, $b)
    };
    ($a:expr, $b:expr, $c:expr) => {
        Subterms::three($a, $b, $c)
    };
    ($a:expr, $b:expr, $c:expr, $d:expr) => {
        Subterms::four($a, $b, $c, $d)
    };
}

macro_rules! term_layout {
($($variant:ident { $($field:ident : $binders:expr),* $(,)? })+) => {
    impl Term {
        #[inline]
        pub(crate) fn subterms(&self) -> Subterms {
            match self {
                $(Term::$variant { $($field),* } => subterms_tuple!($((*$field, $binders)),*),)+
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::Empty
                | Term::Constant { .. } => Subterms::empty(),
            }
        }

        fn payloads_equal(&self, other: &Term) -> bool {
            match (self, other) {
                $((Term::$variant { .. }, Term::$variant { .. }) => true,)+
                (Term::Variable(left), Term::Variable(right)) => left == right,
                (Term::Sort(left), Term::Sort(right)) => left == right,
                (Term::Constant { declaration: left, levels: left_levels },
                 Term::Constant { declaration: right, levels: right_levels }) => {
                    left == right && left_levels == right_levels
                }
                (Term::Two, Term::Two)
                | (Term::TwoZero, Term::TwoZero)
                | (Term::TwoOne, Term::TwoOne)
                | (Term::Empty, Term::Empty) => true,
                _ => false,
            }
        }

        pub(crate) fn with_children(&self, children: &[TermHandle]) -> Term {
            debug_assert_eq!(
                children.len(),
                self.subterms().len(),
                "every slot of a term takes exactly one child"
            );
            let mut next = children.iter().copied();
            match self {
                $(Term::$variant { .. } => Term::$variant {
                    $($field: next.next().expect("one child per term slot")),*
                },)+
                Term::Dummy
                | Term::Variable(_)
                | Term::Sort(_)
                | Term::Two
                | Term::TwoZero
                | Term::TwoOne
                | Term::Empty
                | Term::Constant { .. } => self.clone(),
            }
        }
    }
};
}

term_layout! {
    Pi { domain: 0, codomain: 1 }
    Lambda { domain: 0, body: 1 }
    Apply { function: 0, argument: 0 }
    Sigma { domain: 0, codomain: 1 }
    Pair { first: 0, second: 0 }
    Fst { pair: 0 }
    Snd { pair: 0 }
    CaseTwo { motive: 0, zero_branch: 0, one_branch: 0, scrutinee: 0 }
    Id { ty: 0, left: 0, right: 0 }
    Refl { ty: 0, value: 0 }
    IdElim { motive: 0, base: 0, endpoint: 0, proof: 0 }
    EmptyElim { ty: 0, scrutinee: 0 }
    Squash { ty: 0 }
    SquashIntro { ty: 0, value: 0 }
    SquashElim { proposition: 0, function: 0, scrutinee: 0 }
    Box { ty: 0 }
    BoxIntro { ty: 0, value: 0 }
    BoxElim { motive: 0, body: 0, scrutinee: 0 }
}
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_PREFIX_ID: AtomicU64 = AtomicU64::new(1);

const MAX_DIRECT_CONSTANTS: usize = 8192;

#[derive(Clone, Copy)]
struct BindingSummary {
    required_bindings: u32, // Strict upper bound on free De Bruijn indices (`0` means closed).
    /// `0` when absent/invalid. Otherwise bits `0..30` hold the 1-based handle
    /// generation (`< 2^30`), bit 30 holds `has_constants`, and bit 31 holds
    /// `has_level_params`.
    meta: u32,
}

impl BindingSummary {
    const HAS_LEVEL_PARAMS_BIT: u32 = 1u32 << 31;
    const HAS_CONSTANTS_BIT: u32 = 1u32 << 30;
    const FLAGS_MASK: u32 = Self::HAS_LEVEL_PARAMS_BIT | Self::HAS_CONSTANTS_BIT;
    const GENERATION_MASK: u32 = !Self::FLAGS_MASK;
    const NONE: Self = Self {
        required_bindings: 0,
        meta: 0,
    };

    #[inline]
    const fn new(
        generation: u32,
        required_bindings: u32,
        has_level_params: bool,
        has_constants: bool,
    ) -> Self {
        if generation == 0 || (generation & Self::FLAGS_MASK) != 0 {
            Self::NONE
        } else {
            Self {
                required_bindings,
                meta: generation
                    | if has_level_params {
                        Self::HAS_LEVEL_PARAMS_BIT
                    } else {
                        0
                    }
                    | if has_constants {
                        Self::HAS_CONSTANTS_BIT
                    } else {
                        0
                    },
            }
        }
    }

    #[inline]
    const fn for_generation(self, generation: u32) -> Option<(u32, bool, bool)> {
        if self.meta != 0 && (self.meta & Self::GENERATION_MASK) == generation {
            Some((
                self.required_bindings,
                (self.meta & Self::HAS_LEVEL_PARAMS_BIT) != 0,
                (self.meta & Self::HAS_CONSTANTS_BIT) != 0,
            ))
        } else {
            None
        }
    }

    #[inline]
    const fn for_gen1(self) -> Option<(u32, bool, bool)> {
        if (self.meta & Self::GENERATION_MASK) == 1 {
            Some((
                self.required_bindings,
                (self.meta & Self::HAS_LEVEL_PARAMS_BIT) != 0,
                (self.meta & Self::HAS_CONSTANTS_BIT) != 0,
            ))
        } else {
            None
        }
    }

    /// Combines two generation-1 child summaries directly in registers without
    /// unpacking and re-packing flag booleans.
    #[inline]
    const fn combine_gen1(self, other: Self, other_binders: u32) -> Self {
        if ((self.meta & Self::GENERATION_MASK) == 1) & ((other.meta & Self::GENERATION_MASK) == 1)
        {
            let second_req = other.required_bindings.saturating_sub(other_binders);
            let required_bindings = if self.required_bindings >= second_req {
                self.required_bindings
            } else {
                second_req
            };
            Self {
                required_bindings,
                meta: self.meta | other.meta,
            }
        } else {
            Self::NONE
        }
    }
}

#[inline]
fn mix64(accumulator: u64, value: u64) -> u64 {
    (accumulator.rotate_left(5) ^ value).wrapping_mul(0x517cc1b727220a95)
}

#[inline]
fn finalize_hash(mut hash_state: u64) -> u64 {
    hash_state ^= hash_state >> 33;
    hash_state = hash_state.wrapping_mul(0xff51afd7ed558ccd);
    hash_state ^= hash_state >> 33;
    hash_state
}

#[inline]
fn handle_bits(handle: TermHandle) -> u64 {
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
    fn all_children_within(&self, limit: u32) -> bool {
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

#[inline]
const fn intern_tag(hash: u64) -> u32 {
    ((hash >> 32) as u32) | 1
}

/// Compact open-addressed hash-consing table storing `[tag, arena_index]`
/// (8 bytes per slot, zero-initialized via `alloc_zeroed`) instead of
/// duplicating 40-byte `Term` keys.
#[derive(Clone, Default)]
struct TermInternTable {
    /// `[tag, index]` where `tag == 0` marks an empty slot and `index` is the
    /// 1-based `arena_index` of an append-only interned `TermHandle` (gen 1).
    slots: Vec<[u32; 2]>, // Always power-of-2 length (or empty); kept <= 70% load.
    len: usize, // Count of occupied slots in `slots`.
    /// Slot positions dirtied since the last clear when sparse clearing beats
    /// zeroing the whole table (`dirty_limit > 0`).
    dirty: Vec<u32>,
    dirty_limit: usize, // `0` disables sparse tracking and falls back to full `slots.fill`.
}

impl TermInternTable {
    fn with_capacity(expected_entries: usize) -> Self {
        if expected_entries == 0 {
            return Self::default();
        }
        let min_slots = expected_entries.saturating_mul(10).div_ceil(7).max(64);
        let cap = min_slots.next_power_of_two();
        Self {
            slots: vec![[0u32; 2]; cap],
            len: 0,
            dirty: Vec::new(),
            dirty_limit: 0,
        }
    }

    #[inline]
    fn record_dirty(&mut self, pos: usize) {
        if self.dirty.len() < self.dirty_limit {
            self.dirty.push(pos as u32);
        } else if self.dirty_limit != 0 {
            self.dirty_limit = 0;
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn find(&self, hash: u64, mut matches: impl FnMut(u32) -> bool) -> Option<TermHandle> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let tag = intern_tag(hash);
        let mut slot_pos = (hash as usize) & mask;
        loop {
            let [slot_tag, slot_index] = self.slots[slot_pos];
            if slot_tag == 0 {
                return None;
            }
            if slot_tag == tag && matches(slot_index) {
                return Some(TermHandle::from_parts(slot_index, 1));
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    /// Probes the table once, returning `Ok(handle)` on a hit or `Err(Some(pos))`
    /// with the exact empty slot ready for direct insertion when no grow is needed.
    #[inline]
    fn find_or_slot(
        &self,
        hash: u64,
        mut matches: impl FnMut(u32) -> bool,
    ) -> Result<TermHandle, Option<usize>> {
        if self.slots.is_empty() {
            return Err(None);
        }
        let mask = self.slots.len() - 1;
        let tag = intern_tag(hash);
        let mut slot_pos = (hash as usize) & mask;
        loop {
            let [slot_tag, slot_index] = self.slots[slot_pos];
            if slot_tag == 0 {
                let fits = (self.len + 1) * 10 <= self.slots.len() * 7;
                return Err(fits.then_some(slot_pos));
            }
            if slot_tag == tag && matches(slot_index) {
                return Ok(TermHandle::from_parts(slot_index, 1));
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[inline]
    fn insert_at_or_grow(
        &mut self,
        hash: u64,
        index: u32,
        empty_slot: Option<usize>,
        hash_of_index: impl FnMut(u32) -> u64,
    ) {
        if let Some(slot_pos) = empty_slot {
            debug_assert!(self.slots[slot_pos][0] == 0);
            self.slots[slot_pos] = [intern_tag(hash), index];
            self.len += 1;
            self.record_dirty(slot_pos);
        } else {
            self.insert_unique_cold(hash, index, hash_of_index);
        }
    }

    #[cold]
    #[inline(never)]
    fn insert_unique_cold(&mut self, hash: u64, index: u32, hash_of_index: impl FnMut(u32) -> u64) {
        self.insert_unique(hash, index, hash_of_index);
    }

    #[inline]
    fn insert_unique(&mut self, hash: u64, index: u32, hash_of_index: impl FnMut(u32) -> u64) {
        if self.slots.is_empty() || (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow(hash_of_index);
        }
        let mask = self.slots.len() - 1;
        let tag = intern_tag(hash);
        let mut slot_pos = (hash as usize) & mask;
        loop {
            if self.slots[slot_pos][0] == 0 {
                self.slots[slot_pos] = [tag, index];
                self.len += 1;
                self.record_dirty(slot_pos);
                return;
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self, mut hash_of_index: impl FnMut(u32) -> u64) {
        let new_cap = if self.slots.is_empty() {
            64
        } else {
            self.slots.len() * 2
        };
        let mask = new_cap - 1;
        let mut next = vec![[0u32; 2]; new_cap];
        for &slot in &self.slots {
            if slot[0] == 0 {
                continue;
            }
            let hash = hash_of_index(slot[1]);
            let mut slot_pos = (hash as usize) & mask;
            while next[slot_pos][0] != 0 {
                slot_pos = (slot_pos + 1) & mask;
            }
            next[slot_pos] = slot;
        }
        self.slots = next;
        self.dirty.clear();
        self.dirty_limit = 0;
    }

    #[inline]
    fn clear_retain_capacity(&mut self) {
        if self.slots.len() > 2048 {
            self.slots = Vec::new();
            self.len = 0;
            self.dirty = Vec::new();
            self.dirty_limit = 0;
            return;
        }
        if self.len != 0 {
            if self.dirty_limit != 0 {
                for &slot_pos in &self.dirty {
                    self.slots[slot_pos as usize] = [0u32; 2];
                }
            } else {
                self.slots.fill([0u32; 2]);
            }
            self.len = 0;
            self.dirty.clear();
            self.dirty_limit = if self.slots.len() > 128 {
                self.slots.len() / 8
            } else {
                0
            };
        }
    }

    fn iter_indices(&self) -> impl Iterator<Item = u32> + '_ {
        self.slots
            .iter()
            .filter(|slot| slot[0] != 0)
            .map(|slot| slot[1])
    }
}

const BINARY_KIND_APPLY: u32 = 0;
const BINARY_KIND_PI: u32 = 1;
const BINARY_KIND_LAMBDA: u32 = 2;
const BINARY_KIND_REFL: u32 = 3;
const BINARY_KIND_SIGMA: u32 = 4;
const BINARY_KIND_PAIR: u32 = 5;
const BINARY_KIND_SHIFT: u32 = 29;
const BINARY_RESULT_MASK: u32 = (1u32 << BINARY_KIND_SHIFT) - 1;

#[inline]
const fn pack_binary_slot(kind: u32, first: u32, second: u32, result: u32) -> [u32; 3] {
    [
        first,
        second,
        (kind << BINARY_KIND_SHIFT) | (result & BINARY_RESULT_MASK),
    ]
}

#[inline]
const fn binary_slot_kind(slot: [u32; 3]) -> u32 {
    slot[2] >> BINARY_KIND_SHIFT
}

#[inline]
const fn binary_slot_result(slot: [u32; 3]) -> u32 {
    slot[2] & BINARY_RESULT_MASK
}

const BINARY_KIND_HASH: [u64; 6] = [
    0,
    0x9e37_79b9_7f4a_7c15,
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(2),
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(3),
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(4),
    0x9e37_79b9_7f4a_7c15u64.wrapping_mul(5),
];

#[inline]
const fn hash_binary_key(kind: u32, first: u32, second: u32) -> usize {
    let mut hash_state =
        ((first as u64) | ((second as u64) << 32)) ^ BINARY_KIND_HASH[kind as usize];
    hash_state ^= hash_state >> 30;
    hash_state = hash_state.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    hash_state ^= hash_state >> 27;
    hash_state as usize
}

/// Inline 12-byte open-addressed hash-consing table for the six binary term
/// constructors (`Apply`, `Pi`, `Lambda`, `Refl`, `Sigma`, `Pair`).
///
/// Storing `[first, second, kind_and_result]` as `[u32; 3]` avoids touching the
/// 40-byte `Term` backing vector on hits and growth while allowing zero-filled
/// allocation via `alloc_zeroed`.
#[derive(Clone, Default)]
struct BinaryInternTable {
    /// `[first, second, kind_and_result]` where `first == 0` marks an empty slot.
    slots: Vec<[u32; 3]>, // Always power-of-2 length (or empty); kept <= 50% load.
    len: usize, // Count of occupied slots in `slots`.
    /// Slot positions dirtied since the last clear when sparse clearing beats
    /// zeroing the whole table (`dirty_limit > 0`).
    dirty: Vec<u32>,
    dirty_limit: usize, // `0` disables sparse tracking and falls back to full `slots.fill`.
}

impl BinaryInternTable {
    fn with_capacity(expected_entries: usize) -> Self {
        if expected_entries == 0 {
            return Self::default();
        }
        let min_slots = expected_entries.saturating_mul(2).max(64);
        let cap = min_slots.next_power_of_two();
        Self {
            slots: vec![[0u32; 3]; cap],
            len: 0,
            dirty: Vec::new(),
            dirty_limit: 0,
        }
    }

    #[inline]
    fn record_dirty(&mut self, pos: usize) {
        if self.dirty.len() < self.dirty_limit {
            self.dirty.push(pos as u32);
        } else if self.dirty_limit != 0 {
            self.dirty_limit = 0;
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn find_with_hash(
        &self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
    ) -> Option<TermHandle> {
        let slots = self.slots.as_slice();
        if slots.is_empty() {
            return None;
        }
        let mask = slots.len() - 1;
        let mut slot_pos = hash & mask;
        loop {
            let slot = slots[slot_pos];
            if slot[0] == 0 {
                return None;
            }
            if slot[0] == first && slot[1] == second && binary_slot_kind(slot) == kind {
                return Some(TermHandle::from_parts(binary_slot_result(slot), 1));
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[inline]
    fn find_or_slot_with_hash(
        &self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
    ) -> Result<TermHandle, Option<usize>> {
        let slots = self.slots.as_slice();
        if slots.is_empty() {
            return Err(None);
        }
        let mask = slots.len() - 1;
        let mut slot_pos = hash & mask;
        loop {
            let slot = slots[slot_pos];
            if slot[0] == 0 {
                let fits = (self.len + 1) * 2 <= slots.len();
                return Err(fits.then_some(slot_pos));
            }
            if slot[0] == first && slot[1] == second && binary_slot_kind(slot) == kind {
                return Ok(TermHandle::from_parts(binary_slot_result(slot), 1));
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[inline]
    fn insert_at_or_grow_with_hash(
        &mut self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
        result: u32,
        empty_slot: Option<usize>,
    ) {
        if let Some(slot_pos) = empty_slot {
            debug_assert!(self.slots[slot_pos][0] == 0);
            self.slots[slot_pos] = pack_binary_slot(kind, first, second, result);
            self.len += 1;
            self.record_dirty(slot_pos);
        } else {
            self.insert_unique_cold_with_hash(hash, kind, first, second, result);
        }
    }

    #[cold]
    #[inline(never)]
    fn insert_unique_cold_with_hash(
        &mut self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
        result: u32,
    ) {
        self.insert_unique_with_hash(hash, kind, first, second, result);
    }

    #[inline]
    fn insert_unique_with_hash(
        &mut self,
        hash: usize,
        kind: u32,
        first: u32,
        second: u32,
        result: u32,
    ) {
        if self.slots.is_empty() || (self.len + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot_pos = hash & mask;
        loop {
            if self.slots[slot_pos][0] == 0 {
                self.slots[slot_pos] = pack_binary_slot(kind, first, second, result);
                self.len += 1;
                self.record_dirty(slot_pos);
                return;
            }
            slot_pos = (slot_pos + 1) & mask;
        }
    }

    #[inline]
    fn insert_unique(&mut self, kind: u32, first: u32, second: u32, result: u32) {
        let hash = hash_binary_key(kind, first, second);
        self.insert_unique_with_hash(hash, kind, first, second, result);
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_cap = if self.slots.is_empty() {
            64
        } else {
            self.slots.len() * 2
        };
        let mask = new_cap - 1;
        let mut next = vec![[0u32; 3]; new_cap];
        for &slot in &self.slots {
            if slot[0] == 0 {
                continue;
            }
            let mut slot_pos = hash_binary_key(binary_slot_kind(slot), slot[0], slot[1]) & mask;
            while next[slot_pos][0] != 0 {
                slot_pos = (slot_pos + 1) & mask;
            }
            next[slot_pos] = slot;
        }
        self.slots = next;
        self.dirty.clear();
        self.dirty_limit = 0;
    }

    #[inline]
    fn clear_retain_capacity(&mut self) {
        if self.slots.len() > 2048 {
            self.slots = Vec::new();
            self.len = 0;
            self.dirty = Vec::new();
            self.dirty_limit = 0;
            return;
        }
        if self.len != 0 {
            if self.dirty_limit != 0 {
                for &slot_pos in &self.dirty {
                    self.slots[slot_pos as usize] = [0u32; 3];
                }
            } else {
                self.slots.fill([0u32; 3]);
            }
            self.len = 0;
            self.dirty.clear();
            self.dirty_limit = if self.slots.len() > 128 {
                self.slots.len() / 8
            } else {
                0
            };
        }
    }

    fn iter_slots(&self) -> impl Iterator<Item = [u32; 3]> + '_ {
        self.slots.iter().copied().filter(|slot| slot[0] != 0)
    }
}

/// Immutable snapshot of a sealed, valid, hash-consed [`TermArena`] prefix.
///
/// Instantiating a [`TermArena`] from an `Arc<FrozenTermPrefix>` shares the
/// prefix's term storage, binding summaries, and hash-consing table in O(1)
/// instead of cloning thousands of terms and a hash map per proof evidence.
#[derive(Clone)]
pub(crate) struct FrozenTermPrefix {
    prefix_id: u64,
    terms: Vec<Term>,
    binding_requirements: Vec<BindingSummary>,
    intern: TermInternTable,
    binary_intern: BinaryInternTable,
    cached_two: Option<TermHandle>,
    cached_two_zero: Option<TermHandle>,
    cached_two_one: Option<TermHandle>,
    cached_empty: Option<TermHandle>,
    cached_type_zero: Option<TermHandle>,
    cached_strict_zero: Option<TermHandle>,
    cached_vars: [Option<TermHandle>; 16],
    zero_level_constants: Vec<Option<TermHandle>>,
}

impl FrozenTermPrefix {
    pub(crate) fn prefix_id(&self) -> u64 {
        self.prefix_id
    }

    pub(crate) fn len(&self) -> u32 {
        self.terms.len() as u32
    }

    pub(crate) fn all_constants_below(&self, decl_limit: usize) -> bool {
        self.terms.iter().all(|term| match term {
            Term::Constant { declaration, .. } => (*declaration as usize) < decl_limit,
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::Empty
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. } => true,
        })
    }
}

#[derive(Clone)]
pub struct TermArena {
    /// Last completed scope-zero substitution in this append-only arena.
    /// Derived syntax only. Handles can repeat after any delta reset.
    pub(super) substitution_prefix: Option<super::substitution::SubstitutionPrefix>,
    /// Optional immutable sealed prefix occupying 1-based handles `1..=base_len`
    /// (generation 1). Local slots in `terms` start at `base_len + 1`.
    base: Option<Arc<FrozenTermPrefix>>,
    base_len: u32,
    terms: Arena<Term>,
    /// Constructor-derived syntax only: `(generation, required_bindings, has_level_params)`.
    /// Indexed by 1-based local slot `(handle.arena_index() - base_len) as usize`.
    /// Missing summaries after decoding, or from unresolved children, retain ordinary remapping traversal.
    binding_requirements: Vec<BindingSummary>,
    /// Hash-consing table for valid, non-dummy terms inserted into the local delta.
    intern: TermInternTable,
    /// Inline hash-consing table for the six binary term constructors.
    binary_intern: BinaryInternTable,
    /// True while every slot in `terms` came from inserting a non-dummy term whose
    /// children already resolved to valid earlier handles in this arena. When true,
    /// the arena is acyclic, dummy-free, and canonically hash-consed.
    all_valid_and_interned: bool,
    /// Kernel-internal tag authenticating that slots `0..prefix_len` came verbatim
    /// from a sealed checked prefix arena (0 when unsealed or decoded).
    prefix_id: u64,
    /// Direct handles for the most common leaves, avoiding hashing on lookup and insert.
    cached_two: Option<TermHandle>,
    cached_two_zero: Option<TermHandle>,
    cached_two_one: Option<TermHandle>,
    cached_empty: Option<TermHandle>,
    cached_type_zero: Option<TermHandle>,
    cached_strict_zero: Option<TermHandle>,
    cached_vars: [Option<TermHandle>; 16],
    /// Direct table for zero-level `Term::Constant { declaration, levels: [] }` handles
    /// with `declaration >= base_zero_level_constants_len`.
    zero_level_constants: Vec<Option<TermHandle>>,
}

impl std::fmt::Debug for TermArena {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TermArena")
            .field("base_len", &self.base_len())
            .field("terms", &self.terms)
            .finish()
    }
}

impl PartialEq for TermArena {
    fn eq(&self, other: &Self) -> bool {
        match (&self.base, &other.base) {
            (None, None) => self.terms == other.terms,
            (Some(left), Some(right)) if Arc::ptr_eq(left, right) => self.terms == other.terms,
            _ => {
                let len = self.len();
                if len != other.len() {
                    return false;
                }
                (1..=len).all(|index| {
                    let handle = TermHandle::from_parts(index as u32, 1);
                    self.try_node(handle) == other.try_node(handle)
                })
            }
        }
    }
}

impl Eq for TermArena {}

impl record_storage::Record for TermArena {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| match &self.base {
            None => self.terms.write(output),
            Some(base) => {
                let mut flat = Arena::with_capacity(base.terms.len() + self.terms.len());
                for term in &base.terms {
                    flat.insert(term.clone());
                }
                for term in self.terms.storage_slice() {
                    flat.insert(term.clone());
                }
                flat.write(output)
            }
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let terms = Arena::<Term>::read(input)?;
            Ok(Self {
                base: None,
                base_len: 0,
                terms,
                binding_requirements: Vec::new(),
                intern: TermInternTable::default(),
                binary_intern: BinaryInternTable::default(),
                all_valid_and_interned: false,
                prefix_id: 0,
                substitution_prefix: None,
                cached_two: None,
                cached_two_zero: None,
                cached_two_one: None,
                cached_empty: None,
                cached_type_zero: None,
                cached_strict_zero: None,
                cached_vars: [None; 16],
                zero_level_constants: Vec::new(),
            })
        })
    }
}

impl TermArena {
    pub fn new() -> Self {
        Self {
            base: None,
            base_len: 0,
            terms: Arena::new(),
            binding_requirements: Vec::new(),
            intern: TermInternTable::default(),
            binary_intern: BinaryInternTable::default(),
            all_valid_and_interned: true,
            prefix_id: 0,
            substitution_prefix: None,
            cached_two: None,
            cached_two_zero: None,
            cached_two_one: None,
            cached_empty: None,
            cached_type_zero: None,
            cached_strict_zero: None,
            cached_vars: [None; 16],
            zero_level_constants: Vec::new(),
        }
    }

    #[inline]
    fn base_len(&self) -> usize {
        self.base_len as usize
    }

    #[inline]
    pub fn base_len_u32(&self) -> u32 {
        self.base_len
    }

    #[inline]
    pub(crate) fn delta_len(&self) -> usize {
        self.terms.len()
    }

    #[inline]
    fn base_zero_level_constants_len(&self) -> usize {
        self.base
            .as_ref()
            .map_or(0, |base| base.zero_level_constants.len())
    }

    #[inline]
    fn push_term(&mut self, term: Term) -> TermHandle {
        let local = self.terms.insert(term);
        debug_assert!(!self.all_valid_and_interned || local.generation() == 1);
        let base_len = self.base_len;
        if base_len == 0 {
            local
        } else {
            TermHandle::from_parts(base_len + local.arena_index(), local.generation())
        }
    }

    #[inline]
    pub fn is_all_valid_and_interned(&self) -> bool {
        self.all_valid_and_interned
    }

    pub(crate) fn prefix_id(&self) -> u64 {
        self.prefix_id
    }

    /// Flattens this valid, hash-consed arena into a single immutable
    /// [`FrozenTermPrefix`] with a fresh monotonic `prefix_id`.
    #[cfg(test)]
    pub(crate) fn seal_frozen_prefix(&self) -> Arc<FrozenTermPrefix> {
        self.clone().into_frozen_prefix()
    }

    /// Snapshots a flat (`base.is_none()`) valid interned arena into a frozen
    /// prefix by copying its intern slot arrays directly without re-hashing.
    pub(crate) fn snapshot_flat_frozen_prefix(&self) -> Arc<FrozenTermPrefix> {
        assert!(
            self.base.is_none(),
            "snapshot_flat_frozen_prefix requires a flat arena with no base prefix"
        );
        assert!(
            self.all_valid_and_interned,
            "only valid interned arenas may be sealed as checked prefixes"
        );
        assert_eq!(
            self.terms.len(),
            self.terms.storage_slice().len(),
            "sealed prefix arenas cannot contain freed slots"
        );
        let total_len = self.terms.len();
        let terms = self.terms.storage_slice().to_vec();
        let mut binding_requirements = self.binding_requirements.clone();
        binding_requirements.resize(total_len + 1, BindingSummary::NONE);
        let intern = TermInternTable {
            slots: self.intern.slots.clone(),
            len: self.intern.len,
            dirty: Vec::new(),
            dirty_limit: 0,
        };
        let binary_intern = BinaryInternTable {
            slots: self.binary_intern.slots.clone(),
            len: self.binary_intern.len,
            dirty: Vec::new(),
            dirty_limit: 0,
        };
        let prefix_id = NEXT_PREFIX_ID.fetch_add(1, Ordering::Relaxed);
        Arc::new(FrozenTermPrefix {
            prefix_id,
            terms,
            binding_requirements,
            intern,
            binary_intern,
            cached_two: self.cached_two,
            cached_two_zero: self.cached_two_zero,
            cached_two_one: self.cached_two_one,
            cached_empty: self.cached_empty,
            cached_type_zero: self.cached_type_zero,
            cached_strict_zero: self.cached_strict_zero,
            cached_vars: self.cached_vars,
            zero_level_constants: self.zero_level_constants.clone(),
        })
    }

    pub(crate) fn into_frozen_prefix(mut self) -> Arc<FrozenTermPrefix> {
        assert!(
            self.all_valid_and_interned,
            "only valid interned arenas may be sealed as checked prefixes"
        );
        assert_eq!(
            self.terms.len(),
            self.terms.storage_slice().len(),
            "sealed prefix arenas cannot contain freed slots"
        );
        let base_len = self.base_len();
        let total_len = base_len + self.terms.len();
        let Some(base) = self.base.take() else {
            let terms = self.terms.storage_slice().to_vec();
            let mut binding_requirements = self.binding_requirements;
            binding_requirements.resize(total_len + 1, BindingSummary::NONE);
            let mut intern = self.intern;
            intern.dirty = Vec::new();
            intern.dirty_limit = 0;
            let mut binary_intern = self.binary_intern;
            binary_intern.dirty = Vec::new();
            binary_intern.dirty_limit = 0;
            let prefix_id = NEXT_PREFIX_ID.fetch_add(1, Ordering::Relaxed);
            return Arc::new(FrozenTermPrefix {
                prefix_id,
                terms,
                binding_requirements,
                intern,
                binary_intern,
                cached_two: self.cached_two,
                cached_two_zero: self.cached_two_zero,
                cached_two_one: self.cached_two_one,
                cached_empty: self.cached_empty,
                cached_type_zero: self.cached_type_zero,
                cached_strict_zero: self.cached_strict_zero,
                cached_vars: self.cached_vars,
                zero_level_constants: self.zero_level_constants,
            });
        };

        let mut terms = Vec::with_capacity(total_len);
        terms.extend_from_slice(&base.terms);
        terms.extend_from_slice(self.terms.storage_slice());

        let mut binding_requirements = vec![BindingSummary::NONE; total_len + 1];
        let copy_len = base.binding_requirements.len().min(base_len + 1);
        binding_requirements[..copy_len].copy_from_slice(&base.binding_requirements[..copy_len]);
        for (local_slot, &summary) in self.binding_requirements.iter().enumerate().skip(1) {
            let global_slot = base_len + local_slot;
            if global_slot < binding_requirements.len() {
                binding_requirements[global_slot] = summary;
            }
        }

        let mut zero_level_constants =
            Vec::with_capacity(base.zero_level_constants.len() + self.zero_level_constants.len());
        zero_level_constants.extend_from_slice(&base.zero_level_constants);
        zero_level_constants.extend_from_slice(&self.zero_level_constants);

        let total_intern = base.intern.len() + self.intern.len();
        let desired_intern_cap = total_intern
            .saturating_mul(10)
            .div_ceil(7)
            .max(64)
            .next_power_of_two();
        let mut intern = if base.intern.slots.len() >= desired_intern_cap {
            TermInternTable {
                slots: base.intern.slots.clone(),
                len: base.intern.len(),
                dirty: Vec::new(),
                dirty_limit: 0,
            }
        } else {
            let mut table = TermInternTable::with_capacity(total_intern);
            for entry_index in base.intern.iter_indices() {
                let hash = terms[(entry_index - 1) as usize].fast_hash();
                table.insert_unique(hash, entry_index, |slot_index| {
                    terms[(slot_index - 1) as usize].fast_hash()
                });
            }
            table
        };

        let total_binary = base.binary_intern.len() + self.binary_intern.len();
        let desired_binary_cap = total_binary.saturating_mul(2).max(64).next_power_of_two();
        let mut binary_intern = if base.binary_intern.slots.len() >= desired_binary_cap {
            BinaryInternTable {
                slots: base.binary_intern.slots.clone(),
                len: base.binary_intern.len(),
                dirty: Vec::new(),
                dirty_limit: 0,
            }
        } else {
            let mut table = BinaryInternTable::with_capacity(total_binary);
            for slot in base.binary_intern.iter_slots() {
                table.insert_unique(
                    binary_slot_kind(slot),
                    slot[0],
                    slot[1],
                    binary_slot_result(slot),
                );
            }
            table
        };

        for slot in self.binary_intern.iter_slots() {
            binary_intern.insert_unique(
                binary_slot_kind(slot),
                slot[0],
                slot[1],
                binary_slot_result(slot),
            );
        }
        for entry_index in self.intern.iter_indices() {
            let term = &terms[(entry_index - 1) as usize];
            // Promote any zero-level constants that fell through to `self.intern`
            // because their slot was `None` in the base prefix's table.
            if let Term::Constant {
                declaration,
                levels,
            } = term
                && levels.is_empty()
                && (*declaration as usize) < MAX_DIRECT_CONSTANTS
            {
                let slot = *declaration as usize;
                if slot >= zero_level_constants.len() {
                    zero_level_constants.resize(slot + 1, None);
                }
                zero_level_constants[slot] = Some(TermHandle::from_parts(entry_index, 1));
            } else {
                let hash = term.fast_hash();
                intern.insert_unique(hash, entry_index, |slot_index| {
                    terms[(slot_index - 1) as usize].fast_hash()
                });
            }
        }
        let prefix_id = NEXT_PREFIX_ID.fetch_add(1, Ordering::Relaxed);
        Arc::new(FrozenTermPrefix {
            prefix_id,
            terms,
            binding_requirements,
            intern,
            binary_intern,
            cached_two: self.cached_two,
            cached_two_zero: self.cached_two_zero,
            cached_two_one: self.cached_two_one,
            cached_empty: self.cached_empty,
            cached_type_zero: self.cached_type_zero,
            cached_strict_zero: self.cached_strict_zero,
            cached_vars: self.cached_vars,
            zero_level_constants,
        })
    }

    /// Creates a fresh delta arena sharing `prefix` without copying any of its
    /// terms, binding summaries, or hash-consing table.
    pub(crate) fn from_frozen_prefix(prefix: Arc<FrozenTermPrefix>) -> Self {
        let mut arena = Self {
            base: None,
            base_len: 0,
            terms: Arena::with_capacity(64),
            binding_requirements: Vec::with_capacity(65),
            intern: TermInternTable::default(),
            binary_intern: BinaryInternTable::default(),
            all_valid_and_interned: true,
            prefix_id: 0,
            substitution_prefix: None,
            cached_two: None,
            cached_two_zero: None,
            cached_two_one: None,
            cached_empty: None,
            cached_type_zero: None,
            cached_strict_zero: None,
            cached_vars: [None; 16],
            zero_level_constants: Vec::new(),
        };
        arena.reset_to_frozen_prefix(prefix);
        arena
    }

    /// Clears local delta terms and intern tables while keeping the current
    /// frozen prefix binding and bounded buffer capacities.
    pub fn clear_local_terms_retain_capacity(&mut self) {
        self.substitution_prefix = None;
        if self.terms.len() > 2048 {
            self.terms = Arena::with_capacity(64);
        } else {
            self.terms.reset_retain_capacity();
        }
        if self.binding_requirements.capacity() > 2048 {
            self.binding_requirements = Vec::with_capacity(65);
        } else {
            self.binding_requirements.clear();
        }
        self.binding_requirements.push(BindingSummary::NONE);
        self.intern.clear_retain_capacity();
        self.binary_intern.clear_retain_capacity();
        if self.zero_level_constants.capacity() > 512 {
            self.zero_level_constants = Vec::new();
        } else {
            self.zero_level_constants.clear();
        }
    }

    /// Resets this delta arena to share `prefix`, reusing its local backing
    /// buffers instead of reallocating or growing hash-consing tables per proof.
    pub(crate) fn reset_to_frozen_prefix(&mut self, prefix: Arc<FrozenTermPrefix>) {
        self.clear_local_terms_retain_capacity();
        self.prefix_id = prefix.prefix_id;
        self.base_len = prefix.terms.len() as u32;
        self.cached_two = prefix.cached_two;
        self.cached_two_zero = prefix.cached_two_zero;
        self.cached_two_one = prefix.cached_two_one;
        self.cached_empty = prefix.cached_empty;
        self.cached_type_zero = prefix.cached_type_zero;
        self.cached_strict_zero = prefix.cached_strict_zero;
        self.cached_vars = prefix.cached_vars;
        self.base = Some(prefix);
        self.all_valid_and_interned = true;
    }

    /// Resets this arena to an empty, valid, hash-consed state while retaining
    /// its local backing buffers up to a bounded cap.
    pub fn reset_empty(&mut self) {
        self.clear_local_terms_retain_capacity();
        self.base = None;
        self.base_len = 0;
        self.prefix_id = 0;
        self.all_valid_and_interned = true;
        self.cached_two = None;
        self.cached_two_zero = None;
        self.cached_two_one = None;
        self.cached_empty = None;
        self.cached_type_zero = None;
        self.cached_strict_zero = None;
        self.cached_vars = [None; 16];
    }

    #[inline]
    fn record_summary_raw(&mut self, handle: TermHandle, entry: BindingSummary) {
        let local_slot = (handle.arena_index() as usize) - self.base_len();
        if local_slot == self.binding_requirements.len() {
            self.binding_requirements.push(entry);
        } else {
            self.record_summary_raw_cold(local_slot, entry);
        }
    }

    #[cold]
    fn record_summary_raw_cold(&mut self, local_slot: usize, entry: BindingSummary) {
        if local_slot >= self.binding_requirements.len() {
            self.binding_requirements
                .resize(local_slot + 1, BindingSummary::NONE);
        }
        self.binding_requirements[local_slot] = entry;
    }

    #[inline]
    fn record_summary(&mut self, handle: TermHandle, summary: Option<(u32, u32, bool, bool)>) {
        let entry = match summary {
            Some((generation, required_bindings, has_level_params, has_constants)) => {
                BindingSummary::new(
                    generation,
                    required_bindings,
                    has_level_params,
                    has_constants,
                )
            }
            None => BindingSummary::NONE,
        };
        self.record_summary_raw(handle, entry);
    }

    /// Reads the raw generation-1 [`BindingSummary`] for a non-zero `idx` when
    /// `self.all_valid_and_interned` holds. Returns `None` if `idx` is out of range.
    #[inline]
    fn gen1_summary_raw(&self, idx: u32, local_len: usize) -> Option<BindingSummary> {
        let base_len = self.base_len;
        if idx <= base_len {
            let base = self.base.as_ref()?;
            return Some(base.binding_requirements[idx as usize]);
        }
        let local_idx = (idx - base_len) as usize;
        if local_idx > local_len {
            return None;
        }
        Some(
            self.binding_requirements
                .get(local_idx)
                .copied()
                .unwrap_or(BindingSummary::NONE),
        )
    }

    #[inline]
    const fn build_binary_term(kind: u32, first: TermHandle, second: TermHandle) -> Term {
        match kind {
            BINARY_KIND_APPLY => Term::Apply {
                function: first,
                argument: second,
            },
            BINARY_KIND_PI => Term::Pi {
                domain: first,
                codomain: second,
            },
            BINARY_KIND_LAMBDA => Term::Lambda {
                domain: first,
                body: second,
            },
            BINARY_KIND_REFL => Term::Refl {
                ty: first,
                value: second,
            },
            BINARY_KIND_SIGMA => Term::Sigma {
                domain: first,
                codomain: second,
            },
            _ => Term::Pair { first, second },
        }
    }

    #[inline(never)]
    fn insert_interned_binary_kind(
        &mut self,
        kind: u32,
        first: TermHandle,
        second: TermHandle,
        second_binders: u32,
    ) -> TermHandle {
        let first_idx = first.arena_index();
        let second_idx = second.arena_index();
        if self.all_valid_and_interned
            && first_idx != 0
            && second_idx != 0
            && first.generation() == 1
            && second.generation() == 1
        {
            let hash = hash_binary_key(kind, first_idx, second_idx);
            let base_len = self.base_len;
            if first_idx <= base_len
                && second_idx <= base_len
                && let Some(base) = &self.base
                && let Some(existing) = base
                    .binary_intern
                    .find_with_hash(hash, kind, first_idx, second_idx)
            {
                return existing;
            }
            let empty_slot = match self
                .binary_intern
                .find_or_slot_with_hash(hash, kind, first_idx, second_idx)
            {
                Ok(existing) => return existing,
                Err(slot) => slot,
            };
            let local_len = self.terms.storage_slice().len();
            if let (Some(first_summary), Some(second_summary)) = (
                self.gen1_summary_raw(first_idx, local_len),
                self.gen1_summary_raw(second_idx, local_len),
            ) {
                let term = Self::build_binary_term(kind, first, second);
                let handle = self.push_term(term);
                let result_idx = handle.arena_index();
                if result_idx <= BINARY_RESULT_MASK {
                    self.binary_intern.insert_at_or_grow_with_hash(
                        hash, kind, first_idx, second_idx, result_idx, empty_slot,
                    );
                } else {
                    let local_terms = self.terms.storage_slice();
                    let full_hash = local_terms[(result_idx - base_len - 1) as usize].fast_hash();
                    self.intern
                        .insert_unique(full_hash, result_idx, |entry_index| {
                            local_terms[(entry_index - base_len - 1) as usize].fast_hash()
                        });
                }
                let combined = first_summary.combine_gen1(second_summary, second_binders);
                self.record_summary_raw(handle, combined);
                return handle;
            }
            let term = Self::build_binary_term(kind, first, second);
            self.all_valid_and_interned = false;
            self.prefix_id = 0;
            let handle = self.push_term(term);
            self.record_summary_raw(handle, BindingSummary::NONE);
            return handle;
        }
        self.insert_non_interned_fallback(Self::build_binary_term(kind, first, second))
    }

    #[cold]
    #[inline(never)]
    fn insert_non_interned_fallback(&mut self, term: Term) -> TermHandle {
        self.all_valid_and_interned = false;
        self.prefix_id = 0;
        self.insert(term)
    }

    #[inline]
    pub fn insert_apply(&mut self, function: TermHandle, argument: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_APPLY, function, argument, 0)
    }

    #[inline]
    pub fn insert_pi(&mut self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_PI, domain, codomain, 1)
    }

    #[inline]
    pub fn insert_lambda(&mut self, domain: TermHandle, body: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_LAMBDA, domain, body, 1)
    }

    #[inline]
    pub fn insert_refl(&mut self, ty: TermHandle, value: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_REFL, ty, value, 0)
    }

    #[inline]
    pub fn insert_sigma(&mut self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_SIGMA, domain, codomain, 1)
    }

    #[inline]
    pub fn insert_pair(&mut self, first: TermHandle, second: TermHandle) -> TermHandle {
        self.insert_interned_binary_kind(BINARY_KIND_PAIR, first, second, 0)
    }

    #[inline]
    pub fn insert_variable(&mut self, index: u32) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(&Some(handle)) = self.cached_vars.get(index as usize)
        {
            return handle;
        }
        self.insert(Term::Variable(index))
    }

    #[inline]
    pub fn insert_constant(&mut self, declaration: u32) -> TermHandle {
        if self.all_valid_and_interned {
            let slot = declaration as usize;
            let base_zlc_len = self.base_zero_level_constants_len();
            if slot < base_zlc_len {
                if let Some(base) = &self.base
                    && let Some(handle) = base.zero_level_constants[slot]
                {
                    return handle;
                }
            } else if let Some(&Some(handle)) = self.zero_level_constants.get(slot - base_zlc_len) {
                return handle;
            }
        }
        self.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        })
    }

    #[inline]
    pub fn insert_two(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_two
        {
            return handle;
        }
        self.insert(Term::Two)
    }

    #[inline]
    pub fn insert_two_zero(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_two_zero
        {
            return handle;
        }
        self.insert(Term::TwoZero)
    }

    #[inline]
    pub fn insert_two_one(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_two_one
        {
            return handle;
        }
        self.insert(Term::TwoOne)
    }

    #[inline]
    pub fn insert_type_zero(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_type_zero
        {
            return handle;
        }
        self.insert(Term::Sort(Sort::Type(Level::Constant(0))))
    }

    #[inline]
    pub fn insert_strict_zero(&mut self) -> TermHandle {
        if self.all_valid_and_interned
            && let Some(handle) = self.cached_strict_zero
        {
            return handle;
        }
        self.insert(Term::Sort(Sort::Strict(Level::Constant(0))))
    }

    pub fn insert(&mut self, term: Term) -> TermHandle {
        let mut precomputed_hash: Option<u64> = None;
        let mut empty_intern_slot: Option<usize> = None;
        if self.all_valid_and_interned {
            match &term {
                &Term::Apply { function, argument } => {
                    return self.insert_interned_binary_kind(
                        BINARY_KIND_APPLY,
                        function,
                        argument,
                        0,
                    );
                }
                &Term::Pi { domain, codomain } => {
                    return self.insert_interned_binary_kind(BINARY_KIND_PI, domain, codomain, 1);
                }
                &Term::Lambda { domain, body } => {
                    return self.insert_interned_binary_kind(BINARY_KIND_LAMBDA, domain, body, 1);
                }
                &Term::Refl { ty, value } => {
                    return self.insert_interned_binary_kind(BINARY_KIND_REFL, ty, value, 0);
                }
                &Term::Sigma { domain, codomain } => {
                    return self.insert_interned_binary_kind(
                        BINARY_KIND_SIGMA,
                        domain,
                        codomain,
                        1,
                    );
                }
                &Term::Pair { first, second } => {
                    return self.insert_interned_binary_kind(BINARY_KIND_PAIR, first, second, 0);
                }
                &Term::Id { ty, left, right } => {
                    let hash = finalize_hash(mix64(
                        mix64(mix64(14, handle_bits(ty)), handle_bits(left)),
                        handle_bits(right),
                    ));
                    let base_len = self.base_len;
                    if ty.arena_index() <= base_len
                        && left.arena_index() <= base_len
                        && right.arena_index() <= base_len
                        && let Some(base) = &self.base
                        && let Some(existing) = base.intern.find(hash, |entry_index| {
                            matches!(
                                base.terms[(entry_index - 1) as usize],
                                Term::Id {
                                    ty: node_ty,
                                    left: node_left,
                                    right: node_right,
                                } if node_ty == ty && node_left == left && node_right == right
                            )
                        })
                    {
                        return existing;
                    }
                    let local_terms = self.terms.storage_slice();
                    let empty_slot = match self.intern.find_or_slot(hash, |entry_index| {
                        matches!(
                            local_terms[(entry_index - base_len - 1) as usize],
                            Term::Id {
                                ty: node_ty,
                                left: node_left,
                                right: node_right,
                            } if node_ty == ty && node_left == left && node_right == right
                        )
                    }) {
                        Ok(existing) => return existing,
                        Err(slot) => slot,
                    };
                    let ty_idx = ty.arena_index();
                    let left_idx = left.arena_index();
                    let right_idx = right.arena_index();
                    if ty_idx != 0
                        && left_idx != 0
                        && right_idx != 0
                        && ty.generation() == 1
                        && left.generation() == 1
                        && right.generation() == 1
                    {
                        let local_len = self.terms.storage_slice().len();
                        if let (Some(ts), Some(ls), Some(rs)) = (
                            self.gen1_summary_raw(ty_idx, local_len),
                            self.gen1_summary_raw(left_idx, local_len),
                            self.gen1_summary_raw(right_idx, local_len),
                        ) {
                            let handle = self.push_term(term);
                            let local_terms = self.terms.storage_slice();
                            self.intern.insert_at_or_grow(
                                hash,
                                handle.arena_index(),
                                empty_slot,
                                |entry_index| {
                                    local_terms[(entry_index - base_len - 1) as usize].fast_hash()
                                },
                            );
                            let combined = ts.combine_gen1(ls, 0).combine_gen1(rs, 0);
                            self.record_summary_raw(handle, combined);
                            return handle;
                        }
                    }
                    self.all_valid_and_interned = false;
                    self.prefix_id = 0;
                    let handle = self.push_term(term);
                    self.record_summary_raw(handle, BindingSummary::NONE);
                    return handle;
                }
                Term::Two => {
                    if let Some(handle) = self.cached_two {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_two = Some(handle);
                    return handle;
                }
                Term::TwoZero => {
                    if let Some(handle) = self.cached_two_zero {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_two_zero = Some(handle);
                    return handle;
                }
                Term::TwoOne => {
                    if let Some(handle) = self.cached_two_one {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_two_one = Some(handle);
                    return handle;
                }
                Term::Empty => {
                    if let Some(handle) = self.cached_empty {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_empty = Some(handle);
                    return handle;
                }
                Term::Sort(Sort::Type(Level::Constant(0))) => {
                    if let Some(handle) = self.cached_type_zero {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_type_zero = Some(handle);
                    return handle;
                }
                Term::Sort(Sort::Strict(Level::Constant(0))) => {
                    if let Some(handle) = self.cached_strict_zero {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    self.cached_strict_zero = Some(handle);
                    return handle;
                }
                &Term::Variable(index) if (index as usize) < self.cached_vars.len() => {
                    let slot = index as usize;
                    if let Some(handle) = self.cached_vars[slot] {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(
                        handle,
                        Some((handle.generation(), index + 1, false, false)),
                    );
                    self.cached_vars[slot] = Some(handle);
                    return handle;
                }
                Term::Constant {
                    declaration,
                    levels,
                } if levels.is_empty() && (*declaration as usize) < MAX_DIRECT_CONSTANTS => {
                    let slot = *declaration as usize;
                    let base_zlc_len = self.base_zero_level_constants_len();
                    if slot < base_zlc_len {
                        if let Some(base) = &self.base
                            && let Some(handle) = base.zero_level_constants[slot]
                        {
                            return handle;
                        }
                        let hash = term.fast_hash();
                        let base_len = self.base_len;
                        let local_terms = self.terms.storage_slice();
                        match self.intern.find_or_slot(hash, |entry_index| {
                            local_terms[(entry_index - base_len - 1) as usize].fast_eq(&term)
                        }) {
                            Ok(existing) => return existing,
                            Err(empty) => empty_intern_slot = empty,
                        }
                        precomputed_hash = Some(hash);
                    } else {
                        let local_slot = slot - base_zlc_len;
                        if let Some(&Some(handle)) = self.zero_level_constants.get(local_slot) {
                            return handle;
                        }
                        let handle = self.push_term(term);
                        self.record_summary(handle, Some((handle.generation(), 0, false, true)));
                        if local_slot >= self.zero_level_constants.len() {
                            self.zero_level_constants.resize(local_slot + 1, None);
                        }
                        self.zero_level_constants[local_slot] = Some(handle);
                        return handle;
                    }
                }
                Term::Dummy => {
                    self.all_valid_and_interned = false;
                    self.prefix_id = 0;
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false, false)));
                    return handle;
                }
                Term::Variable(_)
                | Term::Sort(_)
                | Term::Fst { .. }
                | Term::Snd { .. }
                | Term::CaseTwo { .. }
                | Term::IdElim { .. }
                | Term::EmptyElim { .. }
                | Term::Squash { .. }
                | Term::SquashIntro { .. }
                | Term::SquashElim { .. }
                | Term::Box { .. }
                | Term::BoxIntro { .. }
                | Term::BoxElim { .. }
                | Term::Constant { .. } => {
                    let hash = term.fast_hash();
                    let base_len = self.base_len;
                    if let Some(base) = &self.base
                        && term.all_children_within(base_len)
                        && let Some(existing) = base.intern.find(hash, |entry_index| {
                            base.terms[(entry_index - 1) as usize].fast_eq(&term)
                        })
                    {
                        return existing;
                    }
                    let local_terms = self.terms.storage_slice();
                    match self.intern.find_or_slot(hash, |entry_index| {
                        local_terms[(entry_index - base_len - 1) as usize].fast_eq(&term)
                    }) {
                        Ok(existing) => return existing,
                        Err(empty) => empty_intern_slot = empty,
                    }
                    precomputed_hash = Some(hash);
                }
            }
        } else if matches!(term, Term::Dummy) {
            let handle = self.push_term(term);
            self.record_summary(handle, Some((handle.generation(), 0, false, false)));
            return handle;
        }

        let (all_children_valid, required, has_level_params, has_constants) =
            self.inspect_children_for_insert(&term);
        if !all_children_valid {
            self.all_valid_and_interned = false;
            self.prefix_id = 0;
        }
        let handle = self.push_term(term);
        if self.all_valid_and_interned {
            let base_len = self.base_len;
            let local_terms = self.terms.storage_slice();
            let hash = precomputed_hash.unwrap_or_else(|| {
                local_terms[(handle.arena_index() - base_len - 1) as usize].fast_hash()
            });
            self.intern.insert_at_or_grow(
                hash,
                handle.arena_index(),
                empty_intern_slot,
                |entry_index| local_terms[(entry_index - base_len - 1) as usize].fast_hash(),
            );
        }
        let summary = match (required, has_level_params, has_constants) {
            (Some(required), Some(has_level_params), Some(has_constants)) => Some((
                handle.generation(),
                required,
                has_level_params,
                has_constants,
            )),
            _ => None,
        };
        self.record_summary(handle, summary);
        handle
    }

    #[inline]
    fn child_summary_for_insert(&self, child: TermHandle) -> Result<Option<(u32, bool, bool)>, ()> {
        let entry_index = child.arena_index();
        if entry_index == 0 {
            return Err(());
        }
        let base_len = self.base_len;
        if entry_index <= base_len {
            if child.generation() != 1 {
                return Err(());
            }
            let base = self.base.as_ref().ok_or(())?;
            return Ok(base.binding_requirements[entry_index as usize].for_gen1());
        }
        let local_idx = (entry_index - base_len) as usize;
        if self.all_valid_and_interned {
            if child.generation() != 1 || local_idx > self.terms.storage_slice().len() {
                return Err(());
            }
            let entry = self
                .binding_requirements
                .get(local_idx)
                .copied()
                .unwrap_or(BindingSummary::NONE);
            return Ok(entry.for_gen1());
        }
        self.child_summary_slow(child)
    }

    #[cold]
    #[inline(never)]
    fn child_summary_slow(&self, child: TermHandle) -> Result<Option<(u32, bool, bool)>, ()> {
        let entry_index = child.arena_index();
        let base_len = self.base_len;
        if self
            .terms
            .try_get(TermHandle::from_parts(
                entry_index - base_len,
                child.generation(),
            ))
            .is_none()
        {
            return Err(());
        }
        Ok(self.raw_binding_summary(child))
    }

    #[inline]
    fn inspect_children_for_insert(
        &self,
        term: &Term,
    ) -> (bool, Option<u32>, Option<bool>, Option<bool>) {
        macro_rules! check_children {
            ($(($child:expr, $binders:expr)),+ $(,)?) => {{
                let mut required = Some(0u32);
                let mut has_level_params = Some(false);
                let mut has_constants = Some(false);
                $(
                    match self.child_summary_for_insert($child) {
                        Err(()) => return (false, None, None, None),
                        Ok(Some((child_required, child_has_levels, child_has_constants))) => {
                            if let Some(accumulator) = required {
                                required = Some(accumulator.max(child_required.saturating_sub($binders)));
                            }
                            if let Some(accumulator) = has_level_params {
                                has_level_params = Some(accumulator || child_has_levels);
                            }
                            if let Some(accumulator) = has_constants {
                                has_constants = Some(accumulator || child_has_constants);
                            }
                        }
                        Ok(None) => {
                            required = None;
                            has_level_params = None;
                            has_constants = None;
                        }
                    }
                )+
                (true, required, has_level_params, has_constants)
            }};
        }
        match term {
            Term::Apply { function, argument } => check_children!((*function, 0), (*argument, 0)),
            Term::Pi { domain, codomain } | Term::Sigma { domain, codomain } => {
                check_children!((*domain, 0), (*codomain, 1))
            }
            Term::Lambda { domain, body } => check_children!((*domain, 0), (*body, 1)),
            Term::Pair { first, second } => check_children!((*first, 0), (*second, 0)),
            Term::Fst { pair } | Term::Snd { pair } => check_children!((*pair, 0)),
            Term::Squash { ty } | Term::Box { ty } => check_children!((*ty, 0)),
            Term::Refl { ty, value }
            | Term::SquashIntro { ty, value }
            | Term::BoxIntro { ty, value } => check_children!((*ty, 0), (*value, 0)),
            Term::EmptyElim { ty, scrutinee } => check_children!((*ty, 0), (*scrutinee, 0)),
            Term::Id { ty, left, right } => check_children!((*ty, 0), (*left, 0), (*right, 0)),
            Term::SquashElim {
                proposition,
                function,
                scrutinee,
            } => check_children!((*proposition, 0), (*function, 0), (*scrutinee, 0)),
            Term::BoxElim {
                motive,
                body,
                scrutinee,
            } => check_children!((*motive, 0), (*body, 0), (*scrutinee, 0)),
            Term::CaseTwo {
                motive,
                zero_branch,
                one_branch,
                scrutinee,
            } => check_children!(
                (*motive, 0),
                (*zero_branch, 0),
                (*one_branch, 0),
                (*scrutinee, 0)
            ),
            Term::IdElim {
                motive,
                base,
                endpoint,
                proof,
            } => check_children!((*motive, 0), (*base, 0), (*endpoint, 0), (*proof, 0)),
            Term::Variable(index) => (true, index.checked_add(1), Some(false), Some(false)),
            Term::Sort(Sort::Type(level) | Sort::Strict(level)) => (
                true,
                Some(0),
                Some(level.parameter_arity() > 0),
                Some(false),
            ),
            Term::Constant { levels, .. } => (
                true,
                Some(0),
                Some(levels.iter().any(|level| level.parameter_arity() > 0)),
                Some(true),
            ),
            Term::Dummy | Term::Two | Term::TwoZero | Term::TwoOne | Term::Empty => {
                (true, Some(0), Some(false), Some(false))
            }
        }
    }

    #[inline]
    fn raw_binding_summary(&self, term: TermHandle) -> Option<(u32, bool, bool)> {
        let entry_index = term.arena_index() as usize;
        let base_len = self.base_len as usize;
        let entry = if entry_index <= base_len {
            *self.base.as_ref()?.binding_requirements.get(entry_index)?
        } else {
            *self.binding_requirements.get(entry_index - base_len)?
        };
        entry.for_generation(term.generation())
    }

    #[inline]
    fn binding_summary(&self, term: TermHandle) -> Option<(u32, bool, bool)> {
        // `TermArena` never frees slots, and `binding_requirements[0]` is `NONE`,
        // so `entry.valid && entry.generation == term.generation()` already
        // authenticates the complete handle without touching `terms`.
        let summary = self.raw_binding_summary(term)?;
        debug_assert!(self.try_node(term).is_some());
        Some(summary)
    }

    #[inline]
    pub(crate) fn required_bindings(&self, term: TermHandle) -> Option<u32> {
        self.binding_summary(term).map(|(required, _, _)| required)
    }

    #[inline]
    pub(super) fn has_level_params(&self, term: TermHandle) -> Option<bool> {
        self.binding_summary(term)
            .map(|(_, has_params, _)| has_params)
    }

    #[inline]
    pub(crate) fn has_constants(&self, term: TermHandle) -> Option<bool> {
        self.binding_summary(term)
            .map(|(_, _, has_constants)| has_constants)
    }

    /// Skip the tree walk when the constructor's recorded bound rules out this
    /// variable. Terms without a usable bound need the full scan.
    pub fn contains_free_variable(&self, term: TermHandle, index: u32) -> bool {
        if self
            .required_bindings(term)
            .is_some_and(|required| required <= index)
        {
            return false;
        }
        let mut inline_stack = [(TermHandle::invalid(), 0u32); 16];
        inline_stack[0] = (term, index);
        let mut inline_len = 1usize;
        let mut overflow = Vec::new();
        while let Some((term, index)) = if !overflow.is_empty() {
            overflow.pop()
        } else if inline_len > 0 {
            inline_len -= 1;
            Some(inline_stack[inline_len])
        } else {
            None
        } {
            let node = self.node(term);
            if let Term::Variable(position) = node {
                if *position == index {
                    return true;
                }
                continue;
            }
            for (child, binders) in node.subterms().iter().rev() {
                if let Some(nested) = index.checked_add(binders)
                    && !self
                        .required_bindings(child)
                        .is_some_and(|required| required <= nested)
                {
                    if inline_len < inline_stack.len() && overflow.is_empty() {
                        inline_stack[inline_len] = (child, nested);
                        inline_len += 1;
                    } else {
                        overflow.push((child, nested));
                    }
                }
            }
        }
        false
    }

    pub fn apply_arguments(
        &mut self,
        function: TermHandle,
        arguments: &[TermHandle],
    ) -> TermHandle {
        let mut spine = function;
        for &argument in arguments {
            spine = self.insert_apply(spine, argument);
        }
        spine
    }

    /// The type of a tuple of `components`, nested to the right:
    /// `Σ c0 (Σ c1 c2)`. No component depends on another, so each is shifted
    /// past the binders of the components before it. One component is its
    /// own type. None when empty.
    pub fn product_type(&mut self, components: &[TermHandle]) -> Option<TermHandle> {
        let (&last, before) = components.split_last()?;
        let mut ty = last;
        for &domain in before.iter().rev() {
            let codomain = crate::substitution::shift(self, ty, 0, 1);
            ty = self.insert_sigma(domain, codomain);
        }
        Some(ty)
    }

    /// A tuple of `components` in the shape [`Self::product_type`] gives
    /// its type. None when empty.
    pub fn tuple(&mut self, components: &[TermHandle]) -> Option<TermHandle> {
        let (&last, before) = components.split_last()?;
        let mut tuple = last;
        for &first in before.iter().rev() {
            tuple = self.insert_pair(first, tuple);
        }
        Some(tuple)
    }

    /// Component `position` of a tuple of `count` components in the shape
    /// [`Self::product_type`] gives: `position` second projections, then a
    /// first projection unless the component is the last.
    pub fn tuple_component(
        &mut self,
        tuple: TermHandle,
        position: usize,
        count: usize,
    ) -> TermHandle {
        let mut term = tuple;
        for _ in 0..position {
            term = self.insert(Term::Snd { pair: term });
        }
        if position + 1 < count {
            term = self.insert(Term::Fst { pair: term });
        }
        term
    }

    pub fn apply_binary(
        &mut self,
        relation: TermHandle,
        left: TermHandle,
        right: TermHandle,
    ) -> TermHandle {
        self.apply_arguments(relation, &[left, right])
    }

    pub fn get(&self, handle: TermHandle) -> Term {
        self.node(handle).clone()
    }

    #[inline]
    pub fn get_ref(&self, handle: TermHandle) -> &Term {
        self.node(handle)
    }

    #[cold]
    #[inline(never)]
    fn stale_prefix_handle(handle: TermHandle) -> ! {
        panic!(
            "stale TermHandle in frozen prefix: index={}, generation={}",
            handle.arena_index(),
            handle.generation()
        );
    }

    #[inline]
    pub(crate) fn node(&self, handle: TermHandle) -> &Term {
        let entry_index = handle.arena_index();
        let base_len = self.base_len;
        let offset = entry_index.wrapping_sub(1);
        if offset < base_len {
            if handle.generation() == 1
                && let Some(base) = &self.base
            {
                return &base.terms[offset as usize];
            }
            Self::stale_prefix_handle(handle);
        }
        if self.all_valid_and_interned && entry_index > base_len && handle.generation() == 1 {
            let local_idx = (entry_index - base_len - 1) as usize;
            if let Some(term) = self.terms.storage_slice().get(local_idx) {
                return term;
            }
        }
        self.node_slow(handle)
    }

    #[cold]
    #[inline(never)]
    fn node_slow(&self, handle: TermHandle) -> &Term {
        let entry_index = handle.arena_index();
        let base_len = self.base_len;
        if base_len > 0 && entry_index > base_len {
            self.terms.get(TermHandle::from_parts(
                entry_index - base_len,
                handle.generation(),
            ))
        } else {
            self.terms.get(handle)
        }
    }

    #[inline]
    pub(crate) fn try_node(&self, handle: TermHandle) -> Option<&Term> {
        let entry_index = handle.arena_index();
        if entry_index == 0 {
            return None;
        }
        let base_len = self.base_len;
        if entry_index <= base_len {
            if handle.generation() == 1
                && let Some(base) = &self.base
            {
                return Some(&base.terms[(entry_index - 1) as usize]);
            }
            return None;
        }
        if self.all_valid_and_interned {
            return (handle.generation() == 1)
                .then(|| {
                    self.terms
                        .storage_slice()
                        .get((entry_index - base_len - 1) as usize)
                })
                .flatten();
        }
        self.try_node_slow(handle)
    }

    #[cold]
    #[inline(never)]
    fn try_node_slow(&self, handle: TermHandle) -> Option<&Term> {
        let entry_index = handle.arena_index();
        let base_len = self.base_len;
        if base_len > 0 {
            self.terms.try_get(TermHandle::from_parts(
                entry_index - base_len,
                handle.generation(),
            ))
        } else {
            self.terms.try_get(handle)
        }
    }

    pub fn len(&self) -> usize {
        self.base_len() + self.terms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn structurally_equal(&self, left: TermHandle, right: TermHandle) -> bool {
        if self.all_valid_and_interned && self.try_node(left).is_some() {
            if left == right {
                return true;
            }
            if self.try_node(right).is_some() {
                return false;
            }
        }
        self.structurally_equal_shifted(left, right, 0)
    }

    /// Structural equality for well-formed acyclic DAG terms (checked by the kernel),
    /// short-circuiting identical handles in O(1) to avoid re-traversing shared subtrees.
    #[inline]
    pub(crate) fn structurally_equal_dag(&self, left: TermHandle, right: TermHandle) -> bool {
        if left == right {
            return true;
        }
        if self.all_valid_and_interned {
            return false;
        }
        self.structurally_equal_dag_slow(left, right)
    }

    #[cold]
    #[inline(never)]
    fn structurally_equal_dag_slow(&self, left: TermHandle, right: TermHandle) -> bool {
        let mut pending = vec![(left, right)];
        let mut complete = FlatSmallSet::<(TermHandle, TermHandle)>::new();
        while let Some((current_left, current_right)) = pending.pop() {
            if current_left == current_right || !complete.insert((current_left, current_right)) {
                continue;
            }
            let left_node = self.node(current_left);
            let right_node = self.node(current_right);
            if !left_node.payloads_equal(right_node) {
                return false;
            }
            for ((lc, _), (rc, _)) in left_node
                .subterms()
                .iter()
                .zip(right_node.subterms().iter())
                .rev()
            {
                if lc != rc {
                    pending.push((lc, rc));
                }
            }
        }
        true
    }

    /// Compare a term with the same value carried under additional binders.
    /// Locally bound variables keep their indices; only free variables cross
    /// the inserted telescope. This is structural correspondence, not a new
    /// conversion or equality rule, and allocates no shifted term tree.
    pub fn structurally_equal_shifted(
        &self,
        source: TermHandle,
        shifted: TermHandle,
        inserted_binders: u32,
    ) -> bool {
        if self.all_valid_and_interned
            && (inserted_binders == 0 || self.required_bindings(source) == Some(0))
            && self.try_node(source).is_some()
            && self.try_node(shifted).is_some()
        {
            return source == shifted;
        }
        let mut pending = vec![(false, (source, shifted, 0u32))];
        let mut active = FlatSmallSet::<(TermHandle, TermHandle)>::new();
        let mut complete = FlatSmallSet::<(TermHandle, TermHandle, u32)>::new();
        while let Some((finish, pair)) = pending.pop() {
            if finish {
                active.pop_expected((pair.0, pair.1));
                complete.insert(pair);
                continue;
            }
            if complete.contains(pair) {
                continue;
            }
            // The local depth belongs to the key: a shared node may occur
            // both under its own binder and in the surrounding telescope.
            if !active.insert((pair.0, pair.1)) {
                return false;
            }
            let left = self.node(pair.0);
            let right = self.node(pair.1);
            let payloads_equal = match (left, right) {
                (Term::Variable(left), Term::Variable(right)) if *left >= pair.2 => {
                    left.checked_add(inserted_binders) == Some(*right)
                }
                _ => left.payloads_equal(right),
            };
            if !payloads_equal {
                return false;
            }
            pending.push((true, pair));
            for ((left, binders), (right, _)) in
                left.subterms().iter().zip(right.subterms().iter()).rev()
            {
                let depth = if inserted_binders == 0 {
                    0
                } else {
                    let Some(depth) = pair.2.checked_add(binders) else {
                        return false;
                    };
                    depth
                };
                pending.push((false, (left, right, depth)));
            }
        }
        true
    }
}

const FLAT_SMALL_SET_INLINE: usize = 16;

trait FlatKey: Copy + Eq + std::fmt::Debug {
    const SENTINEL: Self;
    fn hash_slot(self) -> usize;
}

impl FlatKey for (TermHandle, TermHandle) {
    const SENTINEL: Self = (TermHandle::invalid(), TermHandle::invalid());

    #[inline]
    fn hash_slot(self) -> usize {
        let first_bits = (self.0.arena_index() as u64) | ((self.0.generation() as u64) << 32);
        let second_bits = (self.1.arena_index() as u64) | ((self.1.generation() as u64) << 32);
        let mixed = first_bits.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ second_bits.wrapping_mul(0x517c_c1b7_2722_0a95);
        (mixed ^ (mixed >> 32)) as usize
    }
}

impl FlatKey for (TermHandle, TermHandle, u32) {
    const SENTINEL: Self = (TermHandle::invalid(), TermHandle::invalid(), 0);

    #[inline]
    fn hash_slot(self) -> usize {
        let first_bits = (self.0.arena_index() as u64) | ((self.0.generation() as u64) << 32);
        let second_bits = (self.1.arena_index() as u64) | ((self.1.generation() as u64) << 32);
        let third_bits = self.2 as u64;
        let mixed = first_bits.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ second_bits.wrapping_mul(0x517c_c1b7_2722_0a95)
            ^ third_bits.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 32)) as usize
    }
}

/// Inline-16 open-addressed key set avoiding heap allocations on small DAG
/// comparisons and supporting O(1) LIFO removal via backward-shift deletion.
enum FlatSmallSet<K: FlatKey> {
    Inline {
        items: [K; FLAT_SMALL_SET_INLINE], // Unordered stack buffer scanned linearly up to `len`.
        len: u8,
    },
    Spilled {
        items: Vec<K>, // Insertion-ordered keys; `pop_expected` relies on LIFO removal from the back.
        buckets: Vec<u32>, // Power-of-2 open-addressed index table storing 1-based indices into `items` (`0` = empty).
    },
}

impl<K: FlatKey> FlatSmallSet<K> {
    #[inline]
    const fn new() -> Self {
        Self::Inline {
            items: [K::SENTINEL; FLAT_SMALL_SET_INLINE],
            len: 0,
        }
    }

    #[inline]
    fn contains(&self, key: K) -> bool {
        match self {
            Self::Inline { items, len } => items[..*len as usize].contains(&key),
            Self::Spilled { items, buckets } => {
                let mask = buckets.len() - 1;
                let mut slot = key.hash_slot() & mask;
                loop {
                    let entry = buckets[slot];
                    if entry == 0 {
                        return false;
                    }
                    if items[(entry - 1) as usize] == key {
                        return true;
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
    }

    #[inline]
    fn insert(&mut self, key: K) -> bool {
        match self {
            Self::Inline { items, len } => {
                let count = *len as usize;
                if items[..count].contains(&key) {
                    return false;
                }
                if count < FLAT_SMALL_SET_INLINE {
                    items[count] = key;
                    *len += 1;
                    return true;
                }
                let mut spilled = Vec::with_capacity(FLAT_SMALL_SET_INLINE * 2);
                spilled.extend_from_slice(&items[..]);
                let mut buckets = vec![0u32; 64];
                Self::rehash_into(&spilled, &mut buckets);
                *self = Self::Spilled {
                    items: spilled,
                    buckets,
                };
            }
            Self::Spilled { .. } => {}
        }
        let Self::Spilled { items, buckets } = self else {
            unreachable!()
        };
        if (items.len() + 1) * 2 > buckets.len() {
            let new_len = (buckets.len() * 2).max(64);
            buckets.clear();
            buckets.resize(new_len, 0);
            Self::rehash_into(items, buckets);
        }
        let mask = buckets.len() - 1;
        let mut slot = key.hash_slot() & mask;
        loop {
            let entry = buckets[slot];
            if entry == 0 {
                items.push(key);
                debug_assert!(items.len() <= u32::MAX as usize);
                buckets[slot] = items.len() as u32;
                return true;
            }
            if items[(entry - 1) as usize] == key {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn pop_expected(&mut self, key: K) {
        match self {
            Self::Inline { items, len } => {
                debug_assert!(*len > 0);
                *len -= 1;
                debug_assert_eq!(items[*len as usize], key);
            }
            Self::Spilled { items, buckets } => {
                let popped = items.pop();
                debug_assert_eq!(popped, Some(key));
                let expected_entry = (items.len() + 1) as u32;
                let mask = buckets.len() - 1;
                let mut slot = key.hash_slot() & mask;
                loop {
                    let entry = buckets[slot];
                    debug_assert_ne!(entry, 0);
                    if entry == expected_entry {
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
                let mut hole = slot;
                let mut probe = (slot + 1) & mask;
                loop {
                    let entry = buckets[probe];
                    if entry == 0 {
                        buckets[hole] = 0;
                        break;
                    }
                    let ideal = items[(entry - 1) as usize].hash_slot() & mask;
                    if (hole.wrapping_sub(ideal) & mask) < (probe.wrapping_sub(ideal) & mask) {
                        buckets[hole] = entry;
                        hole = probe;
                    }
                    probe = (probe + 1) & mask;
                }
            }
        }
    }

    fn rehash_into(items: &[K], buckets: &mut [u32]) {
        let mask = buckets.len() - 1;
        for (index, &item) in items.iter().enumerate() {
            let mut slot = item.hash_slot() & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = (index + 1) as u32;
        }
    }
}

impl Default for TermArena {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod shifted_correspondence_tests;

#[cfg(test)]
mod intern_table_tests {
    use super::*;

    #[test]
    fn compact_intern_table_deduplicates_across_growth_and_frozen_prefix() {
        let mut arena = TermArena::new();
        let base_var = arena.insert(Term::Variable(0));
        let mut prefix_chain = base_var;
        let mut prefix_handles = Vec::with_capacity(256);
        for decl_index in 0..256u32 {
            let arg = arena.insert(Term::Constant {
                declaration: decl_index,
                levels: Vec::new(),
            });
            prefix_chain = arena.insert(Term::Apply {
                function: prefix_chain,
                argument: arg,
            });
            prefix_handles.push((arg, prefix_chain));
        }

        // Re-inserting every prefix node deduplicates identically.
        let mut check_chain = arena.insert(Term::Variable(0));
        for &(arg, expected) in &prefix_handles {
            check_chain = arena.insert(Term::Apply {
                function: check_chain,
                argument: arg,
            });
            assert_eq!(check_chain, expected);
        }

        // Seal into a FrozenTermPrefix and verify delta-over-prefix behavior:
        // prefix hits return the exact prefix handle; local-child terms grow
        // the delta table past multiple resizes and still deduplicate cleanly.
        let sealed = arena.seal_frozen_prefix();
        let mut delta = TermArena::from_frozen_prefix(Arc::clone(&sealed));
        let mut recheck = delta.insert(Term::Variable(0));
        for &(arg, expected) in &prefix_handles {
            recheck = delta.insert(Term::Apply {
                function: recheck,
                argument: arg,
            });
            assert_eq!(recheck, expected);
        }
        assert_eq!(delta.terms.len(), 0);

        let local_root = delta.insert(Term::Pi {
            domain: prefix_chain,
            codomain: base_var,
        });
        let mut local_chain = local_root;
        let mut local_handles = Vec::with_capacity(256);
        for decl_index in 0..256u32 {
            let arg = delta.insert(Term::Constant {
                declaration: 512 + decl_index,
                levels: Vec::new(),
            });
            local_chain = delta.insert(Term::Apply {
                function: local_chain,
                argument: arg,
            });
            local_handles.push((arg, local_chain));
        }
        let mut recheck_local = delta.insert(Term::Pi {
            domain: prefix_chain,
            codomain: base_var,
        });
        assert_eq!(recheck_local, local_root);
        for &(arg, expected) in &local_handles {
            recheck_local = delta.insert(Term::Apply {
                function: recheck_local,
                argument: arg,
            });
            assert_eq!(recheck_local, expected);
        }

        // Invalid children still flip `all_valid_and_interned` off without panicking.
        let invalid = delta.insert(Term::Fst {
            pair: TermHandle::invalid(),
        });
        assert!(!delta.is_all_valid_and_interned());
        assert_eq!(
            delta.try_node(invalid),
            Some(&Term::Fst {
                pair: TermHandle::invalid()
            })
        );
    }

    #[test]
    fn binary_intern_table_distinguishes_all_six_constructors_and_invalid_children() {
        let mut arena = TermArena::new();
        let first_var = arena.insert(Term::Variable(0));
        let second_var = arena.insert(Term::Variable(1));

        let all_six = [
            arena.insert_apply(first_var, second_var),
            arena.insert_pi(first_var, second_var),
            arena.insert_lambda(first_var, second_var),
            arena.insert_refl(first_var, second_var),
            arena.insert_sigma(first_var, second_var),
            arena.insert_pair(first_var, second_var),
        ];
        // Every constructor kind with identical `(a, b)` operands must get a distinct handle.
        for first_kind in 0..all_six.len() {
            for second_kind in (first_kind + 1)..all_six.len() {
                assert_ne!(
                    all_six[first_kind], all_six[second_kind],
                    "kinds {first_kind} and {second_kind} collided"
                );
            }
        }
        // Re-inserting via `TermArena::insert` returns the exact same handles.
        assert_eq!(
            arena.insert(Term::Apply {
                function: first_var,
                argument: second_var
            }),
            all_six[0]
        );
        assert_eq!(
            arena.insert(Term::Pi {
                domain: first_var,
                codomain: second_var
            }),
            all_six[1]
        );
        assert_eq!(
            arena.insert(Term::Lambda {
                domain: first_var,
                body: second_var
            }),
            all_six[2]
        );
        assert_eq!(
            arena.insert(Term::Refl {
                ty: first_var,
                value: second_var
            }),
            all_six[3]
        );
        assert_eq!(
            arena.insert(Term::Sigma {
                domain: first_var,
                codomain: second_var
            }),
            all_six[4]
        );
        assert_eq!(
            arena.insert(Term::Pair {
                first: first_var,
                second: second_var
            }),
            all_six[5]
        );

        // Sealing and opening a delta arena retains all six without allocating local terms.
        let sealed = arena.seal_frozen_prefix();
        let mut delta = TermArena::from_frozen_prefix(sealed);
        assert_eq!(delta.insert_apply(first_var, second_var), all_six[0]);
        assert_eq!(delta.insert_pi(first_var, second_var), all_six[1]);
        assert_eq!(delta.insert_lambda(first_var, second_var), all_six[2]);
        assert_eq!(delta.insert_refl(first_var, second_var), all_six[3]);
        assert_eq!(delta.insert_sigma(first_var, second_var), all_six[4]);
        assert_eq!(delta.insert_pair(first_var, second_var), all_six[5]);
        assert_eq!(delta.terms.len(), 0);

        // Negative twin: invalid binary child disables interning cleanly.
        let invalid = delta.insert_apply(TermHandle::invalid(), second_var);
        assert!(!delta.is_all_valid_and_interned());
        assert_eq!(
            delta.try_node(invalid),
            Some(&Term::Apply {
                function: TermHandle::invalid(),
                argument: second_var,
            })
        );
    }
}
