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

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use arena::Arena;

mod arena_equality;
mod arena_insert;
mod arena_prefix;
mod hashing;
mod intern_tables;
mod levels;
pub(crate) use levels::{instantiate_level, level_leq, levels_equal};

#[derive(record_storage::Record)]
pub enum Level {
    Constant(u32),
    Parameter(u32),
    Successor(Box<Level>),
    Maximum(Box<Level>, Box<Level>),
}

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

static NEXT_PREFIX_ID: AtomicU64 = AtomicU64::new(1);

fn next_prefix_id() -> u64 {
    NEXT_PREFIX_ID.fetch_add(1, Ordering::Relaxed)
}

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
        has_level_parameters: bool,
        has_constants: bool,
    ) -> Self {
        if generation == 0 || (generation & Self::FLAGS_MASK) != 0 {
            Self::NONE
        } else {
            Self {
                required_bindings,
                meta: generation
                    | if has_level_parameters {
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

const FLAT_SMALL_SET_INLINE: usize = 16;

trait FlatKey: Copy + Eq + std::fmt::Debug {
    const SENTINEL: Self;
    fn hash_slot(self) -> usize;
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

#[cfg(test)]
mod shifted_correspondence_tests;

#[cfg(test)]
mod intern_table_tests;
