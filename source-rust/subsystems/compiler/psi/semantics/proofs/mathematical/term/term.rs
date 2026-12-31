// Core syntax (`Level`, `Sort`, `Term`) and hash-consed arena (`TermArena`) for
// the mathematical proof kernel.
//
// `TermArena` stores terms in two tiers: an optional immutable `FrozenTermPrefix`
// occupying 1-based generation-1 handles `1..=base_len`, followed by a local
// `Vec<KernelTerm>` delta whose handles are offset by `base_len`. Forking a delta
// over a sealed prefix shares all prefix terms, binding summaries, and intern
// tables in O(1) without copying per proof.
//
// While `all_valid_and_interned` holds, every inserted term is deduplicated
// through three specialized layers: direct leaf caches (`cached_*` and
// `zero_level_constants`), `BinaryInternTable` (12-byte `[first, second,
// kind|result]` slots for the six hot binary constructors so hits never touch
// the 20-byte `KernelTerm` vector), and `TermInternTable` (8-byte `[tag, index]`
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
    IdEliminate {
        motive: TermHandle,
        base: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
    },
    Empty,
    EmptyEliminate {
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
    SquashEliminate {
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
    BoxEliminate {
        motive: TermHandle,
        body: TermHandle,
        scrutinee: TermHandle,
    },
    Constant {
        declaration: u32,
        levels: Vec<Level>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
/// One-based arena coordinate. Zero represents an invalid edge.
#[repr(transparent)]
pub struct TermId(pub u32);

impl TermId {
    #[inline]
    pub fn handle(self) -> TermHandle {
        if self.0 == 0 {
            TermHandle::invalid()
        } else {
            TermHandle::from_arena_index(self.0)
        }
    }
}

impl From<TermHandle> for TermId {
    #[inline]
    fn from(handle: TermHandle) -> Self {
        // Never turn a stale generation into a valid edge.
        Self(if handle.generation() == 1 {
            handle.arena_index()
        } else {
            0
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KernelSort {
    TypeConst(u32),
    StrictConst(u32),
    TypeParam(u32),
    StrictParam(u32),
    TypeComplex(u32),
    StrictComplex(u32),
}

impl KernelSort {
    pub(crate) fn is_strict(self) -> bool {
        matches!(
            self,
            Self::StrictConst(_) | Self::StrictParam(_) | Self::StrictComplex(_)
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelTerm {
    Dummy,
    Variable(u32),
    Sort(KernelSort),
    Pi {
        domain: TermId,
        codomain: TermId,
    },
    Lambda {
        domain: TermId,
        body: TermId,
    },
    Apply {
        function: TermId,
        argument: TermId,
    },
    Sigma {
        domain: TermId,
        codomain: TermId,
    },
    Pair {
        first: TermId,
        second: TermId,
    },
    Fst {
        pair: TermId,
    },
    Snd {
        pair: TermId,
    },
    Two,
    TwoZero,
    TwoOne,
    CaseTwo {
        motive: TermId,
        zero_branch: TermId,
        one_branch: TermId,
        scrutinee: TermId,
    },
    Id {
        ty: TermId,
        left: TermId,
        right: TermId,
    },
    Refl {
        ty: TermId,
        value: TermId,
    },
    IdEliminate {
        motive: TermId,
        refl_case: TermId,
        target: TermId,
        proof: TermId,
    },
    Empty,
    EmptyEliminate {
        motive: TermId,
        proof: TermId,
    },
    Squash {
        ty: TermId,
    },
    SquashIntro {
        ty: TermId,
        value: TermId,
    },
    SquashEliminate {
        motive: TermId,
        value_case: TermId,
        proof: TermId,
    },
    Box {
        ty: TermId,
    },
    BoxIntro {
        ty: TermId,
        value: TermId,
    },
    BoxEliminate {
        motive: TermId,
        value_case: TermId,
        proof: TermId,
    },
    Constant {
        declaration: u32,
        levels_start: u32,
        levels_len: u32,
    },
}

const _: () = assert!(
    std::mem::size_of::<KernelTerm>() == 20
        && std::mem::align_of::<KernelTerm>() == 4
        && !std::mem::needs_drop::<KernelTerm>()
        && std::mem::size_of::<KernelSort>() == 8
        && !std::mem::needs_drop::<KernelSort>()
);

#[derive(Clone)]
enum Prefix {
    Shared(Arc<FrozenTermPrefix>),
    Static(&'static FrozenTermPrefix),
}

impl std::ops::Deref for Prefix {
    type Target = FrozenTermPrefix;
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Shared(prefix) => prefix,
            Self::Static(prefix) => prefix,
        }
    }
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
($($tag:literal $variant:ident { $($field:ident => $packed:ident : $binders:expr),* $(,)? })+) => {
    hashing::syntax_hash! { $($tag $variant { $($field => $packed : $binders),* })+ }


    impl TermArena {
        fn pack(&mut self, term: Term) -> KernelTerm {
            match term {
                $(Term::$variant { $($field),* } => KernelTerm::$variant {
                    $($packed: $field.into()),*
                },)+
                Term::Dummy => KernelTerm::Dummy,
                Term::Variable(index) => KernelTerm::Variable(index),
                Term::Two => KernelTerm::Two,
                Term::TwoZero => KernelTerm::TwoZero,
                Term::TwoOne => KernelTerm::TwoOne,
                Term::Empty => KernelTerm::Empty,
                Term::Sort(sort) => KernelTerm::Sort(self.pack_sort(sort)),
                Term::Constant { declaration, levels } => self.pack_constant(declaration, levels),
            }
        }
    }

    impl KernelTerm {
        #[inline]
        pub fn owned(self, arena: &TermArena) -> Term {
            match self {
                $(Self::$variant { $($packed),* } => Term::$variant {
                    $($field: $packed.handle()),*
                },)+
                Self::Dummy => Term::Dummy,
                Self::Variable(index) => Term::Variable(index),
                Self::Two => Term::Two,
                Self::TwoZero => Term::TwoZero,
                Self::TwoOne => Term::TwoOne,
                Self::Empty => Term::Empty,
                Self::Sort(sort) => Term::Sort(arena.sort_of(sort)),
                Self::Constant { declaration, levels_start, levels_len } => Term::Constant {
                    declaration,
                    levels: arena.constant_levels(levels_start, levels_len).to_vec(),
                },
            }
        }

        #[inline]
        pub(crate) fn subterms(self) -> Subterms {
            match self {
                $(Self::$variant { $($packed),* } =>
                    subterms_tuple!($(($packed.handle(), $binders)),*),)+
                Self::Dummy | Self::Variable(_) | Self::Sort(_) | Self::Two | Self::TwoZero
                | Self::TwoOne | Self::Empty | Self::Constant { .. } => Subterms::empty(),
            }
        }

        pub(crate) fn with_children(self, arena: &TermArena, children: &[TermHandle]) -> Term {
            debug_assert_eq!(children.len(), self.subterms().len());
            let mut next = children.iter().copied();
            match self {
                $(Self::$variant { .. } => Term::$variant {
                    $($field: next.next().expect("one child per term slot")),*
                },)+
                Self::Dummy | Self::Variable(_) | Self::Sort(_) | Self::Two | Self::TwoZero
                | Self::TwoOne | Self::Empty | Self::Constant { .. } => self.owned(arena),
            }
        }

        pub(crate) fn stored_eq(self, term: &Term, columns: arena_prefix::LevelColumns) -> bool {
            match (self, term) {
                $((Self::$variant { $($packed),* }, Term::$variant { .. }) => {
                    let children = term.subterms();
                    let mut handles = children.iter();
                    $(handles.next().map(|child| child.0) == Some($packed.handle()))&&*
                },)+
                (Self::Sort(sort), Term::Sort(other)) => sort.is_strict() == other.is_strict()
                    && columns.with_level(sort, |level| level == other.level_ref()),
                (Self::Constant { declaration, levels_start, levels_len },
                 Term::Constant { declaration: other, levels }) => declaration == *other
                    && columns.constant_levels(levels_start, levels_len) == levels,
                (Self::Variable(index), Term::Variable(other)) => index == *other,
                (Self::Dummy, Term::Dummy) | (Self::Two, Term::Two)
                | (Self::TwoZero, Term::TwoZero) | (Self::TwoOne, Term::TwoOne)
                | (Self::Empty, Term::Empty) => true,
                _ => false,
            }
        }
    }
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

// Hash tag, constructor, owned field => packed field, binder count.
term_layout! {
    3 Pi { domain => domain: 0, codomain => codomain: 1 }
    4 Lambda { domain => domain: 0, body => body: 1 }
    5 Apply { function => function: 0, argument => argument: 0 }
    6 Sigma { domain => domain: 0, codomain => codomain: 1 }
    7 Pair { first => first: 0, second => second: 0 }
    8 Fst { pair => pair: 0 }
    9 Snd { pair => pair: 0 }
    13 CaseTwo { motive => motive: 0, zero_branch => zero_branch: 0, one_branch => one_branch: 0, scrutinee => scrutinee: 0 }
    14 Id { ty => ty: 0, left => left: 0, right => right: 0 }
    15 Refl { ty => ty: 0, value => value: 0 }
    16 IdEliminate { motive => motive: 0, base => refl_case: 0, endpoint => target: 0, proof => proof: 0 }
    18 EmptyEliminate { ty => motive: 0, scrutinee => proof: 0 }
    19 Squash { ty => ty: 0 }
    20 SquashIntro { ty => ty: 0, value => value: 0 }
    21 SquashEliminate { proposition => motive: 0, function => value_case: 0, scrutinee => proof: 0 }
    22 Box { ty => ty: 0 }
    23 BoxIntro { ty => ty: 0, value => value: 0 }
    24 BoxEliminate { motive => motive: 0, body => value_case: 0, scrutinee => proof: 0 }
}

impl KernelTerm {
    pub(crate) fn children(self) -> impl Iterator<Item = TermHandle> {
        let slots = self.subterms();
        (0..slots.len()).map(move |index| slots.handles[index])
    }

    pub(crate) fn is_leaf(self) -> bool {
        matches!(
            self,
            Self::Dummy
                | Self::Variable(_)
                | Self::Sort(_)
                | Self::Two
                | Self::TwoZero
                | Self::TwoOne
                | Self::Empty
                | Self::Constant { .. }
        )
    }

    pub(crate) fn same_syntax(self, other: Self, arena: &TermArena) -> bool {
        self == other || (self.is_leaf() && self.payloads_equal(other, arena))
    }

    fn payloads_equal(self, other: Self, arena: &TermArena) -> bool {
        if std::mem::discriminant(&self) != std::mem::discriminant(&other) {
            return false;
        }
        if !self.is_leaf() {
            return true;
        }
        if let (
            Self::Constant {
                declaration,
                levels_start,
                levels_len,
            },
            Self::Constant {
                declaration: other_decl,
                levels_start: other_start,
                levels_len: other_len,
            },
        ) = (self, other)
        {
            return declaration == other_decl
                && arena.constant_levels(levels_start, levels_len)
                    == arena.constant_levels(other_start, other_len);
        }
        if let (Self::Sort(left), Self::Sort(right)) = (self, other) {
            let columns = arena.columns();
            return left.is_strict() == right.is_strict()
                && columns.with_level(left, |level| {
                    columns.with_level(right, |other| level == other)
                });
        }
        self == other && self != Self::Dummy
    }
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
/// duplicating 20-byte `KernelTerm` keys.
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
/// 20-byte `KernelTerm` backing vector on hits and growth while allowing zero-filled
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
pub struct FrozenTermPrefix {
    prefix_id: u64,
    terms: Vec<KernelTerm>,
    constant_levels: Vec<Level>,
    complex_levels: Vec<Level>,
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
    base: Option<Prefix>,
    base_len: u32,
    local_terms: Vec<KernelTerm>,
    local_constant_levels: Vec<Level>,
    local_complex_levels: Vec<Level>,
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
