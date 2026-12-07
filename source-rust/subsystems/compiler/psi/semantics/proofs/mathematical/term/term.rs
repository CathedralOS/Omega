use std::collections::HashSet;
use std::sync::Arc;

use arena::Arena;

use crate::substitution::FastHashMap;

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
    pub fn level(&self) -> Level {
        match self {
            Sort::Type(level) | Sort::Strict(level) => level.clone(),
        }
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
    fn from_slice(items: &[(TermHandle, u8)]) -> Self {
        let mut handles = [TermHandle::invalid(); MAX_SUBTERMS];
        let mut binders = [0u8; MAX_SUBTERMS];
        let mut index = 0;
        while index < items.len() {
            handles[index] = items[index].0;
            binders[index] = items[index].1;
            index += 1;
        }
        Self {
            handles,
            binders,
            count: items.len() as u8,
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

macro_rules! term_layout {
($($variant:ident { $($field:ident : $binders:expr),* $(,)? })+) => {
    impl Term {
        #[inline]
        pub(crate) fn subterms(&self) -> Subterms {
            match self {
                $(Term::$variant { $($field),* } => Subterms::from_slice(&[$((*$field, $binders)),*]),)+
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
    generation: u32,
    required_bindings: u32,
    has_level_params: bool,
    valid: bool,
}

impl BindingSummary {
    const NONE: Self = Self {
        generation: 0,
        required_bindings: 0,
        has_level_params: false,
        valid: false,
    };
}

/// Immutable snapshot of a sealed, valid, hash-consed [`TermArena`] prefix.
///
/// Instantiating a [`TermArena`] from an `Arc<FrozenTermPrefix>` shares the
/// prefix's term storage, binding summaries, and hash-consing table in O(1)
/// instead of cloning thousands of terms and a `FastHashMap` per certificate.
#[derive(Clone)]
pub(crate) struct FrozenTermPrefix {
    prefix_id: u64,
    terms: Vec<Term>,
    binding_requirements: Vec<BindingSummary>,
    intern: FastHashMap<Term, TermHandle>,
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
}

#[derive(Clone)]
pub struct TermArena {
    /// Optional immutable sealed prefix occupying 1-based handles `1..=base.terms.len()`
    /// (generation 1). Local slots in `terms` start at `base.terms.len() + 1`.
    base: Option<Arc<FrozenTermPrefix>>,
    terms: Arena<Term>,
    /// Constructor-derived syntax only: `(generation, required_bindings, has_level_params)`.
    /// Indexed by 1-based local slot `(handle.arena_index() - base_len) as usize`.
    /// Missing summaries after decoding, or from unresolved children, retain ordinary remapping traversal.
    binding_requirements: Vec<BindingSummary>,
    /// Hash-consing table for valid, non-dummy terms inserted into the local delta.
    intern: FastHashMap<Term, TermHandle>,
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
                terms,
                binding_requirements: Vec::new(),
                intern: FastHashMap::default(),
                all_valid_and_interned: false,
                prefix_id: 0,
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
            terms: Arena::new(),
            binding_requirements: Vec::new(),
            intern: FastHashMap::default(),
            all_valid_and_interned: true,
            prefix_id: 0,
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
        self.base.as_ref().map_or(0, |base| base.terms.len())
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
        let base_len = self.base_len() as u32;
        if base_len == 0 {
            local
        } else {
            TermHandle::from_parts(base_len + local.arena_index(), local.generation())
        }
    }

    pub(crate) fn is_all_valid_and_interned(&self) -> bool {
        self.all_valid_and_interned
    }

    pub(crate) fn prefix_id(&self) -> u64 {
        self.prefix_id
    }

    /// Flattens this valid, hash-consed arena into a single immutable
    /// [`FrozenTermPrefix`] with a fresh monotonic `prefix_id`.
    pub(crate) fn seal_frozen_prefix(&self) -> Arc<FrozenTermPrefix> {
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
        let mut terms = Vec::with_capacity(total_len);
        let mut binding_requirements = vec![BindingSummary::NONE; total_len + 1];
        let mut intern = FastHashMap::with_capacity_and_hasher(
            self.base.as_ref().map_or(0, |base| base.intern.len()) + self.intern.len(),
            Default::default(),
        );
        let mut zero_level_constants = if let Some(base) = &self.base {
            terms.extend_from_slice(&base.terms);
            let copy_len = base.binding_requirements.len().min(base_len + 1);
            binding_requirements[..copy_len]
                .copy_from_slice(&base.binding_requirements[..copy_len]);
            for (term, &handle) in &base.intern {
                intern.insert(term.clone(), handle);
            }
            let mut zlc = Vec::with_capacity(
                base.zero_level_constants.len() + self.zero_level_constants.len(),
            );
            zlc.extend_from_slice(&base.zero_level_constants);
            zlc.extend_from_slice(&self.zero_level_constants);
            zlc
        } else {
            self.zero_level_constants.clone()
        };
        terms.extend_from_slice(self.terms.storage_slice());
        for (local_slot, &summary) in self.binding_requirements.iter().enumerate().skip(1) {
            let global_slot = base_len + local_slot;
            if global_slot < binding_requirements.len() {
                binding_requirements[global_slot] = summary;
            }
        }
        for (term, &handle) in &self.intern {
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
                zero_level_constants[slot] = Some(handle);
            } else {
                intern.insert(term.clone(), handle);
            }
        }
        let prefix_id = NEXT_PREFIX_ID.fetch_add(1, Ordering::Relaxed);
        Arc::new(FrozenTermPrefix {
            prefix_id,
            terms,
            binding_requirements,
            intern,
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
        let prefix_id = prefix.prefix_id;
        let cached_two = prefix.cached_two;
        let cached_two_zero = prefix.cached_two_zero;
        let cached_two_one = prefix.cached_two_one;
        let cached_empty = prefix.cached_empty;
        let cached_type_zero = prefix.cached_type_zero;
        let cached_strict_zero = prefix.cached_strict_zero;
        let cached_vars = prefix.cached_vars;
        Self {
            base: Some(prefix),
            terms: Arena::with_capacity(64),
            binding_requirements: Vec::with_capacity(65),
            intern: FastHashMap::default(),
            all_valid_and_interned: true,
            prefix_id,
            cached_two,
            cached_two_zero,
            cached_two_one,
            cached_empty,
            cached_type_zero,
            cached_strict_zero,
            cached_vars,
            zero_level_constants: Vec::new(),
        }
    }

    #[inline]
    fn record_summary(&mut self, handle: TermHandle, summary: Option<(u32, u32, bool)>) {
        let local_slot = (handle.arena_index() as usize) - self.base_len();
        if local_slot >= self.binding_requirements.len() {
            self.binding_requirements
                .resize(local_slot + 1, BindingSummary::NONE);
        }
        self.binding_requirements[local_slot] = match summary {
            Some((generation, required_bindings, has_level_params)) => BindingSummary {
                generation,
                required_bindings,
                has_level_params,
                valid: true,
            },
            None => BindingSummary::NONE,
        };
    }

    pub fn insert(&mut self, term: Term) -> TermHandle {
        if self.all_valid_and_interned {
            match &term {
                Term::Two => {
                    if let Some(handle) = self.cached_two {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false)));
                    self.cached_two = Some(handle);
                    return handle;
                }
                Term::TwoZero => {
                    if let Some(handle) = self.cached_two_zero {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false)));
                    self.cached_two_zero = Some(handle);
                    return handle;
                }
                Term::TwoOne => {
                    if let Some(handle) = self.cached_two_one {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false)));
                    self.cached_two_one = Some(handle);
                    return handle;
                }
                Term::Empty => {
                    if let Some(handle) = self.cached_empty {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false)));
                    self.cached_empty = Some(handle);
                    return handle;
                }
                Term::Sort(Sort::Type(Level::Constant(0))) => {
                    if let Some(handle) = self.cached_type_zero {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false)));
                    self.cached_type_zero = Some(handle);
                    return handle;
                }
                Term::Sort(Sort::Strict(Level::Constant(0))) => {
                    if let Some(handle) = self.cached_strict_zero {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), 0, false)));
                    self.cached_strict_zero = Some(handle);
                    return handle;
                }
                &Term::Variable(index) if (index as usize) < self.cached_vars.len() => {
                    let slot = index as usize;
                    if let Some(handle) = self.cached_vars[slot] {
                        return handle;
                    }
                    let handle = self.push_term(term);
                    self.record_summary(handle, Some((handle.generation(), index + 1, false)));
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
                        if let Some(&existing) = self.intern.get(&term) {
                            return existing;
                        }
                    } else {
                        let local_slot = slot - base_zlc_len;
                        if let Some(&Some(handle)) = self.zero_level_constants.get(local_slot) {
                            return handle;
                        }
                        let handle = self.push_term(term);
                        self.record_summary(handle, Some((handle.generation(), 0, false)));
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
                    self.record_summary(handle, Some((handle.generation(), 0, false)));
                    return handle;
                }
                _ => {
                    if let Some(base) = &self.base
                        && let Some(&existing) = base.intern.get(&term)
                    {
                        return existing;
                    }
                    if let Some(&existing) = self.intern.get(&term) {
                        return existing;
                    }
                }
            }
        } else if matches!(term, Term::Dummy) {
            let handle = self.push_term(term);
            self.record_summary(handle, Some((handle.generation(), 0, false)));
            return handle;
        }

        let slots = term.subterms();
        let mut all_children_valid = true;
        let mut required = match &term {
            Term::Variable(index) => index.checked_add(1),
            _ => Some(0),
        };
        let mut has_level_params = match &term {
            Term::Sort(Sort::Type(level) | Sort::Strict(level)) => {
                Some(level.parameter_arity() > 0)
            }
            Term::Constant { levels, .. } => {
                Some(levels.iter().any(|level| level.parameter_arity() > 0))
            }
            _ => Some(false),
        };
        for (child, binders) in slots.iter() {
            if self.try_node(child).is_none() {
                all_children_valid = false;
                required = None;
                has_level_params = None;
                break;
            }
            if let Some((child_required, child_has_levels)) = self.raw_binding_summary(child) {
                if let Some(acc) = required {
                    required = Some(acc.max(child_required.saturating_sub(binders)));
                }
                if let Some(acc) = has_level_params {
                    has_level_params = Some(acc || child_has_levels);
                }
            } else {
                required = None;
                has_level_params = None;
            }
        }
        if !all_children_valid {
            self.all_valid_and_interned = false;
            self.prefix_id = 0;
        }
        let handle = if self.all_valid_and_interned {
            let key = term.clone();
            let handle = self.push_term(term);
            self.intern.insert(key, handle);
            handle
        } else {
            self.push_term(term)
        };
        let summary = match (required, has_level_params) {
            (Some(required), Some(has_level_params)) => {
                Some((handle.generation(), required, has_level_params))
            }
            _ => None,
        };
        self.record_summary(handle, summary);
        handle
    }

    #[inline]
    fn raw_binding_summary(&self, term: TermHandle) -> Option<(u32, bool)> {
        let idx = term.arena_index() as usize;
        let base_len = self.base_len();
        let entry = if idx <= base_len {
            *self.base.as_ref()?.binding_requirements.get(idx)?
        } else {
            *self.binding_requirements.get(idx - base_len)?
        };
        (entry.valid && entry.generation == term.generation())
            .then_some((entry.required_bindings, entry.has_level_params))
    }

    #[inline]
    fn binding_summary(&self, term: TermHandle) -> Option<(u32, bool)> {
        // Authenticate the complete handle before consulting its arena slot.
        self.try_node(term)?;
        self.raw_binding_summary(term)
    }

    #[inline]
    pub(super) fn required_bindings(&self, term: TermHandle) -> Option<u32> {
        self.binding_summary(term).map(|(required, _)| required)
    }

    #[inline]
    pub(super) fn has_level_params(&self, term: TermHandle) -> Option<bool> {
        self.binding_summary(term).map(|(_, has_params)| has_params)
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
        let mut pending = vec![(term, index)];
        while let Some((term, index)) = pending.pop() {
            let node = self.node(term);
            if let Term::Variable(position) = node {
                if *position == index {
                    return true;
                }
                continue;
            }
            for (child, binders) in node.subterms().iter().rev() {
                if let Some(nested) = index.checked_add(binders) {
                    pending.push((child, nested));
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
            spine = self.insert(Term::Apply {
                function: spine,
                argument,
            });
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
            ty = self.insert(Term::Sigma { domain, codomain });
        }
        Some(ty)
    }

    /// A tuple of `components` in the shape [`Self::product_type`] gives
    /// its type. None when empty.
    pub fn tuple(&mut self, components: &[TermHandle]) -> Option<TermHandle> {
        let (&last, before) = components.split_last()?;
        let mut tuple = last;
        for &first in before.iter().rev() {
            tuple = self.insert(Term::Pair {
                first,
                second: tuple,
            });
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
    pub(crate) fn node(&self, handle: TermHandle) -> &Term {
        if let Some(base) = &self.base {
            let idx = handle.arena_index();
            let base_len = base.terms.len() as u32;
            if idx >= 1 && idx <= base_len {
                if handle.generation() == 1 {
                    return &base.terms[(idx - 1) as usize];
                }
                panic!(
                    "stale TermHandle in frozen prefix: index={idx}, generation={}",
                    handle.generation()
                );
            }
            if idx > base_len {
                return self
                    .terms
                    .get(TermHandle::from_parts(idx - base_len, handle.generation()));
            }
        }
        self.terms.get(handle)
    }

    #[inline]
    pub(crate) fn try_node(&self, handle: TermHandle) -> Option<&Term> {
        if let Some(base) = &self.base {
            let idx = handle.arena_index();
            if idx == 0 {
                return None;
            }
            let base_len = base.terms.len() as u32;
            if idx <= base_len {
                return (handle.generation() == 1).then(|| &base.terms[(idx - 1) as usize]);
            }
            return self
                .terms
                .try_get(TermHandle::from_parts(idx - base_len, handle.generation()));
        }
        self.terms.try_get(handle)
    }

    pub fn len(&self) -> usize {
        self.base_len() + self.terms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn structurally_equal(&self, left: TermHandle, right: TermHandle) -> bool {
        if self.all_valid_and_interned
            && self.try_node(left).is_some()
            && self.try_node(right).is_some()
        {
            return left == right;
        }
        self.structurally_equal_shifted(left, right, 0)
    }

    /// Structural equality for well-formed acyclic DAG terms (checked by the kernel),
    /// short-circuiting identical handles in O(1) to avoid re-traversing shared subtrees.
    pub(crate) fn structurally_equal_dag(&self, left: TermHandle, right: TermHandle) -> bool {
        if left == right {
            return true;
        }
        if self.all_valid_and_interned {
            return false;
        }
        let mut pending = vec![(left, right)];
        let mut complete = HashSet::new();
        while let Some((l, r)) = pending.pop() {
            if l == r || !complete.insert((l, r)) {
                continue;
            }
            let left_node = self.node(l);
            let right_node = self.node(r);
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
        let mut active = HashSet::new();
        let mut complete = HashSet::new();
        while let Some((finish, pair)) = pending.pop() {
            if finish {
                active.remove(&(pair.0, pair.1));
                complete.insert(pair);
                continue;
            }
            if complete.contains(&pair) {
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

impl Default for TermArena {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod shifted_correspondence_tests;
