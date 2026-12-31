use std::sync::Arc;

use super::{KernelSort, KernelTerm, Level, Prefix, Sort};
use arena::Arena;

use super::intern_tables::{binary_slot_kind, binary_slot_result};
use super::{
    BinaryInternTable, BindingSummary, FrozenTermPrefix, MAX_DIRECT_CONSTANTS, Term, TermArena,
    TermHandle, TermInternTable, next_prefix_id,
};

const RETAINED_TERM_SLOTS: usize = 65_536;

impl FrozenTermPrefix {
    pub(crate) fn prefix_id(&self) -> u64 {
        self.prefix_id
    }

    pub(crate) fn len(&self) -> u32 {
        self.terms.len() as u32
    }

    pub(crate) fn all_constants_below(&self, declaration_limit: usize) -> bool {
        self.terms.iter().all(|term| match term {
            KernelTerm::Constant { declaration, .. } => (*declaration as usize) < declaration_limit,
            KernelTerm::Dummy
            | KernelTerm::Variable(_)
            | KernelTerm::Sort(_)
            | KernelTerm::Pi { .. }
            | KernelTerm::Lambda { .. }
            | KernelTerm::Apply { .. }
            | KernelTerm::Sigma { .. }
            | KernelTerm::Pair { .. }
            | KernelTerm::Fst { .. }
            | KernelTerm::Snd { .. }
            | KernelTerm::Two
            | KernelTerm::TwoZero
            | KernelTerm::TwoOne
            | KernelTerm::CaseTwo { .. }
            | KernelTerm::Id { .. }
            | KernelTerm::Refl { .. }
            | KernelTerm::IdEliminate { .. }
            | KernelTerm::Empty
            | KernelTerm::EmptyEliminate { .. }
            | KernelTerm::Squash { .. }
            | KernelTerm::SquashIntro { .. }
            | KernelTerm::SquashEliminate { .. }
            | KernelTerm::Box { .. }
            | KernelTerm::BoxIntro { .. }
            | KernelTerm::BoxEliminate { .. } => true,
        })
    }
}

impl std::fmt::Debug for TermArena {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TermArena")
            .field("base_len", &self.base_len())
            .field("terms", &self.local_terms)
            .finish()
    }
}

impl PartialEq for TermArena {
    fn eq(&self, other: &Self) -> bool {
        if self.prefix_id == other.prefix_id
            && (self.prefix_id != 0 || (self.base.is_none() && other.base.is_none()))
        {
            return self.local_terms == other.local_terms
                && self.local_constant_levels == other.local_constant_levels
                && self.local_complex_levels == other.local_complex_levels;
        }
        self.len() == other.len()
            && (1..=self.len()).all(|index| {
                let handle = TermHandle::from_arena_index(index as u32);
                self.get(handle) == other.get(handle)
            })
    }
}

impl Eq for TermArena {}

impl record_storage::Record for TermArena {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            let mut flat = Arena::with_capacity(self.len());
            for index in 1..=self.len() {
                flat.insert(self.get(TermHandle::from_arena_index(index as u32)));
            }
            flat.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let terms = Arena::<Term>::read(input)?;
            let mut arena = Self::new();
            arena.all_valid_and_interned = false;
            arena.local_terms.reserve(terms.len());
            for index in 1..=terms.storage_slice().len() {
                if terms
                    .try_get(TermHandle::from_arena_index(index as u32))
                    .is_none()
                {
                    return Err(input.error("invalid mathematical term slot"));
                }
            }
            for term in terms.storage_slice() {
                arena.push_term(term.clone());
            }
            Ok(arena)
        })
    }
}

impl TermArena {
    pub fn new() -> Self {
        Self {
            base: None,
            base_len: 0,
            local_constant_levels: Vec::new(),
            local_complex_levels: Vec::new(),
            local_terms: Vec::new(),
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
    pub(super) fn base_len(&self) -> usize {
        self.base_len as usize
    }

    #[inline]
    pub fn base_len_u32(&self) -> u32 {
        self.base_len
    }

    #[inline]
    pub(crate) fn delta_len(&self) -> usize {
        self.local_terms.len()
    }

    #[inline]
    pub(super) fn base_zero_level_constants_len(&self) -> usize {
        self.base
            .as_ref()
            .map_or(0, |base| base.zero_level_constants.len())
    }

    #[inline]
    pub(super) fn push_term(&mut self, term: Term) -> TermHandle {
        let index = u32::try_from(self.len() + 1).expect("term index overflow");
        let node = self.pack(term);
        self.local_terms.push(node);
        TermHandle::from_arena_index(index)
    }

    pub(super) fn pack_constant(&mut self, declaration: u32, levels: Vec<Level>) -> KernelTerm {
        let levels_len = u32::try_from(levels.len()).expect("level count overflow");
        let levels_start = if levels_len == 0 {
            0
        } else {
            let start = self
                .base
                .as_ref()
                .map_or(0, |base| base.constant_levels.len())
                + self.local_constant_levels.len();
            let start = u32::try_from(start).expect("level index overflow");
            start.checked_add(levels_len).expect("level range overflow");
            self.local_constant_levels.extend(levels);
            start
        };
        KernelTerm::Constant {
            declaration,
            levels_start,
            levels_len,
        }
    }

    pub(super) fn pack_sort(&mut self, sort: Sort) -> KernelSort {
        match sort {
            Sort::Type(Level::Constant(value)) => KernelSort::TypeConst(value),
            Sort::Strict(Level::Constant(value)) => KernelSort::StrictConst(value),
            Sort::Type(Level::Parameter(value)) => KernelSort::TypeParam(value),
            Sort::Strict(Level::Parameter(value)) => KernelSort::StrictParam(value),
            Sort::Type(level) => KernelSort::TypeComplex(self.push_complex(level)),
            Sort::Strict(level) => KernelSort::StrictComplex(self.push_complex(level)),
        }
    }

    fn push_complex(&mut self, level: Level) -> u32 {
        let index = self
            .base
            .as_ref()
            .map_or(0, |base| base.complex_levels.len())
            + self.local_complex_levels.len();
        self.local_complex_levels.push(level);
        u32::try_from(index).expect("complex level index overflow")
    }

    pub fn constant_levels(&self, start: u32, len: u32) -> &[Level] {
        self.columns().constant_levels(start, len)
    }
    pub fn sort_of(&self, sort: KernelSort) -> Sort {
        self.columns().sort_of(sort)
    }
    pub(crate) fn columns(&self) -> LevelColumns<'_> {
        LevelColumns {
            base: self.base.as_deref(),
            constants: &self.local_constant_levels,
            complex: &self.local_complex_levels,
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

    pub(crate) fn into_frozen_prefix(self) -> Arc<FrozenTermPrefix> {
        assert!(
            self.all_valid_and_interned,
            "only valid interned arenas may be sealed as checked prefixes"
        );
        let base_len = self.base_len();
        let total_len = base_len + self.local_terms.len();
        let Some(base) = self.base.as_deref() else {
            let columns = LevelColumns {
                base: None,
                constants: &self.local_constant_levels,
                complex: &self.local_complex_levels,
            };
            let terms = &self.local_terms;
            let mut binding_requirements = self.binding_requirements;
            binding_requirements.resize(total_len + 1, BindingSummary::NONE);
            binding_requirements.shrink_to_fit();
            let mut intern = TermInternTable::with_frozen_capacity(self.intern.len());
            for entry_index in self.intern.iter_indices() {
                let hash = terms[(entry_index - 1) as usize].stored_hash(columns);
                intern.insert_unique_frozen(hash, entry_index);
            }
            let mut binary_intern =
                BinaryInternTable::with_frozen_capacity(self.binary_intern.len());
            for slot in self.binary_intern.iter_slots() {
                binary_intern.insert_unique_frozen(
                    binary_slot_kind(slot),
                    slot[0],
                    slot[1],
                    binary_slot_result(slot),
                );
            }
            let mut zero_level_constants = self.zero_level_constants;
            zero_level_constants.shrink_to_fit();
            let prefix_id = next_prefix_id();
            return Arc::new(FrozenTermPrefix {
                prefix_id,
                terms: self.local_terms,
                constant_levels: self.local_constant_levels,
                complex_levels: self.local_complex_levels,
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
            });
        };

        let columns = self.columns();
        let mut terms = Vec::with_capacity(total_len);
        terms.extend_from_slice(&base.terms);
        terms.extend_from_slice(&self.local_terms);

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
        let mut intern = TermInternTable::with_frozen_capacity(total_intern);
        for entry_index in base.intern.iter_indices() {
            let hash = terms[(entry_index - 1) as usize].stored_hash(columns);
            intern.insert_unique_frozen(hash, entry_index);
        }

        let total_binary = base.binary_intern.len() + self.binary_intern.len();
        let mut binary_intern = BinaryInternTable::with_frozen_capacity(total_binary);
        for slot in base.binary_intern.iter_slots() {
            binary_intern.insert_unique_frozen(
                binary_slot_kind(slot),
                slot[0],
                slot[1],
                binary_slot_result(slot),
            );
        }
        for slot in self.binary_intern.iter_slots() {
            binary_intern.insert_unique_frozen(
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
            if let KernelTerm::Constant {
                declaration,
                levels_len: 0,
                ..
            } = term
                && (*declaration as usize) < MAX_DIRECT_CONSTANTS
            {
                let slot = *declaration as usize;
                if slot >= zero_level_constants.len() {
                    zero_level_constants.resize(slot + 1, None);
                }
                zero_level_constants[slot] = Some(TermHandle::from_parts(entry_index, 1));
            } else {
                let hash = term.stored_hash(columns);
                intern.insert_unique_frozen(hash, entry_index);
            }
        }
        zero_level_constants.shrink_to_fit();
        let prefix_id = next_prefix_id();
        let mut constant_levels = base.constant_levels.clone();
        constant_levels.extend(self.local_constant_levels);
        let mut complex_levels = base.complex_levels.clone();
        complex_levels.extend(self.local_complex_levels);
        Arc::new(FrozenTermPrefix {
            constant_levels,
            complex_levels,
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
            local_constant_levels: Vec::new(),
            local_complex_levels: Vec::new(),
            local_terms: Vec::with_capacity(64),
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
        self.clear_delta();
        self.restore_prefix();
    }

    fn clear_delta(&mut self) {
        self.substitution_prefix = None;
        self.local_constant_levels.clear();
        self.local_complex_levels.clear();
        if self.local_terms.capacity() > RETAINED_TERM_SLOTS {
            self.local_terms = Vec::with_capacity(64);
        } else {
            self.local_terms.clear();
        }
        if self.binding_requirements.capacity() > RETAINED_TERM_SLOTS {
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
        self.reset_prefix(Prefix::Shared(prefix));
    }

    /// Borrow a process-lifetime prefix without updating its reference count.
    pub fn reset_to_static_frozen_prefix(&mut self, base: &'static FrozenTermPrefix) {
        self.reset_prefix(Prefix::Static(base));
    }
    fn reset_prefix(&mut self, prefix: Prefix) {
        self.base = Some(prefix);
        self.clear_local_terms_retain_capacity();
    }

    // Leaf handles into the old delta must not survive even a same-prefix reset.
    fn restore_prefix(&mut self) {
        let prefix = self.base.as_deref();
        self.prefix_id = prefix.map_or(0, |base| base.prefix_id);
        self.base_len = prefix.map_or(0, FrozenTermPrefix::len);
        self.cached_two = prefix.and_then(|base| base.cached_two);
        self.cached_two_zero = prefix.and_then(|base| base.cached_two_zero);
        self.cached_two_one = prefix.and_then(|base| base.cached_two_one);
        self.cached_empty = prefix.and_then(|base| base.cached_empty);
        self.cached_type_zero = prefix.and_then(|base| base.cached_type_zero);
        self.cached_strict_zero = prefix.and_then(|base| base.cached_strict_zero);
        self.cached_vars = prefix.map_or([None; 16], |base| base.cached_vars);
        self.all_valid_and_interned = true;
    }

    /// Resets this arena to an empty, valid, hash-consed state while retaining
    /// its local backing buffers up to a bounded cap.
    pub fn reset_empty(&mut self) {
        self.base = None;
        self.clear_local_terms_retain_capacity();
    }
}

impl Default for TermArena {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Copy)]
pub(crate) struct LevelColumns<'a> {
    pub(super) base: Option<&'a FrozenTermPrefix>,
    pub(super) constants: &'a [Level],
    pub(super) complex: &'a [Level],
}
impl<'a> LevelColumns<'a> {
    pub(super) fn constant_levels(self, start: u32, len: u32) -> &'a [Level] {
        let base = self
            .base
            .map_or(&[][..], |base| base.constant_levels.as_slice());
        let start = start as usize;
        let (levels, offset) = if start < base.len() {
            (base, start)
        } else {
            (self.constants, start - base.len())
        };
        &levels[offset..offset + len as usize]
    }
    fn complex(self, index: u32) -> &'a Level {
        let base = self
            .base
            .map_or(&[][..], |base| base.complex_levels.as_slice());
        let index = index as usize;
        if index < base.len() {
            &base[index]
        } else {
            &self.complex[index - base.len()]
        }
    }
    pub(crate) fn with_level<Result>(
        self,
        sort: KernelSort,
        visit: impl FnOnce(&Level) -> Result,
    ) -> Result {
        match sort {
            KernelSort::TypeConst(value) | KernelSort::StrictConst(value) => {
                visit(&Level::Constant(value))
            }
            KernelSort::TypeParam(value) | KernelSort::StrictParam(value) => {
                visit(&Level::Parameter(value))
            }
            KernelSort::TypeComplex(index) | KernelSort::StrictComplex(index) => {
                visit(self.complex(index))
            }
        }
    }

    pub(super) fn sort_of(self, sort: KernelSort) -> Sort {
        match sort {
            KernelSort::TypeConst(value) => Sort::Type(Level::Constant(value)),
            KernelSort::StrictConst(value) => Sort::Strict(Level::Constant(value)),
            KernelSort::TypeParam(value) => Sort::Type(Level::Parameter(value)),
            KernelSort::StrictParam(value) => Sort::Strict(Level::Parameter(value)),
            KernelSort::TypeComplex(index) => Sort::Type(self.complex(index).clone()),
            KernelSort::StrictComplex(index) => Sort::Strict(self.complex(index).clone()),
        }
    }
}
