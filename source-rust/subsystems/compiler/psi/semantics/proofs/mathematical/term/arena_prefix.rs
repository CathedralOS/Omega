use std::sync::Arc;

use arena::Arena;

use super::intern_tables::{binary_slot_kind, binary_slot_result};
use super::{
    BinaryInternTable, BindingSummary, FrozenTermPrefix, MAX_DIRECT_CONSTANTS, Term, TermArena,
    TermHandle, TermInternTable, next_prefix_id,
};

impl FrozenTermPrefix {
    pub(crate) fn prefix_id(&self) -> u64 {
        self.prefix_id
    }

    pub(crate) fn len(&self) -> u32 {
        self.terms.len() as u32
    }

    pub(crate) fn all_constants_below(&self, declaration_limit: usize) -> bool {
        self.terms.iter().all(|term| match term {
            Term::Constant { declaration, .. } => (*declaration as usize) < declaration_limit,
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
    pub(super) fn base_len(&self) -> usize {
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
    pub(super) fn base_zero_level_constants_len(&self) -> usize {
        self.base
            .as_ref()
            .map_or(0, |base| base.zero_level_constants.len())
    }

    #[inline]
    pub(super) fn push_term(&mut self, term: Term) -> TermHandle {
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
        let prefix_id = next_prefix_id();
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
            let prefix_id = next_prefix_id();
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
        let prefix_id = next_prefix_id();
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
}

impl Default for TermArena {
    fn default() -> Self {
        Self::new()
    }
}
