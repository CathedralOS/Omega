// Indexed value-equality tables and copy-on-write cycle-checked substitution for `predicate_denotation`.

use arena::BuildIndexHasher;
use semantic_vocabulary::{
    IntegerMathTerm, Proposition, ScalarReadProjection, ScalarTerm, ScalarType, ValueId,
};
use std::borrow::Cow;
use std::hash::{BuildHasher, Hash};

use super::{Budget, PredicateDenotationError};

const HASH_INDEX_THRESHOLD: usize = 8;
const DENSE_VALUE_ID_LIMIT: usize = 4096;
const DENSE_VALUE_THRESHOLD: usize = 4;
const EMPTY_VALUE_SLOT: u32 = u32::MAX; // :ValueDenseFallback
const MULTI_VALUE_SLOT: u32 = u32::MAX - 1; // :ValueDenseFallback

#[inline]
fn hash_scalar_term(term: &ScalarTerm) -> u64 {
    let mut hasher = BuildIndexHasher.build_hasher();
    term.hash(&mut hasher);
    std::hash::Hasher::finish(&hasher)
}

/// Lifetime-free open-addressed index over non-`Value` definition subjects.
/// Stays empty (zero heap allocation) below `HASH_INDEX_THRESHOLD`; once
/// populated, resolves subjects in O(1) against caller-owned storage.
#[derive(Default)]
struct ScalarTermIndex {
    entries: Vec<(u64, usize)>, // `(hash, def_pos)` pairs; `buckets` stores 1-based indices into this vec.
    buckets: Vec<u32>, // Power-of-two linear-probing table; 0 means empty, >=1 means `entries[v - 1]`.
}

impl ScalarTermIndex {
    #[inline]
    fn is_active(&self) -> bool {
        !self.buckets.is_empty()
    }

    #[inline]
    fn find<'a>(
        &self,
        target: &ScalarTerm,
        hash: u64,
        subject_at: impl Fn(usize) -> Option<&'a ScalarTerm>,
    ) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                return None;
            }
            let (entry_hash, entry_position) = self.entries[(entry - 1) as usize];
            if entry_hash == hash && subject_at(entry_position) == Some(target) {
                return Some(entry_position);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, hash: u64, pos: usize) {
        if (self.entries.len() + 1) * 2 > self.buckets.len() {
            let new_len = (self.buckets.len() * 2).max(32);
            self.buckets.clear();
            self.buckets.resize(new_len, 0);
            let mask = new_len - 1;
            for (index, &(entry_hash, _)) in self.entries.iter().enumerate() {
                let mut slot = (entry_hash as usize) & mask;
                while self.buckets[slot] != 0 {
                    slot = (slot + 1) & mask;
                }
                self.buckets[slot] = (index + 1) as u32;
            }
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.buckets[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        self.entries.push((hash, pos));
        debug_assert!(self.entries.len() <= u32::MAX as usize);
        self.buckets[slot] = self.entries.len() as u32;
    }

    fn build_from<'a>(
        positions: &[usize],
        subject_at: impl Fn(usize) -> Option<&'a ScalarTerm>,
    ) -> Self {
        let mut index = Self {
            entries: Vec::with_capacity(positions.len()),
            buckets: vec![0u32; (positions.len() * 2).next_power_of_two().max(32)],
        };
        for &entry_position in positions {
            if let Some(subject) = subject_at(entry_position) {
                index.insert(hash_scalar_term(subject), entry_position);
            }
        }
        index
    }
}

pub(super) trait EqualityLookup {
    fn lookup(&self, original: &ScalarTerm) -> Option<(usize, &ScalarTerm)>;
}

// :ValueDenseFallback
// `value_dense` maps small `ValueId`s (< `DENSE_VALUE_ID_LIMIT`) directly to a definition
// position in O(1). A slot holds `EMPTY_VALUE_SLOT` when unseen, a position when unique, or
// `MULTI_VALUE_SLOT` if multiple definitions share the same raw `ValueId` (e.g., distinct
// types). Whenever a slot hits `MULTI_VALUE_SLOT` or an ID exceeds `DENSE_VALUE_ID_LIMIT`,
// we set `needs_sorted_value_defs` and sort `value_defs` in `finish()` so lookups fall back
// to `find_value_def_start`.
pub(super) struct ValueEqualities<'input> {
    definitions: Vec<(&'input ScalarTerm, &'input ScalarTerm)>,
    value_defs: Vec<(ValueId, usize)>, // `(id, pos)` into `definitions`; sorted iff `needs_sorted_value_defs`.
    value_dense: Vec<u32>, // :ValueDenseFallback; stays empty below `DENSE_VALUE_THRESHOLD`.
    needs_sorted_value_defs: bool, // :ValueDenseFallback
    other_defs: Vec<usize>, // Positions of non-`Value` subjects in `definitions`.
    other_index: ScalarTermIndex, // Activated once `other_defs.len() >= HASH_INDEX_THRESHOLD`.
}

/// Owned, pre-indexed equation table for callers that reuse a fixed set of
/// checked equations across many queries without re-validating or re-indexing.
pub(super) struct OwnedValueEqualities {
    equations: std::sync::Arc<[Proposition]>, // Caller's checked `Equal(subject, rhs)` propositions.
    def_eq_indices: std::sync::Arc<[usize]>, // Maps dense definition `pos` -> index in `equations`.
    value_defs: std::sync::Arc<[(ValueId, usize)]>, // `(id, pos)` into `def_eq_indices`; sorted iff `needs_sorted_value_defs`.
    value_dense: std::sync::Arc<[u32]>,             // :ValueDenseFallback
    needs_sorted_value_defs: bool,                  // :ValueDenseFallback
    other_defs: std::sync::Arc<[usize]>, // Positions of non-`Value` subjects in `def_eq_indices`.
    other_index: ScalarTermIndex, // Activated once `other_defs.len() >= HASH_INDEX_THRESHOLD`.
}

#[inline]
fn record_dense_value_slot(
    value_dense: &mut Vec<u32>,
    needs_sorted_value_defs: &mut bool,
    id: ValueId,
    pos: usize,
) {
    if let Ok(slot) = usize::try_from(id.get())
        && slot < DENSE_VALUE_ID_LIMIT
        && pos < MULTI_VALUE_SLOT as usize
    {
        if slot >= value_dense.len() {
            value_dense.resize(slot + 1, EMPTY_VALUE_SLOT);
        }
        let existing = value_dense[slot];
        if existing == EMPTY_VALUE_SLOT {
            value_dense[slot] = pos as u32;
        } else {
            value_dense[slot] = MULTI_VALUE_SLOT;
            *needs_sorted_value_defs = true;
        }
    } else {
        *needs_sorted_value_defs = true;
    }
}

#[cold]
#[inline(never)]
fn build_dense_value_slots(
    value_defs: &[(ValueId, usize)],
    needs_sorted_value_defs: &mut bool,
) -> Vec<u32> {
    let mut max_slot: Option<usize> = None;
    for &(id, entry_position) in value_defs {
        if let Ok(slot) = usize::try_from(id.get())
            && slot < DENSE_VALUE_ID_LIMIT
            && entry_position < MULTI_VALUE_SLOT as usize
        {
            max_slot = Some(max_slot.map_or(slot, |current_max| current_max.max(slot)));
        } else {
            *needs_sorted_value_defs = true;
        }
    }
    let Some(max_slot) = max_slot else {
        return Vec::new();
    };
    let mut value_dense = vec![EMPTY_VALUE_SLOT; max_slot + 1];
    for &(id, entry_position) in value_defs {
        if let Ok(slot) = usize::try_from(id.get())
            && slot < value_dense.len()
            && entry_position < MULTI_VALUE_SLOT as usize
        {
            if value_dense[slot] == EMPTY_VALUE_SLOT {
                value_dense[slot] = entry_position as u32;
            } else {
                value_dense[slot] = MULTI_VALUE_SLOT;
                *needs_sorted_value_defs = true;
            }
        }
    }
    value_dense
}

impl OwnedValueEqualities {
    pub(super) fn from_checked_equations(equations: Vec<Proposition>) -> Self {
        let equations: std::sync::Arc<[Proposition]> = std::sync::Arc::from(equations);
        let mut def_eq_indices: Vec<usize> = Vec::new();
        let mut value_defs: Vec<(ValueId, usize)> = Vec::new();
        let mut value_dense: Vec<u32> = Vec::new();
        let mut needs_sorted_value_defs = false;
        let mut other_defs: Vec<usize> = Vec::new();
        let mut other_index = ScalarTermIndex::default();

        for (eq_idx, axiom) in equations.iter().enumerate() {
            let Some((left, right)) = axiom.as_equal() else {
                continue;
            };
            if !is_definition_subject(left) || left == right {
                continue;
            }
            if let ScalarTerm::Value { id, .. } = *left {
                let duplicate = if !value_dense.is_empty() {
                    match usize::try_from(id.get()) {
                        Ok(slot) if slot < value_dense.len() => match value_dense[slot] {
                            EMPTY_VALUE_SLOT => false,
                            MULTI_VALUE_SLOT => {
                                value_defs.iter().any(|&(seen_id, entry_position)| {
                                    seen_id == id
                                        && equations[def_eq_indices[entry_position]]
                                            .as_equal()
                                            .map(|(left_term, _)| left_term)
                                            == Some(left)
                                })
                            }
                            first_pos => {
                                equations[def_eq_indices[first_pos as usize]]
                                    .as_equal()
                                    .map(|(left_term, _)| left_term)
                                    == Some(left)
                            }
                        },
                        Ok(slot) if slot < DENSE_VALUE_ID_LIMIT => false,
                        _ => value_defs.iter().any(|&(seen_id, entry_position)| {
                            seen_id == id
                                && equations[def_eq_indices[entry_position]]
                                    .as_equal()
                                    .map(|(left_term, _)| left_term)
                                    == Some(left)
                        }),
                    }
                } else {
                    value_defs.iter().any(|&(seen_id, entry_position)| {
                        seen_id == id
                            && equations[def_eq_indices[entry_position]]
                                .as_equal()
                                .map(|(left_term, _)| left_term)
                                == Some(left)
                    })
                };
                if duplicate {
                    continue;
                }
                let entry_position = def_eq_indices.len();
                def_eq_indices.push(eq_idx);
                value_defs.push((id, entry_position));
                if !value_dense.is_empty() {
                    record_dense_value_slot(
                        &mut value_dense,
                        &mut needs_sorted_value_defs,
                        id,
                        entry_position,
                    );
                } else if value_defs.len() >= DENSE_VALUE_THRESHOLD {
                    value_dense =
                        build_dense_value_slots(&value_defs, &mut needs_sorted_value_defs);
                }
            } else {
                let hash = if other_index.is_active() {
                    let term_hash = hash_scalar_term(left);
                    if other_index
                        .find(left, term_hash, |entry_index| {
                            equations[def_eq_indices[entry_index]]
                                .as_equal()
                                .map(|(left_term, _)| left_term)
                        })
                        .is_some()
                    {
                        continue;
                    }
                    Some(term_hash)
                } else {
                    if other_defs.iter().any(|&entry_position| {
                        equations[def_eq_indices[entry_position]]
                            .as_equal()
                            .map(|(left_term, _)| left_term)
                            == Some(left)
                    }) {
                        continue;
                    }
                    None
                };
                let entry_position = def_eq_indices.len();
                def_eq_indices.push(eq_idx);
                other_defs.push(entry_position);
                if let Some(term_hash) = hash {
                    other_index.insert(term_hash, entry_position);
                } else if other_defs.len() >= HASH_INDEX_THRESHOLD {
                    other_index = ScalarTermIndex::build_from(&other_defs, |entry_index| {
                        equations[def_eq_indices[entry_index]]
                            .as_equal()
                            .map(|(left_term, _)| left_term)
                    });
                }
            }
        }
        if needs_sorted_value_defs && value_defs.len() > 1 && !value_defs.is_sorted() {
            value_defs.sort_unstable();
        }
        Self {
            equations,
            def_eq_indices: std::sync::Arc::from(def_eq_indices),
            value_defs: std::sync::Arc::from(value_defs),
            value_dense: std::sync::Arc::from(value_dense),
            needs_sorted_value_defs,
            other_defs: std::sync::Arc::from(other_defs),
            other_index,
        }
    }
}

#[inline]
fn find_value_def_start(value_defs: &[(ValueId, usize)], id: ValueId) -> Option<usize> {
    let first = value_defs.first()?.0;
    if id < first {
        return None;
    }
    if id == first {
        return Some(0);
    }
    let last = value_defs[value_defs.len() - 1].0;
    if id > last {
        return None;
    }
    // Fast probe: when `ValueId`s are dense and contiguous starting at `first`,
    // `id - first` lands directly on the first matching entry without binary search.
    if let Ok(delta) = usize::try_from(id.get() - first.get())
        && delta < value_defs.len()
        && value_defs[delta].0 == id
        && (delta == 0 || value_defs[delta - 1].0 < id)
    {
        return Some(delta);
    }
    Some(value_defs.partition_point(|&(seen, _)| seen < id))
}

impl EqualityLookup for OwnedValueEqualities {
    fn lookup(&self, original: &ScalarTerm) -> Option<(usize, &ScalarTerm)> {
        if let ScalarTerm::Value { id, .. } = *original {
            if !self.value_dense.is_empty() {
                if let Ok(slot) = usize::try_from(id.get())
                    && slot < self.value_dense.len()
                {
                    match self.value_dense[slot] {
                        EMPTY_VALUE_SLOT => return None,
                        MULTI_VALUE_SLOT => {}
                        entry_position => {
                            let entry_position = entry_position as usize;
                            if let Some((subject, def)) =
                                self.equations[self.def_eq_indices[entry_position]].as_equal()
                                && subject == original
                            {
                                return Some((entry_position, def));
                            }
                            return None;
                        }
                    }
                } else if !self.needs_sorted_value_defs {
                    return None;
                }
            } else if !self.needs_sorted_value_defs {
                for &(seen, entry_position) in self.value_defs.iter() {
                    if seen == id
                        && let Some((subject, def)) =
                            self.equations[self.def_eq_indices[entry_position]].as_equal()
                        && subject == original
                    {
                        return Some((entry_position, def));
                    }
                }
                return None;
            }
            let start = find_value_def_start(&self.value_defs, id)?;
            for &(seen, entry_position) in &self.value_defs[start..] {
                if seen != id {
                    break;
                }
                if let Some((subject, def)) =
                    self.equations[self.def_eq_indices[entry_position]].as_equal()
                    && subject == original
                {
                    return Some((entry_position, def));
                }
            }
            return None;
        }
        if !is_definition_subject(original) {
            return None;
        }
        if self.other_index.is_active() {
            let entry_position =
                self.other_index
                    .find(original, hash_scalar_term(original), |entry_index| {
                        self.equations[self.def_eq_indices[entry_index]]
                            .as_equal()
                            .map(|(left_term, _)| left_term)
                    })?;
            let (_, def) = self.equations[self.def_eq_indices[entry_position]].as_equal()?;
            return Some((entry_position, def));
        }
        for &entry_position in self.other_defs.iter() {
            if let Some((subject, def)) =
                self.equations[self.def_eq_indices[entry_position]].as_equal()
                && subject == original
            {
                return Some((entry_position, def));
            }
        }
        None
    }
}

pub(super) fn is_definition_subject(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::Value { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
    )
}

impl<'input> ValueEqualities<'input> {
    pub(super) fn new() -> Self {
        Self {
            definitions: Vec::new(),
            value_defs: Vec::new(),
            value_dense: Vec::new(),
            needs_sorted_value_defs: false,
            other_defs: Vec::new(),
            other_index: ScalarTermIndex::default(),
        }
    }

    #[inline]
    pub(super) fn push_axiom(&mut self, axiom: &'input Proposition) {
        let Some((left, right)) = axiom.as_equal() else {
            return;
        };
        if !is_definition_subject(left) || left == right {
            return;
        }
        if let ScalarTerm::Value { id, .. } = *left {
            let duplicate = if !self.value_dense.is_empty() {
                match usize::try_from(id.get()) {
                    Ok(slot) if slot < self.value_dense.len() => match self.value_dense[slot] {
                        EMPTY_VALUE_SLOT => false,
                        MULTI_VALUE_SLOT => {
                            self.value_defs.iter().any(|&(seen_id, entry_position)| {
                                seen_id == id && self.definitions[entry_position].0 == left
                            })
                        }
                        first_pos => self.definitions[first_pos as usize].0 == left,
                    },
                    Ok(slot) if slot < DENSE_VALUE_ID_LIMIT => false,
                    _ => self.value_defs.iter().any(|&(seen_id, entry_position)| {
                        seen_id == id && self.definitions[entry_position].0 == left
                    }),
                }
            } else {
                self.value_defs.iter().any(|&(seen_id, entry_position)| {
                    seen_id == id && self.definitions[entry_position].0 == left
                })
            };
            if duplicate {
                return;
            }
            let entry_position = self.definitions.len();
            self.definitions.push((left, right));
            self.value_defs.push((id, entry_position));
            if !self.value_dense.is_empty() {
                record_dense_value_slot(
                    &mut self.value_dense,
                    &mut self.needs_sorted_value_defs,
                    id,
                    entry_position,
                );
            } else if self.value_defs.len() >= DENSE_VALUE_THRESHOLD {
                self.value_dense =
                    build_dense_value_slots(&self.value_defs, &mut self.needs_sorted_value_defs);
            }
        } else {
            let hash = if self.other_index.is_active() {
                let term_hash = hash_scalar_term(left);
                if self
                    .other_index
                    .find(left, term_hash, |entry_index| {
                        Some(self.definitions[entry_index].0)
                    })
                    .is_some()
                {
                    return;
                }
                Some(term_hash)
            } else {
                if self
                    .other_defs
                    .iter()
                    .any(|&entry_position| self.definitions[entry_position].0 == left)
                {
                    return;
                }
                None
            };
            let entry_position = self.definitions.len();
            self.definitions.push((left, right));
            self.other_defs.push(entry_position);
            if let Some(term_hash) = hash {
                self.other_index.insert(term_hash, entry_position);
            } else if self.other_defs.len() >= HASH_INDEX_THRESHOLD {
                self.other_index = ScalarTermIndex::build_from(&self.other_defs, |entry_index| {
                    Some(self.definitions[entry_index].0)
                });
            }
        }
    }

    pub(super) fn finish(&mut self) {
        if self.needs_sorted_value_defs && self.value_defs.len() > 1 && !self.value_defs.is_sorted()
        {
            self.value_defs.sort_unstable();
        }
    }

    pub(super) fn from_semantic_axioms(
        axioms: impl IntoIterator<Item = &'input Proposition>,
    ) -> Self {
        let mut table = Self::new();
        for axiom in axioms {
            table.push_axiom(axiom);
        }
        table.finish();
        table
    }
}

impl EqualityLookup for ValueEqualities<'_> {
    fn lookup(&self, original: &ScalarTerm) -> Option<(usize, &ScalarTerm)> {
        if let ScalarTerm::Value { id, .. } = *original {
            if !self.value_dense.is_empty() {
                if let Ok(slot) = usize::try_from(id.get())
                    && slot < self.value_dense.len()
                {
                    match self.value_dense[slot] {
                        EMPTY_VALUE_SLOT => return None,
                        MULTI_VALUE_SLOT => {}
                        entry_position => {
                            let entry_position = entry_position as usize;
                            return (self.definitions[entry_position].0 == original)
                                .then_some((entry_position, self.definitions[entry_position].1));
                        }
                    }
                } else if !self.needs_sorted_value_defs {
                    return None;
                }
            } else if !self.needs_sorted_value_defs {
                for &(seen, entry_position) in &self.value_defs {
                    if seen == id && self.definitions[entry_position].0 == original {
                        return Some((entry_position, self.definitions[entry_position].1));
                    }
                }
                return None;
            }
            let start = find_value_def_start(&self.value_defs, id)?;
            for &(seen, entry_position) in &self.value_defs[start..] {
                if seen != id {
                    break;
                }
                if self.definitions[entry_position].0 == original {
                    return Some((entry_position, self.definitions[entry_position].1));
                }
            }
            return None;
        }
        if !is_definition_subject(original) {
            return None;
        }
        if self.other_index.is_active() {
            let entry_position =
                self.other_index
                    .find(original, hash_scalar_term(original), |entry_index| {
                        Some(self.definitions[entry_index].0)
                    })?;
            return Some((entry_position, self.definitions[entry_position].1));
        }
        for &entry_position in &self.other_defs {
            if self.definitions[entry_position].0 == original {
                return Some((entry_position, self.definitions[entry_position].1));
            }
        }
        None
    }
}

const INLINE_ACTIVE_DEFS: usize = 8;

// Cycle-detection stack of currently expanding definition positions. Most substitution
// chains are shallow (<= 8), so we keep the active set inline on the stack and only
// spill to `overflow` for deeper chains.
struct ActiveDefinitions {
    inline: [usize; INLINE_ACTIVE_DEFS],
    inline_len: usize,    // Number of valid entries in `inline[..inline_len]`.
    overflow: Vec<usize>, // Used only once `inline` is full; popped before `inline`.
}

impl ActiveDefinitions {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [0; INLINE_ACTIVE_DEFS],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn contains(&self, pos: usize) -> bool {
        self.inline[..self.inline_len].contains(&pos)
            || (!self.overflow.is_empty() && self.overflow.contains(&pos))
    }

    #[inline]
    fn push(&mut self, pos: usize) {
        if self.overflow.is_empty() && self.inline_len < INLINE_ACTIVE_DEFS {
            self.inline[self.inline_len] = pos;
            self.inline_len += 1;
        } else {
            self.overflow.push(pos);
        }
    }

    #[inline]
    fn pop(&mut self) {
        if self.overflow.pop().is_none() && self.inline_len > 0 {
            self.inline_len -= 1;
        }
    }
}

pub(super) fn proposition_cow<'a>(
    equalities: &impl EqualityLookup,
    original: &'a Proposition,
    budget: &mut Budget,
    depth: usize,
) -> Result<Cow<'a, Proposition>, PredicateDenotationError> {
    let mut active = ActiveDefinitions::new();
    proposition_cow_inner(equalities, original, budget, depth, &mut active)
}

fn proposition_cow_inner<'a>(
    equalities: &impl EqualityLookup,
    original: &'a Proposition,
    budget: &mut Budget,
    depth: usize,
    active: &mut ActiveDefinitions,
) -> Result<Cow<'a, Proposition>, PredicateDenotationError> {
    budget.proposition(original, depth)?;
    match original {
        Proposition::Equal(left, right) => {
            let left_term = scalar_cow(equalities, left, budget, depth + 1, active)?;
            let right_term = scalar_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&left_term, &right_term),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                Ok(Cow::Owned(Proposition::Equal(
                    left_term.into_owned(),
                    right_term.into_owned(),
                )))
            }
        }
        Proposition::LessThan(left, right) => {
            let left_term = scalar_cow(equalities, left, budget, depth + 1, active)?;
            let right_term = scalar_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&left_term, &right_term),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                Ok(Cow::Owned(Proposition::LessThan(
                    left_term.into_owned(),
                    right_term.into_owned(),
                )))
            }
        }
        Proposition::LessOrEqual(left, right) => {
            let left_term = scalar_cow(equalities, left, budget, depth + 1, active)?;
            let right_term = scalar_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&left_term, &right_term),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                Ok(Cow::Owned(Proposition::LessOrEqual(
                    left_term.into_owned(),
                    right_term.into_owned(),
                )))
            }
        }
        Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            let left_term = scalar_cow(equalities, left, budget, depth + 1, active)?;
            let right_term = scalar_cow(equalities, right, budget, depth + 1, active)?;
            let needs_swap = kind.is_symmetric() && left_term.as_ref() > right_term.as_ref();
            if !needs_swap
                && matches!(
                    (&left_term, &right_term),
                    (Cow::Borrowed(_), Cow::Borrowed(_))
                )
            {
                Ok(Cow::Borrowed(original))
            } else {
                let (mut left_term, mut right_term) =
                    (left_term.into_owned(), right_term.into_owned());
                if needs_swap {
                    std::mem::swap(&mut left_term, &mut right_term);
                }
                Ok(Cow::Owned(Proposition::ScalarIeeeFloatComparison {
                    kind: *kind,
                    format: *format,
                    left: left_term,
                    right: right_term,
                }))
            }
        }
        Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
            let mut owned: Option<Vec<Proposition>> = None;
            for (value_index, child) in children.iter().enumerate() {
                let child_cow =
                    proposition_cow_inner(equalities, child, budget, depth + 1, active)?;
                match (child_cow, &mut owned) {
                    (Cow::Borrowed(_), None) => {}
                    (Cow::Borrowed(borrowed_child), Some(vec)) => vec.push(borrowed_child.clone()),
                    (Cow::Owned(owned_child), Some(vec)) => vec.push(owned_child),
                    (Cow::Owned(owned_child), None) => {
                        let mut vec = Vec::with_capacity(children.len());
                        vec.extend(children[..value_index].iter().cloned());
                        vec.push(owned_child);
                        owned = Some(vec);
                    }
                }
            }
            if let Some(vec) = owned {
                Ok(Cow::Owned(
                    if matches!(original, Proposition::Conjunction(_)) {
                        Proposition::Conjunction(vec)
                    } else {
                        Proposition::Disjunction(vec)
                    },
                ))
            } else {
                Ok(Cow::Borrowed(original))
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let rewritten_premise =
                proposition_cow_inner(equalities, premise, budget, depth + 1, active)?;
            let rewritten_conclusion =
                proposition_cow_inner(equalities, conclusion, budget, depth + 1, active)?;
            if matches!(
                (&rewritten_premise, &rewritten_conclusion),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                Ok(Cow::Owned(Proposition::Implication {
                    premise: Box::new(rewritten_premise.into_owned()),
                    conclusion: Box::new(rewritten_conclusion.into_owned()),
                }))
            }
        }
        Proposition::IntegerMathEqual(left, right) => {
            let left_term = mathematical_cow(equalities, left, budget, depth + 1, active)?;
            let right_term = mathematical_cow(equalities, right, budget, depth + 1, active)?;
            let needs_swap = left_term.as_ref() > right_term.as_ref();
            if !needs_swap
                && matches!(
                    (&left_term, &right_term),
                    (Cow::Borrowed(_), Cow::Borrowed(_))
                )
            {
                Ok(Cow::Borrowed(original))
            } else {
                let (mut left_term, mut right_term) =
                    (left_term.into_owned(), right_term.into_owned());
                if needs_swap {
                    std::mem::swap(&mut left_term, &mut right_term);
                }
                Ok(Cow::Owned(Proposition::IntegerMathEqual(
                    left_term, right_term,
                )))
            }
        }
        Proposition::IntegerMathLessThan(left, right) => {
            let left_term = mathematical_cow(equalities, left, budget, depth + 1, active)?;
            let right_term = mathematical_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&left_term, &right_term),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                Ok(Cow::Owned(Proposition::IntegerMathLessThan(
                    left_term.into_owned(),
                    right_term.into_owned(),
                )))
            }
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            let left_term = mathematical_cow(equalities, left, budget, depth + 1, active)?;
            let right_term = mathematical_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&left_term, &right_term),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                Ok(Cow::Owned(Proposition::IntegerMathLessOrEqual(
                    left_term.into_owned(),
                    right_term.into_owned(),
                )))
            }
        }
        Proposition::FloatIntegerConversion(clause) => {
            let rewritten_source =
                scalar_cow(equalities, &clause.source, budget, depth + 1, active)?;
            let rewritten_result =
                scalar_cow(equalities, &clause.result, budget, depth + 1, active)?;
            if matches!(
                (&rewritten_source, &rewritten_result),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                let mut updated = clause.clone();
                if let Cow::Owned(rewritten_source) = rewritten_source {
                    updated.source = rewritten_source;
                }
                if let Cow::Owned(rewritten_result) = rewritten_result {
                    updated.result = rewritten_result;
                }
                Ok(Cow::Owned(Proposition::FloatIntegerConversion(updated)))
            }
        }
        Proposition::IeeeFloatIntegerExact { source, .. }
        | Proposition::IntegerIeeeFloatExact { source, .. } => {
            let source_cow = scalar_cow(equalities, source, budget, depth + 1, active)?;
            match source_cow {
                Cow::Borrowed(_) => Ok(Cow::Borrowed(original)),
                Cow::Owned(new_source) => {
                    let mut updated = original.clone();
                    match &mut updated {
                        Proposition::IeeeFloatIntegerExact { source, .. }
                        | Proposition::IntegerIeeeFloatExact { source, .. } => {
                            *source = new_source;
                        }
                        Proposition::Truth
                        | Proposition::Falsehood
                        | Proposition::Atom(_)
                        | Proposition::CpuSupports(_)
                        | Proposition::Equal(..)
                        | Proposition::LessThan(..)
                        | Proposition::LessOrEqual(..)
                        | Proposition::IntegerMathEqual(..)
                        | Proposition::IntegerMathLessThan(..)
                        | Proposition::IntegerMathLessOrEqual(..)
                        | Proposition::IeeeFloatComparison { .. }
                        | Proposition::ScalarIeeeFloatComparison { .. }
                        | Proposition::StructuralCaseMembership { .. }
                        | Proposition::Conjunction(_)
                        | Proposition::Disjunction(_)
                        | Proposition::Implication { .. }
                        | Proposition::ContentConservation(_)
                        | Proposition::FloatIntegerConversion(_)
                        | Proposition::DeclarationIdentity(_)
                        | Proposition::IsMere(_)
                        | Proposition::Squash(_)
                        | Proposition::Boxed(_)
                        | Proposition::Universal { .. }
                        | Proposition::PortWritten { .. }
                        | Proposition::ModelSpecificWritten { .. } => unreachable!(),
                    }
                    Ok(Cow::Owned(updated))
                }
            }
        }
        Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
            let mut any = false;
            let mapped = clause.map_float_sources(|source| {
                let child_cow = scalar_cow(equalities, source, budget, depth + 1, active)?;
                if matches!(child_cow, Cow::Owned(_)) {
                    any = true;
                }
                Ok::<_, PredicateDenotationError>(child_cow.into_owned())
            })?;
            if any {
                Ok(Cow::Owned(Proposition::DeclarationIdentity(mapped)))
            } else {
                Ok(Cow::Borrowed(original))
            }
        }
        Proposition::DeclarationIdentity(clause) => {
            let mut updated = None;
            for (value_index, value) in clause.values.iter().enumerate() {
                if let semantic_vocabulary::ClauseOperand::Scalar(term) = &value.operand {
                    let child_cow = scalar_cow(equalities, term, budget, depth + 1, active)?;
                    if let Cow::Owned(new_term) = child_cow {
                        let target = updated.get_or_insert_with(|| clause.clone());
                        target.values[value_index].operand =
                            semantic_vocabulary::ClauseOperand::Scalar(new_term);
                    }
                }
            }
            if let Some(clause) = updated {
                Ok(Cow::Owned(Proposition::DeclarationIdentity(clause)))
            } else {
                Ok(Cow::Borrowed(original))
            }
        }
        Proposition::IsMere(inner)
        | Proposition::Squash(inner)
        | Proposition::Boxed(inner)
        | Proposition::Universal { body: inner, .. } => {
            let child_cow = proposition_cow_inner(equalities, inner, budget, depth + 1, active)?;
            match child_cow {
                Cow::Borrowed(_) => Ok(Cow::Borrowed(original)),
                Cow::Owned(new_inner) => Ok(Cow::Owned(match original {
                    Proposition::IsMere(_) => Proposition::IsMere(Box::new(new_inner)),
                    Proposition::Squash(_) => Proposition::Squash(Box::new(new_inner)),
                    Proposition::Boxed(_) => Proposition::Boxed(Box::new(new_inner)),
                    Proposition::Universal {
                        carrier, binder, ..
                    } => Proposition::Universal {
                        carrier: *carrier,
                        binder: *binder,
                        body: Box::new(new_inner),
                    },
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => unreachable!(),
                })),
            }
        }
        Proposition::PortWritten { port, byte } => {
            let port_term = scalar_cow(equalities, port, budget, depth + 1, active)?;
            let byte_term = scalar_cow(equalities, byte, budget, depth + 1, active)?;
            if matches!(
                (&port_term, &byte_term),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                Ok(Cow::Owned(Proposition::PortWritten {
                    port: port_term.into_owned(),
                    byte: byte_term.into_owned(),
                }))
            }
        }
        Proposition::ModelSpecificWritten { index, value } => {
            let index_term = scalar_cow(equalities, index, budget, depth + 1, active)?;
            let value_term = scalar_cow(equalities, value, budget, depth + 1, active)?;
            if matches!(
                (&index_term, &value_term),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                Ok(Cow::Owned(Proposition::ModelSpecificWritten {
                    index: index_term.into_owned(),
                    value: value_term.into_owned(),
                }))
            }
        }
        Proposition::IeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_) => Ok(Cow::Borrowed(original)),
    }
}

fn mathematical_cow<'a>(
    equalities: &impl EqualityLookup,
    original: &'a IntegerMathTerm,
    budget: &mut Budget,
    depth: usize,
    active: &mut ActiveDefinitions,
) -> Result<Cow<'a, IntegerMathTerm>, PredicateDenotationError> {
    budget.step(depth)?;
    Ok(match original {
        IntegerMathTerm::Embed(operand) => {
            let scalar = scalar_cow(equalities, operand, budget, depth + 1, active)?;
            if scalar.scalar_type() != operand.scalar_type() {
                return Err(PredicateDenotationError::InvalidValueEquality);
            }
            if let Some(lifted) =
                crate::proof::integer_math_normalization::lift_exact_integer_term_with_applications(
                    &scalar,
                )
            {
                if &lifted == original {
                    Cow::Borrowed(original)
                } else {
                    Cow::Owned(lifted)
                }
            } else {
                match scalar {
                    Cow::Borrowed(_) => {
                        // Validate IntegerMathTerm::embed admissibility without allocating.
                        if matches!(operand.scalar_type(), ScalarType::Integer(_)) {
                            Cow::Borrowed(original)
                        } else {
                            return Err(PredicateDenotationError::InvalidValueEquality);
                        }
                    }
                    Cow::Owned(owned_scalar) => {
                        let term = IntegerMathTerm::embed(owned_scalar)
                            .ok_or(PredicateDenotationError::InvalidValueEquality)?;
                        Cow::Owned(term)
                    }
                }
            }
        }
        IntegerMathTerm::MathValue { source_type, value } => {
            let probe = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
            let scalar = scalar_cow(equalities, &probe, budget, depth + 1, active)?;
            if scalar.scalar_type() != ScalarType::Integer(*source_type) {
                return Err(PredicateDenotationError::InvalidValueEquality);
            }
            if matches!(scalar, Cow::Borrowed(_)) {
                return Ok(Cow::Borrowed(original));
            }
            let term =
                crate::proof::integer_math_normalization::lift_exact_integer_term_with_applications(
                    &scalar,
                )
                .or_else(|| IntegerMathTerm::embed(scalar.into_owned()))
                .ok_or(PredicateDenotationError::InvalidValueEquality)?;
            if &term == original {
                Cow::Borrowed(original)
            } else {
                Cow::Owned(term)
            }
        }
        IntegerMathTerm::IntegerLiteral(_) => Cow::Borrowed(original),
        IntegerMathTerm::Add(left, right) => {
            let rewritten_left = mathematical_cow(equalities, left, budget, depth + 1, active)?;
            let rewritten_right = mathematical_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&rewritten_left, &rewritten_right),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Cow::Borrowed(original)
            } else {
                Cow::Owned(IntegerMathTerm::Add(
                    Box::new(rewritten_left.into_owned()),
                    Box::new(rewritten_right.into_owned()),
                ))
            }
        }
        IntegerMathTerm::Subtract(left, right) => {
            let rewritten_left = mathematical_cow(equalities, left, budget, depth + 1, active)?;
            let rewritten_right = mathematical_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&rewritten_left, &rewritten_right),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Cow::Borrowed(original)
            } else {
                Cow::Owned(IntegerMathTerm::Subtract(
                    Box::new(rewritten_left.into_owned()),
                    Box::new(rewritten_right.into_owned()),
                ))
            }
        }
        IntegerMathTerm::Multiply(left, right) => {
            let rewritten_left = mathematical_cow(equalities, left, budget, depth + 1, active)?;
            let rewritten_right = mathematical_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&rewritten_left, &rewritten_right),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Cow::Borrowed(original)
            } else {
                Cow::Owned(IntegerMathTerm::Multiply(
                    Box::new(rewritten_left.into_owned()),
                    Box::new(rewritten_right.into_owned()),
                ))
            }
        }
        IntegerMathTerm::ShiftLeft { value, count } => {
            let rewritten_value = mathematical_cow(equalities, value, budget, depth + 1, active)?;
            let rewritten_count = mathematical_cow(equalities, count, budget, depth + 1, active)?;
            if matches!(
                (&rewritten_value, &rewritten_count),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Cow::Borrowed(original)
            } else {
                Cow::Owned(IntegerMathTerm::ShiftLeft {
                    value: Box::new(rewritten_value.into_owned()),
                    count: Box::new(rewritten_count.into_owned()),
                })
            }
        }
        IntegerMathTerm::Quotient(left, right) => {
            let rewritten_left = mathematical_cow(equalities, left, budget, depth + 1, active)?;
            let rewritten_right = mathematical_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&rewritten_left, &rewritten_right),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Cow::Borrowed(original)
            } else {
                Cow::Owned(IntegerMathTerm::Quotient(
                    Box::new(rewritten_left.into_owned()),
                    Box::new(rewritten_right.into_owned()),
                ))
            }
        }
        IntegerMathTerm::Remainder(left, right) => {
            let rewritten_left = mathematical_cow(equalities, left, budget, depth + 1, active)?;
            let rewritten_right = mathematical_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&rewritten_left, &rewritten_right),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Cow::Borrowed(original)
            } else {
                Cow::Owned(IntegerMathTerm::Remainder(
                    Box::new(rewritten_left.into_owned()),
                    Box::new(rewritten_right.into_owned()),
                ))
            }
        }
    })
}

fn scalar_cow<'a>(
    equalities: &impl EqualityLookup,
    original: &'a ScalarTerm,
    budget: &mut Budget,
    depth: usize,
    active: &mut ActiveDefinitions,
) -> Result<Cow<'a, ScalarTerm>, PredicateDenotationError> {
    budget.scalar(original, depth)?;
    if let Some((position, definition)) = equalities.lookup(original) {
        if active.contains(position) {
            return Err(PredicateDenotationError::CyclicValueEquality);
        }
        active.push(position);
        // Definitions need the same rebuilding rules as goal terms. In
        // particular, substituting a float literal under a bits projection
        // yields its integer representation even through a chain of reads.
        let result = scalar_cow(equalities, definition, budget, depth + 1, active);
        active.pop();
        return Ok(Cow::Owned(result?.into_owned()));
    }
    match original {
        ScalarTerm::StructuralRead {
            root,
            path,
            scalar_type,
        } => {
            let mut owned_path: Option<Vec<ScalarReadProjection>> = None;
            for (i, segment) in path.iter().enumerate() {
                if let ScalarReadProjection::Index(index) = segment {
                    let child_cow = scalar_cow(equalities, index, budget, depth + 1, active)?;
                    match (child_cow, &mut owned_path) {
                        (Cow::Borrowed(_), None) => {}
                        (Cow::Borrowed(_), Some(vec)) => vec.push(segment.clone()),
                        (Cow::Owned(owned_child), Some(vec)) => {
                            vec.push(ScalarReadProjection::Index(Box::new(owned_child)))
                        }
                        (Cow::Owned(owned_child), None) => {
                            let mut vec = Vec::with_capacity(path.len());
                            vec.extend(path[..i].iter().cloned());
                            vec.push(ScalarReadProjection::Index(Box::new(owned_child)));
                            owned_path = Some(vec);
                        }
                    }
                } else if let Some(vec) = &mut owned_path {
                    vec.push(segment.clone());
                }
            }
            if let Some(path) = owned_path {
                Ok(Cow::Owned(ScalarTerm::StructuralRead {
                    root: *root,
                    path,
                    scalar_type: *scalar_type,
                }))
            } else {
                Ok(Cow::Borrowed(original))
            }
        }
        super::scalar_term_unary_operand!(operand) => {
            let child_cow = scalar_cow(equalities, operand, budget, depth + 1, active)?;
            match child_cow {
                Cow::Borrowed(_) => Ok(Cow::Borrowed(original)),
                Cow::Owned(new_op) => Ok(Cow::Owned(replace_unary_operand(original, new_op))),
            }
        }
        super::scalar_term_binary_operands!(left, right) => {
            let left_cow = scalar_cow(equalities, left, budget, depth + 1, active)?;
            let right_cow = scalar_cow(equalities, right, budget, depth + 1, active)?;
            if matches!(
                (&left_cow, &right_cow),
                (Cow::Borrowed(_), Cow::Borrowed(_))
            ) {
                Ok(Cow::Borrowed(original))
            } else {
                Ok(Cow::Owned(replace_binary_operands(
                    original,
                    left_cow.into_owned(),
                    right_cow.into_owned(),
                )))
            }
        }
        ScalarTerm::DeclarationApplication { .. } => {
            Err("a declaration application requires its mathematical signature".into())
        }
        ScalarTerm::Application { .. }
        | ScalarTerm::Value { .. }
        | semantic_vocabulary::scalar_term_predicate_quint_pattern!(..)
        | ScalarTerm::Boolean(_)
        | semantic_vocabulary::scalar_integer_literal!()
        | ScalarTerm::IeeeFloatLiteral(_) => Ok(Cow::Borrowed(original)),
    }
}

fn replace_unary_operand(original: &ScalarTerm, new_operand: ScalarTerm) -> ScalarTerm {
    let operand = Box::new(new_operand);
    match original {
        ScalarTerm::BooleanNot { .. } => ScalarTerm::BooleanNot { operand },
        ScalarTerm::IntegerBitwiseNot { scalar_type, .. } => ScalarTerm::IntegerBitwiseNot {
            scalar_type: *scalar_type,
            operand,
        },
        ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            ..
        } => ScalarTerm::IntegerWiden {
            source_type: *source_type,
            target_type: *target_type,
            operand,
        },
        ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            ..
        } => ScalarTerm::IntegerExactCast {
            source_type: *source_type,
            target_type: *target_type,
            operand,
        },
        // A literal's bits are written in it, so they fold to that integer.
        ScalarTerm::IeeeFloatBits { format, .. } => {
            ScalarTerm::ieee_float_bits(*format, (*operand).clone()).unwrap_or(
                ScalarTerm::IeeeFloatBits {
                    format: *format,
                    operand,
                },
            )
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. } => unreachable!("unary scalar term expected"),
    }
}

fn replace_binary_operands(
    original: &ScalarTerm,
    new_left: ScalarTerm,
    new_right: ScalarTerm,
) -> ScalarTerm {
    let left = Box::new(new_left);
    let right = Box::new(new_right);
    match original {
        ScalarTerm::BooleanEqual { .. } => ScalarTerm::BooleanEqual { left, right },
        ScalarTerm::IntegerEqual { scalar_type, .. } => ScalarTerm::IntegerEqual {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::IntegerLessThan { scalar_type, .. } => ScalarTerm::IntegerLessThan {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::IntegerLessOrEqual { scalar_type, .. } => ScalarTerm::IntegerLessOrEqual {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::IntegerBitwiseAnd { scalar_type, .. } => ScalarTerm::IntegerBitwiseAnd {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::IntegerBitwiseOr { scalar_type, .. } => ScalarTerm::IntegerBitwiseOr {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::IntegerBitwiseXor { scalar_type, .. } => ScalarTerm::IntegerBitwiseXor {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::WrappingIntegerShiftLeft {
            value_type,
            count_type,
            ..
        } => ScalarTerm::WrappingIntegerShiftLeft {
            value_type: *value_type,
            count_type: *count_type,
            value: left,
            count: right,
        },
        ScalarTerm::WrappingIntegerShiftRight {
            value_type,
            count_type,
            ..
        } => ScalarTerm::WrappingIntegerShiftRight {
            value_type: *value_type,
            count_type: *count_type,
            value: left,
            count: right,
        },
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            ..
        } => ScalarTerm::ExactIntegerShiftLeft {
            value_type: *value_type,
            count_type: *count_type,
            value: left,
            count: right,
        },
        ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            ..
        } => ScalarTerm::ExactIntegerShiftRight {
            value_type: *value_type,
            count_type: *count_type,
            value: left,
            count: right,
        },
        ScalarTerm::ExactIntegerAdd { scalar_type, .. } => ScalarTerm::ExactIntegerAdd {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::ExactIntegerSubtract { scalar_type, .. } => ScalarTerm::ExactIntegerSubtract {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::ExactIntegerMultiply { scalar_type, .. } => ScalarTerm::ExactIntegerMultiply {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::ExactIntegerDivide { scalar_type, .. } => ScalarTerm::ExactIntegerDivide {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::ExactIntegerRemainder { scalar_type, .. } => {
            ScalarTerm::ExactIntegerRemainder {
                scalar_type: *scalar_type,
                left,
                right,
            }
        }
        ScalarTerm::WrappingIntegerDivide { scalar_type, .. } => {
            ScalarTerm::WrappingIntegerDivide {
                scalar_type: *scalar_type,
                left,
                right,
            }
        }
        ScalarTerm::WrappingIntegerRemainder { scalar_type, .. } => {
            ScalarTerm::WrappingIntegerRemainder {
                scalar_type: *scalar_type,
                left,
                right,
            }
        }
        ScalarTerm::SaturatingIntegerDivide { scalar_type, .. } => {
            ScalarTerm::SaturatingIntegerDivide {
                scalar_type: *scalar_type,
                left,
                right,
            }
        }
        ScalarTerm::SaturatingIntegerRemainder { scalar_type, .. } => {
            ScalarTerm::SaturatingIntegerRemainder {
                scalar_type: *scalar_type,
                left,
                right,
            }
        }
        ScalarTerm::WrappingIntegerAdd { scalar_type, .. } => ScalarTerm::WrappingIntegerAdd {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::SaturatingIntegerAdd { scalar_type, .. } => ScalarTerm::SaturatingIntegerAdd {
            scalar_type: *scalar_type,
            left,
            right,
        },
        ScalarTerm::WrappingIntegerSubtract { scalar_type, .. } => {
            ScalarTerm::WrappingIntegerSubtract {
                scalar_type: *scalar_type,
                left,
                right,
            }
        }
        ScalarTerm::SaturatingIntegerSubtract { scalar_type, .. } => {
            ScalarTerm::SaturatingIntegerSubtract {
                scalar_type: *scalar_type,
                left,
                right,
            }
        }
        ScalarTerm::WrappingIntegerMultiply { scalar_type, .. } => {
            ScalarTerm::WrappingIntegerMultiply {
                scalar_type: *scalar_type,
                left,
                right,
            }
        }
        ScalarTerm::SaturatingIntegerMultiply { scalar_type, .. } => {
            ScalarTerm::SaturatingIntegerMultiply {
                scalar_type: *scalar_type,
                left,
                right,
            }
        }
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => unreachable!("binary scalar term expected"),
    }
}
