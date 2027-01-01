// Support module for `tables`: deduplicates identical immutable `ValueRow` and
// `PlaceRow` tables across machines entering the same lowered loop via `Arc`
// copy-on-write wrappers (`CheckingRows`) and a flat open-addressed interner
// (`SharedRowSet`), while keeping row identities machine-local.

use std::hash::{BuildHasher, Hash};
use std::sync::Arc;

use arena::{FlatFnvMap, IdTable, InlineProbeTable};
#[cfg(test)]
use semantic_vocabulary::ValueId;

use super::{MachineTables, PlaceRows, values::ValueRow};

/// Flat open-addressed interning set for shared immutable row tables.
/// Caches each table's 64-bit hash alongside its `Arc` so probes short-circuit
/// before deep equality and resizes never re-hash existing tables.
pub(super) struct SharedRowSet<T> {
    entries: Vec<(u64, Arc<T>)>,
    // 0 = empty, non-zero = 1-based index into `entries`.
    buckets: Vec<u32>,
}

impl<T> Default for SharedRowSet<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<T: Eq + Hash> SharedRowSet<T> {
    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn insert_bucket(buckets: &mut [u32], hash: u64, raw: u32) {
        let mask = buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while buckets[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        buckets[slot] = raw;
    }

    fn ensure_capacity(&mut self, next_len: usize) {
        // Maintain <= 70% load factor without division.
        if self.buckets.len() * 7 >= next_len * 10 {
            return;
        }
        let capacity = (next_len * 2).next_power_of_two().max(16);
        let mut buckets = vec![0u32; capacity];
        for (index, &(hash, _)) in self.entries.iter().enumerate() {
            Self::insert_bucket(&mut buckets, hash, index as u32 + 1);
        }
        self.buckets = buckets;
    }

    pub(super) fn share(&mut self, table: &mut Arc<T>) {
        let hash = arena::BuildIndexHasher.hash_one(table.as_ref());
        if let Some(mask) = self.buckets.len().checked_sub(1) {
            let mut slot = (hash as usize) & mask;
            loop {
                let raw = self.buckets[slot];
                if raw == 0 {
                    break;
                }
                let (existing_hash, existing) = &self.entries[raw as usize - 1];
                if *existing_hash == hash && existing.as_ref() == table.as_ref() {
                    *table = Arc::clone(existing);
                    return;
                }
                slot = (slot + 1) & mask;
            }
        }
        let raw = u32::try_from(self.entries.len() + 1)
            .expect("shared row interner overflowed u32 entries");
        self.entries.push((hash, Arc::clone(table)));
        let previous_capacity = self.buckets.len();
        self.ensure_capacity(self.entries.len());
        if self.buckets.len() == previous_capacity {
            Self::insert_bucket(&mut self.buckets, hash, raw);
        }
    }
}

#[derive(Debug, Clone)]
struct PackedOffsetRows<T> {
    slab: Arc<Box<[T]>>,
    first: u64,
    start: u32,
    len: u32,
}

#[derive(Debug, Clone)]
enum CheckingRowsStorage<Id, T> {
    Empty,
    Owned(Arc<IdTable<Id, T>>),
    /// Wave-packed slice starting at identity `1` (the common case for every
    /// machine-local table), keeping `CheckingRows` at 24 bytes inline.
    PackedFromOne {
        slab: Arc<Box<[T]>>,
        start: u32,
        len: u32,
    },
    /// Wave-packed slice starting at an identity other than `1`.
    PackedOffset(Box<PackedOffsetRows<T>>),
}

#[derive(Debug, Clone)]
pub struct CheckingRows<Id, T>(CheckingRowsStorage<Id, T>);

const _: () =
    assert!(std::mem::size_of::<CheckingRows<semantic_vocabulary::ObligationId, u8>>() <= 24);

impl<Id: arena::NumericId + Copy + Eq + Hash, T: Hash> Hash for CheckingRows<Id, T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.len().hash(state);
        for (id, row) in self.iter() {
            id.hash(state);
            row.hash(state);
        }
    }
}

impl<Id, T> Default for CheckingRows<Id, T> {
    fn default() -> Self {
        Self(CheckingRowsStorage::Empty)
    }
}

impl<Id: arena::NumericId, T> From<IdTable<Id, T>> for CheckingRows<Id, T> {
    fn from(table: IdTable<Id, T>) -> Self {
        if table.is_empty() {
            Self(CheckingRowsStorage::Empty)
        } else {
            Self(CheckingRowsStorage::Owned(Arc::new(table)))
        }
    }
}

impl<Id, T> CheckingRows<Id, T> {
    /// Returns mutable access only when this table is uniquely owned (not
    /// empty, shared, or packed into a wave slab).
    pub fn get_mut_if_unique(&mut self) -> Option<&mut IdTable<Id, T>> {
        match &mut self.0 {
            CheckingRowsStorage::Empty
            | CheckingRowsStorage::PackedFromOne { .. }
            | CheckingRowsStorage::PackedOffset(_) => None,
            CheckingRowsStorage::Owned(table) => Arc::get_mut(table),
        }
    }

    pub fn clear(&mut self) {
        self.0 = CheckingRowsStorage::Empty;
    }
}

impl<Id: arena::NumericId, T> CheckingRows<Id, T> {
    pub fn is_packed(&self) -> bool {
        match &self.0 {
            CheckingRowsStorage::Empty
            | CheckingRowsStorage::PackedFromOne { .. }
            | CheckingRowsStorage::PackedOffset(_) => true,
            CheckingRowsStorage::Owned(table) => table.is_empty() && table.capacity() == 0,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match &self.0 {
            CheckingRowsStorage::Empty => 0,
            CheckingRowsStorage::Owned(table) => table.len(),
            CheckingRowsStorage::PackedFromOne { len, .. } => *len as usize,
            CheckingRowsStorage::PackedOffset(packed) => packed.len as usize,
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        match &self.0 {
            CheckingRowsStorage::Empty => &[],
            CheckingRowsStorage::Owned(table) => table.as_slice(),
            CheckingRowsStorage::PackedFromOne { slab, start, len } => {
                let start = *start as usize;
                &slab[start..start + *len as usize]
            }
            CheckingRowsStorage::PackedOffset(packed) => {
                let start = packed.start as usize;
                &packed.slab[start..start + packed.len as usize]
            }
        }
    }

    #[inline]
    pub fn values(&self) -> std::slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    #[inline]
    pub fn first_raw(&self) -> u64 {
        match &self.0 {
            CheckingRowsStorage::Empty | CheckingRowsStorage::PackedFromOne { .. } => 1,
            CheckingRowsStorage::Owned(table) => table.first_raw(),
            CheckingRowsStorage::PackedOffset(packed) => packed.first,
        }
    }

    #[inline]
    pub fn get(&self, identity: Id) -> Option<&T> {
        let offset = identity.get().checked_sub(self.first_raw())?;
        let index = usize::try_from(offset).ok()?;
        self.as_slice().get(index)
    }

    #[inline]
    pub fn identity_at(&self, slot: usize) -> Option<Id> {
        if slot >= self.len() {
            return None;
        }
        let raw = self.first_raw().checked_add(u64::try_from(slot).ok()?)?;
        Id::new(raw)
    }

    pub fn map<U>(&self, mut transform: impl FnMut(Id, &T) -> U) -> IdTable<Id, U> {
        IdTable::from_rows(self.iter().map(|(id, row)| (id, transform(id, row))))
            .expect("checking rows yields dense identities")
    }

    pub fn keys(&self) -> impl Iterator<Item = Id> + '_ {
        let first = self.first_raw();
        let count = self.len();
        (0..count).map(move |offset| {
            Id::new(first + offset as u64).expect("checking row id must be non-zero")
        })
    }

    pub fn iter(&self) -> impl Iterator<Item = (Id, &T)> + '_ {
        let first = self.first_raw();
        self.as_slice().iter().enumerate().map(move |(index, row)| {
            let raw = first
                .checked_add(u64::try_from(index).expect("checking rows index fits in u64"))
                .expect("checking rows identity fits in u64");
            (
                Id::new(raw).expect("checking rows identity is nonzero"),
                row,
            )
        })
    }

    /// Reclaims excess backing-vector capacity when this table is uniquely
    /// owned and carries at least 12.5% spare capacity.
    pub fn compact(&mut self) {
        if let CheckingRowsStorage::Owned(table) = &mut self.0 {
            if table.is_empty() {
                self.0 = CheckingRowsStorage::Empty;
                return;
            }
            if let Some(unique) = Arc::get_mut(table) {
                let table_count = unique.len();
                let cap = unique.capacity();
                if cap >= 16 && cap > table_count + table_count / 8 {
                    unique.shrink_to_fit();
                }
            }
        }
    }

    pub fn rehome_preserving_sharing(
        &mut self,
        empty: &Arc<IdTable<Id, T>>,
        shared: &mut FlatFnvMap<usize, Arc<IdTable<Id, T>>>,
    ) where
        T: Clone,
    {
        self.rehome_preserving_sharing_with_rows(empty, shared, |_| {});
    }

    pub fn rehome_preserving_sharing_with_rows(
        &mut self,
        empty: &Arc<IdTable<Id, T>>,
        shared: &mut FlatFnvMap<usize, Arc<IdTable<Id, T>>>,
        mut rehome_row: impl FnMut(&mut T),
    ) where
        T: Clone,
    {
        let CheckingRowsStorage::Owned(arc) = &mut self.0 else {
            return;
        };
        if arc.is_empty() {
            self.0 = CheckingRowsStorage::Empty;
            return;
        }
        let source_ptr = Arc::as_ptr(arc) as usize;
        if let Some(existing) = shared.get(source_ptr) {
            *arc = Arc::clone(existing);
            return;
        }
        if Arc::strong_count(arc) == 1 {
            let taken = std::mem::replace(arc, Arc::clone(empty));
            let mut owned = match Arc::try_unwrap(taken) {
                Ok(owned) => owned,
                Err(still_shared) => {
                    IdTable::from_rows(still_shared.iter().map(|(id, row)| (id, row.clone())))
                        .expect("dense checking rows")
                }
            };
            owned.rehome_exact();
            for row in owned.values_mut() {
                rehome_row(row);
            }
            *arc = Arc::new(owned);
            return;
        }
        let mut cloned = IdTable::from_rows(arc.iter().map(|(id, row)| (id, row.clone())))
            .expect("dense checking rows");
        for row in cloned.values_mut() {
            rehome_row(row);
        }
        let rehomed = Arc::new(cloned);
        shared.insert(source_ptr, Arc::clone(&rehomed));
        *arc = rehomed;
    }
}

impl<Id: arena::NumericId, T: Clone> CheckingRows<Id, T> {
    fn detach_slice(first: u64, slice: &[T]) -> IdTable<Id, T> {
        IdTable::from_rows(slice.iter().enumerate().map(|(index, row)| {
            let raw = first
                .checked_add(u64::try_from(index).expect("checking rows index fits in u64"))
                .expect("checking rows identity fits in u64");
            (
                Id::new(raw).expect("checking rows id is nonzero"),
                row.clone(),
            )
        }))
        .expect("dense packed checking rows")
    }

    fn edit(&mut self) -> &mut IdTable<Id, T> {
        match &self.0 {
            CheckingRowsStorage::Empty => {
                self.0 = CheckingRowsStorage::Owned(Arc::new(IdTable::default()));
            }
            CheckingRowsStorage::PackedFromOne { slab, start, len } => {
                let start = *start as usize;
                let end = start + *len as usize;
                let owned = Self::detach_slice(1, &slab[start..end]);
                self.0 = CheckingRowsStorage::Owned(Arc::new(owned));
            }
            CheckingRowsStorage::PackedOffset(packed) => {
                let start = packed.start as usize;
                let end = start + packed.len as usize;
                let owned = Self::detach_slice(packed.first, &packed.slab[start..end]);
                self.0 = CheckingRowsStorage::Owned(Arc::new(owned));
            }
            CheckingRowsStorage::Owned(_) => {}
        }
        let CheckingRowsStorage::Owned(table) = &mut self.0 else {
            unreachable!("detached checking rows")
        };
        Arc::make_mut(table)
    }

    pub fn push(&mut self, value: T) -> Id {
        self.edit().push(value)
    }

    pub fn pop(&mut self) -> Option<T> {
        if self.is_empty() {
            return None;
        }
        self.edit().pop()
    }

    #[inline]
    pub fn get_mut(&mut self, identity: Id) -> Option<&mut T> {
        if self.is_empty() {
            return None;
        }
        self.edit().get_mut(identity)
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (Id, &mut T)> + '_ {
        self.edit().iter_mut()
    }

    pub fn values_mut(&mut self) -> &mut [T] {
        if self.is_empty() {
            return &mut [];
        }
        self.edit().values_mut()
    }

    pub fn pack_wave_with<'a>(
        tables: impl Iterator<Item = &'a mut Self>,
        mut prepare_row: impl FnMut(&mut T),
    ) where
        Id: 'a,
        T: 'a,
    {
        let mut tables: Vec<_> = tables.collect();
        if tables.iter().all(|table| table.is_packed()) {
            return;
        }
        let total: usize = tables.iter().map(|table| table.len()).sum();
        if total == 0 {
            for table in tables {
                table.0 = CheckingRowsStorage::Empty;
            }
            return;
        }
        let mut rows = Vec::with_capacity(total);
        let mut ranges: Vec<(u64, u32, u32)> = Vec::with_capacity(tables.len());
        for table in &mut tables {
            let first = table.first_raw();
            let start = u32::try_from(rows.len()).expect("checking wave slab offset fits in u32");
            let count = table.len();
            let len = u32::try_from(count).expect("checking wave slab len fits in u32");
            if count > 0 {
                let taken = std::mem::replace(&mut table.0, CheckingRowsStorage::Empty);
                match taken {
                    CheckingRowsStorage::Empty => {}
                    CheckingRowsStorage::Owned(arc) => match Arc::try_unwrap(arc) {
                        Ok(owned) => {
                            for mut row in owned.into_values() {
                                prepare_row(&mut row);
                                rows.push(row);
                            }
                        }
                        Err(shared) => {
                            for row in shared.as_slice() {
                                let mut cloned = row.clone();
                                prepare_row(&mut cloned);
                                rows.push(cloned);
                            }
                        }
                    },
                    CheckingRowsStorage::PackedFromOne {
                        slab,
                        start: old_start,
                        len: old_len,
                    } => {
                        let s = old_start as usize;
                        for row in &slab[s..s + old_len as usize] {
                            let mut cloned = row.clone();
                            prepare_row(&mut cloned);
                            rows.push(cloned);
                        }
                    }
                    CheckingRowsStorage::PackedOffset(packed) => {
                        let s = packed.start as usize;
                        for row in &packed.slab[s..s + packed.len as usize] {
                            let mut cloned = row.clone();
                            prepare_row(&mut cloned);
                            rows.push(cloned);
                        }
                    }
                }
            } else {
                table.0 = CheckingRowsStorage::Empty;
            }
            ranges.push((first, start, len));
        }
        let slab = Arc::new(rows.into_boxed_slice());
        for (table, (first, start, len)) in tables.into_iter().zip(ranges) {
            if len > 0 {
                table.0 = if first == 1 {
                    CheckingRowsStorage::PackedFromOne {
                        slab: Arc::clone(&slab),
                        start,
                        len,
                    }
                } else {
                    CheckingRowsStorage::PackedOffset(Box::new(PackedOffsetRows {
                        slab: Arc::clone(&slab),
                        first,
                        start,
                        len,
                    }))
                };
            }
        }
    }

    pub fn pack_wave<'a>(tables: impl Iterator<Item = &'a mut Self>)
    where
        Id: 'a,
        T: 'a,
    {
        Self::pack_wave_with(tables, |_| {});
    }
}

#[derive(Default)]
pub struct LoopCheckingRows {
    values: SharedRowSet<Vec<ValueRow>>,
    observations: SharedRowSet<super::machine_values::Observations>,
    places: InlineProbeTable<PlaceRows>,
}

impl LoopCheckingRows {
    pub fn retain(&mut self, machine: &mut MachineTables) {
        machine.values.share(&mut self.values);
        machine.values.share_observations(&mut self.observations);
        if !machine.places.is_empty() {
            let hash = arena::BuildIndexHasher.hash_one(&machine.places);
            if let Some(existing) = self
                .places
                .get(hash, |candidate| *candidate == machine.places)
            {
                machine.places = existing.clone();
            } else {
                let _ = self.places.insert_unique(
                    hash,
                    |candidate| *candidate == machine.places,
                    machine.places.clone(),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindings::{PlaceOrigin, PlaceRow};
    use crate::values::ValueOrigin;
    use semantic_vocabulary::{PlaceId, ScalarType};

    fn tables(position: u32) -> MachineTables {
        let mut tables = MachineTables::default();
        tables.values.push(ValueRow {
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            origin: ValueOrigin::MachineParameter { position },
            rigid: None,
        });
        tables.places.push(PlaceRow {
            origin: PlaceOrigin::Root(PlaceId::new(1).unwrap()),
            children: crate::bindings::Children::Empty,
        });
        tables
    }

    #[test]
    fn finding_an_existing_projection_keeps_shared_geometry() {
        use crate::MachineId;
        use crate::bindings::{Segment, intern_projection};
        use semantic_vocabulary::StructuralFieldId;

        let mut first = tables(0);
        let owner = MachineId::new(1).unwrap();
        let root = first.places.keys().next().unwrap();
        let project = |tables: &mut MachineTables, field| {
            let segment = Segment::Field(StructuralFieldId::new(field).unwrap());
            intern_projection(owner, &mut tables.places, root, segment).unwrap()
        };
        let known = project(&mut first, 1);
        let mut next = first.clone();
        assert_eq!(project(&mut next, 1), known);
        assert!(first.places.shares_storage(&next.places));
        let fresh = project(&mut next, 2);
        assert!(next.places.get(fresh).is_some());
        assert!(first.places.get(fresh).is_none());
    }

    #[test]
    fn loop_entries_share_equal_rows_and_keep_later_writes_local() {
        let mut store = LoopCheckingRows::default();
        let mut first = tables(0);
        let mut same = tables(0);
        let mut different = tables(1);
        store.retain(&mut first);
        store.retain(&mut same);
        store.retain(&mut different);
        assert!(first.places.shares_storage(&same.places));
        let id = ValueId::new(1).unwrap();
        assert_eq!(first.values.get(id), same.values.get(id));
        assert_ne!(first.values.get(id), different.values.get(id));

        let replacement = different.values.get(id).unwrap().origin;
        same.values.get_mut(id).unwrap().origin = replacement;
        assert_ne!(same.values.get(id), first.values.get(id));
        assert_eq!(same.values.get(id), different.values.get(id));
    }

    #[test]
    fn empty_default_and_packed_checking_rows_preserve_offsets_hashes_and_cow() {
        let mut empty = CheckingRows::<ValueId, u32>::default();
        assert!(matches!(empty.0, CheckingRowsStorage::Empty));
        assert!(empty.is_packed());
        assert!(empty.is_empty());
        assert_eq!(empty.first_raw(), 1);
        assert_eq!(empty.get(ValueId::new(1).unwrap()), None);
        assert_eq!(empty.pop(), None);
        assert_eq!(empty.values_mut(), &mut [] as &mut [u32]);

        let mut from_one = CheckingRows::<ValueId, u32>::default();
        let first_id = from_one.push(10);
        let second_id = from_one.push(20);
        assert_eq!((first_id.get(), second_id.get()), (1, 2));

        let offset_table = IdTable::<ValueId, u32>::from_rows([
            (ValueId::new(7).unwrap(), 70),
            (ValueId::new(8).unwrap(), 80),
        ])
        .unwrap();
        let offset = CheckingRows::from(offset_table);

        let hash_before_one = arena::BuildIndexHasher.hash_one(&from_one);
        let hash_before_offset = arena::BuildIndexHasher.hash_one(&offset);

        let mut wave = [empty, from_one, offset];
        CheckingRows::pack_wave(wave.iter_mut());
        assert!(matches!(wave[0].0, CheckingRowsStorage::Empty));
        assert!(matches!(
            wave[1].0,
            CheckingRowsStorage::PackedFromOne { .. }
        ));
        assert!(matches!(wave[2].0, CheckingRowsStorage::PackedOffset(_)));
        assert_eq!(arena::BuildIndexHasher.hash_one(&wave[1]), hash_before_one);
        assert_eq!(
            arena::BuildIndexHasher.hash_one(&wave[2]),
            hash_before_offset
        );
        assert_eq!(wave[2].get(ValueId::new(6).unwrap()), None);
        assert_eq!(wave[2].get(ValueId::new(7).unwrap()), Some(&70));
        assert_eq!(wave[2].get(ValueId::new(8).unwrap()), Some(&80));

        // Copy-on-write detach preserves the packed sibling.
        let mut edited = wave[2].clone();
        *edited.get_mut(ValueId::new(7).unwrap()).unwrap() = 77;
        assert_eq!(edited.get(ValueId::new(7).unwrap()), Some(&77));
        assert_eq!(wave[2].get(ValueId::new(7).unwrap()), Some(&70));
        edited.clear();
        assert!(matches!(edited.0, CheckingRowsStorage::Empty));
    }
}
