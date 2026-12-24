// Support module for `tables`: deduplicates identical immutable `ValueRow` and
// `PlaceRow` tables across machines entering the same lowered loop via `Arc`
// copy-on-write wrappers (`CheckingRows`) and a flat open-addressed interner
// (`SharedRowSet`), while keeping row identities machine-local.

use std::hash::{BuildHasher, Hash};
use std::ops::{Deref, DerefMut};
use std::sync::{Arc, OnceLock};

use arena::IdTable;
#[cfg(test)]
use semantic_vocabulary::ValueId;

use super::{ExactPlaceId, MachineTables, bindings::PlaceRow, values::ValueRow};

fn empty_places_arc() -> Arc<IdTable<ExactPlaceId, PlaceRow>> {
    static EMPTY: OnceLock<Arc<IdTable<ExactPlaceId, PlaceRow>>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::new(IdTable::default())))
}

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
pub struct CheckingRows<Id, T>(Arc<IdTable<Id, T>>);

impl<Id: arena::NumericId + Copy + Eq + Hash, T: Hash> Hash for CheckingRows<Id, T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.len().hash(state);
        for (id, row) in self.0.iter() {
            id.hash(state);
            row.hash(state);
        }
    }
}

impl<Id, T> Default for CheckingRows<Id, T> {
    fn default() -> Self {
        Self(Arc::default())
    }
}

impl<Id, T> From<IdTable<Id, T>> for CheckingRows<Id, T> {
    fn from(table: IdTable<Id, T>) -> Self {
        Self(Arc::new(table))
    }
}

impl<Id, T> CheckingRows<Id, T> {
    /// Returns mutable access only when this table is not shared with another
    /// machine, allowing in-place compaction without triggering copy-on-write.
    pub fn get_mut_if_unique(&mut self) -> Option<&mut IdTable<Id, T>> {
        Arc::get_mut(&mut self.0)
    }

    /// Reclaims excess backing-vector capacity when this table is uniquely
    /// owned and carries at least 12.5% spare capacity.
    pub fn compact(&mut self)
    where
        Id: arena::NumericId,
    {
        if let Some(table) = Arc::get_mut(&mut self.0) {
            let len = table.len();
            let cap = table.capacity();
            if cap >= 16 && cap > len + len / 8 {
                table.shrink_to_fit();
            }
        }
    }
}

impl<Id, T> Deref for CheckingRows<Id, T> {
    type Target = IdTable<Id, T>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<Id: Clone, T: Clone> DerefMut for CheckingRows<Id, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        Arc::make_mut(&mut self.0)
    }
}

impl<Id: Eq + Hash, T: Eq + Hash> CheckingRows<Id, T> {
    fn share(&mut self, tables: &mut SharedRowSet<IdTable<Id, T>>) {
        tables.share(&mut self.0);
    }
}

#[derive(Default)]
pub struct LoopCheckingRows {
    values: SharedRowSet<Vec<ValueRow>>,
    places: SharedRowSet<IdTable<ExactPlaceId, PlaceRow>>,
}

impl LoopCheckingRows {
    pub fn retain(&mut self, machine: &mut MachineTables) {
        machine.values.share(&mut self.values);
        if machine.places.0.is_empty() {
            machine.places.0 = empty_places_arc();
        } else {
            machine.places.share(&mut self.places);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindings::PlaceOrigin;
    use crate::values::ValueOrigin;
    use semantic_vocabulary::{PlaceId, ScalarType};

    fn tables(position: u32) -> MachineTables {
        let mut tables = MachineTables::default();
        tables.values.push(ValueRow {
            scalar_type: ScalarType::Boolean,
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
        assert!(Arc::ptr_eq(&first.places.0, &next.places.0));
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
        assert!(Arc::ptr_eq(&first.places.0, &same.places.0));
        let id = ValueId::new(1).unwrap();
        assert!(std::ptr::eq(
            first.values.get(id).unwrap(),
            same.values.get(id).unwrap()
        ));
        assert!(Arc::ptr_eq(&first.places.0, &different.places.0));
        assert!(!std::ptr::eq(
            first.values.get(id).unwrap(),
            different.values.get(id).unwrap()
        ));

        let replacement = different.values.get(id).unwrap().origin;
        same.values.get_mut(id).unwrap().origin = replacement;
        assert_ne!(same.values.get(id), first.values.get(id));
        assert_eq!(same.values.get(id), different.values.get(id));
    }
}
