use super::spelled_declarations::{insert_handle_ordered, remove_handle_ordered};
use arena::Handle;
use std::borrow::Borrow;
use std::hash::{BuildHasher, Hash};
use std::sync::Arc;

const EMPTY_BUCKET: u32 = u32::MAX;
const INITIAL_BUCKET_CAPACITY: usize = 8;

/// Inline-first ordered handle list for one index key.
///
/// Almost every declaration key maps to a single handle; storing that first
/// handle inline avoids a separate heap allocation per key while still
/// exposing a borrowed `&[Handle<T>]` slice.
enum HandleBucket<T> {
    Single(Handle<T>),
    // Boxed so the enum stays 16 bytes instead of 32 bytes for the dominant `Single` case.
    #[allow(clippy::box_collection)]
    Multiple(Box<Vec<Handle<T>>>),
}

impl<T> Clone for HandleBucket<T> {
    fn clone(&self) -> Self {
        match self {
            Self::Single(handle) => Self::Single(*handle),
            Self::Multiple(handles) => Self::Multiple(handles.clone()),
        }
    }
}

impl<T> HandleBucket<T> {
    #[inline]
    fn as_slice(&self) -> &[Handle<T>] {
        match self {
            Self::Single(handle) => std::slice::from_ref(handle),
            Self::Multiple(handles) => handles.as_slice(),
        }
    }

    fn insert_ordered(&mut self, handle: Handle<T>) {
        match self {
            Self::Single(existing) => {
                if *existing == handle {
                    return;
                }
                let mut handles = Vec::with_capacity(2);
                if existing.arena_index() < handle.arena_index() {
                    handles.push(*existing);
                    handles.push(handle);
                } else {
                    handles.push(handle);
                    handles.push(*existing);
                }
                *self = Self::Multiple(Box::new(handles));
            }
            Self::Multiple(handles) => insert_handle_ordered(handles, handle),
        }
    }

    /// Removes `handle` from this bucket. Returns `true` if the bucket is now empty.
    fn remove_ordered(&mut self, handle: Handle<T>) -> bool {
        match self {
            Self::Single(existing) => *existing == handle,
            Self::Multiple(handles) => {
                remove_handle_ordered(handles, handle);
                match handles.len() {
                    0 => true,
                    1 => {
                        *self = Self::Single(handles[0]);
                        false
                    }
                    _ => false,
                }
            }
        }
    }
}

/// Compact, zero-allocation-when-empty open-addressed multi-index mapping a key
/// `K` to an `arena_index`-ordered list of `Handle<T>`.
///
/// Uses linear probing with backward-shift deletion (no tombstones) and stores
/// single-handle keys inline without per-key heap allocations.
pub(crate) struct FlatHandleIndex<K, T> {
    entries: Vec<(K, HandleBucket<T>)>,
    buckets: Vec<u32>,
}

impl<K: Clone, T> Clone for FlatHandleIndex<K, T> {
    fn clone(&self) -> Self {
        Self {
            entries: self.entries.clone(),
            buckets: self.buckets.clone(),
        }
    }
}

impl<K, T> Default for FlatHandleIndex<K, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, T> FlatHandleIndex<K, T> {
    pub(crate) const fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

impl<K: Eq + Hash, T> FlatHandleIndex<K, T> {
    #[inline]
    fn hash_key<Q: Hash + ?Sized>(key: &Q) -> usize {
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    pub(crate) fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        let target_entry_count = self.entries.len().saturating_add(additional);
        self.entries.reserve(additional);
        let required_bucket_capacity = required_buckets_for_entries(target_entry_count);
        if required_bucket_capacity > self.buckets.len() {
            self.rehash(required_bucket_capacity);
        }
    }

    #[inline]
    pub(crate) fn get(&self, key: &K) -> &[Handle<T>] {
        self.get_by_borrowed(key)
    }

    pub(crate) fn get_by_borrowed<Q>(&self, key: &Q) -> &[Handle<T>]
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let Some(slot_index) = self.find_slot_by_borrowed(key) else {
            return &[];
        };
        let entry_index = self.buckets[slot_index] as usize;
        self.entries[entry_index].1.as_slice()
    }

    pub(crate) fn insert_ordered(&mut self, key: K, handle: Handle<T>) {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            let next_capacity = (self.buckets.len() * 2).max(INITIAL_BUCKET_CAPACITY);
            self.rehash(next_capacity);
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(&key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                let next_entry_index =
                    u32::try_from(self.entries.len()).expect("flat handle index overflow");
                self.entries.push((key, HandleBucket::Single(handle)));
                self.buckets[slot_index] = next_entry_index;
                return;
            }
            if self.entries[entry_index as usize].0 == key {
                self.entries[entry_index as usize].1.insert_ordered(handle);
                return;
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    pub(crate) fn insert_ordered_borrowed<Q>(
        &mut self,
        key: &Q,
        to_owned: impl FnOnce(&Q) -> K,
        handle: Handle<T>,
    ) where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            let next_capacity = (self.buckets.len() * 2).max(INITIAL_BUCKET_CAPACITY);
            self.rehash(next_capacity);
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                let next_entry_index =
                    u32::try_from(self.entries.len()).expect("flat handle index overflow");
                self.entries
                    .push((to_owned(key), HandleBucket::Single(handle)));
                self.buckets[slot_index] = next_entry_index;
                return;
            }
            if self.entries[entry_index as usize].0.borrow() == key {
                self.entries[entry_index as usize].1.insert_ordered(handle);
                return;
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    pub(crate) fn remove(&mut self, key: &K, handle: Handle<T>) {
        self.remove_by_borrowed(key, handle);
    }

    pub(crate) fn remove_by_borrowed<Q>(&mut self, key: &Q, handle: Handle<T>)
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        let Some(removed_slot_index) = self.find_slot_by_borrowed(key) else {
            return;
        };
        let removed_entry_index = self.buckets[removed_slot_index] as usize;
        if !self.entries[removed_entry_index].1.remove_ordered(handle) {
            return;
        }
        let last_entry_index = self.entries.len() - 1;
        self.entries.swap_remove(removed_entry_index);
        if removed_entry_index != last_entry_index {
            let moved_slot_index = self
                .find_slot_by_entry_index(
                    last_entry_index as u32,
                    &self.entries[removed_entry_index].0,
                )
                .expect("moved flat handle index entry must exist in buckets");
            self.buckets[moved_slot_index] = removed_entry_index as u32;
        }
        self.backward_shift_delete(removed_slot_index);
    }

    fn find_slot_by_borrowed<Q>(&self, key: &Q) -> Option<usize>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                return None;
            }
            if self.entries[entry_index as usize].0.borrow() == key {
                return Some(slot_index);
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn find_slot_by_entry_index(&self, target_entry_index: u32, key: &K) -> Option<usize> {
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                return None;
            }
            if entry_index == target_entry_index {
                return Some(slot_index);
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn backward_shift_delete(&mut self, removed_slot_index: usize) {
        let bucket_mask = self.buckets.len() - 1;
        let mut hole_slot_index = removed_slot_index;
        let mut scan_slot_index = (hole_slot_index + 1) & bucket_mask;
        loop {
            let candidate_entry_index = self.buckets[scan_slot_index];
            if candidate_entry_index == EMPTY_BUCKET {
                self.buckets[hole_slot_index] = EMPTY_BUCKET;
                return;
            }
            let ideal_slot_index =
                Self::hash_key(&self.entries[candidate_entry_index as usize].0) & bucket_mask;
            let distance_to_hole = hole_slot_index.wrapping_sub(ideal_slot_index) & bucket_mask;
            let distance_to_scan = scan_slot_index.wrapping_sub(ideal_slot_index) & bucket_mask;
            if distance_to_hole < distance_to_scan {
                self.buckets[hole_slot_index] = candidate_entry_index;
                hole_slot_index = scan_slot_index;
            }
            scan_slot_index = (scan_slot_index + 1) & bucket_mask;
        }
    }

    fn rehash(&mut self, next_bucket_capacity: usize) {
        debug_assert!(next_bucket_capacity.is_power_of_two());
        let mut next_buckets = vec![EMPTY_BUCKET; next_bucket_capacity];
        let bucket_mask = next_bucket_capacity - 1;
        for (entry_index, (key, _)) in self.entries.iter().enumerate() {
            let mut slot_index = Self::hash_key(key) & bucket_mask;
            while next_buckets[slot_index] != EMPTY_BUCKET {
                slot_index = (slot_index + 1) & bucket_mask;
            }
            next_buckets[slot_index] = entry_index as u32;
        }
        self.buckets = next_buckets;
    }
}

fn required_buckets_for_entries(entry_count: usize) -> usize {
    if entry_count == 0 {
        return 0;
    }
    let min_buckets = entry_count
        .saturating_mul(10)
        .div_ceil(7)
        .max(INITIAL_BUCKET_CAPACITY);
    min_buckets.next_power_of_two()
}

/// Optional copy-on-write wrapper around [`FlatHandleIndex`] so empty tables
/// perform zero heap allocations (not even an `Arc` header).
#[inline]
pub(crate) fn shared_index_get<'a, K: Eq + Hash, T>(
    index: &'a Option<Arc<FlatHandleIndex<K, T>>>,
    key: &K,
) -> &'a [Handle<T>] {
    match index {
        Some(inner) => inner.get(key),
        None => &[],
    }
}

#[inline]
pub(crate) fn shared_index_get_by_borrowed<'a, K, Q, T>(
    index: &'a Option<Arc<FlatHandleIndex<K, T>>>,
    key: &Q,
) -> &'a [Handle<T>]
where
    K: Eq + Hash + Borrow<Q>,
    Q: Hash + Eq + ?Sized,
{
    match index {
        Some(inner) => inner.get_by_borrowed(key),
        None => &[],
    }
}

#[inline]
pub(crate) fn shared_index_mut<K: Clone + Eq + Hash, T>(
    index: &mut Option<Arc<FlatHandleIndex<K, T>>>,
) -> &mut FlatHandleIndex<K, T> {
    let arc = index.get_or_insert_with(|| Arc::new(FlatHandleIndex::new()));
    Arc::make_mut(arc)
}

#[inline]
pub(crate) fn shared_index_remove<K: Clone + Eq + Hash, T>(
    index: &mut Option<Arc<FlatHandleIndex<K, T>>>,
    key: &K,
    handle: Handle<T>,
) {
    let Some(arc) = index.as_mut() else {
        return;
    };
    let inner = Arc::make_mut(arc);
    inner.remove(key, handle);
    if inner.is_empty() {
        *index = None;
    }
}

#[inline]
pub(crate) fn shared_index_remove_by_borrowed<K, Q, T>(
    index: &mut Option<Arc<FlatHandleIndex<K, T>>>,
    key: &Q,
    handle: Handle<T>,
) where
    K: Clone + Eq + Hash + Borrow<Q>,
    Q: Hash + Eq + ?Sized,
{
    let Some(arc) = index.as_mut() else {
        return;
    };
    let inner = Arc::make_mut(arc);
    inner.remove_by_borrowed(key, handle);
    if inner.is_empty() {
        *index = None;
    }
}

/// Compact, zero-allocation-when-empty open-addressed single-value map using
/// 4-byte bucket indices into a flat `entries` vector.
#[derive(Clone)]
pub(crate) struct FlatKeyMap<K, V> {
    entries: Vec<(K, V)>,
    buckets: Vec<u32>,
}

impl<K, V> Default for FlatKeyMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> FlatKeyMap<K, V> {
    pub(crate) const fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter().map(|(key, value)| (key, value))
    }
}

impl<K: std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for FlatKeyMap<K, V> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_map()
            .entries(self.entries.iter().map(|(key, value)| (key, value)))
            .finish()
    }
}

impl<K: Eq + Hash, V: PartialEq> PartialEq for FlatKeyMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.entries.len() == other.entries.len()
            && self
                .entries
                .iter()
                .all(|(key, value)| other.get(key) == Some(value))
    }
}

impl<K: Eq + Hash, V: Eq> Eq for FlatKeyMap<K, V> {}

impl<K: Eq + Hash, V> FlatKeyMap<K, V> {
    #[inline]
    fn hash_key(key: &K) -> usize {
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    pub(crate) fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        let target_entry_count = self.entries.len().saturating_add(additional);
        self.entries.reserve(additional);
        let required_bucket_capacity = required_buckets_for_entries(target_entry_count);
        if required_bucket_capacity > self.buckets.len() {
            self.rehash(required_bucket_capacity);
        }
    }

    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        let slot_index = self.find_slot(key)?;
        let entry_index = self.buckets[slot_index] as usize;
        Some(&self.entries[entry_index].1)
    }

    pub(crate) fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let slot_index = self.find_slot(key)?;
        let entry_index = self.buckets[slot_index] as usize;
        Some(&mut self.entries[entry_index].1)
    }

    pub(crate) fn remove(&mut self, key: &K) -> Option<V> {
        let slot_index = self.find_slot(key)?;
        let entry_index = self.buckets[slot_index] as usize;
        self.backward_shift_delete(slot_index);
        let (_, removed_value) = self.entries.swap_remove(entry_index);
        let moved_from_index = self.entries.len();
        if entry_index < moved_from_index {
            let moved_slot = self
                .find_slot_by_entry_index(moved_from_index as u32, &self.entries[entry_index].0)
                .expect("moved flat key map entry must exist in buckets");
            self.buckets[moved_slot] = entry_index as u32;
        }
        Some(removed_value)
    }

    fn find_slot(&self, key: &K) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                return None;
            }
            if &self.entries[entry_index as usize].0 == key {
                return Some(slot_index);
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn find_slot_by_entry_index(&self, target_entry_index: u32, key: &K) -> Option<usize> {
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                return None;
            }
            if entry_index == target_entry_index {
                return Some(slot_index);
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    fn backward_shift_delete(&mut self, removed_slot_index: usize) {
        let bucket_mask = self.buckets.len() - 1;
        let mut hole_slot_index = removed_slot_index;
        let mut scan_slot_index = (hole_slot_index + 1) & bucket_mask;
        loop {
            let candidate_entry_index = self.buckets[scan_slot_index];
            if candidate_entry_index == EMPTY_BUCKET {
                self.buckets[hole_slot_index] = EMPTY_BUCKET;
                return;
            }
            let ideal_slot_index =
                Self::hash_key(&self.entries[candidate_entry_index as usize].0) & bucket_mask;
            let distance_to_hole = hole_slot_index.wrapping_sub(ideal_slot_index) & bucket_mask;
            let distance_to_scan = scan_slot_index.wrapping_sub(ideal_slot_index) & bucket_mask;
            if distance_to_hole < distance_to_scan {
                self.buckets[hole_slot_index] = candidate_entry_index;
                hole_slot_index = scan_slot_index;
            }
            scan_slot_index = (scan_slot_index + 1) & bucket_mask;
        }
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.ensure_capacity_for_insert();
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(&key) & bucket_mask;
        loop {
            let entry_index = self.buckets[slot_index];
            if entry_index == EMPTY_BUCKET {
                let next_entry_index =
                    u32::try_from(self.entries.len()).expect("flat key map overflow");
                self.entries.push((key, value));
                self.buckets[slot_index] = next_entry_index;
                return None;
            }
            let (existing_key, existing_value) = &mut self.entries[entry_index as usize];
            if existing_key == &key {
                return Some(std::mem::replace(existing_value, value));
            }
            slot_index = (slot_index + 1) & bucket_mask;
        }
    }

    pub(crate) fn get_or_insert_with(&mut self, key: K, create: impl FnOnce() -> V) -> &mut V {
        if !self.buckets.is_empty() {
            let bucket_mask = self.buckets.len() - 1;
            let mut slot_index = Self::hash_key(&key) & bucket_mask;
            loop {
                let entry_index = self.buckets[slot_index];
                if entry_index == EMPTY_BUCKET {
                    break;
                }
                if self.entries[entry_index as usize].0 == key {
                    return &mut self.entries[entry_index as usize].1;
                }
                slot_index = (slot_index + 1) & bucket_mask;
            }
        }
        let value = create();
        self.ensure_capacity_for_insert();
        let bucket_mask = self.buckets.len() - 1;
        let mut slot_index = Self::hash_key(&key) & bucket_mask;
        while self.buckets[slot_index] != EMPTY_BUCKET {
            slot_index = (slot_index + 1) & bucket_mask;
        }
        let next_entry_index = u32::try_from(self.entries.len()).expect("flat key map overflow");
        self.entries.push((key, value));
        self.buckets[slot_index] = next_entry_index;
        &mut self.entries[next_entry_index as usize].1
    }

    pub(crate) fn get_or_insert_default(&mut self, key: K) -> &mut V
    where
        V: Default,
    {
        self.get_or_insert_with(key, V::default)
    }

    fn ensure_capacity_for_insert(&mut self) {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 10 >= self.buckets.len() * 7 {
            let next_capacity = (self.buckets.len() * 2).max(INITIAL_BUCKET_CAPACITY);
            self.rehash(next_capacity);
        }
    }

    fn rehash(&mut self, next_bucket_capacity: usize) {
        debug_assert!(next_bucket_capacity.is_power_of_two());
        let mut next_buckets = vec![EMPTY_BUCKET; next_bucket_capacity];
        let bucket_mask = next_bucket_capacity - 1;
        for (entry_index, (key, _)) in self.entries.iter().enumerate() {
            let mut slot_index = Self::hash_key(key) & bucket_mask;
            while next_buckets[slot_index] != EMPTY_BUCKET {
                slot_index = (slot_index + 1) & bucket_mask;
            }
            next_buckets[slot_index] = entry_index as u32;
        }
        self.buckets = next_buckets;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use symbols::SymbolHandle;

    #[test]
    fn flat_handle_index_handles_single_multiple_and_deletions() {
        let mut index: FlatHandleIndex<SymbolHandle, u32> = FlatHandleIndex::new();
        assert!(index.is_empty());

        let handles: Vec<Handle<u32>> = (1..=32).map(|slot| Handle::from_parts(slot, 1)).collect();
        let keys: Vec<SymbolHandle> = (1..=24)
            .map(|slot| SymbolHandle::from_parts(slot, 1))
            .collect();

        // Insert across multiple resizes with multi-handle buckets out of order.
        for (key_index, &key) in keys.iter().enumerate() {
            index.insert_ordered(key, handles[key_index]);
        }
        index.insert_ordered(keys[0], handles[31]);
        index.insert_ordered(keys[0], handles[25]);
        index.insert_ordered(keys[0], handles[25]); // duplicate ignored

        assert_eq!(index.get(&keys[0]), &[handles[0], handles[25], handles[31]]);
        for (key_index, &key) in keys.iter().enumerate().skip(1) {
            assert_eq!(index.get(&key), &[handles[key_index]]);
        }

        // Remove middle elements and verify backward-shift preserves every remaining probe chain.
        for (key_index, &key) in keys.iter().enumerate().step_by(2).skip(1) {
            index.remove(&key, handles[key_index]);
            assert!(index.get(&key).is_empty());
        }
        for (key_index, &key) in keys.iter().enumerate() {
            if key_index == 0 {
                assert_eq!(index.get(&key), &[handles[0], handles[25], handles[31]]);
            } else if key_index % 2 == 0 {
                assert!(index.get(&key).is_empty());
            } else {
                assert_eq!(index.get(&key), &[handles[key_index]]);
            }
        }

        // Demote multi-handle bucket back to single and then empty.
        index.remove(&keys[0], handles[25]);
        assert_eq!(index.get(&keys[0]), &[handles[0], handles[31]]);
        index.remove(&keys[0], handles[0]);
        assert_eq!(index.get(&keys[0]), &[handles[31]]);
        index.remove(&keys[0], handles[31]);
        assert!(index.get(&keys[0]).is_empty());
    }

    #[test]
    fn flat_key_map_inserts_replaces_and_grows_cleanly() {
        let mut map: FlatKeyMap<SymbolHandle, u32> = FlatKeyMap::new();
        assert!(map.is_empty());
        for key_slot in 1..=32u32 {
            let key = SymbolHandle::from_parts(key_slot, 1);
            assert_eq!(map.insert(key, key_slot * 10), None);
        }
        assert_eq!(map.len(), 32);
        let replaced = SymbolHandle::from_parts(5, 1);
        assert_eq!(map.insert(replaced, 999), Some(50));
        assert_eq!(map.get(&replaced), Some(&999));
        let fresh = SymbolHandle::from_parts(40, 2);
        let value = *map.get_or_insert_with(fresh, || 777);
        assert_eq!(value, 777);
        assert_eq!(map.get(&fresh), Some(&777));
        assert_eq!(map.len(), 33);
        if let Some(slot) = map.get_mut(&fresh) {
            *slot = 888;
        }
        assert_eq!(map.get(&fresh), Some(&888));
        for key_slot in (1..=32u32).step_by(2) {
            let key = SymbolHandle::from_parts(key_slot, 1);
            let expected = if key_slot == 5 { 999 } else { key_slot * 10 };
            assert_eq!(map.remove(&key), Some(expected));
            assert_eq!(map.get(&key), None);
        }
        for key_slot in (2..=32u32).step_by(2) {
            let key = SymbolHandle::from_parts(key_slot, 1);
            assert_eq!(map.get(&key), Some(&(key_slot * 10)));
        }
        assert_eq!(map.remove(&fresh), Some(888));
        assert_eq!(map.len(), 16);
    }
}
