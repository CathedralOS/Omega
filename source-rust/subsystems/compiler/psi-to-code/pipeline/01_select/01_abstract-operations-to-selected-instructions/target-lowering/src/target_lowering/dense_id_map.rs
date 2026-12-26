//! Flat dense-ID indexed map and canonical bitset for Stage 04 lowering tables.
//!
//! Replaces `BTreeMap`/`BTreeSet` keyed by dense `semantic_id!` identifiers
//! (`ValueId`, `PlaceId`, `MachineId`, `BoundaryMachineId`) with contiguous
//! direct-indexed storage that preserves ascending-ID iteration order and
//! canonical structural equality.

use std::fmt;
use std::marker::PhantomData;

use arena::NumericId;

pub(crate) struct DenseIdMap<Id, T> {
    first: u64, // Raw numeric ID mapped to `slots[0]`; meaningless when `slots` is empty.
    slots: Vec<Option<T>>, // Contiguous window `[first .. first + slots.len())`; may contain `None` holes.
    len: usize, // Exact count of `Some` entries in `slots`, kept in sync on insert/remove.
    identity: PhantomData<fn() -> Id>,
}

impl<Id, T> DenseIdMap<Id, T> {
    pub(crate) const fn new() -> Self {
        Self {
            first: 0,
            slots: Vec::new(),
            len: 0,
            identity: PhantomData,
        }
    }

    pub(crate) const fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub(crate) const fn len(&self) -> usize {
        self.len
    }
}

impl<Id: NumericId, T> DenseIdMap<Id, T> {
    #[inline]
    fn slot_index(&self, id: Id) -> Option<usize> {
        let offset = id.get().checked_sub(self.first)?;
        usize::try_from(offset)
            .ok()
            .filter(|&index| index < self.slots.len())
    }

    #[inline]
    pub(crate) fn get(&self, id: &Id) -> Option<&T> {
        let index = self.slot_index(*id)?;
        self.slots[index].as_ref()
    }

    #[inline]
    pub(crate) fn get_mut(&mut self, id: &Id) -> Option<&mut T> {
        let index = self.slot_index(*id)?;
        self.slots[index].as_mut()
    }

    #[inline]
    pub(crate) fn contains_key(&self, id: &Id) -> bool {
        self.get(id).is_some()
    }

    pub(crate) fn insert(&mut self, id: Id, value: T) -> Option<T> {
        let raw = id.get();
        if self.slots.is_empty() {
            self.first = raw;
            self.slots.push(Some(value));
            self.len = 1;
            return None;
        }
        if raw < self.first {
            let shift =
                usize::try_from(self.first - raw).expect("dense ID map span exceeds address space");
            let new_len = shift
                .checked_add(self.slots.len())
                .expect("dense ID map span overflows");
            let mut grown = Vec::with_capacity(new_len);
            grown.push(Some(value));
            grown.resize_with(shift, || None);
            grown.append(&mut self.slots);
            self.slots = grown;
            self.first = raw;
            self.len += 1;
            return None;
        }
        let index =
            usize::try_from(raw - self.first).expect("dense ID map span exceeds address space");
        if index >= self.slots.len() {
            self.slots.resize_with(index + 1, || None);
        }
        let previous = self.slots[index].replace(value);
        if previous.is_none() {
            self.len += 1;
        }
        previous
    }

    pub(crate) fn remove(&mut self, id: &Id) -> Option<T> {
        let index = self.slot_index(*id)?;
        let removed = self.slots[index].take()?;
        self.len -= 1;
        Some(removed)
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = Id> + '_ {
        let first = self.first;
        self.slots
            .iter()
            .enumerate()
            .filter_map(move |(offset, slot)| {
                slot.as_ref().map(|_| {
                    Id::new(first + offset as u64).expect("dense ID map key must be valid")
                })
            })
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &T> + '_ {
        self.slots.iter().filter_map(Option::as_ref)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (Id, &T)> + '_ {
        let first = self.first;
        self.slots
            .iter()
            .enumerate()
            .filter_map(move |(offset, slot)| {
                slot.as_ref().map(|value| {
                    let id =
                        Id::new(first + offset as u64).expect("dense ID map key must be valid");
                    (id, value)
                })
            })
    }
}

impl<Id, T> Default for DenseIdMap<Id, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<Id, T: Clone> Clone for DenseIdMap<Id, T> {
    fn clone(&self) -> Self {
        Self {
            first: self.first,
            slots: self.slots.clone(),
            len: self.len,
            identity: PhantomData,
        }
    }
}

impl<Id: NumericId, T: PartialEq> PartialEq for DenseIdMap<Id, T> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<Id: NumericId, T: Eq> Eq for DenseIdMap<Id, T> {}

impl<Id: NumericId + fmt::Debug, T: fmt::Debug> fmt::Debug for DenseIdMap<Id, T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_map().entries(self.iter()).finish()
    }
}

impl<Id: NumericId, T> FromIterator<(Id, T)> for DenseIdMap<Id, T> {
    fn from_iter<I: IntoIterator<Item = (Id, T)>>(iter: I) -> Self {
        let mut map = Self::new();
        for (id, value) in iter {
            map.insert(id, value);
        }
        map
    }
}

impl<Id: NumericId, T> Extend<(Id, T)> for DenseIdMap<Id, T> {
    fn extend<I: IntoIterator<Item = (Id, T)>>(&mut self, iter: I) {
        for (id, value) in iter {
            self.insert(id, value);
        }
    }
}

pub(crate) struct DenseIdMapIter<'a, Id, T> {
    first: u64,
    inner: std::iter::Enumerate<std::slice::Iter<'a, Option<T>>>,
    identity: PhantomData<fn() -> Id>,
}

impl<'a, Id: NumericId, T> Iterator for DenseIdMapIter<'a, Id, T> {
    type Item = (Id, &'a T);

    fn next(&mut self) -> Option<Self::Item> {
        for (offset, slot) in self.inner.by_ref() {
            if let Some(value) = slot {
                let id =
                    Id::new(self.first + offset as u64).expect("dense ID map key must be valid");
                return Some((id, value));
            }
        }
        None
    }
}

pub(crate) struct DenseIdMapIterMut<'a, Id, T> {
    first: u64,
    inner: std::iter::Enumerate<std::slice::IterMut<'a, Option<T>>>,
    identity: PhantomData<fn() -> Id>,
}

impl<'a, Id: NumericId, T> Iterator for DenseIdMapIterMut<'a, Id, T> {
    type Item = (Id, &'a mut T);

    fn next(&mut self) -> Option<Self::Item> {
        for (offset, slot) in self.inner.by_ref() {
            if let Some(value) = slot {
                let id =
                    Id::new(self.first + offset as u64).expect("dense ID map key must be valid");
                return Some((id, value));
            }
        }
        None
    }
}

pub(crate) struct DenseIdMapIntoIter<Id, T> {
    first: u64,
    inner: std::iter::Enumerate<std::vec::IntoIter<Option<T>>>,
    identity: PhantomData<fn() -> Id>,
}

impl<Id: NumericId, T> Iterator for DenseIdMapIntoIter<Id, T> {
    type Item = (Id, T);

    fn next(&mut self) -> Option<Self::Item> {
        for (offset, slot) in self.inner.by_ref() {
            if let Some(value) = slot {
                let id =
                    Id::new(self.first + offset as u64).expect("dense ID map key must be valid");
                return Some((id, value));
            }
        }
        None
    }
}

impl<'a, Id: NumericId, T> IntoIterator for &'a DenseIdMap<Id, T> {
    type Item = (Id, &'a T);
    type IntoIter = DenseIdMapIter<'a, Id, T>;

    fn into_iter(self) -> Self::IntoIter {
        DenseIdMapIter {
            first: self.first,
            inner: self.slots.iter().enumerate(),
            identity: PhantomData,
        }
    }
}

impl<'a, Id: NumericId, T> IntoIterator for &'a mut DenseIdMap<Id, T> {
    type Item = (Id, &'a mut T);
    type IntoIter = DenseIdMapIterMut<'a, Id, T>;

    fn into_iter(self) -> Self::IntoIter {
        DenseIdMapIterMut {
            first: self.first,
            inner: self.slots.iter_mut().enumerate(),
            identity: PhantomData,
        }
    }
}

impl<Id: NumericId, T> IntoIterator for DenseIdMap<Id, T> {
    type Item = (Id, T);
    type IntoIter = DenseIdMapIntoIter<Id, T>;

    fn into_iter(self) -> Self::IntoIter {
        DenseIdMapIntoIter {
            first: self.first,
            inner: self.slots.into_iter().enumerate(),
            identity: PhantomData,
        }
    }
}

/// Canonical bitset over dense numeric IDs supporting set intersection and
/// exact structural equality without trailing zero words.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct DenseIdSet<Id> {
    words: Vec<u64>, // 64-bit chunks indexed by `id / 64`; invariant: never ends with a `0` word so derived `PartialEq` is canonical.
    identity: PhantomData<fn() -> Id>,
}

impl<Id> Default for DenseIdSet<Id> {
    fn default() -> Self {
        Self::new()
    }
}

impl<Id> DenseIdSet<Id> {
    pub(crate) const fn new() -> Self {
        Self {
            words: Vec::new(),
            identity: PhantomData,
        }
    }

    fn trim(&mut self) {
        while self.words.last() == Some(&0) {
            self.words.pop();
        }
    }
}

impl<Id: NumericId> DenseIdSet<Id> {
    fn coordinate(id: Id) -> (usize, u64) {
        let bit = id.get();
        (
            usize::try_from(bit / 64).expect("identity exceeds address space"),
            1u64 << (bit % 64),
        )
    }

    pub(crate) fn contains(&self, id: &Id) -> bool {
        let (word, mask) = Self::coordinate(*id);
        self.words.get(word).is_some_and(|bits| bits & mask != 0)
    }

    pub(crate) fn insert(&mut self, id: Id) -> bool {
        let (word, mask) = Self::coordinate(id);
        if word >= self.words.len() {
            self.words.resize(word + 1, 0);
        }
        let absent = self.words[word] & mask == 0;
        self.words[word] |= mask;
        absent
    }

    pub(crate) fn intersect_with(&mut self, other: &Self) {
        let common = self.words.len().min(other.words.len());
        self.words.truncate(common);
        for (left, right) in self.words.iter_mut().zip(&other.words) {
            *left &= *right;
        }
        self.trim();
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = Id> + '_ {
        self.words
            .iter()
            .enumerate()
            .flat_map(|(word_index, &bits)| {
                let mut remaining = bits;
                std::iter::from_fn(move || {
                    while remaining != 0 {
                        let bit = remaining.trailing_zeros() as usize;
                        remaining &= remaining - 1;
                        let raw = (word_index * 64 + bit) as u64;
                        if let Some(id) = Id::new(raw) {
                            return Some(id);
                        }
                    }
                    None
                })
            })
    }
}

impl<Id: NumericId + fmt::Debug> fmt::Debug for DenseIdSet<Id> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut set = formatter.debug_set();
        for (word_index, &bits) in self.words.iter().enumerate() {
            let mut remaining = bits;
            while remaining != 0 {
                let bit = remaining.trailing_zeros() as usize;
                let raw = (word_index * 64 + bit) as u64;
                if let Some(id) = Id::new(raw) {
                    set.entry(&id);
                }
                remaining &= remaining - 1;
            }
        }
        set.finish()
    }
}

/// Flat sorted-vector map for composite ordered keys where a direct dense-ID
/// table does not apply. Preserves ascending-key order and canonical equality
/// without heap-allocated tree nodes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SortedMap<K, V> {
    entries: Vec<(K, V)>, // Strictly ascending unique keys; all lookups rely on binary search over this invariant.
}

impl<K, V> Default for SortedMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> SortedMap<K, V> {
    pub(crate) const fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub(crate) const fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = &K> + '_ {
        self.entries.iter().map(|(key, _)| key)
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &V> + '_ {
        self.entries.iter().map(|(_, value)| value)
    }

    pub(crate) fn values_mut(&mut self) -> impl Iterator<Item = &mut V> + '_ {
        self.entries.iter_mut().map(|(_, value)| value)
    }

    pub(crate) fn retain(&mut self, mut predicate: impl FnMut(&K, &mut V) -> bool) {
        self.entries
            .retain_mut(|(key, value)| predicate(key, value));
    }
}

impl<K: Ord, V> SortedMap<K, V> {
    pub(crate) fn from_unsorted(mut entries: Vec<(K, V)>) -> Self {
        if entries.len() <= 1 || entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            return Self { entries };
        }
        entries.sort_by(|(left, _), (right, _)| left.cmp(right));
        // Keep last value for duplicate keys, matching `BTreeMap::from_iter`,
        // coalescing in place without allocating a second buffer.
        let mut write_index = 0usize;
        for read_index in 0..entries.len() {
            if write_index > 0 && entries[write_index - 1].0 == entries[read_index].0 {
                entries.swap(write_index - 1, read_index);
            } else {
                if write_index != read_index {
                    entries.swap(write_index, read_index);
                }
                write_index += 1;
            }
        }
        entries.truncate(write_index);
        Self { entries }
    }

    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        let index = self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(key))
            .ok()?;
        Some(&self.entries[index].1)
    }

    pub(crate) fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let index = self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(key))
            .ok()?;
        Some(&mut self.entries[index].1)
    }

    pub(crate) fn get_or_insert_with(&mut self, key: K, init: impl FnOnce() -> V) -> &mut V {
        if let Some((last_key, _)) = self.entries.last() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => {
                    self.entries.push((key, init()));
                    let last_index = self.entries.len() - 1;
                    return &mut self.entries[last_index].1;
                }
                std::cmp::Ordering::Equal => {
                    let last_index = self.entries.len() - 1;
                    return &mut self.entries[last_index].1;
                }
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.entries.push((key, init()));
            return &mut self.entries[0].1;
        }
        match self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(&key))
        {
            Ok(index) => &mut self.entries[index].1,
            Err(index) => {
                self.entries.insert(index, (key, init()));
                &mut self.entries[index].1
            }
        }
    }

    pub(crate) fn contains_key(&self, key: &K) -> bool {
        self.entries
            .binary_search_by(|(existing, _)| existing.cmp(key))
            .is_ok()
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        if let Some((last_key, last_value)) = self.entries.last_mut() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => {
                    self.entries.push((key, value));
                    return None;
                }
                std::cmp::Ordering::Equal => {
                    return Some(std::mem::replace(last_value, value));
                }
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.entries.push((key, value));
            return None;
        }
        match self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(&key))
        {
            Ok(index) => Some(std::mem::replace(&mut self.entries[index].1, value)),
            Err(index) => {
                self.entries.insert(index, (key, value));
                None
            }
        }
    }

    pub(crate) fn remove(&mut self, key: &K) -> Option<V> {
        if let Some((last_key, _)) = self.entries.last() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => return None,
                std::cmp::Ordering::Equal => return self.entries.pop().map(|(_, value)| value),
                std::cmp::Ordering::Less => {}
            }
        } else {
            return None;
        }
        let index = self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(key))
            .ok()?;
        Some(self.entries.remove(index).1)
    }
}

impl<A: Ord, B, V> SortedMap<(A, B), V> {
    pub(crate) fn entries_for_first_key(&self, first: &A) -> &[((A, B), V)] {
        if self.entries.is_empty() {
            return &[];
        }
        let start_index = self
            .entries
            .partition_point(|((candidate, _), _)| candidate < first);
        if start_index == self.entries.len() || &self.entries[start_index].0.0 != first {
            return &[];
        }
        let run_len =
            self.entries[start_index..].partition_point(|((candidate, _), _)| candidate == first);
        &self.entries[start_index..start_index + run_len]
    }

    pub(crate) fn retain_for_first_key(
        &mut self,
        first: &A,
        mut predicate: impl FnMut(&B, &mut V) -> bool,
    ) {
        if self.entries.is_empty() {
            return;
        }
        let start_index = self
            .entries
            .partition_point(|((candidate, _), _)| candidate < first);
        if start_index == self.entries.len() || &self.entries[start_index].0.0 != first {
            return;
        }
        let run_len =
            self.entries[start_index..].partition_point(|((candidate, _), _)| candidate == first);
        let end_index = start_index + run_len;
        let mut write_index = start_index;
        for read_index in start_index..end_index {
            let keep = {
                let ((_, second), value) = &mut self.entries[read_index];
                predicate(second, value)
            };
            if keep {
                if write_index != read_index {
                    self.entries.swap(write_index, read_index);
                }
                write_index += 1;
            }
        }
        if write_index < end_index {
            self.entries.drain(write_index..end_index);
        }
    }
}

impl<K: Ord, V> Extend<(K, V)> for SortedMap<K, V> {
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
        for (key, value) in iter {
            self.insert(key, value);
        }
    }
}

impl<K, V> IntoIterator for SortedMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<'a, K, V> IntoIterator for &'a SortedMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::iter::Map<std::slice::Iter<'a, (K, V)>, fn(&'a (K, V)) -> (&'a K, &'a V)>;

    fn into_iter(self) -> Self::IntoIter {
        fn split<K, V>(entry: &(K, V)) -> (&K, &V) {
            (&entry.0, &entry.1)
        }
        self.entries.iter().map(split)
    }
}

#[cfg(test)]
mod tests {
    use super::{DenseIdMap, DenseIdSet, ScopedDenseIdMap, ScopedIdSet, SortedMap};
    use semantic_vocabulary::PlaceId;

    fn place(raw: u64) -> PlaceId {
        PlaceId::new(raw).unwrap()
    }

    #[test]
    fn dense_id_map_handles_forward_backward_insert_remove_and_canonical_eq() {
        let mut first_map = DenseIdMap::new();
        assert!(first_map.is_empty());
        assert_eq!(first_map.insert(place(5), "five"), None);
        assert_eq!(first_map.insert(place(2), "two"), None);
        assert_eq!(first_map.insert(place(7), "seven"), None);
        assert_eq!(first_map.insert(place(5), "FIVE"), Some("five"));
        assert_eq!(first_map.get(&place(2)), Some(&"two"));
        assert_eq!(first_map.get(&place(5)), Some(&"FIVE"));
        assert_eq!(first_map.get(&place(3)), None);
        assert_eq!(
            first_map
                .iter()
                .map(|(key, value)| (key, *value))
                .collect::<Vec<_>>(),
            vec![(place(2), "two"), (place(5), "FIVE"), (place(7), "seven")]
        );
        assert_eq!(first_map.remove(&place(2)), Some("two"));

        let mut second_map = DenseIdMap::new();
        second_map.insert(place(5), "FIVE");
        second_map.insert(place(7), "seven");
        assert_eq!(first_map, second_map);
    }

    #[test]
    fn dense_id_set_intersection_keeps_canonical_equality() {
        let mut first_set = DenseIdSet::new();
        assert!(first_set.insert(place(1)));
        assert!(first_set.insert(place(70)));
        let mut second_set = DenseIdSet::new();
        second_set.insert(place(1));
        second_set.insert(place(130));
        first_set.intersect_with(&second_set);
        assert!(first_set.contains(&place(1)));
        assert!(!first_set.contains(&place(70)));

        let mut expected = DenseIdSet::new();
        expected.insert(place(1));
        assert_eq!(first_set, expected);
    }

    #[test]
    fn sorted_map_preserves_order_lookup_and_last_wins_from_unsorted() {
        let mut sorted_map = SortedMap::new();
        assert_eq!(sorted_map.insert((2u32, 1u32), "b"), None);
        assert_eq!(sorted_map.insert((1u32, 0u32), "a"), None);
        assert_eq!(sorted_map.insert((2u32, 1u32), "B"), Some("b"));
        assert_eq!(sorted_map.get(&(1u32, 0u32)), Some(&"a"));
        assert_eq!(sorted_map.get(&(2u32, 1u32)), Some(&"B"));
        assert!(!sorted_map.contains_key(&(3u32, 0u32)));
        let built = SortedMap::from_unsorted(vec![
            ((2u32, 1u32), "b"),
            ((1u32, 0u32), "a"),
            ((2u32, 1u32), "B"),
        ]);
        assert_eq!(sorted_map, built);

        let strictly_sorted =
            SortedMap::from_unsorted(vec![((1u32, 0u32), "a"), ((2u32, 1u32), "B")]);
        assert_eq!(sorted_map, strictly_sorted);
    }

    #[test]
    fn sorted_map_tail_fast_paths_and_first_key_prefix_queries() {
        let mut map = SortedMap::new();
        assert_eq!(map.insert((1u32, 10u32), "a"), None);
        assert_eq!(map.insert((2u32, 1u32), "b1"), None);
        assert_eq!(map.insert((2u32, 2u32), "b2"), None);
        assert_eq!(map.insert((2u32, 3u32), "b3"), None);
        assert_eq!(*map.get_or_insert_with((3u32, 0u32), || "c"), "c");
        assert_eq!(*map.get_or_insert_with((3u32, 0u32), || "ignored"), "c");

        assert!(map.entries_for_first_key(&0u32).is_empty());
        assert!(map.entries_for_first_key(&9u32).is_empty());
        assert_eq!(
            map.entries_for_first_key(&2u32),
            &[
                ((2u32, 1u32), "b1"),
                ((2u32, 2u32), "b2"),
                ((2u32, 3u32), "b3"),
            ]
        );

        map.retain_for_first_key(&9u32, |_, _| false);
        map.retain_for_first_key(&2u32, |second, _| *second == 2u32);
        assert_eq!(map.entries_for_first_key(&2u32), &[((2u32, 2u32), "b2")]);
        assert_eq!(map.remove(&(4u32, 0u32)), None);
        assert_eq!(map.remove(&(3u32, 0u32)), Some("c"));
        assert_eq!(
            map.into_iter().collect::<Vec<_>>(),
            vec![((1u32, 10u32), "a"), ((2u32, 2u32), "b2")]
        );
    }

    #[test]
    fn scoped_dense_id_map_rolls_back_and_replays_deltas_cleanly() {
        let mut scoped = ScopedDenseIdMap::new();
        scoped.insert(place(1), "entry");
        let after_entry = scoped.checkpoint();

        scoped.insert(place(2), "branch_a");
        scoped.insert(place(1), "branch_a_override");
        scoped.insert(place(3), "transient");
        scoped.remove(&place(3));
        let delta = scoped.capture_delta(after_entry);

        assert_eq!(scoped.get(&place(1)), Some(&"branch_a_override"));
        assert_eq!(scoped.get(&place(2)), Some(&"branch_a"));
        assert_eq!(scoped.get(&place(3)), None);

        scoped.rollback(after_entry);
        assert_eq!(scoped.get(&place(1)), Some(&"entry"));
        assert_eq!(scoped.get(&place(2)), None);
        assert_eq!(scoped.get(&place(3)), None);

        let before_replay = scoped.checkpoint();
        scoped.apply_delta(&delta);
        assert_eq!(scoped.get(&place(1)), Some(&"branch_a_override"));
        assert_eq!(scoped.get(&place(2)), Some(&"branch_a"));
        assert_eq!(scoped.get(&place(3)), None);

        scoped.rollback(before_replay);
        assert_eq!(scoped.get(&place(1)), Some(&"entry"));
        assert_eq!(scoped.get(&place(2)), None);
        assert_eq!(scoped.get(&place(3)), None);
    }

    #[test]
    fn scoped_id_set_rolls_back_and_replays_deltas_cleanly() {
        let mut scoped = ScopedIdSet::new();
        assert!(scoped.insert(place(1)));
        let mark = scoped.checkpoint();

        assert!(scoped.insert(place(2)));
        assert!(scoped.remove(place(1)));
        let delta = scoped.capture_delta(mark);
        assert!(!scoped.contains(place(1)));
        assert!(scoped.contains(place(2)));

        scoped.rollback(mark);
        assert!(scoped.contains(place(1)));
        assert!(!scoped.contains(place(2)));

        let replay_mark = scoped.checkpoint();
        scoped.apply_delta(&delta);
        assert!(!scoped.contains(place(1)));
        assert!(scoped.contains(place(2)));

        scoped.rollback(replay_mark);
        assert!(scoped.contains(place(1)));
        assert!(!scoped.contains(place(2)));
    }
}

/// Direct-indexed dense-ID map with O(1) scope checkpoints and O(|writes|)
/// rollback for dominator-tree control-flow lowering.
#[derive(Clone)]
pub(crate) struct ScopedDenseIdMap<Id, T> {
    inner: DenseIdMap<Id, T>,
    undo: Vec<(Id, Option<T>)>, // Append-only log of `(id, previous_value)` popped back to a `checkpoint()` mark on rollback.
}

impl<Id, T> Default for ScopedDenseIdMap<Id, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<Id, T> ScopedDenseIdMap<Id, T> {
    pub(crate) const fn new() -> Self {
        Self {
            inner: DenseIdMap::new(),
            undo: Vec::new(),
        }
    }

    pub(crate) const fn from_dense(inner: DenseIdMap<Id, T>) -> Self {
        Self {
            inner,
            undo: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn checkpoint(&self) -> usize {
        self.undo.len()
    }
}

impl<Id, T> std::ops::Deref for ScopedDenseIdMap<Id, T> {
    type Target = DenseIdMap<Id, T>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<Id: NumericId, T: Clone> ScopedDenseIdMap<Id, T> {
    #[inline]
    pub(crate) fn insert(&mut self, id: Id, value: T) -> Option<T> {
        let previous = self.inner.insert(id, value);
        self.undo.push((id, previous.clone()));
        previous
    }

    #[inline]
    pub(crate) fn remove(&mut self, id: &Id) -> Option<T> {
        let previous = self.inner.remove(id);
        if let Some(ref removed) = previous {
            self.undo.push((*id, Some(removed.clone())));
        }
        previous
    }

    pub(crate) fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            if let Some((id, previous)) = self.undo.pop() {
                match previous {
                    Some(value) => {
                        self.inner.insert(id, value);
                    }
                    None => {
                        self.inner.remove(&id);
                    }
                }
            }
        }
    }

    pub(crate) fn for_each_delta(&self, mark: usize, mut visit: impl FnMut(Id, Option<&T>)) {
        for &(id, _) in &self.undo[mark..] {
            visit(id, self.inner.get(&id));
        }
    }

    pub(crate) fn apply_entry(&mut self, id: Id, value: Option<&T>) {
        match value {
            Some(value) => {
                self.insert(id, value.clone());
            }
            None => {
                self.remove(&id);
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn capture_delta(&self, mark: usize) -> Vec<(Id, Option<T>)> {
        let mut delta = Vec::with_capacity(self.undo.len() - mark);
        self.for_each_delta(mark, |id, value| delta.push((id, value.cloned())));
        delta
    }

    #[cfg(test)]
    pub(crate) fn apply_delta(&mut self, delta: &[(Id, Option<T>)]) {
        for (id, value) in delta {
            self.apply_entry(*id, value.as_ref());
        }
    }
}

/// Bitset-backed dense-ID set with O(1) scope checkpoints and O(|writes|)
/// rollback for dominator-tree control-flow lowering.
#[derive(Clone)]
pub(crate) struct ScopedIdSet<Id: NumericId> {
    inner: arena::IdSet<Id>,
    undo: Vec<(Id, bool)>, // Append-only log of `(id, was_present)` popped back to a `checkpoint()` mark on rollback.
}

impl<Id: NumericId> Default for ScopedIdSet<Id> {
    fn default() -> Self {
        Self::new()
    }
}

impl<Id: NumericId> ScopedIdSet<Id> {
    pub(crate) fn new() -> Self {
        Self {
            inner: arena::IdSet::new(),
            undo: Vec::new(),
        }
    }

    pub(crate) const fn from_set(inner: arena::IdSet<Id>) -> Self {
        Self {
            inner,
            undo: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn checkpoint(&self) -> usize {
        self.undo.len()
    }

    #[inline]
    pub(crate) fn insert(&mut self, id: Id) -> bool {
        let inserted = self.inner.insert(id);
        if inserted {
            self.undo.push((id, false));
        }
        inserted
    }

    #[inline]
    pub(crate) fn remove(&mut self, id: Id) -> bool {
        let removed = self.inner.remove(id);
        if removed {
            self.undo.push((id, true));
        }
        removed
    }

    pub(crate) fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            if let Some((id, was_present)) = self.undo.pop() {
                if was_present {
                    self.inner.insert(id);
                } else {
                    self.inner.remove(id);
                }
            }
        }
    }

    pub(crate) fn for_each_delta(&self, mark: usize, mut visit: impl FnMut(Id, bool)) {
        for &(id, _) in &self.undo[mark..] {
            visit(id, self.inner.contains(id));
        }
    }

    pub(crate) fn apply_entry(&mut self, id: Id, present: bool) {
        if present {
            self.insert(id);
        } else {
            self.remove(id);
        }
    }

    #[cfg(test)]
    pub(crate) fn capture_delta(&self, mark: usize) -> Vec<(Id, bool)> {
        let mut delta = Vec::with_capacity(self.undo.len() - mark);
        self.for_each_delta(mark, |id, present| delta.push((id, present)));
        delta
    }

    #[cfg(test)]
    pub(crate) fn apply_delta(&mut self, delta: &[(Id, bool)]) {
        for &(id, present) in delta {
            self.apply_entry(id, present);
        }
    }
}

impl<Id: NumericId> std::ops::Deref for ScopedIdSet<Id> {
    type Target = arena::IdSet<Id>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}
