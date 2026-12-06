//! Flat set of arena handles keyed by slot index.
//!
//! Small sets stay inline in a contiguous vector without allocating a slot
//! directory. Larger sets promote to a slot-indexed sparse table so lookups
//! and insertions stay O(1) without hashing, and `clear()` resets only the
//! occupied slots in O(len) while retaining the table allocation for reuse.
//! Handles that share a slot index with another generation or exceed the dense
//! slot bound fall back to `overflow`, preserving exact `(arena_index,
//! generation)` equality for stale and malformed handles.

use arena::Handle;
use std::fmt;

const INLINE_LIMIT: usize = 16;
const MAX_SPARSE_SLOT: u32 = 1 << 24;

pub struct HandleSet<T> {
    items: Vec<Handle<T>>,
    slots: Vec<u32>,
    overflow: Vec<Handle<T>>,
}

impl<T> Default for HandleSet<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Clone for HandleSet<T> {
    fn clone(&self) -> Self {
        Self {
            items: self.items.clone(),
            slots: self.slots.clone(),
            overflow: self.overflow.clone(),
        }
    }
}

impl<T> fmt::Debug for HandleSet<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_set().entries(self.iter()).finish()
    }
}

impl<T> PartialEq for HandleSet<T> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().all(|handle| other.contains(handle))
    }
}

impl<T> Eq for HandleSet<T> {}

impl<T> HandleSet<T> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            items: Vec::new(),
            slots: Vec::new(),
            overflow: Vec::new(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.items.len() + self.overflow.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty() && self.overflow.is_empty()
    }

    #[inline]
    pub fn contains(&self, handle: &Handle<T>) -> bool {
        if self.slots.is_empty() {
            return self.items.contains(handle);
        }
        let index = handle.arena_index();
        if index < MAX_SPARSE_SLOT {
            let Some(&entry) = self.slots.get(index as usize) else {
                return false;
            };
            if entry == 0 {
                return false;
            }
            if self.items[(entry - 1) as usize] == *handle {
                return true;
            }
        }
        !self.overflow.is_empty() && self.overflow.contains(handle)
    }

    #[inline]
    pub fn insert(&mut self, handle: Handle<T>) -> bool {
        if self.slots.is_empty() {
            if self.items.contains(&handle) {
                return false;
            }
            if self.items.len() < INLINE_LIMIT {
                self.items.push(handle);
                return true;
            }
            self.promote(handle.arena_index());
        }
        self.insert_sparse(handle)
    }

    #[inline]
    pub fn clear(&mut self) {
        if !self.slots.is_empty() {
            for handle in self.items.drain(..) {
                self.slots[handle.arena_index() as usize] = 0;
            }
            self.overflow.clear();
        } else {
            self.items.clear();
        }
    }

    #[inline]
    pub fn iter(
        &self,
    ) -> std::iter::Chain<std::slice::Iter<'_, Handle<T>>, std::slice::Iter<'_, Handle<T>>> {
        self.items.iter().chain(self.overflow.iter())
    }

    #[inline]
    pub fn difference<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = &'a Handle<T>> {
        self.iter().filter(move |handle| !other.contains(handle))
    }

    #[cold]
    fn promote(&mut self, incoming_index: u32) {
        let mut max_slot = if incoming_index < MAX_SPARSE_SLOT {
            Some(incoming_index as usize)
        } else {
            None
        };
        for handle in &self.items {
            let index = handle.arena_index();
            if index < MAX_SPARSE_SLOT {
                let slot = index as usize;
                max_slot = Some(max_slot.map_or(slot, |current| current.max(slot)));
            }
        }
        // Keep `slots` non-empty once promoted so sparse mode stays active.
        self.slots.resize(max_slot.map_or(1, |slot| slot + 1), 0);
        let existing = std::mem::take(&mut self.items);
        self.items.reserve(existing.len() + 1);
        for handle in existing {
            self.insert_sparse(handle);
        }
    }

    #[inline]
    fn insert_sparse(&mut self, handle: Handle<T>) -> bool {
        let index = handle.arena_index();
        if index >= MAX_SPARSE_SLOT {
            if self.overflow.contains(&handle) {
                return false;
            }
            self.overflow.push(handle);
            return true;
        }
        let slot = index as usize;
        if slot >= self.slots.len() {
            self.slots.resize(slot + 1, 0);
        }
        let entry = self.slots[slot];
        if entry == 0 {
            self.items.push(handle);
            self.slots[slot] = self.items.len() as u32;
            return true;
        }
        if self.items[(entry - 1) as usize] == handle {
            return false;
        }
        if self.overflow.contains(&handle) {
            return false;
        }
        self.overflow.push(handle);
        true
    }
}

impl<T> Extend<Handle<T>> for HandleSet<T> {
    fn extend<I: IntoIterator<Item = Handle<T>>>(&mut self, iter: I) {
        for handle in iter {
            self.insert(handle);
        }
    }
}

impl<T> FromIterator<Handle<T>> for HandleSet<T> {
    fn from_iter<I: IntoIterator<Item = Handle<T>>>(iter: I) -> Self {
        let mut set = Self::new();
        set.extend(iter);
        set
    }
}

impl<T> IntoIterator for HandleSet<T> {
    type Item = Handle<T>;
    type IntoIter = std::iter::Chain<std::vec::IntoIter<Handle<T>>, std::vec::IntoIter<Handle<T>>>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.items.into_iter().chain(self.overflow)
    }
}

impl<'a, T> IntoIterator for &'a HandleSet<T> {
    type Item = &'a Handle<T>;
    type IntoIter =
        std::iter::Chain<std::slice::Iter<'a, Handle<T>>, std::slice::Iter<'a, Handle<T>>>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T> record_storage::Record for HandleSet<T>
where
    Handle<T>: record_storage::Record,
{
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        let mut handles: Vec<Handle<T>> = self.iter().copied().collect();
        handles.sort_unstable_by_key(|handle| (handle.arena_index(), handle.generation()));
        handles.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let handles = Vec::<Handle<T>>::read(reader)?;
        Ok(handles.into_iter().collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Marker;

    #[test]
    fn inline_and_promoted_sets_preserve_exact_handles_and_reuse_slots() {
        let mut set = HandleSet::<Marker>::new();
        let invalid = Handle::invalid();
        let malformed = Handle::from_parts(0, 1);
        let stale = Handle::from_parts(5, 2);
        let high = Handle::from_parts(MAX_SPARSE_SLOT + 7, 1);

        assert!(set.insert(invalid));
        assert!(!set.insert(invalid));
        assert!(set.insert(malformed));
        assert!(set.insert(stale));
        assert!(set.insert(high));

        for index in 1..=32u32 {
            assert!(set.insert(Handle::from_arena_index(index)));
            assert!(!set.insert(Handle::from_arena_index(index)));
        }
        assert!(!set.slots.is_empty());
        assert!(set.contains(&invalid));
        assert!(set.contains(&malformed));
        assert!(set.contains(&stale));
        assert!(set.contains(&Handle::from_arena_index(5)));
        assert!(set.contains(&high));
        assert!(!set.contains(&Handle::from_parts(5, 3)));
        assert_eq!(set.len(), 36);

        let reversed: HandleSet<Marker> = set.iter().copied().rev().collect();
        assert_eq!(set, reversed);

        let mut other = HandleSet::<Marker>::new();
        other.insert(invalid);
        other.insert(Handle::from_arena_index(5));
        let diff: HandleSet<Marker> = set.difference(&other).copied().collect();
        assert_eq!(diff.len(), 34);
        assert!(!diff.contains(&invalid));
        assert!(diff.contains(&malformed));
        assert!(diff.contains(&stale));

        let slot_capacity = set.slots.capacity();
        set.clear();
        assert!(set.is_empty());
        assert_eq!(set.slots.capacity(), slot_capacity);
        assert!(!set.contains(&invalid));
        assert!(!set.contains(&stale));
        assert!(!set.contains(&high));
        assert!(set.insert(Handle::from_arena_index(5)));
        assert_eq!(set.len(), 1);
    }
}
