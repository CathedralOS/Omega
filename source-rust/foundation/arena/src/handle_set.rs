//! Insertion-ordered set of typed arena handles.
//!
//! Sets of up to 16 handles stay in a fixed inline array on the stack with no
//! heap allocation. Larger sets spill to a contiguous vector paired with a
//! power-of-two open-addressed index table (`buckets: Vec<u32>`, `0` = empty,
//! `entry - 1` = position in `items`) whose size scales with the number of
//! inserted handles rather than the highest arena slot index. This preserves
//! exact `(arena_index, generation)` equality and deterministic insertion order
//! while retaining spilled capacity across `clear()`.

use crate::Handle;
use std::fmt;

const INLINE_LIMIT: usize = 16;

#[inline]
const fn hash_handle<T>(handle: Handle<T>) -> usize {
    let key = (handle.arena_index() as u64) | ((handle.generation() as u64) << 32);
    let mixed = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (mixed ^ (mixed >> 32)) as usize
}

enum Storage<T> {
    Inline {
        items: [Handle<T>; INLINE_LIMIT],
        len: u8,
    },
    Spilled {
        items: Vec<Handle<T>>,
        /// Power-of-two open-addressed table storing `item_index + 1`, or `0` for empty.
        buckets: Vec<u32>,
    },
}

pub struct HandleSet<T> {
    storage: Storage<T>,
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
            storage: match &self.storage {
                Storage::Inline { items, len } => Storage::Inline {
                    items: *items,
                    len: *len,
                },
                Storage::Spilled { items, buckets } => Storage::Spilled {
                    items: items.clone(),
                    buckets: buckets.clone(),
                },
            },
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
        let left = self.as_slice();
        let right = other.as_slice();
        if left.len() != right.len() {
            return false;
        }
        left == right || left.iter().all(|handle| other.contains(handle))
    }
}

impl<T> Eq for HandleSet<T> {}

impl<T> HandleSet<T> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            storage: Storage::Inline {
                items: [Handle::invalid(); INLINE_LIMIT],
                len: 0,
            },
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        if capacity <= INLINE_LIMIT {
            return Self::new();
        }
        let bucket_count = capacity.saturating_mul(2).next_power_of_two().max(64);
        Self {
            storage: Storage::Spilled {
                items: Vec::with_capacity(capacity),
                buckets: vec![0u32; bucket_count],
            },
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[Handle<T>] {
        match &self.storage {
            Storage::Inline { items, len } => &items[..*len as usize],
            Storage::Spilled { items, .. } => items.as_slice(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn contains(&self, handle: &Handle<T>) -> bool {
        match &self.storage {
            Storage::Inline { items, len } => items[..*len as usize].contains(handle),
            Storage::Spilled { items, buckets } => {
                let bucket_mask = buckets.len() - 1;
                let mut bucket_index = hash_handle(*handle) & bucket_mask;
                loop {
                    let encoded_item_index = buckets[bucket_index];
                    if encoded_item_index == 0 {
                        return false;
                    }
                    if items[(encoded_item_index - 1) as usize] == *handle {
                        return true;
                    }
                    bucket_index = (bucket_index + 1) & bucket_mask;
                }
            }
        }
    }

    #[inline]
    pub fn insert(&mut self, handle: Handle<T>) -> bool {
        match &mut self.storage {
            Storage::Inline { items, len } => {
                let count = *len as usize;
                if items[..count].contains(&handle) {
                    return false;
                }
                if count < INLINE_LIMIT {
                    items[count] = handle;
                    *len = (count + 1) as u8;
                    return true;
                }
                self.spill(handle);
                true
            }
            Storage::Spilled { items, buckets } => Self::insert_spilled(items, buckets, handle),
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        match &mut self.storage {
            Storage::Inline { len, .. } => *len = 0,
            Storage::Spilled { items, buckets } => {
                if !items.is_empty() {
                    items.clear();
                    buckets.fill(0);
                }
            }
        }
    }

    pub fn retain(&mut self, mut predicate: impl FnMut(&Handle<T>) -> bool) {
        match &mut self.storage {
            Storage::Inline { items, len } => {
                let count = *len as usize;
                let mut retained_handle_count = 0usize;
                for handle_index in 0..count {
                    let handle = items[handle_index];
                    if predicate(&handle) {
                        items[retained_handle_count] = handle;
                        retained_handle_count += 1;
                    }
                }
                *len = retained_handle_count as u8;
            }
            Storage::Spilled { items, buckets } => {
                let original_handle_count = items.len();
                items.retain(predicate);
                if items.len() == original_handle_count {
                    return;
                }
                buckets.fill(0);
                let bucket_mask = buckets.len() - 1;
                for (handle_index, &handle) in items.iter().enumerate() {
                    let mut bucket_index = hash_handle(handle) & bucket_mask;
                    while buckets[bucket_index] != 0 {
                        bucket_index = (bucket_index + 1) & bucket_mask;
                    }
                    buckets[bucket_index] = (handle_index + 1) as u32;
                }
            }
        }
    }

    #[inline]
    pub fn into_vec(self) -> Vec<Handle<T>> {
        match self.storage {
            Storage::Inline { items, len } => items[..len as usize].to_vec(),
            Storage::Spilled { items, .. } => items,
        }
    }

    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, Handle<T>> {
        self.as_slice().iter()
    }

    #[inline]
    pub fn difference<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = &'a Handle<T>> {
        self.iter().filter(move |handle| !other.contains(handle))
    }

    #[cold]
    fn spill(&mut self, incoming: Handle<T>) {
        let Storage::Inline { items: inline, len } = self.storage else {
            unreachable!("spill is only called from inline storage");
        };
        let count = len as usize;
        let bucket_count = ((count + 1) * 2).next_power_of_two();
        let mut items = Vec::with_capacity(count + 1);
        let mut buckets = vec![0u32; bucket_count];
        let bucket_mask = bucket_count - 1;
        for handle in inline[..count].iter().copied() {
            items.push(handle);
            let mut bucket_index = hash_handle(handle) & bucket_mask;
            while buckets[bucket_index] != 0 {
                bucket_index = (bucket_index + 1) & bucket_mask;
            }
            buckets[bucket_index] = items.len() as u32;
        }
        items.push(incoming);
        let mut bucket_index = hash_handle(incoming) & bucket_mask;
        while buckets[bucket_index] != 0 {
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
        buckets[bucket_index] = items.len() as u32;
        self.storage = Storage::Spilled { items, buckets };
    }

    #[inline]
    fn insert_spilled(
        items: &mut Vec<Handle<T>>,
        buckets: &mut Vec<u32>,
        handle: Handle<T>,
    ) -> bool {
        if (items.len() + 1) * 2 > buckets.len() {
            Self::grow_buckets(items, buckets);
        }
        let bucket_mask = buckets.len() - 1;
        let mut bucket_index = hash_handle(handle) & bucket_mask;
        loop {
            let encoded_item_index = buckets[bucket_index];
            if encoded_item_index == 0 {
                items.push(handle);
                buckets[bucket_index] = items.len() as u32;
                return true;
            }
            if items[(encoded_item_index - 1) as usize] == handle {
                return false;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }

    #[cold]
    fn grow_buckets(items: &[Handle<T>], buckets: &mut Vec<u32>) {
        Self::grow_buckets_to(items, buckets, buckets.len());
    }

    #[cold]
    fn grow_buckets_to(items: &[Handle<T>], buckets: &mut Vec<u32>, min_items: usize) {
        let new_bucket_count = min_items
            .saturating_mul(2)
            .next_power_of_two()
            .max(buckets.len().saturating_mul(2))
            .max(64);
        buckets.clear();
        buckets.resize(new_bucket_count, 0);
        let bucket_mask = new_bucket_count - 1;
        for (handle_index, &handle) in items.iter().enumerate() {
            let mut bucket_index = hash_handle(handle) & bucket_mask;
            while buckets[bucket_index] != 0 {
                bucket_index = (bucket_index + 1) & bucket_mask;
            }
            buckets[bucket_index] = (handle_index + 1) as u32;
        }
    }
}

pub enum HandleSetIntoIter<T> {
    Inline {
        items: [Handle<T>; INLINE_LIMIT],
        front: u8,
        back: u8,
    },
    Spilled(std::vec::IntoIter<Handle<T>>),
}

impl<T> Iterator for HandleSetIntoIter<T> {
    type Item = Handle<T>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Inline { items, front, back } => {
                if *front < *back {
                    let handle = items[*front as usize];
                    *front += 1;
                    Some(handle)
                } else {
                    None
                }
            }
            Self::Spilled(iter) => iter.next(),
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.len();
        (remaining, Some(remaining))
    }
}

impl<T> DoubleEndedIterator for HandleSetIntoIter<T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        match self {
            Self::Inline { items, front, back } => {
                if *front < *back {
                    *back -= 1;
                    Some(items[*back as usize])
                } else {
                    None
                }
            }
            Self::Spilled(iter) => iter.next_back(),
        }
    }
}

impl<T> ExactSizeIterator for HandleSetIntoIter<T> {
    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Inline { front, back, .. } => (*back - *front) as usize,
            Self::Spilled(iter) => iter.len(),
        }
    }
}

impl<T> Extend<Handle<T>> for HandleSet<T> {
    fn extend<I: IntoIterator<Item = Handle<T>>>(&mut self, iter: I) {
        let iter = iter.into_iter();
        let additional = iter.size_hint().0;
        if additional > 0
            && let Storage::Spilled { items, buckets } = &mut self.storage
        {
            let target_items = items.len().saturating_add(additional);
            items.reserve(additional);
            if target_items.saturating_mul(2) > buckets.len() {
                Self::grow_buckets_to(items, buckets, target_items);
            }
        }
        for handle in iter {
            self.insert(handle);
        }
    }
}

impl<T> FromIterator<Handle<T>> for HandleSet<T> {
    fn from_iter<I: IntoIterator<Item = Handle<T>>>(iter: I) -> Self {
        let iter = iter.into_iter();
        let mut set = Self::with_capacity(iter.size_hint().0);
        set.extend(iter);
        set
    }
}

impl<T> IntoIterator for HandleSet<T> {
    type Item = Handle<T>;
    type IntoIter = HandleSetIntoIter<T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        match self.storage {
            Storage::Inline { items, len } => HandleSetIntoIter::Inline {
                items,
                front: 0,
                back: len,
            },
            Storage::Spilled { items, .. } => HandleSetIntoIter::Spilled(items.into_iter()),
        }
    }
}

impl<'a, T> IntoIterator for &'a HandleSet<T> {
    type Item = &'a Handle<T>;
    type IntoIter = std::slice::Iter<'a, Handle<T>>;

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
        let handles = self.as_slice();
        if handles.is_sorted_by_key(|handle| (handle.arena_index(), handle.generation())) {
            return writer.record(|writer| {
                writer.sequence(handles.len())?;
                for handle in handles {
                    handle.write(writer)?;
                }
                Ok(())
            });
        }
        let mut sorted_handles = handles.to_vec();
        sorted_handles.sort_unstable_by_key(|handle| (handle.arena_index(), handle.generation()));
        sorted_handles.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        reader.record(|reader| {
            let length = reader.sequence::<Handle<T>>()?;
            let mut set = Self::with_capacity(length);
            for _ in 0..length {
                set.insert(Handle::<T>::read(reader)?);
            }
            Ok(set)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Marker;

    #[test]
    fn inline_and_spilled_sets_preserve_exact_handles_and_reuse_capacity() {
        let mut set = HandleSet::<Marker>::new();
        let invalid = Handle::invalid();
        let malformed = Handle::from_parts(0, 1);
        let stale = Handle::from_parts(5, 2);
        let high = Handle::from_parts((1 << 24) + 7, 1);

        assert!(set.insert(invalid));
        assert!(!set.insert(invalid));
        assert!(set.insert(malformed));
        assert!(set.insert(stale));
        assert!(set.insert(high));
        assert!(matches!(set.storage, Storage::Inline { len: 4, .. }));

        for index in 1..=32u32 {
            assert!(set.insert(Handle::from_arena_index(index)));
            assert!(!set.insert(Handle::from_arena_index(index)));
        }
        let Storage::Spilled { items, buckets } = &set.storage else {
            panic!("expected spilled storage after 36 unique handles");
        };
        assert_eq!(buckets.len(), 128);
        assert_eq!(items.len(), 36);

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

        let mut retained = set.clone();
        retained.retain(|handle| handle.arena_index() <= 5);
        assert!(retained.contains(&invalid));
        assert!(retained.contains(&malformed));
        assert!(retained.contains(&stale));
        assert!(retained.contains(&Handle::from_arena_index(5)));
        assert!(!retained.contains(&high));
        assert!(!retained.contains(&Handle::from_arena_index(6)));
        assert_eq!(retained.len(), 8);

        let (items_capacity, buckets_capacity) = match &set.storage {
            Storage::Spilled { items, buckets } => (items.capacity(), buckets.capacity()),
            Storage::Inline { .. } => unreachable!(),
        };
        set.clear();
        assert!(set.is_empty());
        let Storage::Spilled { items, buckets } = &set.storage else {
            panic!("expected clear to retain spilled storage");
        };
        assert_eq!(items.capacity(), items_capacity);
        assert_eq!(buckets.capacity(), buckets_capacity);
        assert!(!set.contains(&invalid));
        assert!(!set.contains(&stale));
        assert!(!set.contains(&high));
        assert!(set.insert(Handle::from_arena_index(5)));
        assert_eq!(set.len(), 1);
    }

    #[test]
    fn high_arena_indices_spill_without_slot_table_explosion() {
        let mut set = HandleSet::<Marker>::new();
        for offset in 0..20u32 {
            assert!(set.insert(Handle::from_arena_index(500_000 + offset)));
        }
        assert_eq!(set.len(), 20);
        let Storage::Spilled { buckets, .. } = &set.storage else {
            panic!("expected spilled storage");
        };
        assert_eq!(buckets.len(), 64);
        let collected: Vec<_> = set.into_iter().collect();
        assert_eq!(collected.len(), 20);
        assert_eq!(collected[0], Handle::from_arena_index(500_000));
        assert_eq!(collected[19], Handle::from_arena_index(500_019));
    }

    #[test]
    fn retain_and_into_iter_work_on_inline_storage() {
        let mut set = HandleSet::<Marker>::new();
        for index in 1..=6u32 {
            set.insert(Handle::from_arena_index(index));
        }
        set.retain(|handle| handle.arena_index() % 2 == 0);
        let values: Vec<_> = set.into_iter().rev().collect();
        assert_eq!(
            values,
            vec![
                Handle::from_arena_index(6),
                Handle::from_arena_index(4),
                Handle::from_arena_index(2),
            ]
        );
    }

    #[test]
    fn extend_presizes_spilled_buckets_and_equality_handles_same_and_permuted_order() {
        let mut set = HandleSet::<Marker>::with_capacity(20);
        for index in 1..=20u32 {
            set.insert(Handle::from_arena_index(index));
        }
        set.extend((21..=200u32).map(Handle::from_arena_index));
        assert_eq!(set.len(), 200);
        let Storage::Spilled { buckets, .. } = &set.storage else {
            panic!("expected spilled storage");
        };
        assert_eq!(buckets.len(), 512);
        let cloned = set.clone();
        assert_eq!(set, cloned);
        let reversed: HandleSet<Marker> = set.iter().copied().rev().collect();
        assert_eq!(set, reversed);
        assert!(set.contains(&Handle::from_arena_index(200)));
        assert!(!set.contains(&Handle::from_arena_index(201)));
    }
}
