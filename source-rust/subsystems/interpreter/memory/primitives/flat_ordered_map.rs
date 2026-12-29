// Flat two-level sorted-block ordered map (`FlatOrderedMap`) replacing
// `BTreeMap` inside the Terminal Psi interpreter without per-node heap
// allocations or pointer chasing.
//
// Invariants:
// - All live chunks are non-empty. When len == 0 the last emptied chunk
//   can be reused on the next insert, without retaining any keys or values.
// - Entries within each chunk are sorted in strictly ascending key order.
// - Across adjacent chunks, `chunks[left].last().0 < chunks[right].first().0`.
// - `len` equals the sum of `chunk.len()`.
// - A newly constructed map allocates nothing.
//
// For monotonic ascending insertions (minted structural identities), inserts
// hit the last chunk's tail in amortized O(1). For arbitrary lookups and
// mutations, binary search locates the chunk and entry in O(log N) over
// contiguous cache-resident slices, and splitting chunks above `CHUNK_MAX`
// prevents O(N^2) shifts on large random or descending workloads.

use std::cmp::Ordering;
use std::ops::{Bound, RangeBounds};

const CHUNK_MAX: usize = 64;
const CHUNK_SPLIT: usize = 32;

#[derive(Debug, Clone)]
pub(crate) struct FlatOrderedMap<Key, Value> {
    chunks: Vec<Vec<(Key, Value)>>,
    len: usize,
}

impl<Key, Value> Default for FlatOrderedMap<Key, Value> {
    fn default() -> Self {
        Self::new()
    }
}

impl<Key, Value> FlatOrderedMap<Key, Value> {
    pub(crate) const fn new() -> Self {
        Self {
            chunks: Vec::new(),
            len: 0,
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub(crate) fn clear(&mut self) {
        self.chunks.truncate(1);
        if let Some(chunk) = self.chunks.first_mut() {
            chunk.clear();
        }
        self.len = 0;
    }

    /// Locate a key using a comparator returning `existing.cmp(target)`.
    /// Returns `Ok((chunk_index, entry_index))` if found, or the insertion
    /// position `Err((chunk_index, entry_index))` (where `entry_index` may
    /// equal `chunks[chunk_index].len()` when appending to that chunk).
    #[inline]
    fn find_position_by(
        &self,
        mut cmp: impl FnMut(&Key) -> Ordering,
    ) -> Result<(usize, usize), (usize, usize)> {
        let chunk_count = self.chunks.len();
        if self.is_empty() {
            return Err((0, 0));
        }
        let last_chunk_index = chunk_count - 1;
        let last_chunk = &self.chunks[last_chunk_index];
        let last_entry_index = last_chunk.len() - 1;
        match cmp(&last_chunk[last_entry_index].0) {
            Ordering::Less => return Err((last_chunk_index, last_chunk.len())),
            Ordering::Equal => return Ok((last_chunk_index, last_entry_index)),
            Ordering::Greater => {}
        }
        let chunk_index = if chunk_count == 1 {
            0
        } else {
            let upper = self
                .chunks
                .partition_point(|chunk| cmp(&chunk[0].0) != Ordering::Greater);
            if upper == 0 {
                return Err((0, 0));
            }
            upper - 1
        };
        let chunk = &self.chunks[chunk_index];
        let chunk_last = chunk.len() - 1;
        if chunk_index < last_chunk_index {
            match cmp(&chunk[chunk_last].0) {
                Ordering::Less => return Err((chunk_index, chunk.len())),
                Ordering::Equal => return Ok((chunk_index, chunk_last)),
                Ordering::Greater => {}
            }
        }
        match cmp(&chunk[0].0) {
            Ordering::Greater => return Err((chunk_index, 0)),
            Ordering::Equal => return Ok((chunk_index, 0)),
            Ordering::Less => {}
        }
        if chunk_last <= 1 {
            return Err((chunk_index, 1));
        }
        match chunk[1..chunk_last].binary_search_by(|(existing, _)| cmp(existing)) {
            Ok(offset) => Ok((chunk_index, offset + 1)),
            Err(offset) => Err((chunk_index, offset + 1)),
        }
    }

    #[inline]
    pub(crate) fn find_index_by(&self, cmp: impl FnMut(&Key) -> Ordering) -> Option<(u32, u32)> {
        let (chunk_index, entry_index) = self.find_position_by(cmp).ok()?;
        Some((
            u32::try_from(chunk_index).ok()?,
            u32::try_from(entry_index).ok()?,
        ))
    }

    #[inline(always)]
    pub(crate) fn get_at(&self, chunk_index: u32, entry_index: u32) -> Option<&Value> {
        self.chunks
            .get(chunk_index as usize)?
            .get(entry_index as usize)
            .map(|(_, value)| value)
    }

    #[inline(always)]
    pub(crate) fn get_mut_at(&mut self, chunk_index: u32, entry_index: u32) -> Option<&mut Value> {
        self.chunks
            .get_mut(chunk_index as usize)?
            .get_mut(entry_index as usize)
            .map(|(_, value)| value)
    }

    #[inline]
    pub(crate) fn get_by(&self, cmp: impl FnMut(&Key) -> Ordering) -> Option<&Value> {
        let (chunk_index, entry_index) = self.find_position_by(cmp).ok()?;
        Some(&self.chunks[chunk_index][entry_index].1)
    }

    #[inline]
    pub(crate) fn get_mut_by(&mut self, cmp: impl FnMut(&Key) -> Ordering) -> Option<&mut Value> {
        let (chunk_index, entry_index) = self.find_position_by(cmp).ok()?;
        Some(&mut self.chunks[chunk_index][entry_index].1)
    }

    #[inline]
    pub(crate) fn get_key_value_mut_by(
        &mut self,
        cmp: impl FnMut(&Key) -> Ordering,
    ) -> Option<(&Key, &mut Value)> {
        let (chunk, index) = self.find_position_by(cmp).ok()?;
        let (key, value) = &mut self.chunks[chunk][index];
        Some((key, value))
    }

    pub(crate) fn get_key_value_by(
        &self,
        cmp: impl FnMut(&Key) -> Ordering,
    ) -> Option<(&Key, &Value)> {
        let (chunk_index, entry_index) = self.find_position_by(cmp).ok()?;
        let (key, value) = &self.chunks[chunk_index][entry_index];
        Some((key, value))
    }

    #[inline]
    pub(crate) fn contains_key_by(&self, cmp: impl FnMut(&Key) -> Ordering) -> bool {
        self.find_position_by(cmp).is_ok()
    }

    #[inline]
    fn insert_at(
        &mut self,
        chunk_index: usize,
        entry_index: usize,
        key: Key,
        value: Value,
    ) -> &mut Value {
        if self.chunks.is_empty() {
            self.chunks.push(vec![(key, value)]);
            self.len = 1;
            return &mut self.chunks[0][0].1;
        }
        self.len += 1;
        let chunk = &mut self.chunks[chunk_index];
        if entry_index == chunk.len() && chunk.len() >= CHUNK_MAX {
            let mut next = Vec::with_capacity(CHUNK_SPLIT);
            next.push((key, value));
            self.chunks.insert(chunk_index + 1, next);
            return &mut self.chunks[chunk_index + 1][0].1;
        }
        chunk.insert(entry_index, (key, value));
        if chunk.len() > CHUNK_MAX {
            let tail = chunk.split_off(CHUNK_SPLIT);
            self.chunks.insert(chunk_index + 1, tail);
            if entry_index < CHUNK_SPLIT {
                &mut self.chunks[chunk_index][entry_index].1
            } else {
                &mut self.chunks[chunk_index + 1][entry_index - CHUNK_SPLIT].1
            }
        } else {
            &mut self.chunks[chunk_index][entry_index].1
        }
    }

    #[inline]
    fn remove_at(&mut self, chunk_index: usize, entry_index: usize) -> (Key, Value) {
        let entry = self.chunks[chunk_index].remove(entry_index);
        self.len -= 1;
        if self.len != 0 && self.chunks[chunk_index].is_empty() {
            self.chunks.remove(chunk_index);
        }
        entry
    }

    #[inline]
    fn normalize_position(&self, chunk_index: usize, entry_index: usize) -> (usize, usize) {
        if chunk_index < self.chunks.len() && entry_index >= self.chunks[chunk_index].len() {
            (chunk_index + 1, 0)
        } else {
            (chunk_index, entry_index)
        }
    }

    #[inline]
    fn lower_bound_position(&self, bound: Bound<&Key>) -> (usize, usize)
    where
        Key: Ord,
    {
        if self.is_empty() {
            return (0, 0);
        }
        match bound {
            Bound::Unbounded => (0, 0),
            Bound::Included(key) => {
                let (chunk_index, entry_index) =
                    match self.find_position_by(|existing| existing.cmp(key)) {
                        Ok(position) | Err(position) => position,
                    };
                self.normalize_position(chunk_index, entry_index)
            }
            Bound::Excluded(key) => match self.find_position_by(|existing| existing.cmp(key)) {
                Ok((chunk_index, entry_index)) => {
                    self.normalize_position(chunk_index, entry_index + 1)
                }
                Err((chunk_index, entry_index)) => {
                    self.normalize_position(chunk_index, entry_index)
                }
            },
        }
    }

    #[inline]
    fn upper_bound_position(&self, bound: Bound<&Key>) -> (usize, usize)
    where
        Key: Ord,
    {
        if self.is_empty() {
            return (0, 0);
        }
        match bound {
            Bound::Unbounded => (self.chunks.len(), 0),
            Bound::Included(key) => match self.find_position_by(|existing| existing.cmp(key)) {
                Ok((chunk_index, entry_index)) => {
                    self.normalize_position(chunk_index, entry_index + 1)
                }
                Err((chunk_index, entry_index)) => {
                    self.normalize_position(chunk_index, entry_index)
                }
            },
            Bound::Excluded(key) => {
                let (chunk_index, entry_index) =
                    match self.find_position_by(|existing| existing.cmp(key)) {
                        Ok(position) | Err(position) => position,
                    };
                self.normalize_position(chunk_index, entry_index)
            }
        }
    }

    #[inline]
    pub(crate) fn first_key_value(&self) -> Option<(&Key, &Value)> {
        let (key, value) = self.chunks.first()?.first()?;
        Some((key, value))
    }

    #[inline]
    pub(crate) fn last_key_value(&self) -> Option<(&Key, &Value)> {
        let (key, value) = self.chunks.last()?.last()?;
        Some((key, value))
    }

    pub(crate) fn pop_first(&mut self) -> Option<(Key, Value)> {
        if self.is_empty() {
            return None;
        }
        Some(self.remove_at(0, 0))
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = &Key> {
        self.chunks
            .iter()
            .flat_map(|chunk| chunk.iter().map(|(key, _)| key))
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &Value> {
        self.chunks
            .iter()
            .flat_map(|chunk| chunk.iter().map(|(_, value)| value))
    }

    pub(crate) fn iter(&self) -> impl DoubleEndedIterator<Item = (&Key, &Value)> {
        self.chunks
            .iter()
            .flat_map(|chunk| chunk.iter().map(|(key, value)| (key, value)))
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&Key, &mut Value) -> bool) {
        if self.is_empty() {
            return;
        }
        let mut new_len = 0usize;
        for chunk in &mut self.chunks {
            chunk.retain_mut(|(key, value)| keep(key, value));
            new_len += chunk.len();
        }
        self.chunks.retain(|chunk| !chunk.is_empty());
        self.len = new_len;
    }

    pub(crate) fn get(&self, key: &Key) -> Option<&Value>
    where
        Key: Ord,
    {
        self.get_by(|existing| existing.cmp(key))
    }

    pub(crate) fn get_mut(&mut self, key: &Key) -> Option<&mut Value>
    where
        Key: Ord,
    {
        self.get_mut_by(|existing| existing.cmp(key))
    }

    pub(crate) fn contains_key(&self, key: &Key) -> bool
    where
        Key: Ord,
    {
        self.find_position_by(|existing| existing.cmp(key)).is_ok()
    }

    /// Locate an existing row or initialize it at the same search position.
    #[inline]
    pub(crate) fn get_or_default(&mut self, key: Key) -> &mut Value
    where
        Key: Ord,
        Value: Default,
    {
        match self.find_position_by(|existing| existing.cmp(&key)) {
            Ok((chunk, entry)) => &mut self.chunks[chunk][entry].1,
            Err((chunk, entry)) => self.insert_at(chunk, entry, key, Value::default()),
        }
    }

    pub(crate) fn insert(&mut self, key: Key, value: Value) -> Option<Value>
    where
        Key: Ord,
    {
        match self.find_position_by(|existing| existing.cmp(&key)) {
            Ok((chunk_index, entry_index)) => Some(std::mem::replace(
                &mut self.chunks[chunk_index][entry_index].1,
                value,
            )),
            Err((chunk_index, entry_index)) => {
                self.insert_at(chunk_index, entry_index, key, value);
                None
            }
        }
    }

    pub(crate) fn insert_with<Arg, Out, Err>(
        &mut self,
        key: Key,
        argument: Arg,
        on_occupied: impl FnOnce(&mut Value, Arg) -> Result<Out, Err>,
        on_vacant: impl FnOnce(Arg) -> Result<(Value, Out), Err>,
        before_insert: impl FnOnce() -> Result<(), Err>,
    ) -> Result<Out, Err>
    where
        Key: Ord,
    {
        match self.find_position_by(|existing| existing.cmp(&key)) {
            Ok((chunk_index, entry_index)) => {
                on_occupied(&mut self.chunks[chunk_index][entry_index].1, argument)
            }
            Err((chunk_index, entry_index)) => {
                let (value, output) = on_vacant(argument)?;
                before_insert()?;
                self.insert_at(chunk_index, entry_index, key, value);
                Ok(output)
            }
        }
    }

    pub(crate) fn insert_vacant<Err>(
        &mut self,
        key: Key,
        value: Value,
        on_occupied: impl FnOnce() -> Err,
        before_insert: impl FnOnce() -> Result<(), Err>,
    ) -> Result<&mut Value, Err>
    where
        Key: Ord,
    {
        match self.find_position_by(|existing| existing.cmp(&key)) {
            Ok(_) => Err(on_occupied()),
            Err((chunk_index, entry_index)) => {
                before_insert()?;
                Ok(self.insert_at(chunk_index, entry_index, key, value))
            }
        }
    }

    pub(crate) fn remove(&mut self, key: &Key) -> Option<Value>
    where
        Key: Ord,
    {
        let (chunk_index, entry_index) =
            self.find_position_by(|existing| existing.cmp(key)).ok()?;
        Some(self.remove_at(chunk_index, entry_index).1)
    }

    pub(crate) fn range<Range>(&self, range: Range) -> impl Iterator<Item = (&Key, &Value)> + '_
    where
        Key: Ord,
        Range: RangeBounds<Key>,
    {
        let start = self.lower_bound_position(range.start_bound());
        let end = self.upper_bound_position(range.end_bound());
        let slice_range = if self.is_empty() || start >= end {
            0..0
        } else {
            let last_chunk = if end.1 == 0 { end.0 - 1 } else { end.0 };
            start.0..(last_chunk + 1)
        };
        let start_chunk = slice_range.start;
        let last_chunk = slice_range.end.saturating_sub(1);
        self.chunks[slice_range]
            .iter()
            .enumerate()
            .flat_map(move |(offset, chunk)| {
                let chunk_index = start_chunk + offset;
                let from = if chunk_index == start.0 { start.1 } else { 0 };
                let to = if chunk_index == last_chunk && end.1 != 0 {
                    end.1
                } else {
                    chunk.len()
                };
                chunk[from..to].iter().map(|(key, value)| (key, value))
            })
    }

    pub(crate) fn range_mut<Range>(
        &mut self,
        range: Range,
    ) -> impl Iterator<Item = (&Key, &mut Value)> + '_
    where
        Key: Ord,
        Range: RangeBounds<Key>,
    {
        let start = self.lower_bound_position(range.start_bound());
        let end = self.upper_bound_position(range.end_bound());
        let slice_range = if self.is_empty() || start >= end {
            0..0
        } else {
            let last_chunk = if end.1 == 0 { end.0 - 1 } else { end.0 };
            start.0..(last_chunk + 1)
        };
        let start_chunk = slice_range.start;
        let last_chunk = slice_range.end.saturating_sub(1);
        self.chunks[slice_range]
            .iter_mut()
            .enumerate()
            .flat_map(move |(offset, chunk)| {
                let chunk_index = start_chunk + offset;
                let from = if chunk_index == start.0 { start.1 } else { 0 };
                let to = if chunk_index == last_chunk && end.1 != 0 {
                    end.1
                } else {
                    chunk.len()
                };
                chunk[from..to]
                    .iter_mut()
                    .map(|(key, value)| (&*key, value))
            })
    }

    pub(crate) fn remove_matching_in_range<Range>(
        &mut self,
        range: Range,
        mut should_remove: impl FnMut(&Key, &mut Value) -> bool,
    ) -> bool
    where
        Key: Ord,
        Range: RangeBounds<Key>,
    {
        if self.is_empty() {
            return false;
        }
        let start = self.lower_bound_position(range.start_bound());
        let end = self.upper_bound_position(range.end_bound());
        if start >= end {
            return false;
        }
        let last_chunk = if end.1 == 0 { end.0 - 1 } else { end.0 };
        let mut removed_count = 0usize;
        for (chunk_index, chunk) in self
            .chunks
            .iter_mut()
            .enumerate()
            .take(last_chunk + 1)
            .skip(start.0)
        {
            let from = if chunk_index == start.0 { start.1 } else { 0 };
            let to = if chunk_index == last_chunk && end.1 != 0 {
                end.1
            } else {
                chunk.len()
            };
            if from >= to {
                continue;
            }
            let original_len = chunk.len();
            let mut write_index = from;
            for read_index in from..to {
                if read_index != write_index {
                    chunk.swap(write_index, read_index);
                }
                let drop_row = {
                    let (key, value) = &mut chunk[write_index];
                    should_remove(key, value)
                };
                if !drop_row {
                    write_index += 1;
                }
            }
            if write_index < to {
                chunk.drain(write_index..to);
                removed_count += original_len - chunk.len();
            }
        }
        if removed_count > 0 {
            self.len -= removed_count;
            // Only touched chunks can have become empty. A single field
            // replacement must not scan the entire resident table.
            self.chunks
                .extract_if(start.0..=last_chunk, |chunk| chunk.is_empty())
                .for_each(drop);
            true
        } else {
            false
        }
    }

    pub(crate) fn append(&mut self, other: &mut Self)
    where
        Key: Ord,
    {
        if other.is_empty() {
            return;
        }
        if self.is_empty() {
            std::mem::swap(self, other);
            return;
        }
        let disjoint_tail = match (self.last_key_value(), other.first_key_value()) {
            (Some((last, _)), Some((first, _))) => last < first,
            _ => false,
        };
        if disjoint_tail {
            let mut incoming_chunks = other.chunks.drain(..);
            if let Some(first_chunk) = incoming_chunks.next() {
                if let Some(last_chunk) = self.chunks.last_mut()
                    && last_chunk.len() + first_chunk.len() <= CHUNK_MAX
                {
                    last_chunk.extend(first_chunk);
                } else {
                    self.chunks.push(first_chunk);
                }
                self.chunks.extend(incoming_chunks);
            }
            self.len += other.len;
            other.len = 0;
            return;
        }
        let incoming = std::mem::take(other);
        for chunk in incoming.chunks {
            for (key, value) in chunk {
                self.insert(key, value);
            }
        }
    }

    pub(crate) fn extend_from_sorted_unique(&mut self, entries: Vec<(Key, Value)>)
    where
        Key: Ord,
    {
        if entries.is_empty() {
            return;
        }
        if self.is_empty() {
            self.chunks.clear();
        }
        let mut iter = entries.into_iter();
        while let Some(first) = iter.next() {
            let mut chunk = Vec::with_capacity(CHUNK_MAX);
            chunk.push(first);
            for entry in iter.by_ref().take(CHUNK_MAX - 1) {
                chunk.push(entry);
            }
            self.len += chunk.len();
            self.chunks.push(chunk);
        }
    }

    pub(crate) fn extend_dedup(&mut self, entries: Vec<(Key, Value)>)
    where
        Key: Ord,
    {
        for (key, value) in entries {
            self.insert(key, value);
        }
    }
}

impl<Key: Ord, Value> FromIterator<(Key, Value)> for FlatOrderedMap<Key, Value> {
    fn from_iter<Iter: IntoIterator<Item = (Key, Value)>>(iter: Iter) -> Self {
        let mut entries: Vec<(Key, Value)> = iter.into_iter().collect();
        if entries.is_empty() {
            return Self::new();
        }
        if entries.len() > 1 && !entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            entries.sort_by(|left, right| left.0.cmp(&right.0));
            let mut write_index = 0usize;
            for read_index in 0..entries.len() {
                if read_index + 1 < entries.len()
                    && entries[read_index].0 == entries[read_index + 1].0
                {
                    continue;
                }
                if write_index != read_index {
                    entries.swap(write_index, read_index);
                }
                write_index += 1;
            }
            entries.truncate(write_index);
        }
        let mut map = Self::new();
        map.extend_from_sorted_unique(entries);
        map
    }
}

impl<Key, Value> IntoIterator for FlatOrderedMap<Key, Value> {
    type Item = (Key, Value);
    type IntoIter = std::iter::Flatten<std::vec::IntoIter<Vec<(Key, Value)>>>;

    fn into_iter(self) -> Self::IntoIter {
        self.chunks.into_iter().flatten()
    }
}

impl<'map, Key, Value> IntoIterator for &'map FlatOrderedMap<Key, Value> {
    type Item = (&'map Key, &'map Value);
    type IntoIter = std::iter::FlatMap<
        std::slice::Iter<'map, Vec<(Key, Value)>>,
        std::iter::Map<
            std::slice::Iter<'map, (Key, Value)>,
            fn(&'map (Key, Value)) -> (&'map Key, &'map Value),
        >,
        fn(
            &'map Vec<(Key, Value)>,
        ) -> std::iter::Map<
            std::slice::Iter<'map, (Key, Value)>,
            fn(&'map (Key, Value)) -> (&'map Key, &'map Value),
        >,
    >;

    fn into_iter(self) -> Self::IntoIter {
        fn pair_ref<K, V>((key, value): &(K, V)) -> (&K, &V) {
            (key, value)
        }
        #[expect(
            clippy::ptr_arg,
            reason = "FlatMap fn pointer must match slice element type &Vec<(K, V)>"
        )]
        fn chunk_iter<K, V>(
            chunk: &Vec<(K, V)>,
        ) -> std::iter::Map<std::slice::Iter<'_, (K, V)>, fn(&(K, V)) -> (&K, &V)> {
            chunk.iter().map(pair_ref)
        }
        self.chunks.iter().flat_map(chunk_iter)
    }
}

impl<Key: Ord, Value, const N: usize> From<[(Key, Value); N]> for FlatOrderedMap<Key, Value> {
    fn from(items: [(Key, Value); N]) -> Self {
        items.into_iter().collect()
    }
}

/// Zero-allocation comparator matching `StructuralRuntimePlace::cmp` against
/// a borrowed `(opaque_identity, path)` slice.
#[inline]
pub(crate) fn cmp_runtime_place(
    existing: &crate::boundary::values::StructuralRuntimePlace,
    opaque_identity: u64,
    path: &[terminal_psi::StructuralPathSegment],
) -> Ordering {
    existing
        .opaque_identity
        .cmp(&opaque_identity)
        .then_with(|| existing.path.as_slice().cmp(path))
}

/// Zero-allocation comparator matching `StructuralScalarRuntimeField::cmp`
/// against a borrowed `(opaque_identity, path, namespace, field)`.
#[inline]
pub(crate) fn cmp_scalar_runtime_field(
    existing: &crate::boundary::values::StructuralScalarRuntimeField,
    opaque_identity: u64,
    path: &[terminal_psi::StructuralPathSegment],
    namespace: crate::boundary::values::StructuralFieldNamespace,
    field: semantic_vocabulary::StructuralFieldId,
) -> Ordering {
    cmp_runtime_place(&existing.parent, opaque_identity, path)
        .then_with(|| existing.namespace.cmp(&namespace))
        .then_with(|| existing.field.cmp(&field))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_chunk_is_reused_without_exposing_retired_values() {
        let mut map = FlatOrderedMap::new();
        map.insert(1, 2);
        let storage = map.chunks[0].as_ptr();
        assert_eq!(map.remove(&1), Some(2));
        assert_eq!(map.pop_first(), None);
        assert_eq!(map.range(..).count(), 0);
        assert_eq!(map.get(&1), None);
        map.insert(2, 3);
        assert_eq!(map.chunks[0].as_ptr(), storage);
        map.clear();
        assert!(map.is_empty());
        map.extend_from_sorted_unique(vec![(3, 4)]);
        assert_eq!(map.pop_first(), Some((3, 4)));
        assert!(map.is_empty());
    }

    #[test]
    fn range_pruning_drops_only_empty_chunks_between_partial_endpoints() {
        let mut map = FlatOrderedMap::new();
        for key in 0..512 {
            map.insert(key, key);
        }
        assert!(map.remove_matching_in_range(73..409, |key, _| *key != 260));
        assert_eq!(map.len(), 177);
        assert!(map.chunks.iter().all(|chunk| !chunk.is_empty()));
        assert!(map.keys().copied().eq((0..73).chain([260]).chain(409..512)));
        assert!(map.remove_matching_in_range(.., |_, _| true));
        assert!(map.chunks.is_empty());
        assert!(map.is_empty());
    }

    #[test]
    fn ordered_chunk_split_range_and_removal_match_sorted_semantics() {
        let mut map = FlatOrderedMap::new();
        for value in (0u32..250).rev() {
            assert_eq!(map.insert(value * 2, value), None);
        }
        assert_eq!(map.len(), 250);
        for value in 0u32..250 {
            assert_eq!(map.get(&(value * 2)), Some(&value));
            assert_eq!(map.get(&(value * 2 + 1)), None);
        }
        let keys: Vec<_> = map.keys().copied().collect();
        assert!(keys.windows(2).all(|pair| pair[0] < pair[1]));

        let ranged: Vec<_> = map.range(100u32..=110u32).map(|(k, v)| (*k, *v)).collect();
        assert_eq!(
            ranged,
            vec![
                (100, 50),
                (102, 51),
                (104, 52),
                (106, 53),
                (108, 54),
                (110, 55)
            ]
        );
        for (_, value) in map.range_mut(100u32..=104u32) {
            *value += 1000;
        }
        assert_eq!(map.get(&100), Some(&1050));
        assert_eq!(map.get(&104), Some(&1052));
        assert_eq!(map.get(&106), Some(&53));

        assert!(map.remove_matching_in_range(50u32..200u32, |key, _| key % 4 == 0));
        assert_eq!(map.get(&52), None);
        assert_eq!(map.get(&54), Some(&27));
        assert_eq!(map.get(&200), Some(&100));

        let mut other = FlatOrderedMap::new();
        for value in 500u32..600 {
            other.insert(value * 2, value);
        }
        let expected_len = map.len() + other.len();
        map.append(&mut other);
        assert_eq!(map.len(), expected_len);
        assert!(other.is_empty());
        assert!(
            map.keys()
                .copied()
                .collect::<Vec<_>>()
                .windows(2)
                .all(|p| p[0] < p[1])
        );

        while let Some((first, _)) = map.pop_first() {
            assert_eq!(map.get(&first), None);
        }
        assert!(map.is_empty());
    }
}
