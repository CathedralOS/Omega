// Ordered sequence of retained records exposing `Vec`-like indexing over a
// `RootedArena<Option<T>>` paired with an `Arc<Vec<Row<T>>>` logical roster, so
// forks and appends never copy retained record payloads.

use std::fmt;
use std::ops::{Index, IndexMut};
use std::sync::Arc;

use crate::{Arena, Handle, RootedArena};

type Row<T> = Handle<Option<T>>;

pub struct RetainedRows<T> {
    records: RootedArena<Option<T>>, // Owns shared record batches; every handle in `order` resolves to `Some(value)`.
    order: Arc<Vec<Row<T>>>, // Logical sequence of live handles; shared across forks until mutated.
}

impl<T> Default for RetainedRows<T> {
    fn default() -> Self {
        Self {
            records: RootedArena::default(),
            order: Arc::new(Vec::new()),
        }
    }
}

impl<T> Clone for RetainedRows<T> {
    fn clone(&self) -> Self {
        Self {
            records: self.records.clone(),
            order: Arc::clone(&self.order),
        }
    }
}

impl<T> RetainedRows<T> {
    #[inline]
    pub fn len(&self) -> usize {
        self.order.len()
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }
    #[inline]
    fn row(&self, handle: Row<T>) -> &T {
        self.records
            .get(handle)
            .as_ref()
            .expect("retained row roster names an empty record")
    }
    #[inline]
    pub fn get(&self, roster_index: usize) -> Option<&T> {
        self.order.get(roster_index).map(|handle| self.row(*handle))
    }
    #[inline]
    pub fn first(&self) -> Option<&T> {
        self.get(0)
    }
    #[inline]
    pub fn last(&self) -> Option<&T> {
        self.order.last().map(|handle| self.row(*handle))
    }
    #[inline]
    pub fn iter(&self) -> RetainedRowsIter<'_, T> {
        RetainedRowsIter {
            owner: self,
            row_handles: self.order.iter(),
        }
    }
    pub fn push(&mut self, value: T) {
        let row = self.records.insert(Some(value));
        Arc::make_mut(&mut self.order).push(row);
    }
    pub fn insert(&mut self, roster_index: usize, value: T) {
        assert!(
            roster_index <= self.len(),
            "retained row insertion is out of range"
        );
        let row = self.records.insert(Some(value));
        Arc::make_mut(&mut self.order).insert(roster_index, row);
    }
    #[inline]
    pub fn partition_point(&self, mut predicate: impl FnMut(&T) -> bool) -> usize {
        let slice = self.order.as_slice();
        let Some(&first) = slice.first() else {
            return 0;
        };
        if !predicate(self.row(first)) {
            return 0;
        }
        let last_index = slice.len() - 1;
        if last_index == 0 {
            return 1;
        }
        if predicate(self.row(slice[last_index])) {
            return slice.len();
        }
        if last_index == 1 || predicate(self.row(slice[last_index - 1])) {
            return last_index;
        }
        1 + slice[1..last_index].partition_point(|handle| predicate(self.row(*handle)))
    }
    #[inline]
    pub fn binary_search_by_key<K: Ord>(
        &self,
        key: &K,
        mut read: impl FnMut(&T) -> K,
    ) -> Result<usize, usize> {
        let slice = self.order.as_slice();
        let Some(&first) = slice.first() else {
            return Err(0);
        };
        match read(self.row(first)).cmp(key) {
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Greater => return Err(0),
            std::cmp::Ordering::Less => {}
        }
        let last_index = slice.len() - 1;
        if last_index == 0 {
            return Err(1);
        }
        match read(self.row(slice[last_index])).cmp(key) {
            std::cmp::Ordering::Equal => Ok(last_index),
            std::cmp::Ordering::Less => Err(slice.len()),
            std::cmp::Ordering::Greater => {
                if last_index == 1 {
                    return Err(1);
                }
                match slice[1..last_index]
                    .binary_search_by_key(key, |handle| read(self.row(*handle)))
                {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
    #[inline]
    pub fn contains(&self, value: &T) -> bool
    where
        T: PartialEq,
    {
        self.iter().any(|row| row == value)
    }
    #[inline]
    pub fn starts_with(&self, prefix: &Self) -> bool
    where
        T: PartialEq,
    {
        self.len() >= prefix.len()
            && self
                .iter()
                .zip(prefix.iter())
                .all(|(left, right)| left == right)
    }

    /// Compare two retained row tables whose rows satisfy `Eq`, skipping shared
    /// backing batches and identical record references via pointer identity.
    #[inline]
    pub fn eq_shared(&self, other: &Self) -> bool
    where
        T: Eq,
    {
        self.len() == other.len() && self.starts_with_shared(other)
    }

    /// Check whether `self` starts with `prefix` for `Eq` rows, skipping shared
    /// backing batches and identical record references via pointer identity.
    #[inline]
    pub fn starts_with_shared(&self, prefix: &Self) -> bool
    where
        T: Eq,
    {
        if prefix.is_empty() {
            return true;
        }
        if self.len() < prefix.len() {
            return false;
        }
        if Arc::ptr_eq(&self.order, &prefix.order) && self.records.eq_shared(&prefix.records) {
            return true;
        }
        self.order
            .iter()
            .zip(prefix.order.iter())
            .all(|(left, right)| {
                let left_row = self.row(*left);
                let right_row = prefix.row(*right);
                std::ptr::eq(left_row, right_row) || left_row == right_row
            })
    }
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        let Some(first_removed) = self
            .order
            .iter()
            .position(|handle| !keep(self.row(*handle)))
        else {
            return;
        };
        // Keep the owner unchanged if a predicate unwinds. Only after every
        // decision do we update the roster and retire its removed records.
        let mut removed = vec![self.order[first_removed]];
        let mut kept_tail = Vec::new();
        for &handle in &self.order[first_removed + 1..] {
            if keep(self.row(handle)) {
                kept_tail.push(handle);
            } else {
                removed.push(handle);
            }
        }
        if let Some(order) = Arc::get_mut(&mut self.order) {
            order.truncate(first_removed);
            order.extend_from_slice(&kept_tail);
        } else {
            let mut order = Vec::with_capacity(first_removed + kept_tail.len());
            order.extend_from_slice(&self.order[..first_removed]);
            order.extend_from_slice(&kept_tail);
            self.order = Arc::new(order);
        }
        for handle in removed {
            assert!(self.records.free(handle));
        }
    }

    pub fn truncate(&mut self, length: usize) {
        if length == 0 {
            if !self.is_empty() {
                self.clear();
            }
            return;
        }
        if self.len() <= length {
            return;
        }
        let order = Arc::make_mut(&mut self.order);
        for handle in order.drain(length..) {
            assert!(self.records.free(handle));
        }
    }
    pub fn clear(&mut self) {
        if !self.is_empty() {
            *self = Self::default();
        }
    }
    pub fn resize_with(&mut self, length: usize, mut create: impl FnMut() -> T) {
        if length <= self.len() {
            self.truncate(length);
            return;
        }
        let additional = length - self.len();
        let order = Arc::make_mut(&mut self.order);
        order.reserve(additional);
        for _ in 0..additional {
            order.push(self.records.insert(Some(create())));
        }
    }
}

impl<T: Clone> RetainedRows<T> {
    pub fn get_mut(&mut self, roster_index: usize) -> Option<&mut T> {
        let handle = *self.order.get(roster_index)?;
        Some(
            self.records
                .get_mut(handle)
                .as_mut()
                .expect("retained row roster names an empty record"),
        )
    }
    pub fn resize(&mut self, length: usize, value: T) {
        self.resize_with(length, || value.clone());
    }
}

impl<T> Index<usize> for RetainedRows<T> {
    type Output = T;
    #[inline]
    fn index(&self, roster_index: usize) -> &T {
        self.get(roster_index)
            .expect("retained row index is out of range")
    }
}
impl<T: Clone> IndexMut<usize> for RetainedRows<T> {
    fn index_mut(&mut self, roster_index: usize) -> &mut T {
        self.get_mut(roster_index)
            .expect("retained row index is out of range")
    }
}
impl<T> Extend<T> for RetainedRows<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, values: I) {
        let mut iterator = values.into_iter();
        let Some(first) = iterator.next() else {
            return;
        };
        let order = Arc::make_mut(&mut self.order);
        order.reserve(1 + iterator.size_hint().0);
        order.push(self.records.insert(Some(first)));
        for value in iterator {
            order.push(self.records.insert(Some(value)));
        }
    }
}
impl<T> From<Vec<T>> for RetainedRows<T> {
    fn from(values: Vec<T>) -> Self {
        values.into_iter().collect()
    }
}
impl<T> FromIterator<T> for RetainedRows<T> {
    fn from_iter<I: IntoIterator<Item = T>>(values: I) -> Self {
        let values = values.into_iter().map(Some).collect::<Vec<_>>();
        let length = values.len();
        if length == 0 {
            return Self::default();
        }
        let records = Arena::from_storage(None, values, None, 1, true)
            .expect("retained row count exceeds slot identity")
            .into();
        let order = (0..length)
            .map(|roster_index| {
                Row::from_parts(
                    u32::try_from(roster_index + 1)
                        .expect("retained row count exceeds slot identity"),
                    1,
                )
            })
            .collect();
        Self {
            records,
            order: Arc::new(order),
        }
    }
}
impl<T: fmt::Debug> fmt::Debug for RetainedRows<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_list().entries(self.iter()).finish()
    }
}
impl<T: PartialEq> PartialEq for RetainedRows<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}
impl<T: Eq> Eq for RetainedRows<T> {}

pub struct RetainedRowsIter<'a, T> {
    owner: &'a RetainedRows<T>,
    row_handles: std::slice::Iter<'a, Row<T>>, // Slice cursor over `owner.order`.
}
impl<'a, T> Iterator for RetainedRowsIter<'a, T> {
    type Item = &'a T;
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.row_handles
            .next()
            .map(|handle| self.owner.row(*handle))
    }
    #[inline]
    fn nth(&mut self, skip_count: usize) -> Option<Self::Item> {
        self.row_handles
            .nth(skip_count)
            .map(|handle| self.owner.row(*handle))
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.row_handles.size_hint()
    }
}
impl<T> DoubleEndedIterator for RetainedRowsIter<'_, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.row_handles
            .next_back()
            .map(|handle| self.owner.row(*handle))
    }
    #[inline]
    fn nth_back(&mut self, skip_count: usize) -> Option<Self::Item> {
        self.row_handles
            .nth_back(skip_count)
            .map(|handle| self.owner.row(*handle))
    }
}
impl<T> ExactSizeIterator for RetainedRowsIter<'_, T> {
    #[inline]
    fn len(&self) -> usize {
        self.row_handles.len()
    }
}
impl<T> std::iter::FusedIterator for RetainedRowsIter<'_, T> {}
impl<'a, T> IntoIterator for &'a RetainedRows<T> {
    type Item = &'a T;
    type IntoIter = RetainedRowsIter<'a, T>;
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T: record_storage::Record> record_storage::Record for RetainedRows<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        // This is the previous Vec<T> encoding, not the internal optional rows
        // or logical handles. Neither is another semantic authority on ingress.
        output.record(|output| {
            output.sequence(self.len())?;
            for value in self {
                value.write(output)?;
            }
            Ok(())
        })
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            // Decode straight into the adopted batch. Charging Option<T> here
            // covers its real allocation without a transient old Vec<T>.
            let length = input.sequence::<Option<T>>()?;
            if length > u32::MAX as usize {
                return Err(input.error("retained row count exceeds slot identity"));
            }
            std::alloc::Layout::array::<Option<T>>(length)
                .map_err(|_| input.error("retained row payload layout overflow"))?;
            std::alloc::Layout::array::<Row<T>>(length)
                .map_err(|_| input.error("retained row roster layout overflow"))?;
            let metadata = RootedArena::<Option<T>>::decoded_record_metadata_bytes(length)
                .and_then(|bytes| {
                    length
                        .checked_mul(std::mem::size_of::<Row<T>>())
                        .and_then(|roster| bytes.checked_add(roster))
                })
                .and_then(|bytes| {
                    record_storage::shared_allocation_bytes(
                        std::alloc::Layout::new::<Vec<Row<T>>>(),
                    )
                    .and_then(|roster| bytes.checked_add(roster))
                })
                .ok_or_else(|| input.error("retained row metadata allocation overflow"))?;
            input.allocate(metadata)?;
            let mut values = Vec::with_capacity(length);
            for _ in 0..length {
                values.push(Some(T::read(input)?));
            }
            let records = Arena::from_storage(None, values, None, 1, true)
                .map_err(|reason| input.error(reason))?
                .into();
            let order = (0..length)
                .map(|roster_index| Row::from_parts((roster_index + 1) as u32, 1))
                .collect();
            Ok(Self {
                records,
                order: Arc::new(order),
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Tracked {
        value: String,
        copies: Arc<AtomicUsize>,
    }
    impl Clone for Tracked {
        fn clone(&self) -> Self {
            self.copies.fetch_add(1, Ordering::Relaxed);
            Self {
                value: self.value.clone(),
                copies: Arc::clone(&self.copies),
            }
        }
    }

    #[test]
    fn fork_append_and_sorted_insertion_keep_retained_records() {
        let copies = Arc::new(AtomicUsize::new(0));
        let make = |value: String| Tracked {
            value,
            copies: Arc::clone(&copies),
        };
        let mut rows: RetainedRows<_> = (0..260).map(|value| make(value.to_string())).collect();
        let predecessor = rows.clone();
        rows.push(make("tail".into()));
        rows.insert(1, make("inserted".into()));
        assert_eq!(copies.load(Ordering::Relaxed), 0);
        assert!(std::ptr::eq(&predecessor[0], &rows[0]));
        assert!(std::ptr::eq(&predecessor[1], &rows[2]));

        rows[0].value.push_str(" changed");
        assert_eq!(copies.load(Ordering::Relaxed), 1);
        assert_eq!(predecessor[0].value, "0");
        assert_eq!(rows[0].value, "0 changed");
        assert!(std::ptr::eq(&predecessor[1], &rows[2]));

        let mut visits = 0;
        rows.retain(|row| {
            visits += 1;
            row.value != "inserted"
        });
        assert_eq!(visits, 262);
        assert_eq!(copies.load(Ordering::Relaxed), 1);
        assert!(std::ptr::eq(&predecessor[1], &rows[1]));
        assert_eq!(rows.last().unwrap().value, "tail");
    }

    #[test]
    fn a_panicking_retention_predicate_keeps_the_original_roster() {
        let mut rows = RetainedRows::from(vec![
            "first".to_owned(),
            "second".to_owned(),
            "third".to_owned(),
        ]);
        let retained = rows.clone();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            rows.retain(|row| {
                assert_ne!(row, "third", "predicate stopped");
                row != "first"
            });
        }));
        assert!(result.is_err());
        assert_eq!(rows, retained);
        assert!(std::ptr::eq(&rows[0], &retained[0]));
    }

    #[test]
    fn retaining_every_row_leaves_the_roster_shared() {
        let mut rows = RetainedRows::from(vec!["first".to_owned(), "second".to_owned()]);
        let roster = Arc::clone(&rows.order);
        let mut visits = 0;
        rows.retain(|_| {
            visits += 1;
            true
        });
        assert_eq!(visits, 2);
        assert!(Arc::ptr_eq(&rows.order, &roster));
    }

    #[test]
    fn legacy_vector_bytes_and_decoded_allocation_limits_are_preserved() {
        let values = vec!["first".to_owned(), "second".to_owned()];
        let rows = RetainedRows::from(values.clone());
        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&values, limits).unwrap();
        assert_eq!(record_storage::encode(&rows, limits).unwrap(), bytes);
        let decoded: RetainedRows<String> = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(decoded, rows);

        let tight = record_storage::RecordLimits {
            allocation: 128,
            ..limits
        };
        assert!(record_storage::decode::<Vec<String>>(&bytes, tight).is_ok());
        let error = record_storage::decode::<RetainedRows<String>>(&bytes, tight).unwrap_err();
        assert!(error.to_string().contains("allocation limit"), "{error}");
    }

    #[test]
    #[should_panic(expected = "unresolved handle")]
    fn a_stale_logical_roster_cannot_read_a_reused_row() {
        let mut rows = RetainedRows::from(vec!["old".to_owned()]);
        let predecessor = rows.clone();
        let stale = rows.order[0];
        rows.clear();
        rows.push("new".into());
        assert_eq!(predecessor[0], "old");
        // Give this owner an explicitly retired/reused slot, rather than
        // relying on a fresh owner's coincidentally equal slot number.
        let retired = rows.order[0];
        rows.retain(|_| false);
        rows.push("replacement".into());
        assert_eq!(rows.order[0].arena_index(), retired.arena_index());
        assert_ne!(rows.order[0].generation(), retired.generation());
        assert!(predecessor.records.is_valid(stale));
        Arc::make_mut(&mut rows.order)[0] = retired;
        let _ = &rows[0];
    }

    #[test]
    fn eq_shared_and_starts_with_shared_skip_shared_records() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        #[derive(Clone, Debug)]
        struct Counted {
            value: u32,
            comparisons: Arc<AtomicUsize>,
        }
        impl PartialEq for Counted {
            fn eq(&self, other: &Self) -> bool {
                self.comparisons.fetch_add(1, Ordering::Relaxed);
                self.value == other.value
            }
        }
        impl Eq for Counted {}

        let comparisons = Arc::new(AtomicUsize::new(0));
        let base = RetainedRows::from(
            (0..150u32)
                .map(|value| Counted {
                    value,
                    comparisons: Arc::clone(&comparisons),
                })
                .collect::<Vec<_>>(),
        );
        let mut extended = base.clone();
        assert!(extended.eq_shared(&base));
        assert_eq!(comparisons.load(Ordering::Relaxed), 0);

        extended.push(Counted {
            value: 150,
            comparisons: Arc::clone(&comparisons),
        });
        assert!(extended.starts_with_shared(&base));
        assert_eq!(
            comparisons.load(Ordering::Relaxed),
            0,
            "shared records in extended prefix must not call PartialEq"
        );

        extended[42].value = 999;
        assert!(!extended.starts_with_shared(&base));
        assert!(!extended.eq_shared(&base));
    }

    #[test]
    fn truncate_resize_and_extend_keep_predecessor_intact() {
        let mut rows = RetainedRows::from(vec![1u32, 2, 3, 4, 5]);
        let snapshot = rows.clone();
        rows.truncate(2);
        assert_eq!(rows.iter().copied().collect::<Vec<_>>(), vec![1, 2]);
        assert_eq!(
            snapshot.iter().copied().collect::<Vec<_>>(),
            vec![1, 2, 3, 4, 5]
        );
        rows.extend([10, 20, 30]);
        assert_eq!(
            rows.iter().copied().collect::<Vec<_>>(),
            vec![1, 2, 10, 20, 30]
        );
        let mut next_value = 100u32;
        rows.resize_with(7, || {
            let value = next_value;
            next_value += 1;
            value
        });
        assert_eq!(
            rows.iter().copied().collect::<Vec<_>>(),
            vec![1, 2, 10, 20, 30, 100, 101]
        );
        rows.truncate(0);
        assert!(rows.is_empty());
        assert_eq!(snapshot.len(), 5);
    }

    #[test]
    fn unique_retain_reuses_roster_arc_and_empty_fast_paths_avoid_work() {
        let mut rows = RetainedRows::from(vec![10u32, 20, 30, 40, 50]);
        let initial_pointer = Arc::as_ptr(&rows.order);

        // Unique tail-drop truncates existing Arc<Vec> in place.
        rows.retain(|&value| value <= 30);
        assert_eq!(Arc::as_ptr(&rows.order), initial_pointer);
        assert_eq!(rows.iter().copied().collect::<Vec<_>>(), vec![10, 20, 30]);

        // Unique middle-drop compacts existing Arc<Vec> in place.
        rows.retain(|&value| value != 20);
        assert_eq!(Arc::as_ptr(&rows.order), initial_pointer);
        assert_eq!(rows.iter().copied().collect::<Vec<_>>(), vec![10, 30]);

        // Shared fork allocates exact-sized replacement roster without touching predecessor.
        let fork = rows.clone();
        rows.retain(|&value| value == 10);
        assert_ne!(Arc::as_ptr(&rows.order), Arc::as_ptr(&fork.order));
        assert_eq!(rows.iter().copied().collect::<Vec<_>>(), vec![10]);
        assert_eq!(fork.iter().copied().collect::<Vec<_>>(), vec![10, 30]);

        // Empty prefix fast path & clear-on-empty no-op.
        let mut empty = RetainedRows::<u32>::default();
        let empty_pointer = Arc::as_ptr(&empty.order);
        assert!(fork.starts_with_shared(&empty));
        empty.clear();
        assert_eq!(Arc::as_ptr(&empty.order), empty_pointer);

        // O(1) DoubleEndedIterator::nth_back & ExactSizeIterator::len + empty FromIterator.
        let from_empty: RetainedRows<u32> = std::iter::empty().collect();
        assert!(from_empty.is_empty());
        let retained_rows = RetainedRows::from(vec![10u32, 20, 30, 40, 50]);
        let mut iterator = retained_rows.iter();
        assert_eq!(iterator.len(), 5);
        assert_eq!(iterator.nth_back(1), Some(&40));
        assert_eq!(iterator.len(), 3);
        assert_eq!(iterator.nth(1), Some(&20));
        assert_eq!(iterator.len(), 1);
        assert_eq!(iterator.next_back(), Some(&30));
        assert_eq!(iterator.next(), None);
    }
}
