// Slice-like read-only logical row views (`RootRows`) and iterators
// (`RootRowsIter`) for the `rooted` module.

use std::fmt;
use std::ops::{Index, Range};

use super::{HandleSpan, RootedArena};

pub struct RootRows<'arena, T> {
    source: RowSource<'arena, T>, // Either a pre-validated span in a `RootedArena` or a borrowed `&[T]`.
}
enum RowSource<'arena, T> {
    Retained(&'arena RootedArena<T>, HandleSpan<T>), // Span already validated by `RootedArena::span`.
    Slice(&'arena [T]),
}
impl<T> Copy for RowSource<'_, T> {}
impl<T> Clone for RowSource<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for RootRows<'_, T> {}
impl<T> Clone for RootRows<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T: PartialEq> PartialEq for RootRows<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        if let (RowSource::Slice(left), RowSource::Slice(right)) = (self.source, other.source) {
            return left == right;
        }
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}
impl<T: Eq> Eq for RootRows<'_, T> {}
impl<'arena, T> RootRows<'arena, T> {
    pub(super) fn retained(arena: &'arena RootedArena<T>, span: HandleSpan<T>) -> Self {
        Self {
            source: RowSource::Retained(arena, span),
        }
    }

    /// Borrow temporary contiguous rows through the same read-only interface
    /// as retained logical rows, without copying either representation.
    pub fn from_slice(rows: &'arena [T]) -> Self {
        Self {
            source: RowSource::Slice(rows),
        }
    }

    #[inline]
    pub fn len(self) -> usize {
        match self.source {
            RowSource::Retained(_, span) => span.len(),
            RowSource::Slice(rows) => rows.len(),
        }
    }
    #[inline]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    #[inline]
    pub fn get(self, row_index: usize) -> Option<&'arena T> {
        // The view checked the complete span once. Its immutable arena borrow
        // keeps those slots live, even when another fork changes its own rows.
        match self.source {
            RowSource::Retained(arena, span) => (row_index < span.len())
                .then(|| arena.record_at_slot(span.start().arena_index() as usize - 1 + row_index)),
            RowSource::Slice(rows) => rows.get(row_index),
        }
    }
    #[track_caller]
    pub fn at(self, row_index: usize) -> &'arena T {
        self.get(row_index)
            .expect("declaration view position out of bounds")
    }
    pub fn first(self) -> Option<&'arena T> {
        self.get(0)
    }
    pub fn last(self) -> Option<&'arena T> {
        self.len()
            .checked_sub(1)
            .and_then(|row_index| self.get(row_index))
    }
    /// Borrow the final row and its preceding logical view without flattening.
    pub fn split_last(self) -> Option<(&'arena T, Self)> {
        let last = self.last()?;
        Some((last, self.slice(0..self.len() - 1)))
    }

    /// Borrow exactly N rows, returning none for any other cardinality.
    pub fn as_array<const N: usize>(self) -> Option<[&'arena T; N]> {
        (self.len() == N).then(|| std::array::from_fn(|row_index| self.at(row_index)))
    }

    /// Borrow a subrange in logical order; invalid bounds panic like a slice.
    pub fn slice(self, range: Range<usize>) -> Self {
        assert!(
            range.start <= range.end && range.end <= self.len(),
            "declaration view range out of bounds"
        );
        if range.is_empty() {
            return Self::default();
        }
        match self.source {
            RowSource::Retained(arena, span) => Self::retained(
                arena,
                HandleSpan::from_parts(
                    span.handle_at(range.start as u32),
                    (range.end - range.start) as u32,
                ),
            ),
            RowSource::Slice(rows) => Self::from_slice(&rows[range]),
        }
    }
    #[inline]
    pub fn iter(self) -> RootRowsIter<'arena, T> {
        RootRowsIter {
            rows: self,
            row_indexes: 0..self.len(),
        }
    }

    pub fn starts_with(self, prefix: Self) -> bool
    where
        T: PartialEq,
    {
        if let (RowSource::Slice(left), RowSource::Slice(right)) = (self.source, prefix.source) {
            return left.starts_with(right);
        }
        prefix.len() <= self.len()
            && self
                .iter()
                .zip(prefix.iter())
                .all(|(row, prefix_row)| row == prefix_row)
    }

    /// Compare two logical row views whose rows satisfy `Eq`, skipping shared
    /// association pages and shared record references via pointer identity.
    pub fn eq_shared(self, other: Self) -> bool
    where
        T: Eq,
    {
        self.len() == other.len() && self.starts_with_shared(other)
    }

    /// Check whether `self` starts with `prefix` for `Eq` rows, skipping shared
    /// association pages and shared record references via pointer identity.
    pub fn starts_with_shared(self, prefix: Self) -> bool
    where
        T: Eq,
    {
        let prefix_row_count = prefix.len();
        if prefix_row_count > self.len() {
            return false;
        }
        if prefix_row_count == 0 {
            return true;
        }
        if let (RowSource::Slice(left), RowSource::Slice(right)) = (self.source, prefix.source) {
            return std::ptr::eq(left.as_ptr(), right.as_ptr()) || left.starts_with(right);
        }
        if let (
            RowSource::Retained(left_arena, left_span),
            RowSource::Retained(right_arena, right_span),
        ) = (self.source, prefix.source)
        {
            let left_start_slot = left_span.start().arena_index() as usize - 1;
            let right_start_slot = right_span.start().arena_index() as usize - 1;
            if std::ptr::eq(left_arena, right_arena) && left_start_slot == right_start_slot {
                return true;
            }
            // When both spans start at the same slot and one arena's batches
            // cover the other's prefix, identical `Arc` association pages are
            // guaranteed to resolve to identical records and can be skipped whole.
            if left_start_slot == right_start_slot
                && (left_arena.batches_prefix_covers(right_arena)
                    || right_arena.batches_prefix_covers(left_arena))
            {
                let prefix_end_slot = left_start_slot + prefix_row_count;
                let mut current_slot = left_start_slot;
                while current_slot < prefix_end_slot {
                    let association_page_index = current_slot / super::ASSOCIATIONS_PER_PAGE;
                    let page_end_slot = ((association_page_index + 1)
                        * super::ASSOCIATIONS_PER_PAGE)
                        .min(prefix_end_slot);
                    if left_arena.shares_association_page(right_arena, association_page_index) {
                        current_slot = page_end_slot;
                        continue;
                    }
                    for row_slot in current_slot..page_end_slot {
                        let left_row = left_arena.record_at_slot(row_slot);
                        let right_row = right_arena.record_at_slot(row_slot);
                        if !std::ptr::eq(left_row, right_row) && left_row != right_row {
                            return false;
                        }
                    }
                    current_slot = page_end_slot;
                }
                return true;
            }
        }
        self.iter()
            .zip(prefix.iter())
            .all(|(row, prefix_row)| std::ptr::eq(row, prefix_row) || row == prefix_row)
    }

    pub fn to_vec(self) -> Vec<T>
    where
        T: Clone,
    {
        match self.source {
            RowSource::Slice(rows) => rows.to_vec(),
            RowSource::Retained(_, _) => self.iter().cloned().collect(),
        }
    }
}
impl<'arena, T> Default for RootRows<'arena, T> {
    fn default() -> Self {
        Self::from_slice(&[])
    }
}
impl<'arena, T> From<&'arena [T]> for RootRows<'arena, T> {
    fn from(rows: &'arena [T]) -> Self {
        Self::from_slice(rows)
    }
}
impl<'arena, T, const N: usize> From<&'arena [T; N]> for RootRows<'arena, T> {
    fn from(rows: &'arena [T; N]) -> Self {
        Self::from_slice(rows)
    }
}
impl<'arena, T> From<&'arena Vec<T>> for RootRows<'arena, T> {
    fn from(rows: &'arena Vec<T>) -> Self {
        Self::from_slice(rows)
    }
}
impl<T> Index<usize> for RootRows<'_, T> {
    type Output = T;
    fn index(&self, row_index: usize) -> &T {
        self.get(row_index)
            .expect("declaration view position out of bounds")
    }
}
pub struct RootRowsIter<'arena, T> {
    rows: RootRows<'arena, T>,
    row_indexes: Range<usize>, // Remaining 0-based logical offsets within `rows`.
}
impl<'arena, T> Iterator for RootRowsIter<'arena, T> {
    type Item = &'arena T;
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.rows.get(self.row_indexes.next()?)
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.row_indexes.size_hint()
    }
    #[inline]
    fn nth(&mut self, count: usize) -> Option<Self::Item> {
        self.rows.get(self.row_indexes.nth(count)?)
    }
}
impl<T> DoubleEndedIterator for RootRowsIter<'_, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.rows.get(self.row_indexes.next_back()?)
    }
    #[inline]
    fn nth_back(&mut self, count: usize) -> Option<Self::Item> {
        self.rows.get(self.row_indexes.nth_back(count)?)
    }
}
impl<T> ExactSizeIterator for RootRowsIter<'_, T> {}
impl<T> std::iter::FusedIterator for RootRowsIter<'_, T> {}
impl<'arena, T> IntoIterator for RootRows<'arena, T> {
    type Item = &'arena T;
    type IntoIter = RootRowsIter<'arena, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<'arena, T> IntoIterator for &RootRows<'arena, T> {
    type Item = &'arena T;
    type IntoIter = RootRowsIter<'arena, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<T: fmt::Debug> fmt::Debug for RootRows<'_, T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_list().entries(self.iter()).finish()
    }
}
