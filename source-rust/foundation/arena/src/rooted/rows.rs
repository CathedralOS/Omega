//! Slice-like logical row views and iterators over a `RootedArena`.

use std::fmt;
use std::ops::{Index, Range};

use super::{HandleSpan, RootedArena};

pub struct RootRows<'arena, T> {
    source: RowSource<'arena, T>,
}
enum RowSource<'arena, T> {
    Retained(&'arena RootedArena<T>, HandleSpan<T>),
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
        self.iter().eq(other.iter())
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
    pub fn get(self, position: usize) -> Option<&'arena T> {
        // The view checked the complete span once. Its immutable arena borrow
        // keeps those slots live, even when another fork changes its own rows.
        match self.source {
            RowSource::Retained(arena, span) => (position < span.len())
                .then(|| arena.record_at_slot(span.start().arena_index() as usize - 1 + position)),
            RowSource::Slice(rows) => rows.get(position),
        }
    }
    #[track_caller]
    pub fn at(self, position: usize) -> &'arena T {
        self.get(position)
            .expect("declaration view position out of bounds")
    }
    pub fn first(self) -> Option<&'arena T> {
        self.get(0)
    }
    pub fn last(self) -> Option<&'arena T> {
        self.len()
            .checked_sub(1)
            .and_then(|position| self.get(position))
    }
    /// Borrow the final row and its preceding logical view without flattening.
    pub fn split_last(self) -> Option<(&'arena T, Self)> {
        let last = self.last()?;
        Some((last, self.slice(0..self.len() - 1)))
    }

    /// Borrow exactly N rows, returning none for any other cardinality.
    pub fn as_array<const N: usize>(self) -> Option<[&'arena T; N]> {
        (self.len() == N).then(|| std::array::from_fn(|position| self.at(position)))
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
            positions: 0..self.len(),
        }
    }

    pub fn starts_with(self, prefix: Self) -> bool
    where
        T: PartialEq,
    {
        prefix.len() <= self.len()
            && self
                .iter()
                .zip(prefix.iter())
                .all(|(row, prefix)| row == prefix)
    }

    pub fn to_vec(self) -> Vec<T>
    where
        T: Clone,
    {
        self.iter().cloned().collect()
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
    fn index(&self, position: usize) -> &T {
        self.get(position)
            .expect("declaration view position out of bounds")
    }
}
pub struct RootRowsIter<'arena, T> {
    rows: RootRows<'arena, T>,
    positions: Range<usize>,
}
impl<'arena, T> Iterator for RootRowsIter<'arena, T> {
    type Item = &'arena T;
    fn next(&mut self) -> Option<Self::Item> {
        self.rows.get(self.positions.next()?)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.positions.size_hint()
    }
}
impl<T> DoubleEndedIterator for RootRowsIter<'_, T> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.rows.get(self.positions.next_back()?)
    }
}
impl<T> ExactSizeIterator for RootRowsIter<'_, T> {}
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
