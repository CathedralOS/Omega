// Typed slot-and-generation handles, contiguous handle spans, and span iterators
// for the `arena` module.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

pub struct Handle<T> {
    arena_index: u32, // 1-based slot coordinate; 0 is the absence sentinel.
    generation: u32,  // Nonzero for live rows; 0 only on `Handle::invalid()`.
    marker: PhantomData<fn() -> T>, // Function-pointer phantom so `Handle<T>` is `Copy`/`Send`/`Sync` for any `T`.
}

impl<T> Handle<T> {
    #[inline]
    pub const fn invalid() -> Self {
        Self {
            arena_index: 0,
            generation: 0,
            marker: PhantomData,
        }
    }

    #[inline]
    pub const fn from_arena_index(arena_index: u32) -> Self {
        Self {
            arena_index,
            generation: 1,
            marker: PhantomData,
        }
    }

    #[inline]
    pub const fn from_parts(arena_index: u32, generation: u32) -> Self {
        Self {
            arena_index,
            generation,
            marker: PhantomData,
        }
    }

    #[inline]
    pub const fn arena_index(self) -> u32 {
        self.arena_index
    }

    #[inline]
    pub const fn generation(self) -> u32 {
        self.generation
    }

    #[inline]
    pub const fn is_valid(self) -> bool {
        self.arena_index != 0
    }

    // Pack both 32-bit coordinates into one word so equality and hashing touch a single u64.
    #[inline]
    const fn packed(self) -> u64 {
        (self.generation as u64) << 32 | (self.arena_index as u64)
    }
}

impl<T> Clone for Handle<T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Handle<T> {}

impl<T> Default for Handle<T> {
    #[inline]
    fn default() -> Self {
        Self::invalid()
    }
}

impl<T> PartialEq for Handle<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.packed() == other.packed()
    }
}

impl<T> Eq for Handle<T> {}

impl<T> Hash for Handle<T> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.packed());
    }
}

impl<T> fmt::Debug for Handle<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Handle")
            .field("arena_index", &self.arena_index)
            .field("generation", &self.generation)
            .finish()
    }
}

impl<T: 'static> record_storage::Record for Handle<T> {
    #[inline]
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.write_var_u32(self.arena_index)?;
        output.write_var_u32(self.generation)
    }
    #[inline]
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena_index = input.read_var_u32()?;
        let generation = input.read_var_u32()?;
        // Remap nonzero generations through the reader context; leave handle zero untouched.
        let generation = if arena_index == 0 {
            generation
        } else {
            input.generation::<T>(generation)?
        };
        Ok(Self::from_parts(arena_index, generation))
    }
}

// The infallible lookups (`get`, `get_mut`, `span_or_empty`, `span_mut_or_empty`)
// keep handle zero and the empty span as the deliberate names of absence, which
// answer with the arena's shared default or with no rows. Any other handle that
// does not resolve is stale (its slot was retired or rewound, or its page was
// dropped) or was minted for a different arena generation. Answering it with the
// default would let a consumer read a dangling reference as a missing
// declaration, and a write would change the default every absent lookup shares,
// so these lookups refuse it as a broken invariant. A consumer that can meet such
// a handle legitimately validates it first with `try_get`, `span` or `is_valid`.
// Generation checks still cannot tell apart two arenas minted with the same
// generation; that ownership stays with the arena's owning context.
#[cold]
#[inline(never)]
#[track_caller]
pub(crate) fn refuse_unresolved(operation: &str, arena_index: u32, generation: u32) -> ! {
    panic!(
        "arena {operation} received an unresolved handle (arena index {arena_index}, \
         generation {generation}): a stale or foreign handle is not the zero sentinel"
    )
}

#[cold]
#[inline(never)]
#[track_caller]
pub(crate) fn refuse_unresolved_span<T>(operation: &str, span: HandleSpan<T>) -> ! {
    panic!(
        "arena {operation} received an unresolved span (arena index {}, generation {}, \
         count {}): a stale or foreign span is not the empty span",
        span.start().arena_index(),
        span.start().generation(),
        span.count()
    )
}

pub struct HandleSpan<T> {
    start: Handle<T>, // First handle in the contiguous range, or `Handle::invalid()` when empty.
    count: u32,       // Number of consecutive rows in the same generation starting at `start`.
    marker: PhantomData<fn() -> T>, // Function-pointer phantom so `HandleSpan<T>` is `Copy` for any `T`.
}

impl<T> HandleSpan<T> {
    #[inline]
    pub const fn empty() -> Self {
        Self {
            start: Handle::invalid(),
            count: 0,
            marker: PhantomData,
        }
    }

    #[inline]
    pub const fn from_parts(start: Handle<T>, count: u32) -> Self {
        Self {
            start,
            count,
            marker: PhantomData,
        }
    }

    #[inline]
    pub const fn from_parts_or_empty(start: Handle<T>, count: u32) -> Self {
        if count == 0 {
            Self::empty()
        } else {
            Self::from_parts(start, count)
        }
    }

    #[inline]
    pub const fn start(self) -> Handle<T> {
        self.start
    }

    #[inline]
    pub const fn count(self) -> u32 {
        self.count
    }

    #[inline]
    pub const fn len(self) -> usize {
        self.count as usize
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.count == 0
    }

    /// Returns the handle at a zero-based offset within this span.
    ///
    /// # Panics
    /// Panics if the offset is outside the span or the index overflows.
    #[inline]
    pub fn handle_at(self, row_offset: u32) -> Handle<T> {
        assert!(
            row_offset < self.count,
            "handle span offset {row_offset} out of bounds for {} rows",
            self.count
        );
        Handle::from_parts(
            self.start
                .arena_index()
                .checked_add(row_offset)
                .expect("handle span index overflow"),
            self.start.generation(),
        )
    }

    /// Drops the first `row_offset` rows. Dropping the entire span returns an empty span.
    #[inline]
    pub fn suffix(self, row_offset: u32) -> Self {
        let remaining = self
            .count
            .checked_sub(row_offset)
            .expect("span suffix starts past the end");
        if remaining == 0 {
            Self::empty()
        } else {
            Self::from_parts(self.handle_at(row_offset), remaining)
        }
    }

    #[inline]
    pub fn handles(self) -> SpanHandles<T> {
        SpanHandles {
            span: self,
            next_row_offset: 0,
            end_row_offset: self.count,
        }
    }

    /// Appends the next handle in the same generation, preserving a contiguous span.
    #[inline]
    pub fn push_contiguous(&mut self, handle: Handle<T>) {
        self.extend_contiguous(Self::from_parts(handle, 1));
    }

    /// Appends adjacent coordinates without iterating or copying the referenced rows.
    /// Empty spans are ignored. Nonempty spans must share a generation and touch.
    #[inline]
    pub fn extend_contiguous(&mut self, span: Self) {
        if span.is_empty() {
            return;
        }
        if self.is_empty() {
            *self = span;
            return;
        }
        let expected_index = self
            .start
            .arena_index()
            .checked_add(self.count)
            .expect("handle span index overflow");
        assert_eq!(
            span.start.arena_index(),
            expected_index,
            "handle span push must be contiguous"
        );
        assert_eq!(
            span.start.generation(),
            self.start.generation(),
            "handle span push must keep one generation"
        );
        self.count = self
            .count
            .checked_add(span.count)
            .expect("handle span count overflow");
    }
}

#[derive(Debug)]
pub struct SpanHandles<T> {
    span: HandleSpan<T>,
    next_row_offset: u32, // Inclusive front cursor within `0..=span.count()`.
    end_row_offset: u32,  // Exclusive back cursor within `next_row_offset..=span.count()`.
}

impl<T> SpanHandles<T> {
    #[inline]
    pub const fn empty() -> Self {
        Self {
            span: HandleSpan::empty(),
            next_row_offset: 0,
            end_row_offset: 0,
        }
    }

    #[inline]
    fn remaining(&self) -> u32 {
        self.end_row_offset - self.next_row_offset
    }
}

impl<T> Clone for SpanHandles<T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for SpanHandles<T> {}

impl<T> Iterator for SpanHandles<T> {
    type Item = Handle<T>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.next_row_offset >= self.end_row_offset {
            return None;
        }

        let handle = Handle::from_parts(
            self.span
                .start
                .arena_index()
                .checked_add(self.next_row_offset)
                .expect("handle span index overflow"),
            self.span.start.generation(),
        );
        self.next_row_offset += 1;

        Some(handle)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.remaining() as usize;
        (remaining, Some(remaining))
    }

    #[inline]
    fn nth(&mut self, skip_count: usize) -> Option<Self::Item> {
        match u32::try_from(skip_count) {
            Ok(skip) if skip < self.remaining() => {
                self.next_row_offset += skip;
                self.next()
            }
            _ => {
                self.next_row_offset = self.end_row_offset;
                None
            }
        }
    }
}

impl<T> DoubleEndedIterator for SpanHandles<T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.next_row_offset >= self.end_row_offset {
            return None;
        }
        self.end_row_offset -= 1;
        Some(Handle::from_parts(
            self.span
                .start
                .arena_index()
                .checked_add(self.end_row_offset)
                .expect("handle span index overflow"),
            self.span.start.generation(),
        ))
    }

    #[inline]
    fn nth_back(&mut self, skip_count: usize) -> Option<Self::Item> {
        match u32::try_from(skip_count) {
            Ok(skip) if skip < self.remaining() => {
                self.end_row_offset -= skip;
                self.next_back()
            }
            _ => {
                self.end_row_offset = self.next_row_offset;
                None
            }
        }
    }
}

impl<T> ExactSizeIterator for SpanHandles<T> {
    #[inline]
    fn len(&self) -> usize {
        self.remaining() as usize
    }
}

impl<T> std::iter::FusedIterator for SpanHandles<T> {}

impl<T> Clone for HandleSpan<T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for HandleSpan<T> {}

impl<T> Default for HandleSpan<T> {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> PartialEq for HandleSpan<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.start == other.start && self.count == other.count
    }
}

impl<T> Eq for HandleSpan<T> {}

impl<T> std::hash::Hash for HandleSpan<T> {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.start.hash(state);
        self.count.hash(state);
    }
}

impl<T> fmt::Debug for HandleSpan<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("HandleSpan")
            .field("start", &self.start)
            .field("count", &self.count)
            .finish()
    }
}

impl<T: 'static> record_storage::Record for HandleSpan<T> {
    #[inline]
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.start.write(output)?;
        output.write_var_u32(self.count)
    }
    #[inline]
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let start = Handle::read(input)?;
        let count = input.read_var_u32()?;
        if count != 0 && (!start.is_valid() || start.arena_index().checked_add(count - 1).is_none())
        {
            return Err(input.error("arena span has an invalid start or overflowing range"));
        }
        Ok(Self::from_parts(start, count))
    }
}
