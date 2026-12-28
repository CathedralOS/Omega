// Narrow Rayon-compatible indexed parallel iterator traits and combinators driven over `worker_budget::execute_indexed`.

use crate::{dispatch, execute_indexed};
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::ops::Range;

/// Disjoint per-index slot storage allowing lock-free parallel writes or moves
/// where each range belongs to exactly one worker.
struct SlotVec<T> {
    slots: Vec<UnsafeCell<Option<T>>>,
}

// SAFETY: Every index `0..slots.len()` is accessed by strictly one worker at a time
// (guaranteed by unique index claiming) and synchronized before consumption.
unsafe impl<T: Send> Sync for SlotVec<T> {}

impl<T: Send> SlotVec<T> {
    fn from_vec(items: Vec<T>) -> Self {
        let slots = items
            .into_iter()
            .map(|value| UnsafeCell::new(Some(value)))
            .collect();
        Self { slots }
    }

    #[inline]
    unsafe fn take(&self, index: usize) -> T {
        // SAFETY: Caller guarantees unique ownership of `index` and initialized entry.
        unsafe { (*self.slots[index].get()).take().expect("slot initialized") }
    }
}

// The public driver can be implemented outside this crate. Never use its
// indexes to justify shared mutable writes. Each initializer owns a buffer
// and publishes one contiguous run when its state drops.
fn collect_ranges<I, Part>(iter: I, transform: impl Fn(I::Item) -> Part + Sync) -> Vec<Part::Item>
where
    I: IndexedParallelIterator,
    Part: IntoIterator<Item: Send>,
{
    let len = iter.len();
    if len == 0 {
        return Vec::new();
    }
    type Run<T> = (Range<usize>, Vec<T>);
    struct Buffer<'a, T> {
        sender: &'a std::sync::mpsc::Sender<Run<T>>,
        run: Run<T>,
    }
    impl<T> Drop for Buffer<'_, T> {
        fn drop(&mut self) {
            if !self.run.0.is_empty() {
                self.sender
                    .send(std::mem::take(&mut self.run))
                    .expect("collector alive");
            }
        }
    }
    let (sender, receiver) = std::sync::mpsc::channel();
    let capacity = len.div_ceil(crate::current_workers());
    iter.drive_with_init(
        || Buffer {
            sender: &sender,
            run: (0..0, Vec::with_capacity(capacity)),
        },
        |buffer, index, item| {
            if index != buffer.run.0.end {
                if !buffer.run.0.is_empty() {
                    // External drivers can deliver several runs per state.
                    sender
                        .send(std::mem::take(&mut buffer.run))
                        .expect("collector alive");
                }
                buffer.run.0 = index..index;
            }
            buffer.run.0.end += 1;
            buffer.run.1.extend(transform(item));
        },
    );
    drop(sender);
    let mut runs: Vec<_> = receiver.into_iter().collect();
    runs.sort_unstable_by_key(|(range, _)| range.start);
    let mut next = 0;
    let mut output = Vec::new();
    for (range, part) in runs {
        assert_eq!(range.start, next, "invalid indexed iterator coverage");
        next = range.end;
        if output.is_empty() {
            output = part;
        } else {
            output.extend(part);
        }
    }
    assert_eq!(next, len, "incomplete indexed iterator");
    output
}

/// Disjoint mutable slice wrapper for `par_iter_mut` and `par_chunks_mut`.
struct MutSliceRef<'a, T> {
    ptr: *mut T,                       // Base pointer of the borrowed mutable slice.
    len: usize, // Element count; every `get_mut`/`range_mut` index must stay within `0..len`.
    _marker: PhantomData<&'a mut [T]>, // Ties lifetime `'a` and variance to the original `&'a mut [T]`.
}

// SAFETY: Each index or disjoint range within `0..len` is handed out mutably to at most one worker.
unsafe impl<T: Send> Sync for MutSliceRef<'_, T> {}

impl<'a, T: Send> MutSliceRef<'a, T> {
    fn new(slice: &'a mut [T]) -> Self {
        Self {
            ptr: slice.as_mut_ptr(),
            len: slice.len(),
            _marker: PhantomData,
        }
    }

    #[inline]
    #[allow(clippy::mut_from_ref)]
    unsafe fn get_mut(&self, index: usize) -> &'a mut T {
        debug_assert!(index < self.len);
        // SAFETY: Caller guarantees unique ownership of `index < self.len`.
        unsafe { &mut *self.ptr.add(index) }
    }

    #[inline]
    #[allow(clippy::mut_from_ref)]
    unsafe fn range_mut(&self, start_index: usize, end_index: usize) -> &'a mut [T] {
        debug_assert!(start_index <= end_index && end_index <= self.len);
        // SAFETY: Caller guarantees unique ownership of disjoint range `start_index..end_index <= self.len`.
        unsafe {
            std::slice::from_raw_parts_mut(self.ptr.add(start_index), end_index - start_index)
        }
    }
}

/// Parallel iterator trait mirroring the subset of Rayon used across `source-rust/`.
pub trait ParallelIterator: Sized {
    type Item: Send;

    fn collect_vec(self) -> Vec<Self::Item>;

    fn map<R, F>(self, transform: F) -> Map<Self, F>
    where
        R: Send,
        F: Fn(Self::Item) -> R + Sync,
    {
        Map {
            base: self,
            transform,
        }
    }

    fn map_init<S, Init, R, F>(self, init: Init, transform: F) -> MapInit<Self, Init, F>
    where
        Init: Fn() -> S + Sync,
        R: Send,
        F: Fn(&mut S, Self::Item) -> R + Sync,
    {
        MapInit {
            base: self,
            init,
            transform,
        }
    }

    fn filter<P>(self, predicate: P) -> Filter<Self, P>
    where
        P: Fn(&Self::Item) -> bool + Sync,
    {
        Filter {
            base: self,
            predicate,
        }
    }

    fn filter_map<R, F>(self, transform: F) -> FilterMap<Self, F>
    where
        R: Send,
        F: Fn(Self::Item) -> Option<R> + Sync,
    {
        FilterMap {
            base: self,
            transform,
        }
    }

    fn flat_map<I, F>(self, transform: F) -> FlatMap<Self, F>
    where
        I: IntoParallelIterator,
        F: Fn(Self::Item) -> I + Sync,
    {
        FlatMap {
            base: self,
            transform,
        }
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn(Self::Item) + Sync,
    {
        for item in self.collect_vec() {
            consumer(item);
        }
    }

    fn try_for_each<E, F>(self, operation: F) -> Result<(), E>
    where
        E: Send,
        F: Fn(Self::Item) -> Result<(), E> + Sync,
    {
        self.find_map_first(|item| operation(item).err())
            .map_or(Ok(()), Err)
    }

    fn collect<C>(self) -> C
    where
        C: FromParallelIterator<Self::Item>,
    {
        C::from_par_vec(self.collect_vec())
    }

    fn collect_into_vec(self, target: &mut Vec<Self::Item>) {
        if target.capacity() == 0 {
            *target = self.collect_vec();
        } else {
            target.clear();
            target.extend(self.collect_vec());
        }
    }

    fn sum<S>(self) -> S
    where
        S: std::iter::Sum<Self::Item>,
    {
        self.collect_vec().into_iter().sum()
    }

    fn cloned<'a, T>(self) -> Cloned<Self>
    where
        T: 'a + Clone + Send,
        Self: ParallelIterator<Item = &'a T>,
    {
        Cloned { base: self }
    }

    fn copied<'a, T>(self) -> Copied<Self>
    where
        T: 'a + Copy + Send,
        Self: ParallelIterator<Item = &'a T>,
    {
        Copied { base: self }
    }

    fn min_by_key<K, F>(self, key: F) -> Option<Self::Item>
    where
        K: Ord,
        F: Fn(&Self::Item) -> K + Sync,
    {
        self.collect_vec().into_iter().min_by_key(key)
    }

    fn find_map_first<R, F>(self, find_match: F) -> Option<R>
    where
        R: Send,
        F: Fn(Self::Item) -> Option<R> + Sync,
    {
        let items = self.collect_vec();
        if items.len() <= 1 || crate::current_workers() == 1 {
            return items.into_iter().find_map(find_match);
        }
        let item_count = items.len();
        let slots = SlotVec::from_vec(items);
        let mut first = None;
        dispatch(
            item_count,
            1,
            usize::MAX,
            |mut range| {
                range.find_map(|index| {
                    // SAFETY: Only the owner of this range consumes these slots.
                    find_match(unsafe { slots.take(index) })
                })
            },
            |found| {
                if first.is_none() {
                    first = found;
                }
            },
        );
        first
    }

    fn find_first<P>(self, predicate: P) -> Option<Self::Item>
    where
        P: Fn(&Self::Item) -> bool + Sync,
    {
        self.find_map_first(|item| predicate(&item).then_some(item))
    }

    fn find_any<P>(self, predicate: P) -> Option<Self::Item>
    where
        P: Fn(&Self::Item) -> bool + Sync,
    {
        self.find_first(predicate)
    }

    fn any<P>(self, predicate: P) -> bool
    where
        P: Fn(Self::Item) -> bool + Sync,
    {
        self.find_map_first(|item| predicate(item).then_some(()))
            .is_some()
    }

    fn all<P>(self, predicate: P) -> bool
    where
        P: Fn(Self::Item) -> bool + Sync,
    {
        self.find_map_first(|item| (!predicate(item)).then_some(()))
            .is_none()
    }
}

/// Indexed parallel iterator supporting `enumerate`, `zip`, `with_min_len`,
/// `with_max_len`, and direct parallel driving without intermediate buffers.
pub trait IndexedParallelIterator: ParallelIterator {
    fn len(&self) -> usize;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn chunk_step(&self) -> usize {
        1
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, Self::Item) + Sync;

    fn drive_with_init<S, Init, F>(self, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, Self::Item) + Sync,
    {
        let step = self.chunk_step();
        self.drive_with_step(step, init, consumer);
    }

    fn enumerate(self) -> Enumerate<Self> {
        Enumerate { base: self }
    }

    fn zip<Z>(self, other: Z) -> Zip<Self, Z::Iter>
    where
        Z: IntoParallelIterator,
        Z::Iter: IndexedParallelIterator,
    {
        Zip {
            left: self,
            right: other.into_par_iter(),
        }
    }

    fn zip_eq<Z>(self, other: Z) -> Zip<Self, Z::Iter>
    where
        Z: IntoParallelIterator,
        Z::Iter: IndexedParallelIterator,
    {
        let right = other.into_par_iter();
        assert_eq!(
            self.len(),
            right.len(),
            "zip_eq parallel iterators have different lengths"
        );
        Zip { left: self, right }
    }

    fn with_min_len(self, min_len: usize) -> WithChunk<Self> {
        WithChunk {
            base: self,
            step: min_len.max(1),
        }
    }

    fn with_max_len(self, _max_len: usize) -> WithChunk<Self> {
        WithChunk {
            base: self,
            step: 1,
        }
    }
}

/// Conversion from an owned value into a parallel iterator.
pub trait IntoParallelIterator {
    type Iter: ParallelIterator<Item = Self::Item>;
    type Item: Send;

    fn into_par_iter(self) -> Self::Iter;
}

impl<I: ParallelIterator> IntoParallelIterator for I {
    type Iter = I;
    type Item = I::Item;

    fn into_par_iter(self) -> Self::Iter {
        self
    }
}

/// Conversion from a shared reference into a parallel iterator (`par_iter`).
pub trait IntoParallelRefIterator<'data> {
    type Iter: ParallelIterator<Item = Self::Item>;
    type Item: Send + 'data;

    fn par_iter(&'data self) -> Self::Iter;
}

/// Conversion from a mutable reference into a parallel iterator (`par_iter_mut`).
pub trait IntoParallelRefMutIterator<'data> {
    type Iter: ParallelIterator<Item = Self::Item>;
    type Item: Send + 'data;

    fn par_iter_mut(&'data mut self) -> Self::Iter;
}

/// Slice chunking helper (`par_chunks`).
pub trait ParallelSlice<T: Sync> {
    fn par_chunks(&self, chunk_size: usize) -> ParChunks<'_, T>;
}

impl<T: Sync> ParallelSlice<T> for [T] {
    fn par_chunks(&self, chunk_size: usize) -> ParChunks<'_, T> {
        assert!(chunk_size > 0, "chunk size must be non-zero");
        ParChunks {
            slice: self,
            chunk_size,
        }
    }
}

/// Mutable slice chunking helper (`par_chunks_mut`).
pub trait ParallelSliceMut<T: Send> {
    fn par_chunks_mut(&mut self, chunk_size: usize) -> ParChunksMut<'_, T>;
}

impl<T: Send> ParallelSliceMut<T> for [T] {
    fn par_chunks_mut(&mut self, chunk_size: usize) -> ParChunksMut<'_, T> {
        assert!(chunk_size > 0, "chunk size must be non-zero");
        ParChunksMut {
            slice: self,
            chunk_size,
        }
    }
}

/// Collect target for `ParallelIterator::collect`.
pub trait FromParallelIterator<T: Send>: Sized {
    fn from_par_vec(items: Vec<T>) -> Self;
}

impl<T: Send> FromParallelIterator<T> for Vec<T> {
    fn from_par_vec(items: Vec<T>) -> Self {
        items
    }
}

impl<T: Send, E: Send, C: FromParallelIterator<T>> FromParallelIterator<Result<T, E>>
    for Result<C, E>
{
    fn from_par_vec(items: Vec<Result<T, E>>) -> Self {
        let mut ok = Vec::with_capacity(items.len());
        for item in items {
            ok.push(item?);
        }
        Ok(C::from_par_vec(ok))
    }
}

impl<T: Send, C: FromParallelIterator<T>> FromParallelIterator<Option<T>> for Option<C> {
    fn from_par_vec(items: Vec<Option<T>>) -> Self {
        let mut some = Vec::with_capacity(items.len());
        for item in items {
            some.push(item?);
        }
        Some(C::from_par_vec(some))
    }
}

// --- Concrete base parallel iterators ---

pub struct ParVec<T: Send> {
    items: Vec<T>,
}

impl<T: Send> IntoParallelIterator for Vec<T> {
    type Iter = ParVec<T>;
    type Item = T;

    fn into_par_iter(self) -> Self::Iter {
        ParVec { items: self }
    }
}

impl<T: Send> ParallelIterator for ParVec<T> {
    type Item = T;

    fn collect_vec(self) -> Vec<T> {
        self.items
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn(T) + Sync,
    {
        self.drive_with_init(|| (), |(), _, item| consumer(item));
    }
}

impl<T: Send> IndexedParallelIterator for ParVec<T> {
    fn len(&self) -> usize {
        self.items.len()
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, T) + Sync,
    {
        let item_count = self.items.len();
        if item_count == 0 {
            return;
        }
        let slots = SlotVec::from_vec(self.items);
        execute_indexed(item_count, step, |range| {
            let mut state = init();
            for item_index in range {
                // SAFETY: `item_index` is uniquely claimed.
                let item = unsafe { slots.take(item_index) };
                consumer(&mut state, item_index, item);
            }
        });
    }
}

pub struct ParSlice<'a, T: Sync> {
    slice: &'a [T],
}

impl<'a, T: Sync> IntoParallelIterator for &'a [T] {
    type Iter = ParSlice<'a, T>;
    type Item = &'a T;

    fn into_par_iter(self) -> Self::Iter {
        ParSlice { slice: self }
    }
}

impl<'a, T: Sync> IntoParallelIterator for &'a Vec<T> {
    type Iter = ParSlice<'a, T>;
    type Item = &'a T;

    fn into_par_iter(self) -> Self::Iter {
        ParSlice {
            slice: self.as_slice(),
        }
    }
}

impl<'a, T: Sync + 'a> IntoParallelRefIterator<'a> for [T] {
    type Iter = ParSlice<'a, T>;
    type Item = &'a T;

    fn par_iter(&'a self) -> Self::Iter {
        ParSlice { slice: self }
    }
}

impl<'a, T: Sync + 'a> IntoParallelRefIterator<'a> for Vec<T> {
    type Iter = ParSlice<'a, T>;
    type Item = &'a T;

    fn par_iter(&'a self) -> Self::Iter {
        ParSlice {
            slice: self.as_slice(),
        }
    }
}

impl<'a, T: Sync + 'a, const N: usize> IntoParallelRefIterator<'a> for [T; N] {
    type Iter = ParSlice<'a, T>;
    type Item = &'a T;

    fn par_iter(&'a self) -> Self::Iter {
        ParSlice { slice: self }
    }
}

impl<'a, T: Sync> ParallelIterator for ParSlice<'a, T> {
    type Item = &'a T;

    fn collect_vec(self) -> Vec<&'a T> {
        self.slice.iter().collect()
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn(&'a T) + Sync,
    {
        self.drive_with_init(|| (), |(), _, item| consumer(item));
    }
}

impl<'a, T: Sync> IndexedParallelIterator for ParSlice<'a, T> {
    fn len(&self) -> usize {
        self.slice.len()
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, &'a T) + Sync,
    {
        let slice = self.slice;
        execute_indexed(slice.len(), step, |range| {
            let mut state = init();
            for (offset, item) in slice[range.clone()].iter().enumerate() {
                consumer(&mut state, range.start + offset, item);
            }
        });
    }
}

pub struct ParSliceMut<'a, T: Send> {
    slice: &'a mut [T],
}

impl<'a, T: Send> IntoParallelIterator for &'a mut [T] {
    type Iter = ParSliceMut<'a, T>;
    type Item = &'a mut T;

    fn into_par_iter(self) -> Self::Iter {
        ParSliceMut { slice: self }
    }
}

impl<'a, T: Send> IntoParallelIterator for &'a mut Vec<T> {
    type Iter = ParSliceMut<'a, T>;
    type Item = &'a mut T;

    fn into_par_iter(self) -> Self::Iter {
        ParSliceMut {
            slice: self.as_mut_slice(),
        }
    }
}

impl<'a, T: Send + 'a> IntoParallelRefMutIterator<'a> for [T] {
    type Iter = ParSliceMut<'a, T>;
    type Item = &'a mut T;

    fn par_iter_mut(&'a mut self) -> Self::Iter {
        ParSliceMut { slice: self }
    }
}

impl<'a, T: Send + 'a> IntoParallelRefMutIterator<'a> for Vec<T> {
    type Iter = ParSliceMut<'a, T>;
    type Item = &'a mut T;

    fn par_iter_mut(&'a mut self) -> Self::Iter {
        ParSliceMut {
            slice: self.as_mut_slice(),
        }
    }
}

impl<'a, T: Send> ParallelIterator for ParSliceMut<'a, T> {
    type Item = &'a mut T;

    fn collect_vec(self) -> Vec<&'a mut T> {
        self.slice.iter_mut().collect()
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn(&'a mut T) + Sync,
    {
        self.drive_with_init(|| (), |(), _, item| consumer(item));
    }
}

impl<'a, T: Send> IndexedParallelIterator for ParSliceMut<'a, T> {
    fn len(&self) -> usize {
        self.slice.len()
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, &'a mut T) + Sync,
    {
        let element_count = self.slice.len();
        let shared = MutSliceRef::new(self.slice);
        execute_indexed(element_count, step, |range| {
            let mut state = init();
            for item_index in range {
                // SAFETY: `item_index` is uniquely claimed.
                let item = unsafe { shared.get_mut(item_index) };
                consumer(&mut state, item_index, item);
            }
        });
    }
}

pub struct ParRange {
    range: Range<usize>,
}

impl IntoParallelIterator for Range<usize> {
    type Iter = ParRange;
    type Item = usize;

    fn into_par_iter(self) -> Self::Iter {
        ParRange { range: self }
    }
}

impl ParallelIterator for ParRange {
    type Item = usize;

    fn collect_vec(self) -> Vec<usize> {
        self.range.collect()
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn(usize) + Sync,
    {
        self.drive_with_init(|| (), |(), _, item| consumer(item));
    }
}

impl IndexedParallelIterator for ParRange {
    fn len(&self) -> usize {
        self.range.end.saturating_sub(self.range.start)
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, usize) + Sync,
    {
        let start_val = self.range.start;
        let element_count = self.len();
        execute_indexed(element_count, step, |range| {
            let mut state = init();
            for item_index in range {
                consumer(&mut state, item_index, start_val + item_index);
            }
        });
    }
}

pub struct ParChunks<'a, T: Sync> {
    slice: &'a [T],
    chunk_size: usize,
}

impl<'a, T: Sync> ParallelIterator for ParChunks<'a, T> {
    type Item = &'a [T];

    fn collect_vec(self) -> Vec<&'a [T]> {
        self.slice.chunks(self.chunk_size).collect()
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn(&'a [T]) + Sync,
    {
        self.drive_with_init(|| (), |(), _, item| consumer(item));
    }
}

impl<'a, T: Sync> IndexedParallelIterator for ParChunks<'a, T> {
    fn len(&self) -> usize {
        self.slice.len().div_ceil(self.chunk_size)
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, &'a [T]) + Sync,
    {
        let slice = self.slice;
        let chunk_size = self.chunk_size;
        let element_count = self.len();
        execute_indexed(element_count, step, |range| {
            let mut state = init();
            for chunk_index in range {
                let first_element_index = chunk_index * chunk_size;
                let end_element_index = (first_element_index + chunk_size).min(slice.len());
                consumer(
                    &mut state,
                    chunk_index,
                    &slice[first_element_index..end_element_index],
                );
            }
        });
    }
}

pub struct ParChunksMut<'a, T: Send> {
    slice: &'a mut [T],
    chunk_size: usize,
}

impl<'a, T: Send> ParallelIterator for ParChunksMut<'a, T> {
    type Item = &'a mut [T];

    fn collect_vec(self) -> Vec<&'a mut [T]> {
        self.slice.chunks_mut(self.chunk_size).collect()
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn(&'a mut [T]) + Sync,
    {
        self.drive_with_init(|| (), |(), _, item| consumer(item));
    }
}

impl<'a, T: Send> IndexedParallelIterator for ParChunksMut<'a, T> {
    fn len(&self) -> usize {
        self.slice.len().div_ceil(self.chunk_size)
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, &'a mut [T]) + Sync,
    {
        let element_count = self.slice.len();
        let chunk_size = self.chunk_size;
        let len = self.len();
        let shared = MutSliceRef::new(self.slice);
        execute_indexed(len, step, |range| {
            let mut state = init();
            for chunk_index in range {
                let first_element_index = chunk_index * chunk_size;
                let end_element_index = (first_element_index + chunk_size).min(element_count);
                // SAFETY: Distinct chunk indexes give disjoint element ranges.
                let chunk = unsafe { shared.range_mut(first_element_index, end_element_index) };
                consumer(&mut state, chunk_index, chunk);
            }
        });
    }
}

// --- Combinators ---

pub struct WithChunk<I> {
    base: I,     // Underlying indexed parallel iterator.
    step: usize, // Minimum range width hint.
}

impl<I: IndexedParallelIterator> ParallelIterator for WithChunk<I> {
    type Item = I::Item;

    fn collect_vec(self) -> Vec<Self::Item> {
        self.base.collect_vec()
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn(Self::Item) + Sync,
    {
        self.drive_with_init(|| (), |(), _, item| consumer(item));
    }
}

impl<I: IndexedParallelIterator> IndexedParallelIterator for WithChunk<I> {
    fn len(&self) -> usize {
        self.base.len()
    }

    fn chunk_step(&self) -> usize {
        self.step
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, Self::Item) + Sync,
    {
        self.base.drive_with_step(step, init, consumer);
    }
}

pub struct Enumerate<I> {
    base: I,
}

impl<I: IndexedParallelIterator> ParallelIterator for Enumerate<I> {
    type Item = (usize, I::Item);

    fn collect_vec(self) -> Vec<(usize, I::Item)> {
        self.base.collect_vec().into_iter().enumerate().collect()
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn((usize, I::Item)) + Sync,
    {
        self.drive_with_init(|| (), |(), _, item| consumer(item));
    }
}

impl<I: IndexedParallelIterator> IndexedParallelIterator for Enumerate<I> {
    fn len(&self) -> usize {
        self.base.len()
    }

    fn chunk_step(&self) -> usize {
        self.base.chunk_step()
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, (usize, I::Item)) + Sync,
    {
        self.base
            .drive_with_step(step, init, |state, item_index, item| {
                consumer(state, item_index, (item_index, item))
            });
    }
}

pub struct Zip<A, B> {
    left: A,
    right: B,
}

impl<A: IndexedParallelIterator, B: IndexedParallelIterator> ParallelIterator for Zip<A, B> {
    type Item = (A::Item, B::Item);

    fn collect_vec(self) -> Vec<(A::Item, B::Item)> {
        self.left
            .collect_vec()
            .into_iter()
            .zip(self.right.collect_vec())
            .collect()
    }

    fn for_each<F>(self, consumer: F)
    where
        F: Fn((A::Item, B::Item)) + Sync,
    {
        self.drive_with_init(|| (), |(), _, item| consumer(item));
    }
}

impl<A: IndexedParallelIterator, B: IndexedParallelIterator> IndexedParallelIterator for Zip<A, B> {
    fn len(&self) -> usize {
        self.left.len().min(self.right.len())
    }

    fn chunk_step(&self) -> usize {
        self.left.chunk_step().max(self.right.chunk_step())
    }

    fn drive_with_step<S, Init, F>(self, step: usize, init: Init, consumer: F)
    where
        Init: Fn() -> S + Sync,
        F: Fn(&mut S, usize, (A::Item, B::Item)) + Sync,
    {
        let pairs: Vec<(A::Item, B::Item)> = self
            .left
            .collect_vec()
            .into_iter()
            .zip(self.right.collect_vec())
            .collect();
        ParVec { items: pairs }.drive_with_step(step, init, consumer);
    }
}

pub struct Map<I, F> {
    base: I,
    transform: F,
}

impl<I, R, F> ParallelIterator for Map<I, F>
where
    I: IndexedParallelIterator,
    R: Send,
    F: Fn(I::Item) -> R + Sync,
{
    type Item = R;

    fn collect_vec(self) -> Vec<R> {
        collect_ranges(self, Some)
    }

    fn for_each<C>(self, consumer: C)
    where
        C: Fn(R) + Sync,
    {
        let transform = &self.transform;
        self.base
            .drive_with_init(|| (), |(), _, item| consumer(transform(item)));
    }
}

impl<I, R, F> IndexedParallelIterator for Map<I, F>
where
    I: IndexedParallelIterator,
    R: Send,
    F: Fn(I::Item) -> R + Sync,
{
    fn len(&self) -> usize {
        self.base.len()
    }

    fn chunk_step(&self) -> usize {
        self.base.chunk_step()
    }

    fn drive_with_step<S, Init, C>(self, step: usize, init: Init, consumer: C)
    where
        Init: Fn() -> S + Sync,
        C: Fn(&mut S, usize, R) + Sync,
    {
        let transform = &self.transform;
        self.base
            .drive_with_step(step, init, |state, item_index, item| {
                consumer(state, item_index, transform(item))
            });
    }
}

pub struct MapInit<I, Init, F> {
    base: I,
    init: Init,
    transform: F,
}

impl<I, S, Init, R, F> ParallelIterator for MapInit<I, Init, F>
where
    I: IndexedParallelIterator,
    Init: Fn() -> S + Sync,
    R: Send,
    F: Fn(&mut S, I::Item) -> R + Sync,
{
    type Item = R;

    fn collect_vec(self) -> Vec<R> {
        collect_ranges(self, Some)
    }

    fn for_each<C>(self, consumer: C)
    where
        C: Fn(R) + Sync,
    {
        let transform = &self.transform;
        self.base
            .drive_with_init(self.init, |state, _, item| consumer(transform(state, item)));
    }
}

impl<I, S, Init, R, F> IndexedParallelIterator for MapInit<I, Init, F>
where
    I: IndexedParallelIterator,
    Init: Fn() -> S + Sync,
    R: Send,
    F: Fn(&mut S, I::Item) -> R + Sync,
{
    fn len(&self) -> usize {
        self.base.len()
    }

    fn chunk_step(&self) -> usize {
        self.base.chunk_step()
    }

    fn drive_with_step<S2, Init2, C>(self, step: usize, init2: Init2, consumer: C)
    where
        Init2: Fn() -> S2 + Sync,
        C: Fn(&mut S2, usize, R) + Sync,
    {
        let init = &self.init;
        let transform = &self.transform;
        self.base.drive_with_step(
            step,
            || (init(), init2()),
            |(s1, s2), item_index, item| consumer(s2, item_index, transform(s1, item)),
        );
    }
}

pub struct Filter<I, P> {
    base: I,
    predicate: P,
}

impl<I, P> ParallelIterator for Filter<I, P>
where
    I: IndexedParallelIterator,
    P: Fn(&I::Item) -> bool + Sync,
{
    type Item = I::Item;

    fn collect_vec(self) -> Vec<I::Item> {
        collect_ranges(self.base, |item| (self.predicate)(&item).then_some(item))
    }

    fn for_each<C>(self, consumer: C)
    where
        C: Fn(I::Item) + Sync,
    {
        let predicate = &self.predicate;
        self.base.drive_with_init(
            || (),
            |(), _, item| {
                if predicate(&item) {
                    consumer(item);
                }
            },
        );
    }
}

pub struct FilterMap<I, F> {
    base: I,
    transform: F,
}

impl<I, R, F> ParallelIterator for FilterMap<I, F>
where
    I: IndexedParallelIterator,
    R: Send,
    F: Fn(I::Item) -> Option<R> + Sync,
{
    type Item = R;

    fn collect_vec(self) -> Vec<R> {
        collect_ranges(self.base, self.transform)
    }

    fn for_each<C>(self, consumer: C)
    where
        C: Fn(R) + Sync,
    {
        let transform = &self.transform;
        self.base.drive_with_init(
            || (),
            |(), _, item| {
                if let Some(mapped_item) = transform(item) {
                    consumer(mapped_item);
                }
            },
        );
    }
}

pub struct FlatMap<I, F> {
    base: I,
    transform: F,
}

impl<I, Sub, F> ParallelIterator for FlatMap<I, F>
where
    I: IndexedParallelIterator,
    Sub: IntoParallelIterator,
    F: Fn(I::Item) -> Sub + Sync,
{
    type Item = Sub::Item;

    fn collect_vec(self) -> Vec<Sub::Item> {
        collect_ranges(self.base, |item| {
            (self.transform)(item).into_par_iter().collect_vec()
        })
    }

    fn for_each<C>(self, consumer: C)
    where
        C: Fn(Sub::Item) + Sync,
    {
        let transform = &self.transform;
        let consumer = &consumer;
        self.base.drive_with_init(
            || (),
            |(), _, item| {
                transform(item).into_par_iter().for_each(consumer);
            },
        );
    }
}

pub struct Cloned<I> {
    base: I,
}

impl<'a, I, T> ParallelIterator for Cloned<I>
where
    I: ParallelIterator<Item = &'a T>,
    T: 'a + Clone + Send,
{
    type Item = T;

    fn collect_vec(self) -> Vec<T> {
        self.base.collect_vec().into_iter().cloned().collect()
    }

    fn for_each<C>(self, consumer: C)
    where
        C: Fn(T) + Sync,
    {
        self.base.for_each(|item| consumer(item.clone()));
    }
}

impl<'a, I, T> IndexedParallelIterator for Cloned<I>
where
    I: IndexedParallelIterator<Item = &'a T>,
    T: 'a + Clone + Send,
{
    fn len(&self) -> usize {
        self.base.len()
    }

    fn chunk_step(&self) -> usize {
        self.base.chunk_step()
    }

    fn drive_with_step<S, Init, C>(self, step: usize, init: Init, consumer: C)
    where
        Init: Fn() -> S + Sync,
        C: Fn(&mut S, usize, T) + Sync,
    {
        self.base
            .drive_with_step(step, init, |state, item_index, item| {
                consumer(state, item_index, item.clone());
            });
    }
}

pub struct Copied<I> {
    base: I,
}

impl<'a, I, T> ParallelIterator for Copied<I>
where
    I: ParallelIterator<Item = &'a T>,
    T: 'a + Copy + Send,
{
    type Item = T;

    fn collect_vec(self) -> Vec<T> {
        self.base.collect_vec().into_iter().copied().collect()
    }

    fn for_each<C>(self, consumer: C)
    where
        C: Fn(T) + Sync,
    {
        self.base.for_each(|item| consumer(*item));
    }
}

impl<'a, I, T> IndexedParallelIterator for Copied<I>
where
    I: IndexedParallelIterator<Item = &'a T>,
    T: 'a + Copy + Send,
{
    fn len(&self) -> usize {
        self.base.len()
    }

    fn chunk_step(&self) -> usize {
        self.base.chunk_step()
    }

    fn drive_with_step<S, Init, C>(self, step: usize, init: Init, consumer: C)
    where
        Init: Fn() -> S + Sync,
        C: Fn(&mut S, usize, T) + Sync,
    {
        self.base
            .drive_with_step(step, init, |state, item_index, item| {
                consumer(state, item_index, *item);
            });
    }
}
