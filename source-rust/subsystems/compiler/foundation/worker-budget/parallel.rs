// Narrow Rayon-compatible indexed parallel iterator traits and combinators driven over `worker_budget::execute_indexed`.

use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::ops::Range;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::execute_indexed;

/// Disjoint per-index slot storage allowing lock-free parallel writes or moves
/// where each index is claimed by at most one worker via `AtomicUsize::fetch_add`.
struct SlotVec<T> {
    slots: Vec<UnsafeCell<Option<T>>>, // Disjoint per-index slots; each index is claimed by at most one worker via `fetch_add`.
}

// SAFETY: Every index `0..slots.len()` is accessed by strictly one worker at a time
// (guaranteed by unique index claiming) and synchronized before consumption.
unsafe impl<T: Send> Sync for SlotVec<T> {}

impl<T: Send> SlotVec<T> {
    fn empty(slot_count: usize) -> Self {
        let mut slots = Vec::with_capacity(slot_count);
        slots.resize_with(slot_count, || UnsafeCell::new(None));
        Self { slots }
    }

    fn from_vec(items: Vec<T>) -> Self {
        let slots = items
            .into_iter()
            .map(|value| UnsafeCell::new(Some(value)))
            .collect();
        Self { slots }
    }

    #[inline]
    unsafe fn write(&self, index: usize, value: T) {
        // SAFETY: Caller guarantees unique ownership of `index`.
        unsafe { *self.slots[index].get() = Some(value) };
    }

    #[inline]
    unsafe fn take(&self, index: usize) -> T {
        // SAFETY: Caller guarantees unique ownership of `index` and initialized entry.
        unsafe { (*self.slots[index].get()).take().expect("slot initialized") }
    }

    fn into_vec(self) -> Vec<T> {
        self.slots
            .into_iter()
            .map(|cell| cell.into_inner().expect("every parallel slot populated"))
            .collect()
    }
}

impl<T: Send> SlotVec<Option<T>> {
    fn into_flattened_options(self) -> Vec<T> {
        let populated_slot_count = self
            .slots
            .iter()
            .filter(|cell| {
                // SAFETY: Exclusive ownership of `self` after parallel completion.
                unsafe { (*cell.get()).as_ref().is_some_and(Option::is_some) }
            })
            .count();
        let mut items = Vec::with_capacity(populated_slot_count);
        for cell in self.slots {
            if let Some(Some(item)) = cell.into_inner() {
                items.push(item);
            }
        }
        items
    }
}

impl<T: Send> SlotVec<Vec<T>> {
    fn into_flattened_vecs(self) -> Vec<T> {
        let total_item_count: usize = self
            .slots
            .iter()
            .map(|cell| {
                // SAFETY: Exclusive ownership of `self` after parallel completion.
                unsafe { (*cell.get()).as_ref().map_or(0, Vec::len) }
            })
            .sum();
        let mut combined_items = Vec::with_capacity(total_item_count);
        for cell in self.slots {
            if let Some(items) = cell.into_inner() {
                combined_items.extend(items);
            }
        }
        combined_items
    }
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
        let items = self.collect_vec();
        let collected_item_count = items.len();
        if collected_item_count == 0 {
            return Ok(());
        }
        let item_slots = SlotVec::from_vec(items);
        let cancelled = AtomicBool::new(false);
        let earliest_error: Mutex<Option<(usize, E)>> = Mutex::new(None);
        execute_indexed(
            collected_item_count,
            1,
            |next_item_index, item_count, chunk_size| {
                loop {
                    if cancelled.load(Ordering::Relaxed) {
                        return;
                    }
                    let first_item_index = next_item_index.fetch_add(chunk_size, Ordering::Relaxed);
                    if first_item_index >= item_count {
                        return;
                    }
                    let end_item_index = (first_item_index + chunk_size).min(item_count);
                    for item_index in first_item_index..end_item_index {
                        if cancelled.load(Ordering::Relaxed) {
                            return;
                        }
                        // SAFETY: `item_index` is uniquely claimed by this worker.
                        let item = unsafe { item_slots.take(item_index) };
                        if let Err(item_error) = operation(item) {
                            cancelled.store(true, Ordering::Relaxed);
                            let mut slot = earliest_error
                                .lock()
                                .unwrap_or_else(|poisoned| poisoned.into_inner());
                            if slot
                                .as_ref()
                                .is_none_or(|(earliest_index, _)| item_index < *earliest_index)
                            {
                                *slot = Some((item_index, item_error));
                            }
                            return;
                        }
                    }
                }
            },
        );
        if let Some((_, item_error)) = earliest_error
            .into_inner()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
        {
            return Err(item_error);
        }
        Ok(())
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
        let collected_item_count = items.len();
        if collected_item_count == 0 {
            return None;
        }
        let item_slots = SlotVec::from_vec(items);
        let earliest_match_index = AtomicUsize::new(usize::MAX);
        let earliest_match: Mutex<Option<(usize, R)>> = Mutex::new(None);
        execute_indexed(
            collected_item_count,
            1,
            |next_item_index, item_count, chunk_size| {
                loop {
                    let first_item_index = next_item_index.fetch_add(chunk_size, Ordering::Relaxed);
                    if first_item_index >= item_count
                        || first_item_index >= earliest_match_index.load(Ordering::Relaxed)
                    {
                        return;
                    }
                    let end_item_index = (first_item_index + chunk_size).min(item_count);
                    for item_index in first_item_index..end_item_index {
                        if item_index >= earliest_match_index.load(Ordering::Relaxed) {
                            return;
                        }
                        // SAFETY: `item_index` is uniquely claimed.
                        let item = unsafe { item_slots.take(item_index) };
                        if let Some(found) = find_match(item) {
                            let previous_index =
                                earliest_match_index.fetch_min(item_index, Ordering::Relaxed);
                            if item_index < previous_index {
                                let mut slot = earliest_match
                                    .lock()
                                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                                if slot
                                    .as_ref()
                                    .is_none_or(|(best_index, _)| item_index < *best_index)
                                {
                                    *slot = Some((item_index, found));
                                }
                            }
                            return;
                        }
                    }
                }
            },
        );
        earliest_match
            .into_inner()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .map(|(_, matched_value)| matched_value)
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
        // Dynamic item-level claiming (`step = 1`) already respects `with_max_len(1)`.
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
        execute_indexed(item_count, step, |next_item_index, item_count, step| {
            let mut state = init();
            loop {
                let first_item_index = next_item_index.fetch_add(step, Ordering::Relaxed);
                if first_item_index >= item_count {
                    return;
                }
                let end_item_index = (first_item_index + step).min(item_count);
                for item_index in first_item_index..end_item_index {
                    // SAFETY: `item_index` is uniquely claimed.
                    let item = unsafe { slots.take(item_index) };
                    consumer(&mut state, item_index, item);
                }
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
        execute_indexed(slice.len(), step, |next_item_index, item_count, step| {
            let mut state = init();
            loop {
                let first_item_index = next_item_index.fetch_add(step, Ordering::Relaxed);
                if first_item_index >= item_count {
                    return;
                }
                let end_item_index = (first_item_index + step).min(item_count);
                for (offset, item) in slice[first_item_index..end_item_index].iter().enumerate() {
                    consumer(&mut state, first_item_index + offset, item);
                }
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
        let len = self.slice.len();
        let shared = MutSliceRef::new(self.slice);
        execute_indexed(len, step, |next_item_index, item_count, step| {
            let mut state = init();
            loop {
                let first_item_index = next_item_index.fetch_add(step, Ordering::Relaxed);
                if first_item_index >= item_count {
                    return;
                }
                let end_item_index = (first_item_index + step).min(item_count);
                for item_index in first_item_index..end_item_index {
                    // SAFETY: `item_index` is uniquely claimed.
                    let item = unsafe { shared.get_mut(item_index) };
                    consumer(&mut state, item_index, item);
                }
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
        let len = self.len();
        execute_indexed(len, step, |next_item_index, item_count, step| {
            let mut state = init();
            loop {
                let first_item_index = next_item_index.fetch_add(step, Ordering::Relaxed);
                if first_item_index >= item_count {
                    return;
                }
                let end_item_index = (first_item_index + step).min(item_count);
                for item_index in first_item_index..end_item_index {
                    consumer(&mut state, item_index, start_val + item_index);
                }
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
        let len = self.len();
        execute_indexed(len, step, |next_chunk_index, chunk_count, step| {
            let mut state = init();
            loop {
                let first_chunk_index = next_chunk_index.fetch_add(step, Ordering::Relaxed);
                if first_chunk_index >= chunk_count {
                    return;
                }
                let end_chunk_index = (first_chunk_index + step).min(chunk_count);
                for chunk_index in first_chunk_index..end_chunk_index {
                    let first_element_index = chunk_index * chunk_size;
                    let end_element_index = (first_element_index + chunk_size).min(slice.len());
                    consumer(
                        &mut state,
                        chunk_index,
                        &slice[first_element_index..end_element_index],
                    );
                }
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
        execute_indexed(len, step, |next_chunk_index, chunk_count, step| {
            let mut state = init();
            loop {
                let first_chunk_index = next_chunk_index.fetch_add(step, Ordering::Relaxed);
                if first_chunk_index >= chunk_count {
                    return;
                }
                let end_chunk_index = (first_chunk_index + step).min(chunk_count);
                for chunk_index in first_chunk_index..end_chunk_index {
                    let first_element_index = chunk_index * chunk_size;
                    let end_element_index = (first_element_index + chunk_size).min(element_count);
                    // SAFETY: Distinct chunk indexes give disjoint element ranges.
                    let chunk = unsafe { shared.range_mut(first_element_index, end_element_index) };
                    consumer(&mut state, chunk_index, chunk);
                }
            }
        });
    }
}

// --- Combinators ---

pub struct WithChunk<I> {
    base: I,     // Underlying indexed parallel iterator.
    step: usize, // Items claimed per atomic `fetch_add` (`>= 1`).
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
        let len = self.base.len();
        if len == 0 {
            return Vec::new();
        }
        let out = SlotVec::empty(len);
        let transform = &self.transform;
        self.base.drive_with_init(
            || (),
            |(), item_index, item| {
                // SAFETY: `item_index` is uniquely claimed.
                unsafe { out.write(item_index, transform(item)) };
            },
        );
        out.into_vec()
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
        let len = self.base.len();
        if len == 0 {
            return Vec::new();
        }
        let out = SlotVec::empty(len);
        let transform = &self.transform;
        self.base
            .drive_with_init(self.init, |state, item_index, item| {
                // SAFETY: `item_index` is uniquely claimed.
                unsafe { out.write(item_index, transform(state, item)) };
            });
        out.into_vec()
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
        let len = self.base.len();
        if len == 0 {
            return Vec::new();
        }
        let out = SlotVec::empty(len);
        let predicate = &self.predicate;
        self.base.drive_with_init(
            || (),
            |(), item_index, item| {
                let keep = predicate(&item).then_some(item);
                // SAFETY: `item_index` is uniquely claimed.
                unsafe { out.write(item_index, keep) };
            },
        );
        out.into_flattened_options()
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
        let len = self.base.len();
        if len == 0 {
            return Vec::new();
        }
        let out = SlotVec::empty(len);
        let transform = &self.transform;
        self.base.drive_with_init(
            || (),
            |(), item_index, item| {
                // SAFETY: `item_index` is uniquely claimed.
                unsafe { out.write(item_index, transform(item)) };
            },
        );
        out.into_flattened_options()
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
        let len = self.base.len();
        if len == 0 {
            return Vec::new();
        }
        let out = SlotVec::empty(len);
        let transform = &self.transform;
        self.base.drive_with_init(
            || (),
            |(), item_index, item| {
                let nested = transform(item).into_par_iter().collect_vec();
                // SAFETY: `item_index` is uniquely claimed.
                unsafe { out.write(item_index, nested) };
            },
        );
        out.into_flattened_vecs()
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
