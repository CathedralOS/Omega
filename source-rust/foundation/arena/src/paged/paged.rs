// Generation-addressed paged arena storage (`PagedArenaSet<T>`). We partition
// rows across dense `Arena<T>` pages keyed by handle generation: `first_page`
// lives inline for the common single-page case, and later pages live in
// `additional_pages` sorted by generation. A direct lookup table
// `page_positions` indexed by `generation - page_base` (`0` = absent,
// `entry - 1` = index in `additional_pages`) resolves handles in O(1) without
// allocating an empty prefix when generations start high.
//
// Calling `share_pages` wraps non-empty pages in `Arc<Arena<T>>`
// (`ArenaPage::Shared`). Checkpoint forks clone those `Arc`s without copying
// rows and detach a page on its first mutable access via `DerefMut`
// (unwrapping in place when uniquely owned, cloning only when `strong_count > 1`).
// `PagedArenaFrontier<T>` captures `(generation, next_arena_index)` so callers
// can slice or rewind rows appended since a checkpoint on the active page.

// `PagedArenaSet` routes handles by generation, so every page carries its own
// generation and `rewind_appended` cannot cross a published page boundary.
// When callers need stable absolute slot numbers across continuations without
// changing generations, use `RetainedArena`; when callers need per-record
// copy-on-write without detaching an entire page on one write, use
// `RootedArena`.

// Unit tests live in `tests.rs`.

use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

use crate::arena::{RevisionStamp, refuse_unresolved, refuse_unresolved_span};
use crate::{Arena, ArenaIter, ArenaSpanInserter, Handle, HandleSpan};

enum ArenaPage<T> {
    Owned(Arena<T>),
    Shared {
        arena: Arc<Arena<T>>,
        // Stored as a function pointer so `DerefMut` can detach a shared page
        // without requiring `T: Clone` on every method that never calls `share_pages`.
        copy: fn(&Arena<T>) -> Arena<T>,
    },
}

impl<T> From<Arena<T>> for ArenaPage<T> {
    fn from(arena: Arena<T>) -> Self {
        Self::Owned(arena)
    }
}

impl<T> Deref for ArenaPage<T> {
    type Target = Arena<T>;
    #[inline]
    fn deref(&self) -> &Arena<T> {
        match self {
            Self::Owned(arena) => arena,
            Self::Shared { arena, .. } => arena,
        }
    }
}

impl<T: Default> ArenaPage<T> {
    #[cold]
    #[inline(never)]
    fn detach_shared(&mut self) {
        if let Self::Shared { arena, copy } = self {
            if Arc::strong_count(arena) > 1 {
                let detached = copy(arena);
                *self = Self::Owned(detached);
            } else {
                let Self::Shared { arena, .. } =
                    std::mem::replace(self, Self::Owned(Arena::default()))
                else {
                    unreachable!()
                };
                *self = Self::Owned(match Arc::try_unwrap(arena) {
                    Ok(arena) => arena,
                    Err(_) => unreachable!("unique arena page gained an owner"),
                });
            }
        }
    }
}

impl<T: Default> DerefMut for ArenaPage<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Arena<T> {
        if matches!(self, Self::Shared { .. }) {
            self.detach_shared();
        }
        match self {
            Self::Owned(arena) => arena,
            Self::Shared { .. } => unreachable!(),
        }
    }
}

impl<T> ArenaPage<T> {
    #[inline]
    fn shares_storage(&self, other: &Self) -> bool {
        matches!(
            (self, other),
            (
                Self::Shared { arena: left, .. },
                Self::Shared { arena: right, .. },
            ) if Arc::ptr_eq(left, right)
        )
    }
}

impl<T: Default> ArenaPage<T> {
    fn shrink_to_fit_exact(&mut self) {
        if let Self::Owned(arena) = self {
            arena.shrink_to_fit_exact();
        }
    }
}

impl<T: Default + Clone> ArenaPage<T> {
    fn share(&mut self) {
        if let Self::Owned(arena) = self {
            arena.shrink_to_fit_exact();
            if !arena.is_empty() {
                let Self::Owned(arena) = std::mem::replace(self, Self::Owned(Arena::default()))
                else {
                    unreachable!()
                };
                *self = Self::Shared {
                    arena: Arc::new(arena),
                    copy: Arena::clone,
                };
            }
        }
    }
}

impl<T: Clone> Clone for ArenaPage<T> {
    fn clone(&self) -> Self {
        match self {
            Self::Owned(arena) => Self::Owned(arena.clone()),
            Self::Shared { arena, copy } => Self::Shared {
                arena: arena.clone(),
                copy: *copy,
            },
        }
    }
    fn clone_from(&mut self, other: &Self) {
        match (self, other) {
            (Self::Owned(destination), Self::Owned(source)) => destination.clone_from(source),
            (
                Self::Shared {
                    arena: destination, ..
                },
                Self::Shared { arena: source, .. },
            ) if Arc::ptr_eq(destination, source) => {}
            (destination, source) => *destination = source.clone(),
        }
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for ArenaPage<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.deref().fmt(formatter)
    }
}

impl<T: PartialEq> PartialEq for ArenaPage<T> {
    fn eq(&self, other: &Self) -> bool {
        self.deref() == other.deref()
    }
}

impl<T: Eq> Eq for ArenaPage<T> {}

impl<T: Default + Clone + record_storage::Record + 'static> record_storage::Record
    for ArenaPage<T>
{
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        match self {
            Self::Owned(arena) => {
                false.write(output)?;
                arena.write(output)
            }
            Self::Shared { arena, .. } => {
                true.write(output)?;
                arena.write(output)
            }
        }
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        if bool::read(input)? {
            Ok(Self::Shared {
                arena: Arc::read(input)?,
                copy: Arena::clone,
            })
        } else {
            Arena::read(input).map(Self::Owned)
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct PagedArenaFrontier<T> {
    generation: u32,       // Active page generation when the frontier was recorded.
    next_arena_index: u32, // Next 1-based slot index to be appended on `generation`.
    marker: PhantomData<fn() -> T>,
}

impl<T> PagedArenaFrontier<T> {
    pub fn contains(&self, handle: Handle<T>) -> bool {
        handle.generation() > self.generation
            || (handle.generation() == self.generation
                && handle.arena_index() >= self.next_arena_index)
    }
}

impl<T> Clone for PagedArenaFrontier<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for PagedArenaFrontier<T> {}

impl<T> Default for PagedArenaFrontier<T> {
    fn default() -> Self {
        Self {
            generation: 1,
            next_arena_index: 1,
            marker: PhantomData,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct PagedArenaSet<T: Default> {
    // One epoch covers page membership, selected generation, and mutable row access.
    // Adding child epochs cannot distinguish these independent inputs, and scanning
    // every page for each query would make a retained index depend on page count.
    revision: RevisionStamp,
    first_generation: u32,    // Nonzero generation owned by `first_page`.
    first_page: ArenaPage<T>, // Inline initial page; avoids `additional_pages` traffic on single-page sets.
    additional_pages: Vec<(u32, ArenaPage<T>)>, // Strictly ascending by generation (`> first_generation`).
    page_positions: Vec<u32>, // One-based index in `additional_pages` at `generation - page_base` (`0` = absent).
    page_base: u32, // Generation of `additional_pages[0]`, or `0` when `additional_pages` is empty.
    current_generation: u32, // Active generation receiving new appends (`>= first_generation`).
    active_count: usize, // Sum of live rows across `first_page` and `additional_pages`.
}

impl<T: Default + Clone> Clone for PagedArenaSet<T> {
    fn clone(&self) -> Self {
        Self {
            revision: self.revision.copy(),
            first_generation: self.first_generation,
            first_page: self.first_page.clone(),
            additional_pages: self.additional_pages.clone(),
            page_positions: self.page_positions.clone(),
            page_base: self.page_base,
            current_generation: self.current_generation,
            active_count: self.active_count,
        }
    }

    fn clone_from(&mut self, source: &Self) {
        self.revision.invalidate();
        self.first_generation = source.first_generation;
        self.first_page.clone_from(&source.first_page);
        self.additional_pages.clone_from(&source.additional_pages);
        self.page_positions.clone_from(&source.page_positions);
        self.page_base = source.page_base;
        self.current_generation = source.current_generation;
        self.active_count = source.active_count;
        self.revision = source.revision.copy();
    }
}

impl<T: Default> PagedArenaSet<T> {
    /// Moves a set holding one never-rewritten page to `generation`, so a
    /// page produced in one forest can be adopted by another without copying
    /// its rows. `visit` moves the handles each row stores.
    #[inline]
    pub fn relocate_single_page(
        &mut self,
        generation: u32,
        visit: impl FnMut(&mut T),
    ) -> Result<(), &'static str> {
        if !self.additional_pages.is_empty() {
            return Err("only a single-page arena set can move generation");
        }
        self.revision.invalidate();
        self.first_page
            .relocate_fresh_generation(generation, visit)?;
        self.first_generation = generation;
        self.current_generation = generation;
        Ok(())
    }

    pub fn shrink_to_fit_exact(&mut self) {
        self.first_page.shrink_to_fit_exact();
        for (_, page) in &mut self.additional_pages {
            page.shrink_to_fit_exact();
        }
        self.additional_pages.shrink_to_fit();
        self.page_positions.shrink_to_fit();
    }

    pub fn share_pages(&mut self)
    where
        T: Clone,
    {
        self.first_page.share();
        for (_, page) in &mut self.additional_pages {
            page.share();
        }
    }

    // Compare two paged sets whose rows satisfy `Eq`, short-circuiting shared
    // `Arc` pages via pointer identity instead of comparing every row.
    pub fn eq_shared(&self, other: &Self) -> bool
    where
        T: Eq,
    {
        self.first_generation == other.first_generation
            && self.current_generation == other.current_generation
            && self.active_count == other.active_count
            && self.additional_pages.len() == other.additional_pages.len()
            && (self.first_page.shares_storage(&other.first_page)
                || *self.first_page == *other.first_page)
            && self
                .additional_pages
                .iter()
                .zip(&other.additional_pages)
                .all(|((left_gen, left_page), (right_gen, right_page))| {
                    left_gen == right_gen
                        && (left_page.shares_storage(right_page) || **left_page == **right_page)
                })
    }

    pub fn equal_by(&self, other: &Self, mut equal: impl FnMut(&T, &T) -> bool) -> bool {
        self.first_generation == other.first_generation
            && self.current_generation == other.current_generation
            && self.active_count == other.active_count
            && self.first_page.equal_by(&other.first_page, &mut equal)
            && self.additional_pages.len() == other.additional_pages.len()
            && self
                .additional_pages
                .iter()
                .zip(&other.additional_pages)
                .all(|((left_gen, left_page), (right_gen, right_page))| {
                    left_gen == right_gen && left_page.equal_by(right_page, &mut equal)
                })
    }

    #[inline]
    pub fn new() -> Self {
        Self::with_generation(1)
    }

    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        let mut set = Self::new();
        set.reserve(capacity);
        set
    }

    #[inline]
    pub fn with_generation(generation: u32) -> Self {
        assert!(
            generation != 0,
            "paged arena set generation must be nonzero"
        );
        Self {
            revision: RevisionStamp::unstamped(),
            first_generation: generation,
            first_page: Arena::with_generation(generation).into(),
            additional_pages: Vec::new(),
            page_positions: Vec::new(),
            page_base: 0,
            current_generation: generation,
            active_count: 0,
        }
    }

    pub fn adopt(&mut self, other: Self) {
        self.revision.invalidate();
        let other_current_generation = other.current_generation;
        let other_active_count = other.active_count;
        self.insert_page(other.first_generation, other.first_page);
        for (generation, page) in other.additional_pages {
            self.insert_page(generation, page);
        }
        self.current_generation = self.current_generation.max(other_current_generation);
        self.active_count = self
            .active_count
            .checked_add(other_active_count)
            .expect("paged arena active count overflow");
    }

    #[cfg(test)]
    pub fn take_additional_pages(&mut self) -> Self {
        self.revision.invalidate();
        let mut taken = Self::with_generation(self.first_generation);
        let first_length = self.first_page.len();
        taken.additional_pages = std::mem::take(&mut self.additional_pages);
        taken.page_positions = std::mem::take(&mut self.page_positions);
        taken.page_base = std::mem::take(&mut self.page_base);
        taken.active_count = self.active_count - first_length;
        taken.current_generation = self.current_generation;
        self.current_generation = self.first_generation;
        self.active_count = first_length;
        taken
    }

    #[cfg(test)]
    pub fn adopt_additional_pages(&mut self, other: Self) {
        self.revision.invalidate();
        self.current_generation = self.current_generation.max(other.current_generation);
        if other.additional_pages.is_empty() {
            return;
        }
        if self.additional_pages.is_empty() && other.additional_pages[0].0 > self.first_generation {
            let added_count = other.active_count - other.first_page.len();
            self.additional_pages = other.additional_pages;
            self.page_positions = other.page_positions;
            self.page_base = other.page_base;
            self.active_count += added_count;
            return;
        }
        self.additional_pages.reserve(other.additional_pages.len());
        for (generation, page) in other.additional_pages {
            self.active_count += page.len();
            self.insert_page(generation, page);
        }
    }

    pub fn latest_generation(&self) -> u32 {
        self.additional_pages
            .last()
            .map_or(self.current_generation, |(generation, _)| {
                (*generation).max(self.current_generation)
            })
    }

    #[inline]
    pub fn current_generation(&self) -> u32 {
        self.current_generation
    }

    #[cfg(test)]
    pub fn take_pages_from(&mut self, generation: u32, restored_current: u32) -> Self {
        self.revision.invalidate();
        assert!(
            generation > self.first_generation,
            "split generation must exceed first generation"
        );
        let split = first_page_at_or_after(&self.additional_pages, generation);
        let mut taken = Self::with_generation(self.first_generation);
        taken.current_generation = self.current_generation.max(generation);
        if split == self.additional_pages.len() {
            self.current_generation = restored_current;
            return taken;
        }
        if split == 0 {
            let first_length = self.first_page.len();
            taken.additional_pages = std::mem::take(&mut self.additional_pages);
            taken.page_positions = std::mem::take(&mut self.page_positions);
            taken.page_base = std::mem::take(&mut self.page_base);
            taken.active_count = self.active_count - first_length;
            self.active_count = first_length;
            self.current_generation = restored_current;
            return taken;
        }
        let pages = self.additional_pages.split_off(split);
        taken.active_count = pages.iter().map(|(_, page)| page.len()).sum();
        taken.additional_pages = pages;
        taken.rebuild_generation_page_indexes();
        self.active_count -= taken.active_count;
        let kept_last_generation = self
            .additional_pages
            .last()
            .expect("non-empty kept pages")
            .0;
        let kept_span = usize::try_from(kept_last_generation - self.page_base)
            .expect("paged arena generation exceeds usize")
            .checked_add(1)
            .expect("paged arena directory exceeds usize");
        self.page_positions.truncate(kept_span);
        self.current_generation = restored_current;
        taken
    }

    pub fn begin_page(&mut self, generation: u32) {
        assert!(
            generation != 0,
            "paged arena set generation must be nonzero"
        );
        assert!(
            generation > self.first_generation,
            "paged arena extension must exceed first generation"
        );
        assert!(
            self.page_for_generation(generation).is_none(),
            "paged arena generation {generation} already exists"
        );
        self.revision.invalidate();
        self.current_generation = generation;
    }

    #[inline]
    pub fn first_generation(&self) -> u32 {
        self.first_generation
    }

    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        self.current_mut().reserve(additional);
    }

    #[inline]
    pub fn insert(&mut self, item: T) -> Handle<T> {
        self.append(item)
    }

    pub fn free(&mut self, handle: Handle<T>) -> bool {
        let freed = self.page_mut(handle).is_some_and(|page| page.free(handle));
        if freed {
            self.active_count -= 1;
        }
        freed
    }

    #[inline(always)]
    pub fn append(&mut self, item: T) -> Handle<T> {
        let handle = self.current_mut().append(item);
        self.active_count += 1;
        handle
    }

    pub fn append_to_span(&mut self, span: &mut HandleSpan<T>, item: T) -> Handle<T>
    where
        T: Clone,
    {
        if !span.is_empty() && span.start().generation() != self.current_generation {
            let existing = self
                .span(*span)
                .expect("paged arena span append requires a live range");
            let mut relocated = Vec::with_capacity(existing.len() + 1);
            relocated.extend_from_slice(existing);
            relocated.push(item);
            let new_span = self.insert_many(relocated);
            let handle = new_span.handle_at(new_span.count() - 1);
            *span = new_span;
            return handle;
        }
        let page = self.current_mut();
        let before = page.len();
        let handle = page.append_to_span(span, item);
        self.active_count += page.len() - before;
        handle
    }

    #[inline]
    pub fn insert_many(&mut self, items: impl IntoIterator<Item = T>) -> HandleSpan<T> {
        let page = self.current_mut();
        let before = page.len();
        let span = page.insert_many(items);
        self.active_count += page.len() - before;
        span
    }

    pub fn try_insert_many_with<E>(
        &mut self,
        insert_items: impl FnOnce(&mut ArenaSpanInserter<'_, T>) -> Result<(), E>,
    ) -> Result<HandleSpan<T>, E> {
        let page = self.current_mut();
        let before = page.len();
        let span = page.try_insert_many_with(insert_items)?;
        self.active_count += page.len() - before;
        Ok(span)
    }

    pub fn try_insert_many<E>(
        &mut self,
        items: impl IntoIterator<Item = Result<T, E>>,
    ) -> Result<HandleSpan<T>, E> {
        let page = self.current_mut();
        let before = page.len();
        let span = page.try_insert_many(items)?;
        self.active_count += page.len() - before;
        Ok(span)
    }

    pub fn copy_span_pair(&mut self, first: HandleSpan<T>, second: HandleSpan<T>) -> HandleSpan<T>
    where
        T: Clone,
    {
        let first_items = self.span(first).unwrap_or(&[]);
        let second_items = self.span(second).unwrap_or(&[]);
        let total = first_items.len() + second_items.len();
        if total == 0 {
            return HandleSpan::empty();
        }
        let mut values = Vec::with_capacity(total);
        values.extend_from_slice(first_items);
        values.extend_from_slice(second_items);
        self.insert_many(values)
    }

    /// Handle zero answers with the shared default; any other handle must
    /// resolve on its page (see `refuse_unresolved` in `arena.rs`).
    #[inline(always)]
    #[track_caller]
    pub fn get(&self, handle: Handle<T>) -> &T {
        if !handle.is_valid() {
            return self.first_page.dummy();
        }
        match self.page(handle) {
            Some(page) => page.get(handle),
            None => refuse_unresolved("get", handle.arena_index(), handle.generation()),
        }
    }

    #[inline]
    #[track_caller]
    pub fn get_mut(&mut self, handle: Handle<T>) -> &mut T {
        self.revision.invalidate();
        match self.page_mut(handle) {
            Some(page) => page.get_mut(handle),
            None => refuse_unresolved("get_mut", handle.arena_index(), handle.generation()),
        }
    }

    /// Writes `value` to `handle`, updating an owned single page in one lookup
    /// while skipping copy-on-write detachment on shared pages when unchanged.
    #[inline]
    #[track_caller]
    pub fn set_if_changed(&mut self, handle: Handle<T>, value: T)
    where
        T: PartialEq,
    {
        if handle.generation() == self.first_generation
            && let ArenaPage::Owned(arena) = &mut self.first_page
        {
            self.revision.invalidate();
            *arena.get_mut(handle) = value;
            return;
        }
        self.set_if_changed_slow(handle, value);
    }

    #[cold]
    #[inline(never)]
    #[track_caller]
    fn set_if_changed_slow(&mut self, handle: Handle<T>, value: T)
    where
        T: PartialEq,
    {
        if *self.get(handle) == value {
            return;
        }
        *self.get_mut(handle) = value;
    }

    #[inline]
    pub fn is_valid(&self, handle: Handle<T>) -> bool {
        self.page(handle).is_some_and(|page| page.is_valid(handle))
    }

    #[inline]
    pub fn span(&self, span: HandleSpan<T>) -> Option<&[T]> {
        if span.is_empty() {
            return Some(&[]);
        }
        self.page(span.start())?.span(span)
    }

    #[inline]
    #[track_caller]
    pub fn span_or_empty(&self, span: HandleSpan<T>) -> &[T] {
        match self.span(span) {
            Some(items) => items,
            None => refuse_unresolved_span("span_or_empty", span),
        }
    }

    #[inline]
    pub fn span_mut(&mut self, span: HandleSpan<T>) -> Option<&mut [T]> {
        if span.is_empty() {
            return Some(&mut []);
        }
        self.page_mut(span.start())?.span_mut(span)
    }

    #[inline]
    #[track_caller]
    pub fn span_mut_or_empty(&mut self, span: HandleSpan<T>) -> &mut [T] {
        match self.span_mut(span) {
            Some(items) => items,
            None => refuse_unresolved_span("span_mut_or_empty", span),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.active_count
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.active_count == 0
    }

    pub fn iter(
        &self,
    ) -> impl DoubleEndedIterator<Item = (Handle<T>, &T)> + ExactSizeIterator + std::iter::FusedIterator
    {
        PagedArenaIter {
            first_page: Some(&*self.first_page),
            additional_pages: self.additional_pages.iter(),
            front: None,
            front_remaining: 0,
            back: None,
            back_remaining: 0,
            remaining: self.active_count,
        }
    }

    pub fn for_each_mut(&mut self, mut visit: impl FnMut(Handle<T>, &mut T)) {
        self.revision.invalidate();
        self.first_page.for_each_mut(&mut visit);
        for (_, page) in &mut self.additional_pages {
            page.for_each_mut(&mut visit);
        }
    }

    #[inline]
    pub fn rewind_appended(&mut self, frontier: PagedArenaFrontier<T>) {
        if self.current_generation == frontier.generation
            && self.current_generation == self.first_generation
            && self.first_page.append_epoch().is_some()
            && self.first_page.storage_slice().len() + 1 == frontier.next_arena_index as usize
        {
            return;
        }
        self.rewind_appended_slow(frontier);
    }

    #[cold]
    #[inline(never)]
    fn rewind_appended_slow(&mut self, frontier: PagedArenaFrontier<T>) {
        assert_eq!(
            self.current_generation, frontier.generation,
            "append rewind cannot cross a published page"
        );
        let length = frontier
            .next_arena_index
            .checked_sub(1)
            .and_then(|value| usize::try_from(value).ok())
            .expect("arena frontier length exceeds usize");
        let Some(current_page) = self.current() else {
            assert_eq!(length, 0, "append rewind exceeds page");
            return;
        };
        assert!(
            current_page.append_epoch().is_some(),
            "append rewind requires an unretired arena"
        );
        let removed = current_page
            .storage_slice()
            .len()
            .checked_sub(length)
            .expect("append rewind exceeds page");
        if removed != 0 {
            self.current_mut().rewind_appended(length);
            self.active_count -= removed;
        }
    }

    pub fn span_since(&self, frontier: PagedArenaFrontier<T>) -> HandleSpan<T> {
        let end = self.frontier();
        if frontier.generation > end.generation {
            return HandleSpan::empty();
        }
        let start = if frontier.generation == end.generation {
            frontier.next_arena_index
        } else {
            1
        };
        let count = end.next_arena_index.saturating_sub(start);
        if count == 0 {
            HandleSpan::empty()
        } else {
            HandleSpan::from_parts(Handle::from_parts(start, end.generation), count)
        }
    }

    #[inline]
    pub fn reset_retain_capacity(&mut self) {
        self.revision.invalidate();
        self.first_page.reset_retain_capacity();
        self.additional_pages.clear();
        self.page_positions.clear();
        self.page_base = 0;
        self.current_generation = self.first_generation;
        self.active_count = 0;
    }

    #[inline]
    pub fn reset_retain_capacity_with_generation(&mut self, generation: u32) {
        assert!(
            generation != 0,
            "paged arena set generation must be nonzero"
        );
        self.revision.invalidate();
        self.first_generation = generation;
        self.first_page
            .reset_retain_capacity_with_generation(generation);
        self.additional_pages.clear();
        self.page_positions.clear();
        self.page_base = 0;
        self.current_generation = generation;
        self.active_count = 0;
    }

    #[inline]
    pub fn revision(&self) -> u64 {
        self.revision.get()
    }

    pub fn handle_of(&self, item: &T) -> Option<Handle<T>> {
        self.pages().find_map(|page| page.handle_of(item))
    }

    fn pages(&self) -> impl Iterator<Item = &Arena<T>> {
        std::iter::once(&*self.first_page)
            .chain(self.additional_pages.iter().map(|(_, page)| &**page))
    }

    pub fn page_count(&self) -> usize {
        usize::try_from(self.current_generation - self.first_generation)
            .ok()
            .and_then(|offset| offset.checked_add(1))
            .expect("paged arena page count overflow")
    }

    #[inline]
    pub fn frontier(&self) -> PagedArenaFrontier<T> {
        let slot_count = if self.current_generation == self.first_generation {
            self.first_page.storage_slice().len()
        } else {
            self.current_additional_length()
        };
        let next_arena_index = slot_count
            .checked_add(1)
            .and_then(|index| u32::try_from(index).ok())
            .expect("paged arena frontier index overflow");
        PagedArenaFrontier {
            generation: self.current_generation,
            next_arena_index,
            marker: PhantomData,
        }
    }

    #[cold]
    #[inline(never)]
    fn current_additional_length(&self) -> usize {
        self.page_for_generation(self.current_generation)
            .map_or(0, |page| page.storage_slice().len())
    }

    #[inline]
    fn current(&self) -> Option<&Arena<T>> {
        self.page_for_generation(self.current_generation)
    }

    #[inline(always)]
    fn current_mut(&mut self) -> &mut Arena<T> {
        self.revision.invalidate();
        let generation = self.current_generation;
        if generation == self.first_generation {
            return &mut self.first_page;
        }
        self.current_additional_mut(generation)
    }

    #[cold]
    #[inline(never)]
    fn current_additional_mut(&mut self, generation: u32) -> &mut Arena<T> {
        let page_index = match self.page_index_for_generation(generation) {
            Some(page_index) => page_index,
            None => self.insert_page(generation, Arena::with_generation(generation).into()),
        };
        &mut self.additional_pages[page_index].1
    }

    #[inline(always)]
    fn page(&self, handle: Handle<T>) -> Option<&Arena<T>> {
        self.page_for_generation(handle.generation())
    }

    #[inline]
    fn page_mut(&mut self, handle: Handle<T>) -> Option<&mut Arena<T>> {
        self.page_for_generation_mut(handle.generation())
    }

    #[inline(always)]
    fn page_for_generation(&self, generation: u32) -> Option<&Arena<T>> {
        if generation == self.first_generation {
            return Some(&self.first_page);
        }
        let page_index = self.page_index_for_generation(generation)?;
        Some(&self.additional_pages[page_index].1)
    }

    #[inline]
    fn page_for_generation_mut(&mut self, generation: u32) -> Option<&mut Arena<T>> {
        self.revision.invalidate();
        if generation == self.first_generation {
            return Some(&mut self.first_page);
        }
        self.page_for_additional_generation_mut(generation)
    }

    #[cold]
    #[inline(never)]
    fn page_for_additional_generation_mut(&mut self, generation: u32) -> Option<&mut Arena<T>> {
        let page_index = self.page_index_for_generation(generation)?;
        Some(&mut self.additional_pages[page_index].1)
    }

    #[inline(always)]
    fn page_index_for_generation(&self, generation: u32) -> Option<usize> {
        let generation_offset = generation.checked_sub(self.page_base)?;
        let one_based_page_index = *self.page_positions.get(generation_offset as usize)?;
        (one_based_page_index as usize).checked_sub(1)
    }

    fn remember_page_index(&mut self, generation: u32, page_index: usize) {
        let generation_offset = usize::try_from(generation - self.page_base)
            .expect("paged arena generation exceeds usize");
        if self.page_positions.len() <= generation_offset {
            self.page_positions.resize(generation_offset + 1, 0);
        }
        self.page_positions[generation_offset] =
            u32::try_from(page_index + 1).expect("paged arena page roster overflow");
    }

    fn rebuild_generation_page_indexes(&mut self) {
        self.page_positions.clear();
        let Some(&(first_generation, _)) = self.additional_pages.first() else {
            self.page_base = 0;
            return;
        };
        let last_generation = self.additional_pages.last().expect("non-empty pages").0;
        self.page_base = first_generation;
        let generation_count = usize::try_from(last_generation - first_generation)
            .expect("paged arena generation exceeds usize")
            .checked_add(1)
            .expect("paged arena directory exceeds usize");
        self.page_positions.resize(generation_count, 0);
        for (page_index, &(generation, _)) in self.additional_pages.iter().enumerate() {
            let generation_offset = usize::try_from(generation - first_generation)
                .expect("paged arena generation exceeds usize");
            self.page_positions[generation_offset] =
                u32::try_from(page_index + 1).expect("paged arena page roster overflow");
        }
    }

    fn insert_page(&mut self, generation: u32, page: ArenaPage<T>) -> usize {
        self.revision.invalidate();
        assert!(
            generation > self.first_generation,
            "additional page generation must exceed first generation"
        );
        if self
            .additional_pages
            .last()
            .is_none_or(|(last_generation, _)| *last_generation < generation)
        {
            self.additional_pages.push((generation, page));
            let page_index = self.additional_pages.len() - 1;
            if page_index == 0 {
                self.page_positions.clear();
                self.page_base = generation;
            }
            self.remember_page_index(generation, page_index);
            return page_index;
        }
        let last_index = self.additional_pages.len() - 1;
        match search_generation_page(&self.additional_pages[..last_index], generation) {
            Ok(_) => panic!("paged arena generation {generation} already exists"),
            Err(page_index) => {
                self.additional_pages.insert(page_index, (generation, page));
                self.rebuild_generation_page_indexes();
                page_index
            }
        }
    }
}

// Check the first and last pages before binary-searching the interior so
// boundary lookups avoid binary search overhead on small page lists.
#[inline]
#[cfg(test)]
fn first_page_at_or_after<P>(pages: &[(u32, P)], generation: u32) -> usize {
    let Some((first_generation, _)) = pages.first() else {
        return 0;
    };
    if *first_generation >= generation {
        return 0;
    }
    let last_index = pages.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if pages[last_index].0 < generation {
        return pages.len();
    }
    if last_index == 1 || pages[last_index - 1].0 < generation {
        return last_index;
    }
    1 + pages[1..last_index].partition_point(|(page_generation, _)| *page_generation < generation)
}

#[inline]
fn search_generation_page<P>(pages: &[(u32, P)], generation: u32) -> Result<usize, usize> {
    let Some((first_generation, _)) = pages.first() else {
        return Err(0);
    };
    match first_generation.cmp(&generation) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = pages.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match pages[last_index].0.cmp(&generation) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(pages.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match pages[1..last_index]
                .binary_search_by_key(&generation, |(page_generation, _)| *page_generation)
            {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

impl<T: Default> Default for PagedArenaSet<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> record_storage::Record for PagedArenaFrontier<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.generation.write(output)?;
        self.next_arena_index.write(output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let generation = u32::read(input)?;
        let next_arena_index = u32::read(input)?;
        if generation == 0 || next_arena_index == 0 {
            return Err(input.error("paged arena frontier has an invalid coordinate"));
        }
        Ok(Self {
            generation,
            next_arena_index,
            marker: PhantomData,
        })
    }
}

impl<T: Default + Clone + record_storage::Record + 'static> record_storage::Record
    for PagedArenaSet<T>
{
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.first_generation.write(output)?;
            self.first_page.write(output)?;
            self.additional_pages.write(output)?;
            self.current_generation.write(output)?;
            self.active_count.write(output)?;
            self.first_page.dummy().write(output)
        })
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let mut result = Self {
                revision: RevisionStamp::unstamped(),
                first_generation: u32::read(input)?,
                first_page: ArenaPage::read(input)?,
                additional_pages: Vec::read(input)?,
                page_positions: Vec::new(),
                page_base: 0,
                current_generation: u32::read(input)?,
                active_count: usize::read(input)?,
            };
            let _dummy = T::read(input)?;
            if result.first_generation == 0
                || result.current_generation < result.first_generation
                || result.first_page.storage_view().fresh_generation != result.first_generation
            {
                return Err(input.error("paged arena has an invalid first or current page"));
            }
            let mut previous_generation = result.first_generation;
            let mut counted_active = result.first_page.len();
            for (generation, page) in &result.additional_pages {
                if *generation <= previous_generation {
                    return Err(
                        input.error("paged arena page generations are not strictly ordered")
                    );
                }
                if page.storage_view().fresh_generation != *generation {
                    return Err(input.error("paged arena slot disagrees with its page generation"));
                }
                counted_active = counted_active.checked_add(page.len()).ok_or_else(|| {
                    input.error("paged arena live row count disagrees with its pages")
                })?;
                previous_generation = *generation;
            }
            if counted_active != result.active_count {
                return Err(input.error("paged arena live row count disagrees with its pages"));
            }
            let span = match (
                result.additional_pages.first(),
                result.additional_pages.last(),
            ) {
                (Some((first, _)), Some((last, _))) => u64::from(last - first) + 1,
                _ => 0,
            };
            input.allocate(
                usize::try_from(span)
                    .ok()
                    .and_then(|span| span.checked_mul(std::mem::size_of::<u32>()))
                    .ok_or_else(|| input.error("paged arena directory exceeds usize"))?,
            )?;
            result.rebuild_generation_page_indexes();
            Ok(result)
        })
    }
}

struct PagedArenaIter<'a, T: Default> {
    first_page: Option<&'a Arena<T>>, // Taken once when the front or back reaches page 0.
    additional_pages: std::slice::Iter<'a, (u32, ArenaPage<T>)>, // Unopened middle pages.
    front: Option<ArenaIter<'a, T>>,  // Active front page iterator.
    front_remaining: usize, // Live rows left in `front`; lets `nth` skip whole pages in O(1).
    back: Option<ArenaIter<'a, T>>, // Active back page iterator.
    back_remaining: usize,  // Live rows left in `back`; lets `nth_back` skip whole pages in O(1).
    remaining: usize,       // Exact live rows remaining across all pages.
}

impl<'a, T: Default> Iterator for PagedArenaIter<'a, T> {
    type Item = (Handle<T>, &'a T);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(front) = &mut self.front {
                if let Some(item) = front.next() {
                    self.front_remaining -= 1;
                    self.remaining -= 1;
                    return Some(item);
                }
                self.front = None;
                self.front_remaining = 0;
            }
            if let Some(first) = self.first_page.take() {
                let page_length = first.len();
                if page_length != 0 {
                    self.front = Some(first.iter());
                    self.front_remaining = page_length;
                }
                continue;
            }
            if let Some((_, page)) = self.additional_pages.next() {
                let page_length = page.len();
                if page_length != 0 {
                    self.front = Some(page.iter());
                    self.front_remaining = page_length;
                }
                continue;
            }
            if let Some(back) = &mut self.back {
                if let Some(item) = back.next() {
                    self.back_remaining -= 1;
                    self.remaining -= 1;
                    return Some(item);
                }
                self.back = None;
                self.back_remaining = 0;
            }
            return None;
        }
    }

    fn nth(&mut self, mut skip_count: usize) -> Option<Self::Item> {
        if skip_count >= self.remaining {
            self.first_page = None;
            self.additional_pages = [].iter();
            self.front = None;
            self.front_remaining = 0;
            self.back = None;
            self.back_remaining = 0;
            self.remaining = 0;
            return None;
        }
        loop {
            if let Some(front) = &mut self.front {
                if skip_count < self.front_remaining {
                    let item = front.nth(skip_count);
                    self.front_remaining -= skip_count + 1;
                    self.remaining -= skip_count + 1;
                    if self.front_remaining == 0 {
                        self.front = None;
                    }
                    return item;
                }
                skip_count -= self.front_remaining;
                self.remaining -= self.front_remaining;
                self.front_remaining = 0;
                self.front = None;
            }
            if let Some(first) = self.first_page.take() {
                let page_length = first.len();
                if skip_count < page_length {
                    let mut page_iterator = first.iter();
                    let item = page_iterator.nth(skip_count);
                    self.front_remaining = page_length - (skip_count + 1);
                    self.front = (self.front_remaining != 0).then_some(page_iterator);
                    self.remaining -= skip_count + 1;
                    return item;
                }
                skip_count -= page_length;
                self.remaining -= page_length;
                continue;
            }
            if let Some((_, page)) = self.additional_pages.next() {
                let page_length = page.len();
                if skip_count < page_length {
                    let mut page_iterator = page.iter();
                    let item = page_iterator.nth(skip_count);
                    self.front_remaining = page_length - (skip_count + 1);
                    self.front = (self.front_remaining != 0).then_some(page_iterator);
                    self.remaining -= skip_count + 1;
                    return item;
                }
                skip_count -= page_length;
                self.remaining -= page_length;
                continue;
            }
            if let Some(back) = &mut self.back {
                if skip_count < self.back_remaining {
                    let item = back.nth(skip_count);
                    self.back_remaining -= skip_count + 1;
                    self.remaining -= skip_count + 1;
                    if self.back_remaining == 0 {
                        self.back = None;
                    }
                    return item;
                }
                self.remaining -= self.back_remaining;
                self.back_remaining = 0;
                self.back = None;
            }
            return None;
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<'a, T: Default> DoubleEndedIterator for PagedArenaIter<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(back) = &mut self.back {
                if let Some(item) = back.next_back() {
                    self.back_remaining -= 1;
                    self.remaining -= 1;
                    return Some(item);
                }
                self.back = None;
                self.back_remaining = 0;
            }
            if let Some((_, page)) = self.additional_pages.next_back() {
                let page_length = page.len();
                if page_length != 0 {
                    self.back = Some(page.iter());
                    self.back_remaining = page_length;
                }
                continue;
            }
            if let Some(first) = self.first_page.take() {
                let page_length = first.len();
                if page_length != 0 {
                    self.back = Some(first.iter());
                    self.back_remaining = page_length;
                }
                continue;
            }
            if let Some(front) = &mut self.front {
                if let Some(item) = front.next_back() {
                    self.front_remaining -= 1;
                    self.remaining -= 1;
                    return Some(item);
                }
                self.front = None;
                self.front_remaining = 0;
            }
            return None;
        }
    }

    fn nth_back(&mut self, mut skip_count: usize) -> Option<Self::Item> {
        if skip_count >= self.remaining {
            self.first_page = None;
            self.additional_pages = [].iter();
            self.front = None;
            self.front_remaining = 0;
            self.back = None;
            self.back_remaining = 0;
            self.remaining = 0;
            return None;
        }
        loop {
            if let Some(back) = &mut self.back {
                if skip_count < self.back_remaining {
                    let item = back.nth_back(skip_count);
                    self.back_remaining -= skip_count + 1;
                    self.remaining -= skip_count + 1;
                    if self.back_remaining == 0 {
                        self.back = None;
                    }
                    return item;
                }
                skip_count -= self.back_remaining;
                self.remaining -= self.back_remaining;
                self.back_remaining = 0;
                self.back = None;
            }
            if let Some((_, page)) = self.additional_pages.next_back() {
                let page_length = page.len();
                if skip_count < page_length {
                    let mut page_iterator = page.iter();
                    let item = page_iterator.nth_back(skip_count);
                    self.back_remaining = page_length - (skip_count + 1);
                    self.back = (self.back_remaining != 0).then_some(page_iterator);
                    self.remaining -= skip_count + 1;
                    return item;
                }
                skip_count -= page_length;
                self.remaining -= page_length;
                continue;
            }
            if let Some(first) = self.first_page.take() {
                let page_length = first.len();
                if skip_count < page_length {
                    let mut page_iterator = first.iter();
                    let item = page_iterator.nth_back(skip_count);
                    self.back_remaining = page_length - (skip_count + 1);
                    self.back = (self.back_remaining != 0).then_some(page_iterator);
                    self.remaining -= skip_count + 1;
                    return item;
                }
                skip_count -= page_length;
                self.remaining -= page_length;
                continue;
            }
            if let Some(front) = &mut self.front {
                if skip_count < self.front_remaining {
                    let item = front.nth_back(skip_count);
                    self.front_remaining -= skip_count + 1;
                    self.remaining -= skip_count + 1;
                    if self.front_remaining == 0 {
                        self.front = None;
                    }
                    return item;
                }
                self.remaining -= self.front_remaining;
                self.front_remaining = 0;
                self.front = None;
            }
            return None;
        }
    }
}

impl<T: Default> ExactSizeIterator for PagedArenaIter<'_, T> {
    #[inline]
    fn len(&self) -> usize {
        self.remaining
    }
}

impl<T: Default> std::iter::FusedIterator for PagedArenaIter<'_, T> {}

#[cfg(test)]
mod tests;
