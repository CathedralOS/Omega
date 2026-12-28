// Absolute-slot append-paged arena (`RetainedArena<T>`). We present one
// 1-based slot space across a sequence of closed `RetainedPage<T>`s in
// `directory` plus one active `appended: Arc<Arena<T>>` starting at `start`.
// On `clone()`, both forks share `directory` and `appended` through `Arc`. The
// first append on a shared fork calls `prepare_append()`, sealing the non-empty
// `appended` page into `directory` and opening a fresh private append page at
// the new `start`, so continuations never copy retained rows or renumber
// existing handles.
//
// `RetainedDirectory::page_by_slot` maps each closed 0-based slot to its page
// index in O(1); closed slots keep their page association even after retirement
// while each page's `Arena` stays authoritative for occupancy and generation.
// Editing or retiring a row detaches only its owning page via `Arc::make_mut`.
// Every issued `HandleSpan` lives inside one page; `append_to_span` relocates
// a closed-page span into `appended` rather than spanning a page boundary.

// Retired slots are never reused (`insert` always delegates to `append`) so
// absolute slot coordinates stay monotonic across forks. If a caller needs
// slot reuse or per-record copy-on-write without detaching an entire page on
// a single write, use `RootedArena`.

// Unit tests live in `retained/tests.rs`.

use std::sync::Arc;

use crate::arena::{RevisionStamp, refuse_unresolved, refuse_unresolved_span};
use crate::{Arena, Handle, HandleSpan};

#[derive(Debug, PartialEq, Eq)]
struct RetainedPage<T> {
    start: usize,        // 0-based absolute slot offset of `rows[0]`.
    rows: Arc<Arena<T>>, // Non-empty closed page shared across forks until detached on write.
}

impl<T> Clone for RetainedPage<T> {
    fn clone(&self) -> Self {
        Self {
            start: self.start,
            rows: Arc::clone(&self.rows),
        }
    }
}

/// Closed slots retain their page association even after a row is retired.
/// The page still checks occupancy and generation; this directory only finds it.
#[derive(Debug, Default)]
struct RetainedDirectory<T> {
    pages: Vec<RetainedPage<T>>, // Non-empty closed pages in strictly contiguous slot order.
    page_by_slot: Vec<u32>,      // Maps each closed 0-based slot `< start` to its index in `pages`.
}

impl<T> Clone for RetainedDirectory<T> {
    fn clone(&self) -> Self {
        Self {
            pages: self.pages.clone(),
            page_by_slot: self.page_by_slot.clone(),
        }
    }
}

/// Absolute-slot tables whose continuations share retained rows and own their
/// appends. Rewriting an existing row detaches its page, not the append output
/// of other continuations. Retired slots are not reused.
///
/// Issued spans always fit in one page. A caller must extend a span through
/// `append_to_span`, not manufacture a span across retained and appended rows.
#[derive(Debug, Clone)]
pub struct RetainedArena<T> {
    directory: Arc<RetainedDirectory<T>>, // Shared closed pages and their 0-based slot lookup table.
    appended: Arc<Arena<T>>, // Active tail page starting at `start`; sealed into `directory` if shared on append.
    start: usize, // Total physical slots across `directory.pages`; equals `directory.page_by_slot.len()`.
    revision: RevisionStamp, // Process-unique stamp of logical contents (unaffected by `finish_append_page`).
    rewrite_revision: u64,   // Monotonic counter bumped on in-place edits, frees, and resets.
    append_only: bool,       // True while no row has been retired; gates `append_epoch()`.
    retired: usize,          // Total retired slots across `directory.pages` and `appended`.
}

impl<T: Default> Default for RetainedArena<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Default> RetainedArena<T> {
    pub fn new() -> Self {
        Self {
            directory: Arc::new(RetainedDirectory::default()),
            appended: Arc::new(Arena::new()),
            start: 0,
            revision: RevisionStamp::unstamped(),
            rewrite_revision: 0,
            append_only: true,
            retired: 0,
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        let mut rows = Self::new();
        rows.reserve(capacity);
        rows
    }
}

#[derive(Clone, record_storage::Record)]
pub struct RetainedArenaSplitHeader<T> {
    pages: Vec<(usize, T, Option<crate::ArenaSlotStorage>, u32, bool, usize)>,
    appended: (T, Option<crate::ArenaSlotStorage>, u32, bool, usize),
    start: usize,
}

fn write_optional_reference<T: record_storage::Record>(
    value: Option<&T>,
    output: &mut record_storage::RecordWriter,
) -> Result<(), record_storage::RecordError> {
    use record_storage::Record;
    output.record(|output| match value {
        None => 0u8.write(output),
        Some(value) => {
            1u8.write(output)?;
            value.write(output)
        }
    })
}

impl<T: Default + record_storage::Record> RetainedArena<T> {
    // Split serialization separates page metadata (`write_split_header`) from
    // row ranges (`write_split_range`) so callers can stream or chunk large
    // tables and reconstruct them in one pass via `from_split_parts`.
    pub fn split_item_count(&self) -> usize {
        self.start + self.appended.storage_slice().len()
    }

    pub fn write_split_header(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        output.record(|output| {
            output.record(|output| {
                output.sequence(self.directory.pages.len())?;
                for page in &self.directory.pages {
                    let view = page.rows.storage_view();
                    page.start.write(output)?;
                    view.dummy.write(output)?;
                    write_optional_reference(view.slots, output)?;
                    view.fresh_generation.write(output)?;
                    view.fresh.write(output)?;
                    view.items.len().write(output)?;
                }
                Ok(())
            })?;
            let view = self.appended.storage_view();
            view.dummy.write(output)?;
            write_optional_reference(view.slots, output)?;
            view.fresh_generation.write(output)?;
            view.fresh.write(output)?;
            view.items.len().write(output)?;
            self.start.write(output)
        })
    }

    pub fn write_split_range(
        &self,
        range: std::ops::Range<usize>,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        if range.start > range.end || range.end > self.split_item_count() {
            return Err(output.error("retained arena split range out of bounds"));
        }
        let requested_row_count = range.end - range.start;
        output.record(|output| {
            output.sequence(requested_row_count)?;
            if requested_row_count == 0 {
                return Ok(());
            }
            let first_page = self.first_page_index(range.start);
            for page in &self.directory.pages[first_page..] {
                if page.start >= range.end {
                    break;
                }
                let page_rows = page.rows.storage_slice();
                let overlap_start_row = range.start.max(page.start);
                let overlap_end_row = range.end.min(page.start + page_rows.len());
                if overlap_start_row < overlap_end_row {
                    for row in
                        &page_rows[overlap_start_row - page.start..overlap_end_row - page.start]
                    {
                        row.write(output)?;
                    }
                }
            }
            if range.end > self.start {
                let page_rows = self.appended.storage_slice();
                let overlap_start_row = range.start.max(self.start);
                let overlap_end_row = range.end.min(self.start + page_rows.len());
                if overlap_start_row < overlap_end_row {
                    for row in
                        &page_rows[overlap_start_row - self.start..overlap_end_row - self.start]
                    {
                        row.write(output)?;
                    }
                }
            }
            Ok(())
        })
    }

    pub fn read_split_header<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<RetainedArenaSplitHeader<T>, record_storage::RecordError> {
        use record_storage::Record;
        RetainedArenaSplitHeader::<T>::read(input)
    }

    pub fn from_split_parts(
        header: RetainedArenaSplitHeader<T>,
        mut items: Vec<T>,
    ) -> Result<Self, &'static str> {
        let total_expected = header
            .pages
            .iter()
            .try_fold(0usize, |total, page| total.checked_add(page.5))
            .and_then(|total| total.checked_add(header.appended.4))
            .ok_or("retained arena split item count overflow")?;
        if items.len() != total_expected {
            return Err("retained arena split item count mismatch");
        }
        let mut pages = Vec::with_capacity(header.pages.len());
        let mut expected = 0usize;
        let mut append_only = true;
        let mut retired = 0usize;
        let (dummy, slots, fresh_generation, fresh, appended_length) = header.appended;
        let appended_items = if header.pages.is_empty() {
            items
        } else {
            let mut drain = items.drain(..);
            for (start, dummy, slots, fresh_generation, fresh, page_length) in header.pages {
                if start != expected || page_length == 0 {
                    return Err("retained arena pages have invalid slot ranges");
                }
                let page_items: Vec<T> = drain.by_ref().take(page_length).collect();
                let arena = Arena::from_storage(dummy, page_items, slots, fresh_generation, fresh)?;
                append_only &= arena.append_epoch().is_some();
                retired += arena.storage_slice().len() - arena.len();
                expected = expected
                    .checked_add(page_length)
                    .ok_or("retained arena slot overflow")?;
                pages.push(RetainedPage {
                    start,
                    rows: Arc::new(arena),
                });
            }
            drain.by_ref().take(appended_length).collect()
        };
        let appended = Arc::new(Arena::from_storage(
            dummy,
            appended_items,
            slots,
            fresh_generation,
            fresh,
        )?);
        let start = header.start;
        if start != expected
            || start
                .checked_add(appended.storage_slice().len())
                .is_none_or(|length| length > u32::MAX as usize)
        {
            return Err("retained arena append range is invalid");
        }
        append_only &= appended.append_epoch().is_some();
        retired += appended.storage_slice().len() - appended.len();
        let mut page_by_slot = Vec::with_capacity(start);
        for (position, page) in pages.iter().enumerate() {
            let position = u32::try_from(position).map_err(|_| "retained arena page overflow")?;
            page_by_slot.resize(page.start + page.rows.storage_slice().len(), position);
        }
        Ok(Self {
            directory: Arc::new(RetainedDirectory {
                pages,
                page_by_slot,
            }),
            appended,
            start,
            revision: RevisionStamp::unstamped(),
            rewrite_revision: 0,
            append_only,
            retired,
        })
    }
}

impl<T: Default> RetainedArena<T> {
    /// An append after a fork starts a private page, rather than making an
    /// independent copy of the retained rows. Read-only forks allocate no rows.
    fn prepare_append(&mut self) {
        if Arc::strong_count(&self.appended) == 1 {
            return;
        }
        let length = self.appended.storage_slice().len();
        let generation = self.appended.storage_view().fresh_generation;
        if length == 0 {
            self.appended = Arc::new(Arena::with_generation(generation));
            return;
        }
        self.finish_append_page();
    }

    /// Keep a completed owner's rows separate from the next owner's output.
    /// Empty tails need no page, and moving a page changes neither handles
    /// nor the table's logical revision.
    pub fn finish_append_page(&mut self) {
        let length = self.appended.storage_slice().len();
        if length == 0 {
            return;
        }
        let generation = self.appended.storage_view().fresh_generation;
        let end = self
            .start
            .checked_add(length)
            .filter(|end| *end <= u32::MAX as usize)
            .expect("retained arena slot overflow");
        let directory = Arc::make_mut(&mut self.directory);
        let position =
            u32::try_from(directory.pages.len()).expect("retained arena page count overflow");
        directory.pages.push(RetainedPage {
            start: self.start,
            rows: std::mem::replace(
                &mut self.appended,
                Arc::new(Arena::with_generation(generation)),
            ),
        });
        directory.page_by_slot.resize(end, position);
        self.start = end;
    }

    #[inline]
    fn storage_len(&self) -> usize {
        self.start + self.appended.storage_slice().len()
    }

    #[inline]
    fn page_position(&self, slot: usize) -> Option<usize> {
        self.directory
            .page_by_slot
            .get(slot)
            .map(|position| *position as usize)
    }

    #[inline]
    fn first_page_index(&self, slot: usize) -> usize {
        if slot < self.start {
            self.page_position(slot)
                .unwrap_or(self.directory.pages.len())
        } else {
            self.directory.pages.len()
        }
    }

    #[inline]
    fn local(handle: Handle<T>, start: usize) -> Handle<T> {
        Handle::from_parts(
            handle
                .arena_index()
                .saturating_sub(u32::try_from(start).expect("retained arena slot overflow")),
            handle.generation(),
        )
    }

    #[inline]
    fn absolute(handle: Handle<T>, start: usize) -> Handle<T> {
        if !handle.is_valid() {
            return handle;
        }
        Handle::from_parts(
            handle
                .arena_index()
                .checked_add(u32::try_from(start).expect("retained arena slot overflow"))
                .expect("retained arena slot overflow"),
            handle.generation(),
        )
    }

    #[inline]
    fn absolute_span(span: HandleSpan<T>, start: usize) -> HandleSpan<T> {
        HandleSpan::from_parts(Self::absolute(span.start(), start), span.count())
    }

    #[inline]
    fn local_span(span: HandleSpan<T>, start: usize) -> HandleSpan<T> {
        HandleSpan::from_parts(Self::local(span.start(), start), span.count())
    }

    #[inline]
    fn page(&self, handle: Handle<T>) -> Option<(usize, &Arena<T>)> {
        let slot = usize::try_from(handle.arena_index().checked_sub(1)?).ok()?;
        if slot >= self.start {
            return Some((self.start, &self.appended));
        }
        let page = &self.directory.pages[self.page_position(slot)?];
        Some((page.start, &page.rows))
    }

    #[inline]
    pub fn revision(&self) -> u64 {
        self.revision.get()
    }

    pub fn append_epoch(&self) -> Option<(u64, usize)> {
        self.append_only
            .then_some((self.rewrite_revision, self.storage_len()))
    }

    pub fn reserve(&mut self, additional: usize) {
        self.prepare_append();
        Arc::get_mut(&mut self.appended)
            .expect("private append page")
            .reserve(additional);
    }

    pub fn insert(&mut self, value: T) -> Handle<T> {
        self.append(value)
    }

    pub fn append(&mut self, value: T) -> Handle<T> {
        self.revision.invalidate();
        self.prepare_append();
        Self::absolute(
            Arc::get_mut(&mut self.appended)
                .expect("private append page")
                .append(value),
            self.start,
        )
    }

    pub fn insert_many(&mut self, values: impl IntoIterator<Item = T>) -> HandleSpan<T> {
        self.revision.invalidate();
        self.prepare_append();
        Self::absolute_span(
            Arc::get_mut(&mut self.appended)
                .expect("private append page")
                .insert_many(values),
            self.start,
        )
    }

    pub fn try_insert_many<E>(
        &mut self,
        values: impl IntoIterator<Item = Result<T, E>>,
    ) -> Result<HandleSpan<T>, E> {
        self.revision.invalidate();
        self.prepare_append();
        Arc::get_mut(&mut self.appended)
            .expect("private append page")
            .try_insert_many(values)
            .map(|span| Self::absolute_span(span, self.start))
    }

    #[inline]
    pub fn try_get(&self, handle: Handle<T>) -> Option<&T> {
        let (start, page) = self.page(handle)?;
        page.try_get(Self::local(handle, start))
    }

    #[inline]
    #[track_caller]
    pub fn get(&self, handle: Handle<T>) -> &T {
        if !handle.is_valid() {
            return self.appended.dummy();
        }
        match self.try_get(handle) {
            Some(row) => row,
            None => refuse_unresolved("get", handle.arena_index(), handle.generation()),
        }
    }

    #[inline]
    pub fn is_valid(&self, handle: Handle<T>) -> bool {
        self.try_get(handle).is_some()
    }

    pub fn span(&self, span: HandleSpan<T>) -> Option<&[T]> {
        if span.is_empty() {
            return Some(&[]);
        }
        let (start, page) = self.page(span.start())?;
        page.span(Self::local_span(span, start))
    }

    #[track_caller]
    pub fn span_or_empty(&self, span: HandleSpan<T>) -> &[T] {
        match self.span(span) {
            Some(rows) => rows,
            None => refuse_unresolved_span("span_or_empty", span),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.storage_len() - self.retired
    }

    /// Whether every retained and append page fits a consumer's row bound.
    /// Checks physical slots, including any retired rows; decoding must not
    /// hide an oversized copy-on-write allocation behind a small live count.
    pub fn pages_fit(&self, maximum_rows: usize) -> bool {
        self.appended.storage_slice().len() <= maximum_rows
            && self
                .directory
                .pages
                .iter()
                .all(|page| page.rows.storage_slice().len() <= maximum_rows)
    }

    /// Dense rows that can issue further spans in their existing generation.
    /// The empty append page matters too: its next handle must keep the same
    /// generation as retained rows, rather than only looking equal today.
    pub fn has_dense_generation(&self) -> bool {
        if self.retired != 0 {
            return false;
        }
        let generation = self.appended.storage_view().fresh_generation;
        let page_matches = |page: &Arena<T>| {
            let storage = page.storage_view();
            match storage.slots {
                None => storage.items.is_empty() || storage.fresh_generation == generation,
                Some(slots) => {
                    slots.occupied.iter().all(|&occupied| occupied)
                        && slots
                            .generations
                            .iter()
                            .all(|&row_generation| row_generation == generation)
                }
            }
        };
        page_matches(&self.appended)
            && self
                .directory
                .pages
                .iter()
                .all(|page| page_matches(&page.rows))
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn iter(&self) -> impl Iterator<Item = (Handle<T>, &T)> {
        self.iter_from(0)
    }

    pub fn iter_from(&self, slot: usize) -> impl Iterator<Item = (Handle<T>, &T)> {
        let first_page = self.first_page_index(slot);
        self.directory.pages[first_page..]
            .iter()
            .map(|page| (page.start, page.rows.as_ref()))
            .chain(std::iter::once((self.start, self.appended.as_ref())))
            .filter(move |(start, page)| *start + page.storage_slice().len() > slot)
            .flat_map(move |(start, page)| {
                page.iter_from(slot.saturating_sub(start))
                    .map(move |(handle, row)| (Self::absolute(handle, start), row))
            })
    }

    /// Find a partition in stored rows without flattening retained pages.
    /// As with a slice partition, the caller supplies a partitioned predicate;
    /// retired slots still occupy their original storage positions.
    pub fn partition_point(&self, mut predicate: impl FnMut(&T) -> bool) -> usize {
        let page = first_sorted_index_by(&self.directory.pages, |page| {
            predicate(
                page.rows
                    .storage_slice()
                    .last()
                    .expect("retained page is nonempty"),
            )
        });
        match self.directory.pages.get(page) {
            Some(page) => page.start + first_sorted_index_by(page.rows.storage_slice(), predicate),
            None => self.start + first_sorted_index_by(self.appended.storage_slice(), predicate),
        }
    }

    fn page_stored_rows(page: &Arena<T>) -> impl Iterator<Item = (&T, u32, bool)> {
        let storage = page.storage_view();
        storage.items.iter().enumerate().map(move |(slot, row)| {
            let generation = storage
                .slots
                .map_or(storage.fresh_generation, |slots| slots.generations[slot]);
            let occupied = storage.slots.is_none_or(|slots| slots.occupied[slot]);
            (row, generation, occupied)
        })
    }

    fn stored_rows(&self) -> impl Iterator<Item = (&T, u32, bool)> {
        self.directory
            .pages
            .iter()
            .map(|page| page.rows.as_ref())
            .chain(std::iter::once(self.appended.as_ref()))
            .flat_map(Self::page_stored_rows)
    }

    fn stored_rows_from(&self, slot: usize) -> impl Iterator<Item = (&T, u32, bool)> {
        let first_page = self.first_page_index(slot);
        self.directory.pages[first_page..]
            .iter()
            .map(|page| (page.start, page.rows.as_ref()))
            .chain(std::iter::once((self.start, self.appended.as_ref())))
            .filter(move |(start, page)| *start + page.storage_slice().len() > slot)
            .flat_map(move |(start, page)| {
                let skip = slot.saturating_sub(start);
                let storage = page.storage_view();
                storage.items[skip..]
                    .iter()
                    .enumerate()
                    .map(move |(offset, row)| {
                        let index = skip + offset;
                        let generation = storage
                            .slots
                            .map_or(storage.fresh_generation, |slots| slots.generations[index]);
                        let occupied = storage.slots.is_none_or(|slots| slots.occupied[index]);
                        (row, generation, occupied)
                    })
            })
    }

    // Walk shared `Arc` page prefixes across two forks, including the case where
    // one fork has sealed `appended` into `directory.pages` and the other has not.
    fn shared_prefix_end(&self, other: &Self) -> usize {
        let mut shared_end = 0usize;
        for (left, right) in self.directory.pages.iter().zip(&other.directory.pages) {
            if left.start == shared_end
                && right.start == shared_end
                && Arc::ptr_eq(&left.rows, &right.rows)
            {
                shared_end += left.rows.storage_slice().len();
            } else {
                return shared_end;
            }
        }
        if shared_end == self.start
            && let Some(right) = other.directory.pages.get(self.directory.pages.len())
            && right.start == shared_end
            && Arc::ptr_eq(&self.appended, &right.rows)
        {
            shared_end += right.rows.storage_slice().len();
        } else if shared_end == other.start
            && let Some(left) = self.directory.pages.get(other.directory.pages.len())
            && left.start == shared_end
            && Arc::ptr_eq(&other.appended, &left.rows)
        {
            shared_end += left.rows.storage_slice().len();
        }
        shared_end
    }

    fn page_stored_rows_eq(left: &Arena<T>, right: &Arena<T>) -> bool
    where
        T: PartialEq,
    {
        let left_storage = left.storage_view();
        let right_storage = right.storage_view();
        if left_storage.items.len() != right_storage.items.len() {
            return false;
        }
        if left_storage.slots.is_none() && right_storage.slots.is_none() {
            return (left_storage.items.is_empty()
                || left_storage.fresh_generation == right_storage.fresh_generation)
                && left_storage.items == right_storage.items;
        }
        Self::page_stored_rows(left).eq(Self::page_stored_rows(right))
    }

    /// Compare two retained arenas whose rows satisfy `Eq`, skipping pages
    /// shared via `Arc::ptr_eq` instead of comparing every element.
    pub fn eq_shared(&self, other: &Self) -> bool
    where
        T: Eq,
    {
        if Arc::ptr_eq(&self.directory, &other.directory)
            && Arc::ptr_eq(&self.appended, &other.appended)
            && self.start == other.start
        {
            return true;
        }
        if self.retired != other.retired
            || self.storage_len() != other.storage_len()
            || self.appended.storage_view().fresh_generation
                != other.appended.storage_view().fresh_generation
            || self.appended.dummy() != other.appended.dummy()
        {
            return false;
        }
        if self.start == other.start && self.directory.pages.len() == other.directory.pages.len() {
            let mut aligned = true;
            for (left, right) in self.directory.pages.iter().zip(&other.directory.pages) {
                if left.start != right.start
                    || left.rows.storage_slice().len() != right.rows.storage_slice().len()
                {
                    aligned = false;
                    break;
                }
                if !Arc::ptr_eq(&left.rows, &right.rows)
                    && !Self::page_stored_rows_eq(&left.rows, &right.rows)
                {
                    return false;
                }
            }
            if aligned {
                return Arc::ptr_eq(&self.appended, &other.appended)
                    || Self::page_stored_rows_eq(&self.appended, &other.appended);
            }
        }
        let shared_end = self.shared_prefix_end(other);
        if shared_end == self.storage_len() {
            return true;
        }
        self.stored_rows_from(shared_end)
            .eq(other.stored_rows_from(shared_end))
    }
}

impl<T: Default + Clone> RetainedArena<T> {
    fn rewrite(&mut self) {
        self.revision.invalidate();
        self.rewrite_revision = self
            .rewrite_revision
            .checked_add(1)
            .expect("retained arena revision overflow");
    }

    fn page_mut(&mut self, handle: Handle<T>) -> Option<(usize, &mut Arena<T>)> {
        let slot = usize::try_from(handle.arena_index().checked_sub(1)?).ok()?;
        if slot >= self.start {
            return Some((self.start, Arc::make_mut(&mut self.appended)));
        }
        let position = self.page_position(slot)?;
        let page = &mut Arc::make_mut(&mut self.directory).pages[position];
        Some((page.start, Arc::make_mut(&mut page.rows)))
    }

    /// Reuse dense storage without allowing any retained handle to name a new row.
    pub fn retire_all_retain_capacity(&mut self) {
        let latest_generation = self
            .directory
            .pages
            .iter()
            .map(|page| page.rows.as_ref())
            .chain(std::iter::once(self.appended.as_ref()))
            .map(|page| {
                let storage = page.storage_view();
                storage.slots.map_or(storage.fresh_generation, |slots| {
                    slots
                        .generations
                        .iter()
                        .copied()
                        .fold(storage.fresh_generation, u32::max)
                })
            })
            .max()
            .expect("retained arena always has an append page");
        let generation = latest_generation
            .checked_add(1)
            .expect("retained arena generation exhausted during dense retirement");
        self.reset_retain_capacity();
        Arc::get_mut(&mut self.appended)
            .expect("reset owns its empty append page")
            .relocate_fresh_generation(generation, |_| {})
            .expect("empty reset arena has fresh storage");
    }

    pub fn reset_retain_capacity(&mut self) {
        self.rewrite();
        if let Some(appended) = Arc::get_mut(&mut self.appended) {
            appended.reset_retain_capacity();
        } else {
            let generation = self.appended.storage_view().fresh_generation;
            let dummy = self.appended.dummy().clone();
            self.appended = Arc::new(
                Arena::from_storage(dummy, Vec::new(), None, generation, true)
                    .expect("empty retained append page is valid"),
            );
        }
        self.start = 0;
        self.retired = 0;
        self.append_only = true;
        if let Some(directory) = Arc::get_mut(&mut self.directory) {
            directory.pages.clear();
            directory.page_by_slot.clear();
        } else {
            self.directory = Arc::new(RetainedDirectory::default());
        }
    }

    #[track_caller]
    pub fn get_mut(&mut self, handle: Handle<T>) -> &mut T {
        if !self.is_valid(handle) {
            refuse_unresolved("get_mut", handle.arena_index(), handle.generation());
        }
        self.rewrite();
        let (start, page) = self
            .page_mut(handle)
            .expect("validated retained arena handle");
        page.get_mut(Self::local(handle, start))
    }

    pub fn free(&mut self, handle: Handle<T>) -> bool {
        if !self.is_valid(handle) {
            return false;
        }
        self.rewrite();
        let (start, page) = self
            .page_mut(handle)
            .expect("validated retained arena handle");
        let retired = page.free(Self::local(handle, start));
        if retired {
            self.append_only = false;
            self.retired += 1;
        }
        retired
    }

    pub fn span_mut(&mut self, span: HandleSpan<T>) -> Option<&mut [T]> {
        if span.is_empty() {
            return Some(&mut []);
        }
        self.span(span)?;
        self.rewrite();
        let (start, page) = self.page_mut(span.start())?;
        page.span_mut(Self::local_span(span, start))
    }

    #[track_caller]
    pub fn span_mut_or_empty(&mut self, span: HandleSpan<T>) -> &mut [T] {
        match self.span_mut(span) {
            Some(rows) => rows,
            None => refuse_unresolved_span("span_mut_or_empty", span),
        }
    }

    pub fn copy_span_pair(&mut self, first: HandleSpan<T>, second: HandleSpan<T>) -> HandleSpan<T> {
        if first.is_empty() && second.is_empty() {
            return HandleSpan::empty();
        }
        let first_rows = self.span_or_empty(first);
        let second_rows = self.span_or_empty(second);
        let mut values = Vec::with_capacity(first_rows.len() + second_rows.len());
        values.extend_from_slice(first_rows);
        values.extend_from_slice(second_rows);
        self.insert_many(values)
    }

    pub fn append_to_span(&mut self, span: &mut HandleSpan<T>, value: T) -> Handle<T> {
        self.prepare_append();
        if !span.is_empty() && span.start().arena_index() as usize <= self.start {
            let existing_rows = span
                .start()
                .arena_index()
                .checked_sub(1)
                .and_then(|slot| self.directory.page_by_slot.get(slot as usize).copied())
                .and_then(|position| self.directory.pages.get(position as usize))
                .and_then(|page| page.rows.span(Self::local_span(*span, page.start)))
                .unwrap_or_else(|| refuse_unresolved_span("append_to_span", *span));
            let local_span = Arc::get_mut(&mut self.appended)
                .expect("private append page")
                .insert_many(existing_rows.iter().cloned().chain(std::iter::once(value)));
            self.revision.invalidate();
            let absolute = Self::absolute_span(local_span, self.start);
            *span = absolute;
            return absolute.handle_at(absolute.count() - 1);
        }
        let mut local = Self::local_span(*span, self.start);
        let handle = Arc::get_mut(&mut self.appended)
            .expect("private append page")
            .append_to_span(&mut local, value);
        self.revision.invalidate();
        *span = Self::absolute_span(local, self.start);
        Self::absolute(handle, self.start)
    }
}

impl<T: record_storage::Record + 'static> record_storage::Record for RetainedPage<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.start.write(output)?;
        self.rows.write(output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Ok(Self {
            start: usize::read(input)?,
            rows: Arc::read(input)?,
        })
    }
}

impl<T: Default + record_storage::Record + 'static> record_storage::Record for RetainedArena<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.directory.pages.write(output)?;
            self.appended.write(output)?;
            self.start.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let pages = Vec::<RetainedPage<T>>::read(input)?;
            let appended = Arc::<Arena<T>>::read(input)?;
            let start = usize::read(input)?;
            let mut expected = 0usize;
            let mut append_only = appended.append_epoch().is_some();
            let mut retired = appended.storage_slice().len() - appended.len();
            for page in &pages {
                let page_length = page.rows.storage_slice().len();
                if page.start != expected || page_length == 0 {
                    return Err(input.error("retained arena pages have invalid slot ranges"));
                }
                append_only &= page.rows.append_epoch().is_some();
                retired += page_length - page.rows.len();
                expected = expected
                    .checked_add(page_length)
                    .ok_or_else(|| input.error("retained arena slot overflow"))?;
            }
            if start != expected
                || start
                    .checked_add(appended.storage_slice().len())
                    .is_none_or(|length| length > u32::MAX as usize)
            {
                return Err(input.error("retained arena append range is invalid"));
            }
            input.allocate(
                start
                    .checked_mul(std::mem::size_of::<u32>())
                    .and_then(|bytes| {
                        bytes.checked_add(std::mem::size_of::<RetainedDirectory<T>>())
                    })
                    .and_then(|bytes| bytes.checked_add(2 * std::mem::size_of::<usize>()))
                    .ok_or_else(|| input.error("retained arena directory allocation overflow"))?,
            )?;
            let mut page_by_slot = Vec::with_capacity(start);
            for (position, page) in pages.iter().enumerate() {
                let position = u32::try_from(position)
                    .map_err(|_| input.error("retained arena page count overflow"))?;
                page_by_slot.resize(page.start + page.rows.storage_slice().len(), position);
            }
            Ok(Self {
                directory: Arc::new(RetainedDirectory {
                    pages,
                    page_by_slot,
                }),
                appended,
                start,
                revision: RevisionStamp::unstamped(),
                rewrite_revision: 0,
                append_only,
                retired,
            })
        })
    }
}

impl<T: Default + PartialEq> PartialEq for RetainedArena<T> {
    fn eq(&self, other: &Self) -> bool {
        self.retired == other.retired
            && self.storage_len() == other.storage_len()
            // Equal stored rows must also produce equal future handles, even
            // when no live row records the append generation.
            && self.appended.storage_view().fresh_generation
                == other.appended.storage_view().fresh_generation
            && self.appended.dummy() == other.appended.dummy()
            && self.stored_rows().eq(other.stored_rows())
    }
}

impl<T: Default + Eq> Eq for RetainedArena<T> {}

#[inline]
fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

#[cfg(test)]
mod tests;
