// Indirected versioned arena (`RootedArena<T>`) that separates logical row
// identity from record storage. Logical slots live in fixed 128-slot
// association pages (`associations: Vec<Arc<Arena<RecordAddress<T>>>>`), while
// record payloads live in append-only `batches: Vec<Arc<Vec<T>>>`. Each
// `RecordAddress` holds a 1-based `batch` index, a 0-based `row` offset, and
// an `exclusive` flag. Cloning a `RootedArena` or projecting a filtered roster
// (`project`) shares both association pages and record batches via `Arc`
// without copying payloads; `project` clears `exclusive` on aliased addresses
// so a later write to either alias copies only that single record into a
// private batch instead of detaching its cohort.
//
// `free_slots` mirrors the exact LIFO slot-reuse order of a flat `Arena<T>`
// across association pages, and `Record` reads and writes the same wire layout
// as `Arena<T>` so callers can interchange the two without changing encoded
// artifacts.

// Because records can live across multiple batches or be aliased by `project`,
// `span` returns a borrowed logical view (`RootRows<'_, T>`) rather than a
// contiguous `&[T]` slice. Callers that require `&[T]` slices should use
// `Arena`, `PagedArenaSet`, or `RetainedArena`.

// Logical row views and iterators live in `rows.rs`, and unit tests live in
// `tests.rs`.

use std::alloc::Layout;
use std::fmt;
use std::sync::Arc;

use record_storage::shared_allocation_bytes;

use crate::arena::{RevisionStamp, refuse_unresolved, refuse_unresolved_span};
use crate::{Arena, ArenaSlotStorage, Handle, HandleSpan};

// Association pages bound a point write independently of the size of a record
// batch. Records themselves retain the producer's original Vec allocation.
const ASSOCIATIONS_PER_PAGE: usize = 128;

fn decoded_association_allocation<T>(length: usize) -> Option<usize> {
    let page_count = length.div_ceil(ASSOCIATIONS_PER_PAGE);
    // Page metadata includes the owning Arena box, exact free rosters and
    // the temporary count/vector/occupancy buffers used during partitioning.
    let page = shared_allocation_bytes(Layout::new::<Arena<RecordAddress<T>>>())?
        .checked_add(std::mem::size_of::<ArenaSlotStorage>() + 6 * std::mem::size_of::<usize>())?;
    length
        .checked_mul(std::mem::size_of::<RecordAddress<T>>() + 10)?
        .checked_add(page_count.checked_mul(page)?)?
        .checked_add(shared_allocation_bytes(Layout::new::<T>())?)?
        .checked_add(shared_allocation_bytes(Layout::new::<Vec<T>>())?)?
        .checked_add(std::mem::size_of::<Arc<Vec<T>>>())
}

struct RecordAddress<T> {
    batch: u32,      // 1-based index into `RootedArena::batches`; `0` is only for `Default`.
    row: u32,        // 0-based element index inside `batches[batch - 1]`.
    exclusive: bool, // False once aliased by `project` or `extend_shared`; forces copy-on-write even on a unique batch `Arc`.
    marker: std::marker::PhantomData<fn() -> T>,
}

impl<T> Default for RecordAddress<T> {
    fn default() -> Self {
        Self {
            batch: 0,
            row: 0,
            exclusive: false,
            marker: std::marker::PhantomData,
        }
    }
}
impl<T> Copy for RecordAddress<T> {}
impl<T> Clone for RecordAddress<T> {
    fn clone(&self) -> Self {
        *self
    }
}

/// Versioned declaration rows over shared immutable record batches. A filtered
/// roster gets distinct handles while retaining its predecessors' record values.
/// Reads expose a borrowed view rather than manufacturing a contiguous slice.
pub struct RootedArena<T> {
    associations: Vec<Arc<Arena<RecordAddress<T>>>>, // Fixed-width 128-slot pages mapping logical slots to `RecordAddress`.
    batches: Vec<Arc<Vec<T>>>, // Append-only record batches shared across forks and projections.
    // Invalid handles keep the exact sentinel supplied by the owning arena.
    dummy: Arc<T>,
    // This is the Arena free order across association pages. Each page remains
    // the authority for the selected slot's generation and occupancy.
    free_slots: Vec<u32>,
    length: usize, // Total logical slots allocated across `associations` (live + retired).
    active_count: usize, // Number of currently live logical slots.
    fresh_generation: u32, // Nonzero generation assigned to newly appended slots.
    fresh: bool,   // True while no slot has been retired; enables O(1) span and handle checks.
    explicit_slots: bool, // Mirrors whether wire encoding must emit explicit slot metadata.
    revision: RevisionStamp, // Process-unique stamp of logical contents.
    rewrite_revision: u64, // Monotonic counter bumped on non-append mutations and frees.
}

impl<T> Clone for RootedArena<T> {
    fn clone(&self) -> Self {
        Self {
            associations: self.associations.clone(),
            batches: self.batches.clone(),
            dummy: Arc::clone(&self.dummy),
            free_slots: self.free_slots.clone(),
            length: self.length,
            active_count: self.active_count,
            fresh_generation: self.fresh_generation,
            fresh: self.fresh,
            explicit_slots: self.explicit_slots,
            revision: self.revision.copy(),
            rewrite_revision: self.rewrite_revision,
        }
    }
}

impl<T: Default> Default for RootedArena<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Default> RootedArena<T> {
    pub fn new() -> Self {
        Arena::new().into()
    }

    pub fn with_capacity(capacity: usize) -> Self {
        let mut result = Self::new();
        result.reserve(capacity);
        result
    }
}

impl<T> RootedArena<T> {
    /// Bytes a decoder must charge when retaining an already charged record Vec.
    /// This excludes the Vec's payload and includes the logical row directory.
    pub fn decoded_record_metadata_bytes(length: usize) -> Option<usize> {
        decoded_association_allocation::<T>(length)
    }

    pub(super) fn from_storage_parts(
        dummy: T,
        items: Vec<T>,
        mut slots: Option<ArenaSlotStorage>,
        fresh_generation: u32,
        fresh: bool,
    ) -> Self {
        let length = items.len();
        let free_slots = slots
            .as_mut()
            .map_or_else(Vec::new, |slots| std::mem::take(&mut slots.free_indices));
        let active_count = length - free_slots.len();
        let page_count = length.div_ceil(ASSOCIATIONS_PER_PAGE);
        let mut page_free_slots = (slots.is_some() && !free_slots.is_empty()).then(|| {
            let mut free_counts = vec![0usize; page_count];
            for slot in &free_slots {
                free_counts[(*slot as usize - 1) / ASSOCIATIONS_PER_PAGE] += 1;
            }
            let mut rosters = free_counts
                .into_iter()
                .map(Vec::with_capacity)
                .collect::<Vec<Vec<u32>>>();
            for slot in &free_slots {
                let position = *slot as usize - 1;
                rosters[position / ASSOCIATIONS_PER_PAGE]
                    .push((position % ASSOCIATIONS_PER_PAGE + 1) as u32);
            }
            rosters.into_iter()
        });
        let mut associations = Vec::with_capacity(page_count);
        for start in (0..length).step_by(ASSOCIATIONS_PER_PAGE) {
            let end = (start + ASSOCIATIONS_PER_PAGE).min(length);
            let addresses = (start..end)
                .map(|row| RecordAddress {
                    batch: 1,
                    row: row as u32,
                    exclusive: true,
                    marker: std::marker::PhantomData,
                })
                .collect();
            let page_slots = slots.as_ref().map(|slots| ArenaSlotStorage {
                generations: slots.generations[start..end].to_vec(),
                occupied: slots.occupied[start..end].to_vec(),
                free_indices: page_free_slots.as_mut().map_or_else(Vec::new, |rosters| {
                    rosters
                        .next()
                        .expect("one free roster per association page")
                }),
            });
            associations.push(Arc::new(
                Arena::from_storage(
                    RecordAddress::default(),
                    addresses,
                    page_slots,
                    fresh_generation,
                    fresh,
                )
                .expect("partitioned valid arena storage"),
            ));
        }
        Self {
            associations,
            batches: if items.is_empty() {
                Vec::new()
            } else {
                vec![Arc::new(items)]
            },
            dummy: Arc::new(dummy),
            free_slots,
            length,
            active_count,
            fresh_generation,
            fresh,
            explicit_slots: slots.is_some(),
            revision: RevisionStamp::unstamped(),
            rewrite_revision: 0,
        }
    }
}

impl<T> RootedArena<T> {
    #[inline]
    fn association_handle(handle: Handle<T>) -> Handle<RecordAddress<T>> {
        Handle::from_parts(
            (handle.arena_index() - 1) % ASSOCIATIONS_PER_PAGE as u32 + 1,
            handle.generation(),
        )
    }

    #[inline]
    fn record(&self, address: RecordAddress<T>) -> &T {
        let batch = address
            .batch
            .checked_sub(1)
            .expect("logical declaration row has a retained record");
        &self.batches[batch as usize][address.row as usize]
    }

    #[inline]
    fn record_at_slot(&self, slot: usize) -> &T {
        let page = &self.associations[slot / ASSOCIATIONS_PER_PAGE];
        self.record(page.storage_slice()[slot % ASSOCIATIONS_PER_PAGE])
    }

    #[inline]
    fn address(&self, handle: Handle<T>) -> Option<RecordAddress<T>> {
        let slot = handle.arena_index().checked_sub(1)? as usize;
        // An unretired root has one generation and no vacant slots, just as
        // its validated spans do. A retired root must consult its page roster.
        if self.fresh {
            return (handle.generation() == self.fresh_generation && slot < self.length).then(
                || {
                    self.associations[slot / ASSOCIATIONS_PER_PAGE].storage_slice()
                        [slot % ASSOCIATIONS_PER_PAGE]
                },
            );
        }
        self.associations
            .get(slot / ASSOCIATIONS_PER_PAGE)?
            .try_get(Self::association_handle(handle))
            .copied()
    }

    fn stored_rows(&self) -> impl Iterator<Item = (&RecordAddress<T>, u32, bool)> {
        self.associations.iter().flat_map(|page| {
            let storage = page.storage_view();
            storage
                .items
                .iter()
                .enumerate()
                .map(move |(slot, address)| {
                    (
                        address,
                        storage
                            .slots
                            .map_or(storage.fresh_generation, |slots| slots.generations[slot]),
                        storage.slots.is_none_or(|slots| slots.occupied[slot]),
                    )
                })
        })
    }

    pub fn revision(&self) -> u64 {
        self.revision.get()
    }
    pub fn append_epoch(&self) -> Option<(u64, usize)> {
        self.fresh.then_some((self.rewrite_revision, self.length))
    }
    #[inline]
    pub fn len(&self) -> usize {
        self.active_count
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.active_count == 0
    }
    #[inline]
    pub fn try_get(&self, handle: Handle<T>) -> Option<&T> {
        Some(self.record(self.address(handle)?))
    }
    #[inline]
    pub fn is_valid(&self, handle: Handle<T>) -> bool {
        self.address(handle).is_some()
    }
    #[track_caller]
    #[inline]
    pub fn get(&self, handle: Handle<T>) -> &T {
        if !handle.is_valid() {
            return &self.dummy;
        }
        self.try_get(handle)
            .unwrap_or_else(|| refuse_unresolved("get", handle.arena_index(), handle.generation()))
    }

    #[inline]
    pub fn span(&self, span: HandleSpan<T>) -> Option<RootRows<'_, T>> {
        if !span.is_empty() {
            let start = span.start().arena_index().checked_sub(1)? as usize;
            let end = start
                .checked_add(span.len())
                .filter(|end| *end <= self.length)?;
            if self.fresh && span.start().generation() == self.fresh_generation {
                return Some(RootRows::retained(self, span));
            }
            let mut position = start;
            while position < end {
                let page = position / ASSOCIATIONS_PER_PAGE;
                let count =
                    (end - position).min(ASSOCIATIONS_PER_PAGE - position % ASSOCIATIONS_PER_PAGE);
                self.associations.get(page)?.span(HandleSpan::from_parts(
                    Handle::from_parts(
                        (position % ASSOCIATIONS_PER_PAGE + 1) as u32,
                        span.start().generation(),
                    ),
                    count as u32,
                ))?;
                position += count;
            }
        }
        Some(RootRows::retained(self, span))
    }

    #[track_caller]
    #[inline]
    pub fn span_or_empty(&self, span: HandleSpan<T>) -> RootRows<'_, T> {
        self.span(span)
            .unwrap_or_else(|| refuse_unresolved_span("span_or_empty", span))
    }

    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = (Handle<T>, &T)> {
        self.iter_from(0)
    }

    /// Visit live logical rows starting at the requested storage slot.
    pub fn iter_from(&self, first_slot: usize) -> impl Iterator<Item = (Handle<T>, &T)> {
        self.associations
            .iter()
            .enumerate()
            .skip(first_slot / ASSOCIATIONS_PER_PAGE)
            .flat_map(move |(page, rows)| {
                rows.iter_from(first_slot.saturating_sub(page * ASSOCIATIONS_PER_PAGE))
                    .map(move |(handle, address)| {
                        (
                            Handle::from_parts(
                                handle.arena_index() + (page * ASSOCIATIONS_PER_PAGE) as u32,
                                handle.generation(),
                            ),
                            self.record(*address),
                        )
                    })
            })
    }

    /// Read every logical slot, including retired rows, in storage order.
    pub fn stored_values(&self) -> impl Iterator<Item = &T> {
        self.stored_rows()
            .map(|(address, _, _)| self.record(*address))
    }

    pub fn reserve(&mut self, additional: usize) {
        if additional == 0 {
            return;
        }
        let end = self
            .length
            .checked_add(additional)
            .filter(|end| *end <= u32::MAX as usize)
            .expect("declaration reservation exceeds slot domain");
        self.associations
            .reserve(end.div_ceil(ASSOCIATIONS_PER_PAGE) - self.associations.len());
        if let Some(batch) = self.batches.last_mut().and_then(Arc::get_mut) {
            batch.reserve(additional);
        } else {
            self.batches.push(Arc::new(Vec::with_capacity(additional)));
        }
    }

    fn append_record(&mut self, value: T) -> RecordAddress<T> {
        if self
            .batches
            .last()
            .is_none_or(|batch| Arc::strong_count(batch) != 1)
        {
            self.batches.push(Arc::new(Vec::new()));
        }
        let batch = self.batches.len();
        let rows = Arc::get_mut(&mut self.batches[batch - 1]).expect("private declaration output");
        let row = u32::try_from(rows.len()).expect("declaration batch row overflow");
        rows.push(value);
        RecordAddress {
            batch: u32::try_from(batch).expect("declaration batch count overflow"),
            row,
            exclusive: true,
            marker: std::marker::PhantomData,
        }
    }

    fn replace_record(&mut self, address: RecordAddress<T>, value: T) -> RecordAddress<T> {
        if address.exclusive
            && let Some(batch) = Arc::get_mut(&mut self.batches[address.batch as usize - 1])
        {
            batch[address.row as usize] = value;
            address
        } else {
            self.append_record(value)
        }
    }

    fn append_address(&mut self, address: RecordAddress<T>) -> Handle<T> {
        let slot = u32::try_from(self.length).expect("declaration slot overflow");
        let page = self.length / ASSOCIATIONS_PER_PAGE;
        if page == self.associations.len() {
            self.associations
                .push(Arc::new(Arena::with_capacity_and_generation(
                    ASSOCIATIONS_PER_PAGE,
                    self.fresh_generation,
                )));
        }
        let local = Arc::make_mut(&mut self.associations[page]).append(address);
        self.length += 1;
        self.active_count += 1;
        self.revision.invalidate();
        Handle::from_parts(
            slot.checked_add(1).expect("declaration slot overflow"),
            local.generation(),
        )
    }

    pub fn append(&mut self, value: T) -> Handle<T> {
        let address = self.append_record(value);
        self.append_address(address)
    }

    pub fn insert(&mut self, value: T) -> Handle<T> {
        let Some(slot) = self.free_slots.pop() else {
            return self.append(value);
        };
        let address = self.append_record(value);
        let position = slot as usize - 1;
        let local =
            Arc::make_mut(&mut self.associations[position / ASSOCIATIONS_PER_PAGE]).insert(address);
        assert_eq!(
            local.arena_index(),
            (position % ASSOCIATIONS_PER_PAGE + 1) as u32,
            "declaration free order disagrees with its owning page"
        );
        self.active_count += 1;
        self.rewrite();
        Handle::from_parts(slot, local.generation())
    }

    pub fn insert_many(&mut self, values: impl IntoIterator<Item = T>) -> HandleSpan<T> {
        let mut values = values.into_iter();
        let Some(first) = values.next() else {
            return HandleSpan::empty();
        };
        self.reserve(values.size_hint().0.saturating_add(1));
        let start_length = self.length;
        if self
            .batches
            .last()
            .is_none_or(|batch| Arc::strong_count(batch) != 1)
        {
            self.batches.push(Arc::new(Vec::new()));
        }
        let batch_index = self.batches.len();
        let batch_id = u32::try_from(batch_index).expect("declaration batch count overflow");
        let rows =
            Arc::get_mut(&mut self.batches[batch_index - 1]).expect("private declaration output");
        let start_row = rows.len();
        rows.push(first);
        rows.extend(values);
        let added = rows.len() - start_row;
        let _ = u32::try_from(rows.len() - 1).expect("declaration batch row overflow");

        let end = self
            .length
            .checked_add(added)
            .filter(|end| *end <= u32::MAX as usize)
            .expect("declaration slot overflow");
        let target_pages = end.div_ceil(ASSOCIATIONS_PER_PAGE);
        if target_pages > self.associations.len() {
            self.associations
                .reserve(target_pages - self.associations.len());
        }

        let mut next_row = start_row;
        let mut remaining = added;
        let last_page_remainder = self.length % ASSOCIATIONS_PER_PAGE;
        if last_page_remainder != 0 {
            let fill = (ASSOCIATIONS_PER_PAGE - last_page_remainder).min(remaining);
            let page = Arc::make_mut(
                self.associations
                    .last_mut()
                    .expect("partial association page"),
            );
            for offset in 0..fill {
                page.append(RecordAddress {
                    batch: batch_id,
                    row: (next_row + offset) as u32,
                    exclusive: true,
                    marker: std::marker::PhantomData,
                });
            }
            next_row += fill;
            remaining -= fill;
        }
        while remaining > 0 {
            let chunk = remaining.min(ASSOCIATIONS_PER_PAGE);
            let mut addresses = Vec::with_capacity(ASSOCIATIONS_PER_PAGE);
            addresses.extend((next_row..next_row + chunk).map(|row| RecordAddress {
                batch: batch_id,
                row: row as u32,
                exclusive: true,
                marker: std::marker::PhantomData,
            }));
            self.associations.push(Arc::new(
                Arena::from_storage(
                    RecordAddress::default(),
                    addresses,
                    None,
                    self.fresh_generation,
                    true,
                )
                .expect("valid association page"),
            ));
            next_row += chunk;
            remaining -= chunk;
        }

        self.length = end;
        self.active_count += added;
        self.revision.invalidate();
        HandleSpan::from_parts(
            Handle::from_parts(
                (start_length as u32)
                    .checked_add(1)
                    .expect("declaration slot overflow"),
                self.fresh_generation,
            ),
            u32::try_from(added).expect("declaration span count overflow"),
        )
    }

    /// Append `count` logical rows that share one retained copy of `value`
    /// and share full association pages until a slot is mutated via `set`,
    /// `get_mut`, or `free`.
    pub fn extend_shared(&mut self, mut count: usize, value: T) {
        if count == 0 {
            return;
        }
        let mut shared = self.append_record(value);
        shared.exclusive = false;

        while count > 0
            && let Some(slot) = self.free_slots.pop()
        {
            let position = slot as usize - 1;
            let local = Arc::make_mut(&mut self.associations[position / ASSOCIATIONS_PER_PAGE])
                .insert(shared);
            assert_eq!(
                local.arena_index(),
                (position % ASSOCIATIONS_PER_PAGE + 1) as u32,
                "declaration free order disagrees with its owning page"
            );
            self.active_count += 1;
            self.rewrite();
            count -= 1;
        }
        if count == 0 {
            return;
        }

        let end = self
            .length
            .checked_add(count)
            .filter(|end| *end <= u32::MAX as usize)
            .expect("declaration slot overflow");
        let target_pages = end.div_ceil(ASSOCIATIONS_PER_PAGE);
        if target_pages > self.associations.len() {
            self.associations
                .reserve(target_pages - self.associations.len());
        }

        let last_page_remainder = self.length % ASSOCIATIONS_PER_PAGE;
        if last_page_remainder != 0 {
            let fill = (ASSOCIATIONS_PER_PAGE - last_page_remainder).min(count);
            let page = Arc::make_mut(
                self.associations
                    .last_mut()
                    .expect("partial association page"),
            );
            for _ in 0..fill {
                page.append(shared);
            }
            self.length += fill;
            self.active_count += fill;
            count -= fill;
        }

        // Reuse one `Arc<Arena<RecordAddress<T>>>` across every full 128-slot
        // page so bulk uniform fills allocate O(1) pages until a slot is mutated.
        let full_pages = count / ASSOCIATIONS_PER_PAGE;
        if full_pages > 0 {
            let full_page = Arc::new(
                Arena::from_storage(
                    RecordAddress::default(),
                    vec![shared; ASSOCIATIONS_PER_PAGE],
                    None,
                    self.fresh_generation,
                    true,
                )
                .expect("valid shared association page"),
            );
            for _ in 1..full_pages {
                self.associations.push(Arc::clone(&full_page));
            }
            self.associations.push(full_page);
            let added = full_pages * ASSOCIATIONS_PER_PAGE;
            self.length += added;
            self.active_count += added;
            count -= added;
        }

        if count > 0 {
            let mut addresses = Vec::with_capacity(ASSOCIATIONS_PER_PAGE);
            addresses.resize(count, shared);
            self.associations.push(Arc::new(
                Arena::from_storage(
                    RecordAddress::default(),
                    addresses,
                    None,
                    self.fresh_generation,
                    true,
                )
                .expect("valid shared association tail page"),
            ));
            self.length += count;
            self.active_count += count;
        }

        self.revision.invalidate();
    }

    /// Replace a complete record without first copying the value being replaced.
    #[track_caller]
    pub fn set(&mut self, handle: Handle<T>, value: T) {
        let Some(address) = self.address(handle) else {
            refuse_unresolved("set", handle.arena_index(), handle.generation());
        };
        let replacement = self.replace_record(address, value);
        if replacement.batch != address.batch || replacement.row != address.row {
            let slot = handle.arena_index() as usize - 1;
            *Arc::make_mut(&mut self.associations[slot / ASSOCIATIONS_PER_PAGE])
                .get_mut(Self::association_handle(handle)) = replacement;
        }
        self.rewrite();
    }

    fn rewrite(&mut self) {
        self.revision.invalidate();
        self.rewrite_revision = self
            .rewrite_revision
            .checked_add(1)
            .expect("declaration revision overflow");
    }

    fn share_address(&mut self, handle: Handle<T>) -> RecordAddress<T> {
        let position = handle.arena_index() as usize - 1;
        let current = self.associations[position / ASSOCIATIONS_PER_PAGE].storage_slice()
            [position % ASSOCIATIONS_PER_PAGE];
        if !current.exclusive {
            return current;
        }
        let row = Arc::make_mut(&mut self.associations[position / ASSOCIATIONS_PER_PAGE])
            .get_mut(Self::association_handle(handle));
        row.exclusive = false;
        *row
    }

    /// Produce a distinct logical roster without copying its record values.
    pub fn project(
        &mut self,
        span: HandleSpan<T>,
        mut selected: impl FnMut(&T) -> bool,
    ) -> HandleSpan<T> {
        self.span_or_empty(span);
        let mut projected = HandleSpan::empty();
        for handle in span.handles() {
            if selected(self.get(handle)) {
                let address = self.share_address(handle);
                projected.push_contiguous(self.append_address(address));
            }
        }
        projected
    }

    pub fn append_to_span(&mut self, span: &mut HandleSpan<T>, value: T) -> Handle<T> {
        self.span_or_empty(*span);
        if !span.is_empty()
            && (span.start().generation() != self.fresh_generation
                || span.start().arena_index() as usize + span.len() != self.length + 1)
        {
            *span = self.project(*span, |_| true);
        }
        let handle = self.append(value);
        span.push_contiguous(handle);
        handle
    }
}

impl<T: Default> RootedArena<T> {
    pub fn free(&mut self, handle: Handle<T>) -> bool {
        let Some(address) = self.address(handle) else {
            return false;
        };
        let replacement = self.replace_record(address, T::default());
        let slot = handle.arena_index() as usize - 1;
        let freed = Arc::make_mut(&mut self.associations[slot / ASSOCIATIONS_PER_PAGE])
            .retire_with_replacement(Self::association_handle(handle), || replacement);
        if freed {
            self.active_count -= 1;
            self.free_slots.push(handle.arena_index());
            self.fresh = false;
            self.explicit_slots = true;
            self.rewrite();
        }
        freed
    }
}

impl<T> RootedArena<T> {
    #[inline]
    fn shares_association_page(&self, other: &Self, page: usize) -> bool {
        Arc::ptr_eq(&self.associations[page], &other.associations[page])
    }

    #[inline]
    fn shares_dummy_or_eq(&self, other: &Self) -> bool
    where
        T: Eq,
    {
        Arc::ptr_eq(&self.dummy, &other.dummy) || *self.dummy == *other.dummy
    }

    #[inline]
    fn batches_prefix_covers(&self, prefix: &Self) -> bool {
        self.batches.len() >= prefix.batches.len()
            && self
                .batches
                .iter()
                .zip(&prefix.batches)
                .all(|(left, right)| Arc::ptr_eq(left, right))
    }

    /// Compare two rooted arenas whose rows satisfy `Eq`, skipping shared
    /// association pages and shared record references via pointer identity.
    pub fn eq_shared(&self, other: &Self) -> bool
    where
        T: Eq,
    {
        if std::ptr::eq(self, other) {
            return true;
        }
        if self.length != other.length
            || self.active_count != other.active_count
            || self.fresh_generation != other.fresh_generation
            || self.free_slots != other.free_slots
            || !self.shares_dummy_or_eq(other)
        {
            return false;
        }
        let shared_batches_prefix =
            self.batches_prefix_covers(other) || other.batches_prefix_covers(self);
        if self.associations.len() == other.associations.len() {
            for (left_page, right_page) in self.associations.iter().zip(&other.associations) {
                if shared_batches_prefix && Arc::ptr_eq(left_page, right_page) {
                    continue;
                }
                let left_storage = left_page.storage_view();
                let right_storage = right_page.storage_view();
                if left_storage.items.len() != right_storage.items.len() {
                    return self.stored_rows().zip(other.stored_rows()).all(
                        |(
                            (left_record_reference, left_generation, left_occupied),
                            (right_record_reference, right_generation, right_occupied),
                        )| {
                            left_generation == right_generation
                                && left_occupied == right_occupied
                                && {
                                    let left_row = self.record(*left_record_reference);
                                    let right_row = other.record(*right_record_reference);
                                    std::ptr::eq(left_row, right_row) || left_row == right_row
                                }
                        },
                    );
                }
                if left_storage.slots.is_none() && right_storage.slots.is_none() {
                    if !left_storage.items.is_empty()
                        && left_storage.fresh_generation != right_storage.fresh_generation
                    {
                        return false;
                    }
                    for (&left_address, &right_address) in
                        left_storage.items.iter().zip(right_storage.items)
                    {
                        let left_row = self.record(left_address);
                        let right_row = other.record(right_address);
                        if !std::ptr::eq(left_row, right_row) && left_row != right_row {
                            return false;
                        }
                    }
                    continue;
                }
                for slot in 0..left_storage.items.len() {
                    let left_generation = left_storage
                        .slots
                        .map_or(left_storage.fresh_generation, |slots| {
                            slots.generations[slot]
                        });
                    let right_generation = right_storage
                        .slots
                        .map_or(right_storage.fresh_generation, |slots| {
                            slots.generations[slot]
                        });
                    let left_occupied = left_storage.slots.is_none_or(|slots| slots.occupied[slot]);
                    let right_occupied =
                        right_storage.slots.is_none_or(|slots| slots.occupied[slot]);
                    if left_generation != right_generation || left_occupied != right_occupied {
                        return false;
                    }
                    let left_row = self.record(left_storage.items[slot]);
                    let right_row = other.record(right_storage.items[slot]);
                    if !std::ptr::eq(left_row, right_row) && left_row != right_row {
                        return false;
                    }
                }
            }
            return true;
        }
        self.stored_rows().zip(other.stored_rows()).all(
            |(
                (left_record_reference, left_generation, left_occupied),
                (right_record_reference, right_generation, right_occupied),
            )| {
                left_generation == right_generation && left_occupied == right_occupied && {
                    let left_row = self.record(*left_record_reference);
                    let right_row = other.record(*right_record_reference);
                    std::ptr::eq(left_row, right_row) || left_row == right_row
                }
            },
        )
    }
}

impl<T: Clone> RootedArena<T> {
    /// Write one member after validating its complete span and position.
    #[track_caller]
    pub fn get_span_member_mut(&mut self, span: HandleSpan<T>, position: usize) -> &mut T {
        // A live neighboring slot is not a member of this span. Validate before
        // detaching a page or record; fresh spans use the existing O(1) path.
        assert!(
            position < self.span_or_empty(span).len(),
            "declaration write position out of bounds"
        );
        self.get_mut(span.handle_at(position as u32))
    }

    /// Mutate span members after validating the entire span once.
    #[track_caller]
    pub fn for_each_span_mut(&mut self, span: HandleSpan<T>, mut apply: impl FnMut(&mut T)) {
        let _ = self.span_or_empty(span);
        // The exclusive arena borrow prevents retirement while callbacks hold
        // one record at a time. Each write still uses scalar generation checks.
        for handle in span.handles() {
            apply(self.get_mut(handle));
        }
    }

    #[track_caller]
    pub fn get_mut(&mut self, handle: Handle<T>) -> &mut T {
        let Some(mut address) = self.address(handle) else {
            refuse_unresolved("get_mut", handle.arena_index(), handle.generation());
        };
        // Detach only this single record when aliased or when its owning batch
        // is shared with a fork; sibling records in the batch stay shared.
        if !address.exclusive
            || address.batch == 0
            || Arc::strong_count(&self.batches[address.batch as usize - 1]) != 1
        {
            address = self.append_record(self.record(address).clone());
            let slot = handle.arena_index() as usize - 1;
            *Arc::make_mut(&mut self.associations[slot / ASSOCIATIONS_PER_PAGE])
                .get_mut(Self::association_handle(handle)) = address;
        }
        self.rewrite();
        &mut Arc::get_mut(&mut self.batches[address.batch as usize - 1])
            .expect("private declaration record")[address.row as usize]
    }
}

mod rows;
#[cfg(test)]
mod tests;

pub use rows::{RootRows, RootRowsIter};

impl<T: fmt::Debug> fmt::Debug for RootedArena<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_list().entries(self.iter()).finish()
    }
}
impl<T: PartialEq> PartialEq for RootedArena<T> {
    fn eq(&self, other: &Self) -> bool {
        self.length == other.length
            && self.active_count == other.active_count
            && self.fresh_generation == other.fresh_generation
            && self.free_slots == other.free_slots
            && *self.dummy == *other.dummy
            && self.stored_rows().zip(other.stored_rows()).all(
                |(
                    (left_record_reference, left_generation, left_occupied),
                    (right_record_reference, right_generation, right_occupied),
                )| {
                    left_generation == right_generation
                        && left_occupied == right_occupied
                        && self.record(*left_record_reference)
                            == other.record(*right_record_reference)
                },
            )
    }
}
impl<T: Eq> Eq for RootedArena<T> {}

impl<T: record_storage::Record> record_storage::Record for RootedArena<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            (*self.dummy).write(output)?;
            output.record(|output| {
                output.sequence(self.length)?;
                for (address, _, _) in self.stored_rows() {
                    self.record(*address).write(output)?;
                }
                Ok(())
            })?;
            self.explicit_slots.write(output)?;
            if self.explicit_slots {
                output.record(|output| {
                    output.record(|output| {
                        output.sequence(self.length)?;
                        for (_, generation, _) in self.stored_rows() {
                            generation.write(output)?;
                        }
                        Ok(())
                    })?;
                    output.record(|output| {
                        output.sequence(self.length)?;
                        for (_, _, occupied) in self.stored_rows() {
                            occupied.write(output)?;
                        }
                        Ok(())
                    })?;
                    self.free_slots.write(output)
                })?;
            }
            self.fresh_generation.write(output)?;
            self.fresh.write(output)
        })
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = Arena::<T>::read(input)?;
        let length = arena.storage_view().items.len();
        let additional = Self::decoded_record_metadata_bytes(length)
            .ok_or_else(|| input.error("declaration association allocation overflow"))?;
        input.allocate(additional)?;
        Ok(Self::from(arena))
    }
}
