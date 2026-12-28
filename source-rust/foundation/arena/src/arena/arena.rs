// Dense 1-based row storage backed by a single `Vec<T>`. A handle's
// `arena_index` addresses `items[arena_index - 1]`; index `0` is reserved for
// absence and reads from `dummy`. While an arena stays unretired (`fresh` and
// `implicit_slot_metadata`), every slot implicitly shares `fresh_generation`
// and is occupied, so we allocate no per-slot generation, occupancy, or free
// tables and lookups skip metadata checks. On the first `free` or `clear`, we
// materialize `Box<SlotMetadata>`, bump the slot's generation (skipping `0`),
// and push its 1-based index onto `free_indices` for LIFO reuse by `insert`.
//
// Freshness is tracked lazily through `RevisionStamp`: mutations clear it to
// `0` with a plain store through `&mut`, and the next `revision()` call draws
// a unique stamp from a process-wide atomic counter (`NEXT_REVISION_STAMP`).
// Clones copy the stamp (drawing one first if unstamped) so snapshots keep
// their epoch without invalidating derived indexes until either side mutates.

// `Arena<T>` owns one flat `Vec<T>` with no copy-on-write sharing across
// forks. When callers need cheap checkpoint forks, switch to `PagedArenaSet`
// (generation-routed shared pages), `RetainedArena` (shared published pages
// with absolute slot numbers), or `RootedArena` (shared immutable record
// batches with per-record copy-on-write). Generation checks catch stale slots
// within one arena, but two independent arenas initialized with the same
// generation cannot tell their handles apart; that ownership stays with the
// caller.

// Handle and span types live in `handles.rs`, parent-child trees in
// `hierarchy.rs`, and unit tests in `tests.rs` (plus `tests/handle_spans.rs`).

use std::fmt;
use std::marker::PhantomData;
use std::ops::Range;
use std::sync::atomic::{AtomicU64, Ordering};

/// The next unassigned freshness stamp. A stamp names one arena storage at one
/// mutation epoch, so it is drawn from one process-wide sequence: replacement storage
/// can never present the stamp a derived index was built against.
static NEXT_REVISION_STAMP: AtomicU64 = AtomicU64::new(1);

/// The freshness stamp of one arena. Zero means "mutated since the last query"; the
/// first query after a mutation draws the next process-wide stamp. Mutation stays a
/// plain store through `&mut`, and only queries that follow a mutation touch the
/// shared sequence.
pub(super) struct RevisionStamp(AtomicU64);

impl RevisionStamp {
    const UNSTAMPED: u64 = 0;

    pub(super) const fn unstamped() -> Self {
        Self(AtomicU64::new(Self::UNSTAMPED))
    }

    #[inline]
    pub(super) fn get(&self) -> u64 {
        let current = self.0.load(Ordering::Acquire);
        if current != Self::UNSTAMPED {
            return current;
        }
        self.assign_stamp()
    }

    #[cold]
    #[inline(never)]
    fn assign_stamp(&self) -> u64 {
        let fresh = NEXT_REVISION_STAMP.fetch_add(1, Ordering::Relaxed);
        assert!(fresh != Self::UNSTAMPED, "arena revision overflow");
        match self
            .0
            .compare_exchange(Self::UNSTAMPED, fresh, Ordering::AcqRel, Ordering::Acquire)
        {
            Ok(_) => fresh,
            Err(winner) => winner,
        }
    }

    #[inline]
    pub(super) fn invalidate(&mut self) {
        *self.0.get_mut() = Self::UNSTAMPED;
    }

    /// A copy names the same contents, so it shares the source's stamp. An unstamped
    /// source draws its stamp first; otherwise the two would later draw different
    /// stamps for the same contents, and a snapshot would not keep its epoch.
    #[inline]
    pub(super) fn copy(&self) -> Self {
        Self(AtomicU64::new(self.get()))
    }
}

impl Clone for RevisionStamp {
    #[inline]
    fn clone(&self) -> Self {
        self.copy()
    }
}

// Freshness is derived bookkeeping, not part of an arena's logical value.
impl PartialEq for RevisionStamp {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for RevisionStamp {}

impl fmt::Debug for RevisionStamp {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("RevisionStamp")
    }
}

mod handles;
mod hierarchy;
#[cfg(test)]
mod tests;

pub use handles::{Handle, HandleSpan, SpanHandles};
pub(crate) use handles::{refuse_unresolved, refuse_unresolved_span};
pub use hierarchy::{HierarchyArena, HierarchyNode, HierarchyStorage};

#[derive(Default, record_storage::Record)]
pub struct ArenaSlotStorage {
    pub generations: Vec<u32>, // Parallel to `items`; nonzero generation per physical slot.
    pub occupied: Vec<bool>,   // Parallel to `items`; true while the slot holds a live row.
    pub free_indices: Vec<u32>, // LIFO stack of vacant 1-based `arena_index` values.
}

type SlotMetadata = ArenaSlotStorage;

pub struct ArenaStorageView<'storage, T> {
    pub dummy: &'storage T,
    pub items: &'storage [T],
    pub slots: Option<&'storage ArenaSlotStorage>,
    pub fresh_generation: u32,
    pub fresh: bool,
}

static EMPTY_SLOT_METADATA: SlotMetadata = SlotMetadata {
    generations: Vec::new(),
    occupied: Vec::new(),
    free_indices: Vec::new(),
};

impl Clone for SlotMetadata {
    fn clone(&self) -> Self {
        Self {
            generations: self.generations.clone(),
            occupied: self.occupied.clone(),
            free_indices: self.free_indices.clone(),
        }
    }
    fn clone_from(&mut self, source: &Self) {
        self.generations.clone_from(&source.generations);
        self.occupied.clone_from(&source.occupied);
        self.free_indices.clone_from(&source.free_indices);
    }
}

pub struct Arena<T> {
    dummy: T,      // Shared default returned by `get(Handle::invalid())`.
    items: Vec<T>, // 0-based payload storage; `arena_index` is `index + 1`.
    slot_metadata: Option<Box<SlotMetadata>>, // Lazily allocated on first retirement or clear.
    active_count: usize, // Number of currently occupied slots.
    fresh_generation: u32, // Nonzero generation assigned to every newly appended row.
    fresh: bool,   // True while no slot has been freed or cleared since last empty.
    implicit_slot_metadata: bool, // Physical storage mode separate from logical `fresh`.
    revision: RevisionStamp, // Process-unique stamp of this storage's current contents.
    rewrite_revision: u64, // Monotonic counter bumped on non-append rewrites and frees.
}

impl<T> From<Arena<T>> for crate::RootedArena<T> {
    fn from(arena: Arena<T>) -> Self {
        Self::from_storage_parts(
            arena.dummy,
            arena.items,
            (!arena.implicit_slot_metadata)
                .then(|| *arena.slot_metadata.expect("explicit arena slots")),
            arena.fresh_generation,
            arena.fresh,
        )
    }
}

impl<T> Arena<T> {
    pub fn storage_view(&self) -> ArenaStorageView<'_, T> {
        ArenaStorageView {
            dummy: &self.dummy,
            items: &self.items,
            slots: (!self.implicit_slot_metadata).then(|| self.slot_metadata()),
            fresh_generation: self.fresh_generation,
            fresh: self.fresh,
        }
    }

    #[cfg(test)]
    pub(super) fn storage_allocation_bytes(&self) -> usize {
        self.items.capacity() * std::mem::size_of::<T>()
            + self.slot_metadata.as_ref().map_or(0, |slots| {
                std::mem::size_of::<ArenaSlotStorage>()
                    + slots.generations.capacity() * std::mem::size_of::<u32>()
                    + slots.occupied.capacity() * std::mem::size_of::<bool>()
                    + slots.free_indices.capacity() * std::mem::size_of::<u32>()
            })
    }

    pub fn from_storage(
        dummy: T,
        items: Vec<T>,
        slots: Option<ArenaSlotStorage>,
        fresh_generation: u32,
        fresh: bool,
    ) -> Result<Self, &'static str> {
        if fresh_generation == 0 || items.len() > u32::MAX as usize {
            return Err("arena storage has an invalid generation or row count");
        }
        let active_count = if let Some(slots) = &slots {
            if slots.generations.len() != items.len() || slots.occupied.len() != items.len() {
                return Err("arena slot roster does not match payload storage");
            }
            let mut all_fresh_generation = true;
            for &generation in &slots.generations {
                if generation == 0 {
                    return Err("arena slot roster has a zero generation");
                }
                if generation != fresh_generation {
                    all_fresh_generation = false;
                }
            }
            // Special-case 0 and 1 vacant slots so common deserializations avoid
            // allocating the duplicate-checking bitset.
            match slots.free_indices.as_slice() {
                [] => {
                    if slots.occupied.contains(&false) {
                        return Err("arena free list omits a vacant slot");
                    }
                }
                &[only_arena_index] => {
                    let Some(slot_index) = only_arena_index
                        .checked_sub(1)
                        .map(|index| index as usize)
                        .filter(|&index| index < items.len())
                    else {
                        return Err("arena free list has an out-of-range slot");
                    };
                    if slots.occupied[slot_index] {
                        return Err("arena free list repeats a slot or includes an occupied slot");
                    }
                    if slots.occupied[..slot_index].contains(&false)
                        || slots.occupied[slot_index + 1..].contains(&false)
                    {
                        return Err("arena free list omits a vacant slot");
                    }
                }
                free_indices => {
                    let mut seen_free = vec![0u64; items.len().div_ceil(64)];
                    for &arena_index in free_indices {
                        let Some(slot_index) = arena_index
                            .checked_sub(1)
                            .map(|index| index as usize)
                            .filter(|&index| index < items.len())
                        else {
                            return Err("arena free list has an out-of-range slot");
                        };
                        let word = slot_index / 64;
                        let mask = 1u64 << (slot_index & 63);
                        if slots.occupied[slot_index] || (seen_free[word] & mask) != 0 {
                            return Err(
                                "arena free list repeats a slot or includes an occupied slot",
                            );
                        }
                        seen_free[word] |= mask;
                    }
                    let vacant_count = slots.occupied.iter().filter(|&&occupied| !occupied).count();
                    if vacant_count != free_indices.len() {
                        return Err("arena free list omits a vacant slot");
                    }
                }
            }
            if fresh && (!slots.free_indices.is_empty() || !all_fresh_generation) {
                return Err("arena fresh storage disagrees with its slot roster");
            }
            items.len() - slots.free_indices.len()
        } else {
            if !fresh {
                return Err("arena nonuniform storage is missing its slot roster");
            }
            items.len()
        };
        Ok(Self {
            dummy,
            items,
            implicit_slot_metadata: slots.is_none(),
            slot_metadata: slots.map(Box::new),
            active_count,
            fresh_generation,
            fresh,
            revision: RevisionStamp::unstamped(),
            rewrite_revision: 0,
        })
    }

    #[inline]
    fn slot_metadata(&self) -> &SlotMetadata {
        self.slot_metadata
            .as_deref()
            .unwrap_or(&EMPTY_SLOT_METADATA)
    }

    fn slot_metadata_mut(&mut self) -> &mut SlotMetadata {
        self.slot_metadata
            .get_or_insert_with(|| Box::new(SlotMetadata::default()))
    }

    fn equal_slot_metadata(&self, other: &Self) -> bool {
        match (self.implicit_slot_metadata, other.implicit_slot_metadata) {
            (true, true) => true,
            (false, false) => {
                self.slot_metadata().generations == other.slot_metadata().generations
                    && self.slot_metadata().occupied == other.slot_metadata().occupied
            }
            (true, false) => {
                other
                    .slot_metadata()
                    .generations
                    .iter()
                    .all(|generation| *generation == self.fresh_generation)
                    && other
                        .slot_metadata()
                        .occupied
                        .iter()
                        .all(|occupied| *occupied)
            }
            (false, true) => {
                self.slot_metadata()
                    .generations
                    .iter()
                    .all(|generation| *generation == other.fresh_generation)
                    && self
                        .slot_metadata()
                        .occupied
                        .iter()
                        .all(|occupied| *occupied)
            }
        }
    }

    pub fn equal_by(&self, other: &Self, mut equal: impl FnMut(&T, &T) -> bool) -> bool {
        self.active_count == other.active_count
            && self.fresh_generation == other.fresh_generation
            && self.items.len() == other.items.len()
            && equal(&self.dummy, &other.dummy)
            && self
                .items
                .iter()
                .zip(&other.items)
                .all(|(left, right)| equal(left, right))
            && self.equal_slot_metadata(other)
            && self.slot_metadata().free_indices == other.slot_metadata().free_indices
    }
}

impl<T: PartialEq> PartialEq for Arena<T> {
    fn eq(&self, other: &Self) -> bool {
        self.active_count == other.active_count
            && self.fresh_generation == other.fresh_generation
            && self.items.len() == other.items.len()
            && self.dummy == other.dummy
            && self.items == other.items
            && self.equal_slot_metadata(other)
            && self.slot_metadata().free_indices == other.slot_metadata().free_indices
    }
}

impl<T: Eq> Eq for Arena<T> {}

impl<T: std::fmt::Debug> std::fmt::Debug for Arena<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        struct UniformRows<T> {
            value: T,
            count: usize,
        }
        impl<T: std::fmt::Debug> std::fmt::Debug for UniformRows<T> {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter
                    .debug_list()
                    .entries(std::iter::repeat_n(&self.value, self.count))
                    .finish()
            }
        }
        let mut debug = formatter.debug_struct("Arena");
        debug
            .field("dummy", &self.dummy)
            .field("items", &self.items);
        if self.implicit_slot_metadata {
            debug.field(
                "generations",
                &UniformRows {
                    value: self.fresh_generation,
                    count: self.items.len(),
                },
            );
            debug.field(
                "occupied",
                &UniformRows {
                    value: true,
                    count: self.items.len(),
                },
            );
        } else {
            debug
                .field("generations", &self.slot_metadata().generations)
                .field("occupied", &self.slot_metadata().occupied);
        }
        debug
            .field("free_indices", &self.slot_metadata().free_indices)
            .field("active_count", &self.active_count)
            .field("fresh_generation", &self.fresh_generation)
            .field("fresh", &self.fresh)
            .finish()
    }
}

impl<T: Clone> Clone for Arena<T> {
    fn clone(&self) -> Self {
        Self {
            dummy: self.dummy.clone(),
            items: self.items.clone(),
            slot_metadata: if self.implicit_slot_metadata {
                None
            } else {
                self.slot_metadata.clone()
            },
            active_count: self.active_count,
            fresh_generation: self.fresh_generation,
            fresh: self.fresh,
            implicit_slot_metadata: self.implicit_slot_metadata,
            revision: self.revision.copy(),
            rewrite_revision: self.rewrite_revision,
        }
    }

    fn clone_from(&mut self, source: &Self) {
        self.bump_rewrite_revision();
        self.dummy.clone_from(&source.dummy);
        if source.implicit_slot_metadata {
            if let Some(metadata) = self.slot_metadata.as_mut() {
                metadata.generations.clear();
                metadata.occupied.clear();
                metadata.free_indices.clear();
            }
        } else if let Some(source_metadata) = source.slot_metadata.as_deref() {
            self.slot_metadata_mut().clone_from(source_metadata);
        }
        self.active_count = source.active_count;
        self.fresh_generation = source.fresh_generation;
        self.fresh = source.fresh;
        self.implicit_slot_metadata = source.implicit_slot_metadata;

        // If `items.clone_from` panics mid-way, `items.len()` may have shrunk or
        // only partially grown; truncate slot metadata and recompute `active_count`
        // on unwind so the arena stays structurally valid.
        struct PayloadCloneGuard<'arena, T> {
            arena: &'arena mut Arena<T>,
            complete: bool,
        }

        impl<T> Drop for PayloadCloneGuard<'_, T> {
            fn drop(&mut self) {
                if self.complete {
                    return;
                }
                let length = self.arena.items.len();
                if let Some(metadata) = self.arena.slot_metadata.as_mut() {
                    metadata.generations.truncate(length);
                    metadata.occupied.truncate(length);
                    metadata.free_indices.retain(|arena_index| {
                        storage_index_from_arena_index(*arena_index) < length
                    });
                }
                self.arena.active_count = if self.arena.implicit_slot_metadata {
                    length
                } else {
                    self.arena
                        .slot_metadata()
                        .occupied
                        .iter()
                        .filter(|occupied| **occupied)
                        .count()
                };
            }
        }

        let mut guard = PayloadCloneGuard {
            arena: self,
            complete: false,
        };
        guard.arena.items.clone_from(&source.items);
        guard.complete = true;
    }
}

pub struct ArenaSpanInserter<'arena, T> {
    arena: &'arena mut Arena<T>,
    count: u32,
}

impl<T> Arena<T> {
    #[inline]
    /// A process-unique stamp of this storage's current contents: equal stamps mean
    /// the same storage lineage with no mutation between, so a derived index keyed on
    /// it survives clones and is rebuilt after mutation or storage replacement. Stamps
    /// assigned later are larger.
    pub fn revision(&self) -> u64 {
        self.revision.get()
    }

    #[inline]
    pub fn append_epoch(&self) -> Option<(u64, usize)> {
        self.fresh
            .then_some((self.rewrite_revision, self.items.len()))
    }

    #[inline]
    fn bump_revision(&mut self) {
        self.revision.invalidate();
    }

    #[inline]
    fn bump_rewrite_revision(&mut self) {
        self.bump_revision();
        self.rewrite_revision = self
            .rewrite_revision
            .checked_add(1)
            .expect("arena rewrite revision overflow");
    }
}

impl<T> Arena<T> {
    /// Moves every row of a never-rewritten arena to `generation`, visiting
    /// each row so the caller can move the handles it stores with it. An
    /// arena whose slots were freed or reused keeps per-slot generations that
    /// no single move can rewrite, so it is refused.
    #[inline]
    pub fn relocate_fresh_generation(
        &mut self,
        generation: u32,
        visit: impl FnMut(&mut T),
    ) -> Result<(), &'static str> {
        if generation == 0 {
            return Err("arena generation must be nonzero");
        }
        if !self.fresh || !self.implicit_slot_metadata {
            return Err("arena rows were rewritten after they were appended");
        }
        self.bump_rewrite_revision();
        self.fresh_generation = generation;
        self.items.iter_mut().for_each(visit);
        Ok(())
    }
}

impl<T: Default> Arena<T> {
    #[cold]
    #[inline(never)]
    fn append_slot_metadata_cold(&mut self) {
        let generation = self.fresh_generation;
        let metadata = self.slot_metadata_mut();
        metadata.generations.push(generation);
        metadata.occupied.push(true);
    }

    #[inline]
    fn append_slot_metadata(&mut self) {
        if !self.implicit_slot_metadata {
            self.append_slot_metadata_cold();
        }
    }

    #[cold]
    #[inline(never)]
    fn extend_slot_metadata_cold(&mut self, new_length: usize) {
        let generation = self.fresh_generation;
        let metadata = self.slot_metadata_mut();
        metadata.generations.resize(new_length, generation);
        metadata.occupied.resize(new_length, true);
    }

    #[inline]
    fn extend_slot_metadata(&mut self, new_length: usize) {
        if !self.implicit_slot_metadata {
            self.extend_slot_metadata_cold(new_length);
        }
    }

    #[cold]
    #[inline(never)]
    fn reserve_slot_metadata_cold(&mut self, additional: usize) {
        self.slot_metadata_mut().generations.reserve(additional);
        self.slot_metadata_mut().occupied.reserve(additional);
    }

    fn materialize_slot_metadata(&mut self) {
        if self.implicit_slot_metadata && !self.items.is_empty() {
            let length = self.items.len();
            let generation = self.fresh_generation;
            let metadata = self.slot_metadata_mut();
            metadata.generations.resize(length, generation);
            metadata.occupied.resize(length, true);
            self.implicit_slot_metadata = false;
        }
    }

    #[inline]
    pub fn new() -> Self {
        Self::with_capacity_and_generation(0, 1)
    }

    #[inline]
    pub fn with_generation(generation: u32) -> Self {
        Self::with_capacity_and_generation(0, generation)
    }

    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self::with_capacity_and_generation(capacity, 1)
    }

    #[inline]
    pub fn with_capacity_and_generation(capacity: usize, generation: u32) -> Self {
        assert!(generation != 0, "arena fresh generation must be nonzero");
        Self {
            dummy: T::default(),
            items: Vec::with_capacity(capacity),
            slot_metadata: None,
            active_count: 0,
            fresh_generation: generation,
            fresh: true,
            implicit_slot_metadata: true,
            revision: RevisionStamp::unstamped(),
            rewrite_revision: 0,
        }
    }

    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        self.items.reserve(additional);
        if !self.implicit_slot_metadata {
            self.reserve_slot_metadata_cold(additional);
        }
    }

    /// Releases spare capacity in the backing item storage (and optional slot
    /// metadata), freeing the allocation completely when the arena is empty.
    pub fn shrink_to_fit_exact(&mut self) {
        if self.items.is_empty() {
            if self.items.capacity() != 0 {
                self.items = Vec::new();
            }
        } else if self.items.capacity() > self.items.len() + self.items.len() / 16 {
            self.items.shrink_to_fit();
        }
        if let Some(metadata) = self.slot_metadata.as_mut() {
            if self.implicit_slot_metadata {
                self.slot_metadata = None;
            } else {
                metadata.generations.shrink_to_fit();
                metadata.occupied.shrink_to_fit();
                metadata.free_indices.shrink_to_fit();
            }
        }
    }

    #[inline(always)]
    fn append_fresh(&mut self, item: T) -> Handle<T> {
        self.bump_revision();
        let arena_index = next_arena_index(self.items.len());
        self.items.push(item);
        self.active_count = self.items.len();
        Handle::from_parts(arena_index, self.fresh_generation)
    }

    #[cold]
    #[inline(never)]
    fn append_with_metadata_cold(&mut self, item: T) -> Handle<T> {
        self.bump_revision();
        let arena_index = next_arena_index(self.items.len());
        self.items.push(item);
        self.append_slot_metadata_cold();
        self.active_count = self
            .active_count
            .checked_add(1)
            .expect("arena active count overflow");
        Handle::from_parts(arena_index, self.fresh_generation)
    }

    #[cold]
    #[inline(never)]
    fn insert_with_metadata_cold(&mut self, item: T) -> Handle<T> {
        self.bump_revision();
        if let Some(arena_index) = self
            .slot_metadata
            .as_mut()
            .and_then(|metadata| metadata.free_indices.pop())
        {
            self.rewrite_revision = self
                .rewrite_revision
                .checked_add(1)
                .expect("arena rewrite revision overflow");
            let index = storage_index_from_arena_index(arena_index);

            self.items[index] = item;
            self.slot_metadata_mut().occupied[index] = true;
            self.active_count = self
                .active_count
                .checked_add(1)
                .expect("arena active count overflow");

            return Handle::from_parts(arena_index, self.slot_metadata().generations[index]);
        }

        let arena_index = next_arena_index(self.items.len());
        self.items.push(item);
        self.append_slot_metadata();
        self.active_count = self
            .active_count
            .checked_add(1)
            .expect("arena active count overflow");

        Handle::from_parts(arena_index, self.fresh_generation)
    }

    #[inline]
    pub fn insert(&mut self, item: T) -> Handle<T> {
        if self.slot_metadata.is_some() {
            return self.insert_with_metadata_cold(item);
        }
        self.append_fresh(item)
    }

    #[inline(always)]
    pub fn append(&mut self, item: T) -> Handle<T> {
        if !self.implicit_slot_metadata {
            return self.append_with_metadata_cold(item);
        }
        self.append_fresh(item)
    }

    pub fn append_to_span(&mut self, span: &mut HandleSpan<T>, item: T) -> Handle<T>
    where
        T: Clone,
    {
        self.bump_revision();
        if !span.is_empty()
            && (span.start().generation() != self.fresh_generation
                || span
                    .start()
                    .arena_index()
                    .checked_add(span.count())
                    .expect("arena span index overflow")
                    != next_arena_index(self.items.len()))
        {
            let range = self
                .valid_span_range(*span)
                .expect("arena span append on an unresolvable span");
            let added = range
                .len()
                .checked_add(1)
                .expect("arena span count overflow");
            let count = u32::try_from(added).expect("arena span count overflow");
            let start_index = next_arena_index(self.items.len());
            self.items.reserve(added);
            self.items.extend_from_within(range);
            self.items.push(item);
            let handle = Handle::from_parts(
                next_arena_index(self.items.len() - 1),
                self.fresh_generation,
            );
            self.extend_slot_metadata(self.items.len());
            self.active_count = self
                .active_count
                .checked_add(added)
                .expect("arena active count overflow");
            *span = HandleSpan::from_parts(
                Handle::from_parts(start_index, self.fresh_generation),
                count,
            );
            return handle;
        }

        let handle = self.append(item);
        *span = if span.is_empty() {
            HandleSpan::from_parts(handle, 1)
        } else {
            HandleSpan::from_parts(
                span.start(),
                span.count()
                    .checked_add(1)
                    .expect("arena span count overflow"),
            )
        };
        handle
    }

    #[inline]
    pub fn insert_many(&mut self, items: impl IntoIterator<Item = T>) -> HandleSpan<T> {
        self.bump_revision();
        let start_length = self.items.len();
        let start_index = next_arena_index(start_length);
        let iterator = items.into_iter();
        self.items.reserve(iterator.size_hint().0);
        self.items.extend(iterator);
        let added = self.items.len() - start_length;

        if added == 0 {
            HandleSpan::empty()
        } else {
            let count = u32::try_from(added).expect("arena span count overflow");
            let _ = next_arena_index(self.items.len() - 1);
            self.extend_slot_metadata(self.items.len());
            self.active_count = self
                .active_count
                .checked_add(added)
                .expect("arena active count overflow");

            HandleSpan::from_parts(
                Handle::from_parts(start_index, self.fresh_generation),
                count,
            )
        }
    }

    pub fn try_insert_many_with<E>(
        &mut self,
        insert_items: impl FnOnce(&mut ArenaSpanInserter<'_, T>) -> Result<(), E>,
    ) -> Result<HandleSpan<T>, E> {
        self.bump_revision();
        let start_length = self.items.len();
        let start_active_count = self.active_count;
        let start_index = next_arena_index(start_length);
        let mut inserter = ArenaSpanInserter {
            arena: self,
            count: 0,
        };

        if let Err(error) = insert_items(&mut inserter) {
            inserter.arena.items.truncate(start_length);
            if let Some(metadata) = inserter.arena.slot_metadata.as_mut() {
                metadata.generations.truncate(start_length);
                metadata.occupied.truncate(start_length);
            }
            inserter.arena.active_count = start_active_count;
            return Err(error);
        }

        if inserter.count == 0 {
            Ok(HandleSpan::empty())
        } else {
            Ok(HandleSpan::from_parts(
                Handle::from_parts(start_index, inserter.arena.fresh_generation),
                inserter.count,
            ))
        }
    }

    pub fn try_insert_many<E>(
        &mut self,
        items: impl IntoIterator<Item = Result<T, E>>,
    ) -> Result<HandleSpan<T>, E> {
        self.bump_revision();
        let start_length = self.items.len();
        let start_index = next_arena_index(start_length);
        let iterator = items.into_iter();
        self.items.reserve(iterator.size_hint().0);
        let mut count = 0u32;

        for item in iterator {
            match item {
                Ok(item) => {
                    self.items.push(item);
                    count = count.checked_add(1).expect("arena span count overflow");
                }
                Err(error) => {
                    self.items.truncate(start_length);
                    return Err(error);
                }
            }
        }

        if count == 0 {
            Ok(HandleSpan::empty())
        } else {
            let _ = next_arena_index(self.items.len() - 1);
            self.extend_slot_metadata(self.items.len());
            self.active_count = self
                .active_count
                .checked_add(usize::try_from(count).expect("arena span count overflow"))
                .expect("arena active count overflow");

            Ok(HandleSpan::from_parts(
                Handle::from_parts(start_index, self.fresh_generation),
                count,
            ))
        }
    }

    pub fn copy_span_pair(&mut self, first: HandleSpan<T>, second: HandleSpan<T>) -> HandleSpan<T>
    where
        T: Clone,
    {
        let first_range = self.valid_span_range(first);
        let second_range = self.valid_span_range(second);
        let count = first_range
            .as_ref()
            .map_or(0, Range::len)
            .checked_add(second_range.as_ref().map_or(0, Range::len))
            .expect("arena copied span count overflow");

        if count == 0 {
            return HandleSpan::empty();
        }
        self.bump_revision();

        let start_index = next_arena_index(self.items.len());
        self.items.reserve(count);

        if let Some(first_range) = first_range {
            self.items.extend_from_within(first_range);
        }

        if let Some(second_range) = second_range {
            self.items.extend_from_within(second_range);
        }

        self.extend_slot_metadata(self.items.len());
        self.active_count = self
            .active_count
            .checked_add(count)
            .expect("arena active count overflow");

        HandleSpan::from_parts(
            Handle::from_parts(start_index, self.fresh_generation),
            count.try_into().expect("arena span count overflow"),
        )
    }

    /// Resolves a live row, or the shared default for handle zero. A nonzero
    /// handle that does not resolve here is refused; see `refuse_unresolved`.
    #[inline(always)]
    #[track_caller]
    pub fn get(&self, handle: Handle<T>) -> &T {
        match self.try_get(handle) {
            Some(item) => item,
            None if !handle.is_valid() => &self.dummy,
            None => refuse_unresolved("get", handle.arena_index(), handle.generation()),
        }
    }

    /// Resolves a live row without substituting the shared default. Zero,
    /// retired generations and out-of-range handles return `None`; ownership
    /// by a particular arena still requires its owning context.
    #[inline(always)]
    pub fn try_get(&self, handle: Handle<T>) -> Option<&T> {
        self.items.get(self.index_from_valid_handle(handle))
    }

    /// Resolves a live row for writing. Every unresolved handle is refused,
    /// handle zero included: a write through it would change the shared
    /// default that every absent lookup of this arena answers with.
    #[inline]
    #[track_caller]
    pub fn get_mut(&mut self, handle: Handle<T>) -> &mut T {
        let index = self.index_from_valid_handle(handle);
        if index >= self.items.len() {
            refuse_unresolved("get_mut", handle.arena_index(), handle.generation());
        }
        self.bump_rewrite_revision();
        &mut self.items[index]
    }

    /// Retires a live row and makes its slot available for reuse.
    /// Returns false if the handle does not resolve to a live row.
    pub fn free(&mut self, handle: Handle<T>) -> bool {
        self.retire_with_replacement(handle, T::default)
    }

    pub(super) fn retire_with_replacement(
        &mut self,
        handle: Handle<T>,
        replacement: impl FnOnce() -> T,
    ) -> bool {
        let index = self.index_from_valid_handle(handle);

        if index == invalid_index() {
            return false;
        }
        self.bump_rewrite_revision();

        let replacement = replacement();
        self.materialize_slot_metadata();
        self.items[index] = replacement;
        self.slot_metadata_mut().occupied[index] = false;
        self.slot_metadata_mut().generations[index] =
            next_generation(self.slot_metadata().generations[index]);
        self.slot_metadata_mut()
            .free_indices
            .push(next_arena_index(index));
        self.active_count -= 1;
        self.fresh = false;

        true
    }

    #[inline]
    pub fn is_valid(&self, handle: Handle<T>) -> bool {
        self.index_from_valid_handle(handle) != invalid_index()
    }

    #[inline]
    pub fn handle_of(&self, item: &T) -> Option<Handle<T>> {
        let size = std::mem::size_of::<T>();
        // Zero-sized rows have no distinct addresses and would divide by zero.
        if size == 0 {
            return None;
        }
        let base = self.items.as_ptr().addr();
        let address = std::ptr::from_ref(item).addr();
        let offset_bytes = address.checked_sub(base)?;
        let index = offset_bytes / size;
        let candidate = self.items.get(index)?;
        // Reject unaligned pointers that landed inside a slot's byte range.
        if !std::ptr::eq(candidate, item) {
            return None;
        }
        if self.fresh {
            return Some(Handle::from_parts(
                next_arena_index(index),
                self.fresh_generation,
            ));
        }
        self.slot_metadata()
            .occupied
            .get(index)
            .copied()
            .unwrap_or(false)
            .then(|| {
                Handle::from_parts(
                    next_arena_index(index),
                    self.slot_metadata().generations[index],
                )
            })
    }

    #[inline]
    pub fn span(&self, span: HandleSpan<T>) -> Option<&[T]> {
        if span.is_empty() {
            return Some(&[]);
        }

        let range = self.valid_span_range(span)?;

        self.items.get(range)
    }

    /// Resolves a span, or no rows for an empty span. A nonempty span that does
    /// not resolve is refused rather than read as having no members.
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
        self.bump_rewrite_revision();
        if span.is_empty() {
            return Some(&mut []);
        }

        let range = self.valid_span_range(span)?;

        self.items.get_mut(range)
    }

    #[inline]
    #[track_caller]
    pub fn span_mut_or_empty(&mut self, span: HandleSpan<T>) -> &mut [T] {
        if span.is_empty() {
            return &mut [];
        }
        let Some(range) = self.valid_span_range(span) else {
            refuse_unresolved_span("span_mut_or_empty", span);
        };
        self.bump_rewrite_revision();
        &mut self.items[range]
    }

    #[inline]
    fn valid_span_range(&self, span: HandleSpan<T>) -> Option<Range<usize>> {
        if self.fresh {
            let start_handle = span.start();
            if !start_handle.is_valid() || start_handle.generation() != self.fresh_generation {
                return None;
            }
            let start = storage_index_from_arena_index(start_handle.arena_index());
            let count = usize::try_from(span.count()).ok()?;
            let end = start.checked_add(count)?;
            return (end <= self.items.len()).then_some(start..end);
        }
        self.valid_nonfresh_span_range(span)
    }

    #[cold]
    #[inline(never)]
    fn valid_nonfresh_span_range(&self, span: HandleSpan<T>) -> Option<Range<usize>> {
        let start = self.index_from_valid_handle(span.start());
        if start == invalid_index() {
            return None;
        }

        let count = usize::try_from(span.count()).ok()?;
        let end = start.checked_add(count)?;
        let occupied = self.slot_metadata().occupied.get(start..end)?;
        let generations = self.slot_metadata().generations.get(start..end)?;

        if occupied.iter().any(|occupied| !occupied) {
            return None;
        }

        if generations
            .iter()
            .any(|generation| *generation != span.start().generation())
        {
            return None;
        }

        Some(start..end)
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.active_count
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn clear(&mut self) {
        self.bump_rewrite_revision();
        self.materialize_slot_metadata();
        if let Some(metadata) = self.slot_metadata.as_mut() {
            for (index, item) in self.items.iter_mut().enumerate() {
                *item = T::default();
                metadata.generations[index] = next_generation(metadata.generations[index]);
                metadata.occupied[index] = false;
            }
            metadata.free_indices.clear();
            metadata
                .free_indices
                .extend((0..self.items.len()).map(next_arena_index));
        }
        self.active_count = 0;
        self.fresh = self.items.is_empty();
    }

    pub fn rewind_appended(&mut self, retained_length: usize) {
        assert!(self.fresh, "append rewind requires an unretired arena");
        assert!(
            retained_length <= self.items.len(),
            "append rewind exceeds arena"
        );
        self.bump_rewrite_revision();
        self.items.truncate(retained_length);
        if let Some(metadata) = self.slot_metadata.as_mut() {
            metadata.generations.truncate(retained_length);
            metadata.occupied.truncate(retained_length);
        }
        self.active_count = retained_length;
    }

    /// Reuse dense storage without allowing a retired handle to name a new row.
    pub fn retire_all_retain_capacity(&mut self) {
        // Advance past the highest generation ever issued by any slot in this
        // arena so no prior handle can accidentally match a newly appended row.
        let latest_generation = if self.implicit_slot_metadata {
            self.fresh_generation
        } else {
            self.slot_metadata()
                .generations
                .iter()
                .copied()
                .fold(self.fresh_generation, u32::max)
        };
        let generation = latest_generation
            .checked_add(1)
            .expect("arena generation exhausted during dense retirement");
        self.reset_retain_capacity();
        self.fresh_generation = generation;
    }

    #[inline]
    pub fn reset_retain_capacity(&mut self) {
        self.bump_rewrite_revision();
        self.items.clear();
        if let Some(metadata) = self.slot_metadata.as_mut() {
            metadata.generations.clear();
            metadata.occupied.clear();
            metadata.free_indices.clear();
        }
        self.active_count = 0;
        self.fresh = true;
        self.implicit_slot_metadata = true;
    }

    #[inline]
    pub fn reset_retain_capacity_with_generation(&mut self, generation: u32) {
        assert!(generation != 0, "arena fresh generation must be nonzero");
        self.reset_retain_capacity();
        self.fresh_generation = generation;
    }

    pub fn map<U: Default>(self, mut map_item: impl FnMut(T) -> U) -> Arena<U> {
        let mut items = Vec::with_capacity(self.items.len());
        items.extend(self.items.into_iter().map(&mut map_item));

        Arena {
            dummy: U::default(),
            items,
            slot_metadata: self.slot_metadata,
            active_count: self.active_count,
            fresh_generation: self.fresh_generation,
            fresh: self.fresh,
            implicit_slot_metadata: self.implicit_slot_metadata,
            revision: RevisionStamp::unstamped(),
            rewrite_revision: self.rewrite_revision,
        }
    }

    #[inline]
    pub fn storage_slice(&self) -> &[T] {
        &self.items
    }

    #[inline]
    pub fn dummy(&self) -> &T {
        &self.dummy
    }

    #[inline]
    pub fn iter(&self) -> ArenaIter<'_, T> {
        ArenaIter {
            arena: self,
            index: 0,
            back_index: self.items.len(),
            marker: PhantomData,
        }
    }

    #[inline]
    pub fn iter_from(&self, start: usize) -> ArenaIter<'_, T> {
        ArenaIter {
            arena: self,
            index: start.min(self.items.len()),
            back_index: self.items.len(),
            marker: PhantomData,
        }
    }

    #[cfg(test)]
    pub fn into_items(self) -> impl Iterator<Item = T> {
        let implicit = self.implicit_slot_metadata;
        let occupied = self.slot_metadata.map(|metadata| metadata.occupied);
        self.items
            .into_iter()
            .enumerate()
            .filter_map(move |(index, item)| {
                (implicit || occupied.as_deref().unwrap_or(&[])[index]).then_some(item)
            })
    }

    pub fn for_each_mut(&mut self, mut visit: impl FnMut(Handle<T>, &mut T)) {
        self.bump_rewrite_revision();
        if self.implicit_slot_metadata {
            for (index, item) in self.items.iter_mut().enumerate() {
                visit(
                    Handle::from_parts(next_arena_index(index), self.fresh_generation),
                    item,
                );
            }
            return;
        }
        let Some(metadata) = self.slot_metadata.as_deref() else {
            return;
        };
        for (index, ((&occupied, &generation), item)) in metadata
            .occupied
            .iter()
            .zip(&metadata.generations)
            .zip(&mut self.items)
            .enumerate()
        {
            if occupied {
                visit(
                    Handle::from_parts(next_arena_index(index), generation),
                    item,
                );
            }
        }
    }

    #[inline]
    fn index_from_valid_handle(&self, handle: Handle<T>) -> usize {
        if !handle.is_valid() || handle.generation() == 0 {
            return invalid_index();
        }

        let index = storage_index_from_arena_index(handle.arena_index());

        if self.fresh {
            return if handle.generation() == self.fresh_generation && index < self.items.len() {
                index
            } else {
                invalid_index()
            };
        }

        self.nonfresh_index_from_valid_handle(handle, index)
    }

    #[cold]
    #[inline(never)]
    fn nonfresh_index_from_valid_handle(&self, handle: Handle<T>, index: usize) -> usize {
        let metadata = self.slot_metadata();
        if metadata
            .generations
            .get(index)
            .is_some_and(|generation| *generation == handle.generation())
            && metadata
                .occupied
                .get(index)
                .is_some_and(|occupied| *occupied)
        {
            index
        } else {
            invalid_index()
        }
    }
}

impl<T: Default> ArenaSpanInserter<'_, T> {
    /// Only the rows written by this insertion, excluding earlier spans in the arena.
    pub fn inserted(&self) -> &[T] {
        let start = self.arena.items.len() - self.count as usize;
        &self.arena.items[start..]
    }

    pub fn insert(&mut self, item: T) -> Handle<T> {
        let arena_index = next_arena_index(self.arena.items.len());

        self.arena.items.push(item);
        self.arena.append_slot_metadata();
        self.arena.active_count = self
            .arena
            .active_count
            .checked_add(1)
            .expect("arena active count overflow");
        self.count = self
            .count
            .checked_add(1)
            .expect("arena span count overflow");

        Handle::from_parts(arena_index, self.arena.fresh_generation)
    }
}

impl<T: Default> Default for Arena<T> {
    fn default() -> Self {
        Self::new()
    }
}

pub struct ArenaIter<'arena, T> {
    arena: &'arena Arena<T>,
    index: usize,
    back_index: usize,
    marker: PhantomData<&'arena T>,
}

impl<'arena, T: Default> Iterator for ArenaIter<'arena, T> {
    type Item = (Handle<T>, &'arena T);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.arena.fresh {
            if self.index >= self.back_index {
                return None;
            }
            let index = self.index;
            self.index += 1;
            let handle = Handle::from_parts(next_arena_index(index), self.arena.fresh_generation);
            return Some((handle, &self.arena.items[index]));
        }
        while self.index < self.back_index {
            let index = self.index;
            self.index += 1;

            if !self.arena.slot_metadata().occupied[index] {
                continue;
            }

            let arena_index = next_arena_index(index);
            let handle =
                Handle::from_parts(arena_index, self.arena.slot_metadata().generations[index]);

            return Some((handle, &self.arena.items[index]));
        }

        None
    }

    #[inline]
    fn nth(&mut self, skip_count: usize) -> Option<Self::Item> {
        if self.arena.fresh {
            let remaining = self.back_index.saturating_sub(self.index);
            if skip_count >= remaining {
                self.index = self.back_index;
                return None;
            }
            let index = self.index + skip_count;
            self.index = index + 1;
            let handle = Handle::from_parts(next_arena_index(index), self.arena.fresh_generation);
            return Some((handle, &self.arena.items[index]));
        }
        for _ in 0..skip_count {
            self.next()?;
        }
        self.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining_slots = self.back_index.saturating_sub(self.index);
        if self.arena.fresh {
            (remaining_slots, Some(remaining_slots))
        } else {
            (0, Some(remaining_slots.min(self.arena.active_count)))
        }
    }
}

impl<'arena, T: Default> DoubleEndedIterator for ArenaIter<'arena, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.arena.fresh {
            if self.index >= self.back_index {
                return None;
            }
            self.back_index -= 1;
            let index = self.back_index;
            let handle = Handle::from_parts(next_arena_index(index), self.arena.fresh_generation);
            return Some((handle, &self.arena.items[index]));
        }
        while self.index < self.back_index {
            self.back_index -= 1;
            let index = self.back_index;

            if !self.arena.slot_metadata().occupied[index] {
                continue;
            }

            let arena_index = next_arena_index(index);
            let handle =
                Handle::from_parts(arena_index, self.arena.slot_metadata().generations[index]);

            return Some((handle, &self.arena.items[index]));
        }

        None
    }

    #[inline]
    fn nth_back(&mut self, skip_count: usize) -> Option<Self::Item> {
        if self.arena.fresh {
            let remaining = self.back_index.saturating_sub(self.index);
            if skip_count >= remaining {
                self.back_index = self.index;
                return None;
            }
            let index = self.back_index - 1 - skip_count;
            self.back_index = index;
            let handle = Handle::from_parts(next_arena_index(index), self.arena.fresh_generation);
            return Some((handle, &self.arena.items[index]));
        }
        for _ in 0..skip_count {
            self.next_back()?;
        }
        self.next_back()
    }
}

impl<T: Default> std::iter::FusedIterator for ArenaIter<'_, T> {}

#[inline]
fn invalid_index() -> usize {
    usize::MAX
}

#[inline]
fn next_arena_index(storage_length: usize) -> u32 {
    storage_length
        .checked_add(1)
        .and_then(|index| index.try_into().ok())
        .expect("arena index overflow")
}

#[inline]
fn storage_index_from_arena_index(arena_index: u32) -> usize {
    arena_index
        .checked_sub(1)
        .and_then(|index| usize::try_from(index).ok())
        .unwrap_or_else(invalid_index)
}

// Skip 0 on wraparound because generation 0 is reserved for `Handle::invalid()`.
#[inline]
fn next_generation(generation: u32) -> u32 {
    let next = generation.wrapping_add(1);

    if next == 0 { 1 } else { next }
}

impl<T: record_storage::Record> record_storage::Record for Arena<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            let storage = self.storage_view();
            storage.dummy.write(output)?;
            output.record(|output| {
                output.sequence(storage.items.len())?;
                for item in storage.items {
                    item.write(output)?;
                }
                Ok(())
            })?;
            match storage.slots {
                Some(slots) => {
                    true.write(output)?;
                    slots.write(output)?;
                }
                None => false.write(output)?,
            }
            storage.fresh_generation.write(output)?;
            storage.fresh.write(output)
        })
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let dummy = T::read(input)?;
            let items = Vec::<T>::read(input)?;
            let slots = if bool::read(input)? {
                Some(ArenaSlotStorage::read(input)?)
            } else {
                None
            };
            Self::from_storage(dummy, items, slots, u32::read(input)?, bool::read(input)?)
                .map_err(|reason| input.error(reason))
        })
    }
}
