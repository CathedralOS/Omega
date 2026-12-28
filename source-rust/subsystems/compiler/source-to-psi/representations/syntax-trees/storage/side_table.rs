//! Dense side-table indexing contracts over frozen `SyntaxTrees` arenas.
//!
//! Syntax-tree handles carry `(arena_index, generation)` coordinates across pages of
//! `PagedArenaSet`. Downstream additive passes (`ResolvedSideTable`, `TypedSideTable`,
//! `PreparedSideTable`) pre-size flat dense storage from [`SyntaxTableCounts`] and map
//! paged handles bijectively to `0..count` through [`DenseHandleIndex`] and
//! [`DenseSyntaxIndex`] in O(1) without hash maps.

// Support module implementing O(1) bijective `DenseHandleIndex`, `DenseSyntaxIndex`, `DenseSideTable`, and `DenseSentinelTable`.

use crate::expression::{ExpressionHandle, ExpressionNode};
use crate::item::{Item, ItemHandle};
use crate::statement::{StatementHandle, StatementNode};
use crate::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::{SyntaxTreeTables, SyntaxTrees};
use arena::{Handle, PagedArenaSet};
use std::fmt;
use std::marker::PhantomData;

#[cfg(test)]
mod tests;

/// Row counts for the four primary syntax-tree arenas so additive side-tables
/// can pre-size flat dense storage in O(1) without reallocation.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct SyntaxTableCounts {
    pub item_count: usize,
    pub expression_count: usize,
    pub statement_count: usize,
    pub type_reference_count: usize,
}

impl SyntaxTableCounts {
    /// Total allocated syntax nodes across the four primary arenas.
    #[inline]
    pub const fn total_count(self) -> usize {
        self.item_count + self.expression_count + self.statement_count + self.type_reference_count
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct PageDenseRange {
    dense_base: u32, // Running start offset in `0..total_count`; stays monotonic even on empty gap pages.
    slot_count: u32, // Populated 1-based slots on this page (`0` for unpopulated generation gaps).
}

/// O(1) bijective mapping from paged `Handle<Row>` coordinates to dense `0..len()` indices.
///
/// Each non-empty arena page contributes a contiguous range
/// `[dense_base, dense_base + slot_count)` indexed directly by
/// `generation - first_generation` (no `HashMap` or `BTreeMap`).
pub struct DenseHandleIndex<Row> {
    first_generation: u32, // Lowest populated generation (`0` when empty).
    page_ranges: Vec<PageDenseRange>, // Direct-indexed by `generation - first_generation`.
    total_count: usize,    // Sum of `slot_count` across `page_ranges`.
    marker: PhantomData<fn() -> Row>,
}

impl<Row> DenseHandleIndex<Row> {
    /// An empty index containing zero handles.
    #[inline]
    pub const fn empty() -> Self {
        Self {
            first_generation: 0,
            page_ranges: Vec::new(),
            total_count: 0,
            marker: PhantomData,
        }
    }

    pub(crate) fn from_arena(arena: &PagedArenaSet<Row>) -> Self
    where
        Row: Default,
    {
        Self::from_columns(arena)
    }

    pub(crate) fn from_columns<Column: Default>(arena: &PagedArenaSet<Column>) -> Self {
        let total_count = arena.len();
        if total_count == 0 {
            return Self::empty();
        }

        let mut first_generation: u32 = 0;
        let mut page_ranges: Vec<PageDenseRange> = Vec::new();
        let mut running_dense_base: u32 = 0;

        let mut active_generation: u32 = 0;
        let mut active_slot_count: u32 = 0;

        for (handle, _) in arena.iter() {
            let generation = handle.generation();
            let arena_index = handle.arena_index();
            debug_assert!(generation != 0 && arena_index != 0);

            if active_generation == 0 {
                first_generation = generation;
                active_generation = generation;
                assert_eq!(
                    arena_index, 1,
                    "dense syntax handle index requires contiguous 1-based arena slots per page"
                );
                active_slot_count = 1;
            } else if generation == active_generation {
                active_slot_count = active_slot_count
                    .checked_add(1)
                    .expect("dense syntax handle index slot count overflow");
                assert_eq!(
                    arena_index, active_slot_count,
                    "dense syntax handle index requires contiguous 1-based arena slots per page"
                );
            } else {
                assert!(
                    generation > active_generation,
                    "paged arena iterator must yield generations in ascending order"
                );
                record_page_range(
                    &mut page_ranges,
                    first_generation,
                    active_generation,
                    running_dense_base,
                    active_slot_count,
                );
                running_dense_base = running_dense_base
                    .checked_add(active_slot_count)
                    .expect("dense syntax handle index total count overflow");
                active_generation = generation;
                assert_eq!(
                    arena_index, 1,
                    "dense syntax handle index requires contiguous 1-based arena slots per page"
                );
                active_slot_count = 1;
            }
        }

        if active_generation != 0 {
            record_page_range(
                &mut page_ranges,
                first_generation,
                active_generation,
                running_dense_base,
                active_slot_count,
            );
            running_dense_base = running_dense_base
                .checked_add(active_slot_count)
                .expect("dense syntax handle index total count overflow");
        }

        assert_eq!(
            running_dense_base as usize, total_count,
            "dense syntax handle index count must match arena length"
        );
        Self {
            first_generation,
            page_ranges,
            total_count,
            marker: PhantomData,
        }
    }

    /// Total number of handles indexed in `0..len()`.
    #[inline]
    pub fn len(&self) -> usize {
        self.total_count
    }

    /// Returns `true` when zero handles are indexed.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.total_count == 0
    }

    /// Maps a paged handle to its dense 0-based `usize` index in O(1), or `None` if
    /// the handle is invalid, out of range, or belongs to an unindexed generation.
    #[inline]
    pub fn dense_index(&self, handle: Handle<Row>) -> Option<usize> {
        let arena_index = handle.arena_index();
        if arena_index == 0 {
            return None;
        }
        let generation_offset = handle.generation().checked_sub(self.first_generation)?;
        let range = *self
            .page_ranges
            .get(usize::try_from(generation_offset).ok()?)?;
        let zero_based_slot = arena_index - 1;
        if zero_based_slot >= range.slot_count {
            return None;
        }
        Some((range.dense_base + zero_based_slot) as usize)
    }

    /// Maps a paged handle to its dense 0-based `u32` slot index in O(1).
    #[inline]
    pub fn slot_index(&self, handle: Handle<Row>) -> Option<u32> {
        self.dense_index(handle)
            .map(|dense_index| u32::try_from(dense_index).expect("dense slot index exceeds u32"))
    }

    /// Returns `true` when `handle` belongs to this frozen index.
    #[inline]
    pub fn contains(&self, handle: Handle<Row>) -> bool {
        self.dense_index(handle).is_some()
    }

    /// Inverse lookup: returns the handle mapped to `dense_index`, or `None` if out of bounds.
    pub fn handle_at(&self, dense_index: usize) -> Option<Handle<Row>> {
        if dense_index >= self.total_count {
            return None;
        }
        // `page_ranges` is monotonically non-decreasing in `dense_base + slot_count`
        // (gap pages have `slot_count == 0` at the running `dense_base`), so
        // `partition_point` skips empty gap pages and lands on the owning page.
        let page_offset = self.page_ranges.partition_point(|range| {
            (range.dense_base as usize) + (range.slot_count as usize) <= dense_index
        });
        let range = *self.page_ranges.get(page_offset)?;
        debug_assert!(range.slot_count > 0);
        let generation = self
            .first_generation
            .checked_add(u32::try_from(page_offset).ok()?)?;
        let slot_offset = u32::try_from(dense_index - range.dense_base as usize).ok()?;
        debug_assert!(slot_offset < range.slot_count);
        Some(Handle::from_parts(slot_offset + 1, generation))
    }

    /// Iterates every `(dense_index, handle)` pair in dense `0..len()` order.
    pub fn handles(&self) -> impl Iterator<Item = (usize, Handle<Row>)> + '_ {
        self.page_ranges
            .iter()
            .enumerate()
            .flat_map(|(page_offset, range)| {
                let generation = self.first_generation + page_offset as u32;
                let dense_base = range.dense_base as usize;
                (0..range.slot_count).map(move |slot_offset| {
                    (
                        dense_base + slot_offset as usize,
                        Handle::from_parts(slot_offset + 1, generation),
                    )
                })
            })
    }

    /// Iterates every `(dense_index, handle)` pair in dense `start_dense..len()` order
    /// using a single `partition_point` seek over page ranges instead of per-slot binary search.
    pub fn handles_from(
        &self,
        start_dense: usize,
    ) -> impl Iterator<Item = (usize, Handle<Row>)> + '_ {
        let first_page_offset = if start_dense >= self.total_count {
            self.page_ranges.len()
        } else {
            self.page_ranges.partition_point(|range| {
                (range.dense_base as usize) + (range.slot_count as usize) <= start_dense
            })
        };
        let first_generation = self.first_generation;
        self.page_ranges[first_page_offset..]
            .iter()
            .enumerate()
            .flat_map(move |(relative_page, range)| {
                let page_offset = first_page_offset + relative_page;
                let generation = first_generation + page_offset as u32;
                let dense_base = range.dense_base as usize;
                let first_slot = if relative_page == 0 {
                    start_dense.saturating_sub(dense_base) as u32
                } else {
                    0
                };
                (first_slot..range.slot_count).map(move |slot_offset| {
                    (
                        dense_base + slot_offset as usize,
                        Handle::from_parts(slot_offset + 1, generation),
                    )
                })
            })
    }
}

fn record_page_range(
    page_ranges: &mut Vec<PageDenseRange>,
    first_generation: u32,
    generation: u32,
    dense_base: u32,
    slot_count: u32,
) {
    let generation_offset = usize::try_from(generation - first_generation)
        .expect("dense syntax handle index generation offset exceeds usize");
    // Fill any skipped generations with `slot_count: 0` at the current
    // `dense_base` so `dense_index` rejects gaps via `zero_based_slot >= 0`
    // while `handle_at`'s binary search stays monotonic.
    if page_ranges.len() <= generation_offset {
        page_ranges.resize(
            generation_offset + 1,
            PageDenseRange {
                dense_base,
                slot_count: 0,
            },
        );
    }
    page_ranges[generation_offset] = PageDenseRange {
        dense_base,
        slot_count,
    };
}

impl<Row> Clone for DenseHandleIndex<Row> {
    fn clone(&self) -> Self {
        Self {
            first_generation: self.first_generation,
            page_ranges: self.page_ranges.clone(),
            total_count: self.total_count,
            marker: PhantomData,
        }
    }
}

impl<Row> Default for DenseHandleIndex<Row> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<Row> PartialEq for DenseHandleIndex<Row> {
    fn eq(&self, other: &Self) -> bool {
        self.first_generation == other.first_generation
            && self.page_ranges == other.page_ranges
            && self.total_count == other.total_count
    }
}

impl<Row> Eq for DenseHandleIndex<Row> {}

impl<Row> fmt::Debug for DenseHandleIndex<Row> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("DenseHandleIndex")
            .field("first_generation", &self.first_generation)
            .field("page_ranges", &self.page_ranges)
            .field("total_count", &self.total_count)
            .finish()
    }
}

/// Frozen dense handle indices for the four primary arenas of a [`SyntaxTrees`].
///
/// Build once after parsing/freezing a `SyntaxTrees` (`trees.dense_index()`) and share
/// across downstream additive side-tables (`ResolvedSideTable`, `TypedSideTable`,
/// `PreparedSideTable`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DenseSyntaxIndex {
    pub items: DenseHandleIndex<Item>,
    pub expressions: DenseHandleIndex<ExpressionNode>,
    pub statements: DenseHandleIndex<StatementNode>,
    pub type_references: DenseHandleIndex<TypeReferenceNode>,
}

impl DenseSyntaxIndex {
    /// Builds dense handle indices for all four primary arenas in `tables`.
    pub fn from_tables(tables: &SyntaxTreeTables) -> Self {
        Self {
            items: tables.items.dense_item_index(),
            expressions: tables.expressions.dense_expression_index(),
            statements: tables.statements.dense_statement_index(),
            type_references: tables.type_references.dense_type_reference_index(),
        }
    }

    /// Builds dense handle indices for all four primary arenas in `trees`.
    pub fn from_trees(trees: &SyntaxTrees) -> Self {
        Self::from_tables(&trees.tables)
    }

    /// Row counts covered by this frozen index.
    #[inline]
    pub fn table_counts(&self) -> SyntaxTableCounts {
        SyntaxTableCounts {
            item_count: self.items.len(),
            expression_count: self.expressions.len(),
            statement_count: self.statements.len(),
            type_reference_count: self.type_references.len(),
        }
    }

    #[inline]
    pub fn item_index(&self, handle: ItemHandle) -> Option<usize> {
        self.items.dense_index(handle)
    }

    #[inline]
    pub fn item_slot(&self, handle: ItemHandle) -> Option<u32> {
        self.items.slot_index(handle)
    }

    #[inline]
    pub fn expression_index(&self, handle: ExpressionHandle) -> Option<usize> {
        self.expressions.dense_index(handle)
    }

    #[inline]
    pub fn expression_slot(&self, handle: ExpressionHandle) -> Option<u32> {
        self.expressions.slot_index(handle)
    }

    #[inline]
    pub fn statement_index(&self, handle: StatementHandle) -> Option<usize> {
        self.statements.dense_index(handle)
    }

    #[inline]
    pub fn statement_slot(&self, handle: StatementHandle) -> Option<u32> {
        self.statements.slot_index(handle)
    }

    #[inline]
    pub fn type_reference_index(&self, handle: TypeReferenceHandle) -> Option<usize> {
        self.type_references.dense_index(handle)
    }

    #[inline]
    pub fn type_reference_slot(&self, handle: TypeReferenceHandle) -> Option<u32> {
        self.type_references.slot_index(handle)
    }
}

/// Flat dense `Vec<Value>` side-table sized to a frozen syntax arena count.
///
/// Indexed either directly by dense 0-based slot (`get_slot`/`set_slot`) or by paged
/// syntax handle through a shared [`DenseHandleIndex`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DenseSideTable<Value> {
    slots: Vec<Value>,
}

impl<Value> DenseSideTable<Value> {
    /// Allocates a dense side-table of `slot_count` entries initialized to `initial_value`.
    pub fn new(slot_count: usize, initial_value: Value) -> Self
    where
        Value: Clone,
    {
        Self {
            slots: vec![initial_value; slot_count],
        }
    }

    /// Allocates a dense side-table of `slot_count` default-initialized entries.
    pub fn with_default(slot_count: usize) -> Self
    where
        Value: Default,
    {
        let mut slots = Vec::with_capacity(slot_count);
        slots.resize_with(slot_count, Value::default);
        Self { slots }
    }

    /// Allocates a dense side-table sized to `index.len()`, initialized to `initial_value`.
    pub fn from_index<Row>(index: &DenseHandleIndex<Row>, initial_value: Value) -> Self
    where
        Value: Clone,
    {
        Self::new(index.len(), initial_value)
    }

    /// Allocates a dense side-table sized to `index.len()`, default-initialized.
    pub fn from_index_default<Row>(index: &DenseHandleIndex<Row>) -> Self
    where
        Value: Default,
    {
        Self::with_default(index.len())
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    #[inline]
    pub fn as_slice(&self) -> &[Value] {
        &self.slots
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [Value] {
        &mut self.slots
    }

    #[inline]
    pub fn get_slot(&self, dense_index: usize) -> Option<&Value> {
        self.slots.get(dense_index)
    }

    #[inline]
    pub fn get_slot_mut(&mut self, dense_index: usize) -> Option<&mut Value> {
        self.slots.get_mut(dense_index)
    }

    #[inline]
    pub fn set_slot(&mut self, dense_index: usize, value: Value) -> bool {
        let Some(slot) = self.slots.get_mut(dense_index) else {
            return false;
        };
        *slot = value;
        true
    }

    #[inline]
    pub fn get<Row>(&self, index: &DenseHandleIndex<Row>, handle: Handle<Row>) -> Option<&Value> {
        let dense_index = index.dense_index(handle)?;
        self.get_slot(dense_index)
    }

    #[inline]
    pub fn get_mut<Row>(
        &mut self,
        index: &DenseHandleIndex<Row>,
        handle: Handle<Row>,
    ) -> Option<&mut Value> {
        let dense_index = index.dense_index(handle)?;
        self.get_slot_mut(dense_index)
    }

    #[inline]
    pub fn set<Row>(
        &mut self,
        index: &DenseHandleIndex<Row>,
        handle: Handle<Row>,
        value: Value,
    ) -> bool {
        let Some(dense_index) = index.dense_index(handle) else {
            return false;
        };
        self.set_slot(dense_index, value)
    }

    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, Value> {
        self.slots.iter()
    }

    #[inline]
    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, Value> {
        self.slots.iter_mut()
    }
}

/// Flat dense `Vec<u32>` side-table using `0` ([`Self::NONE`]) as the absent sentinel.
///
/// Supports either raw nonzero `u32` payloads (`get_raw`/`set_raw`) or 0-based target
/// indices encoded as `target_index + 1` (`get_encoded_index`/`set_encoded_index`).
#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DenseSentinelTable {
    slots: Vec<u32>,
}

impl DenseSentinelTable {
    /// Sentinel value marking an absent or unresolved slot.
    pub const NONE: u32 = 0;

    /// Allocates `slot_count` entries initialized to [`Self::NONE`].
    pub fn new(slot_count: usize) -> Self {
        Self {
            slots: vec![Self::NONE; slot_count],
        }
    }

    /// Allocates a sentinel table sized to `index.len()`, initialized to [`Self::NONE`].
    pub fn from_index<Row>(index: &DenseHandleIndex<Row>) -> Self {
        Self::new(index.len())
    }

    /// Resizes this table in place, zero-filling any newly added slots while
    /// reusing existing heap capacity across recycled Build prelude tables.
    #[inline]
    pub fn resize(&mut self, len: usize) {
        self.slots.resize(len, Self::NONE);
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    #[inline]
    pub fn as_slice(&self) -> &[u32] {
        &self.slots
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u32] {
        &mut self.slots
    }

    /// Reads a raw nonzero payload at `dense_index`, returning `None` for [`Self::NONE`] or
    /// an out-of-bounds slot.
    #[inline]
    pub fn get_raw_slot(&self, dense_index: usize) -> Option<u32> {
        let raw = *self.slots.get(dense_index)?;
        (raw != Self::NONE).then_some(raw)
    }

    /// Writes a nonzero payload at `dense_index`. Panics if `value == Self::NONE`.
    #[inline]
    pub fn set_raw_slot(&mut self, dense_index: usize, value: u32) -> bool {
        assert!(
            value != Self::NONE,
            "DenseSentinelTable::set_raw_slot requires a nonzero value; use clear_slot for NONE"
        );
        let Some(slot) = self.slots.get_mut(dense_index) else {
            return false;
        };
        *slot = value;
        true
    }

    /// Resets `dense_index` back to [`Self::NONE`].
    #[inline]
    pub fn clear_slot(&mut self, dense_index: usize) -> bool {
        let Some(slot) = self.slots.get_mut(dense_index) else {
            return false;
        };
        *slot = Self::NONE;
        true
    }

    /// Reads a 0-based index encoded as `target_index + 1` at `dense_index`.
    #[inline]
    pub fn get_encoded_index_slot(&self, dense_index: usize) -> Option<u32> {
        self.get_raw_slot(dense_index).map(|raw| raw - 1)
    }

    /// Stores a 0-based `target_index` encoded as `target_index + 1` at `dense_index`.
    #[inline]
    pub fn set_encoded_index_slot(&mut self, dense_index: usize, target_index: u32) -> bool {
        let encoded = target_index
            .checked_add(1)
            .expect("DenseSentinelTable encoded index overflow");
        self.set_raw_slot(dense_index, encoded)
    }

    /// Reads a raw nonzero payload for `handle`, returning `None` when absent or unindexed.
    #[inline]
    pub fn get_raw<Row>(&self, index: &DenseHandleIndex<Row>, handle: Handle<Row>) -> Option<u32> {
        let dense_index = index.dense_index(handle)?;
        self.get_raw_slot(dense_index)
    }

    /// Writes a raw nonzero payload for `handle`. Panics if `value == Self::NONE`.
    #[inline]
    pub fn set_raw<Row>(
        &mut self,
        index: &DenseHandleIndex<Row>,
        handle: Handle<Row>,
        value: u32,
    ) -> bool {
        let Some(dense_index) = index.dense_index(handle) else {
            return false;
        };
        self.set_raw_slot(dense_index, value)
    }

    /// Resets `handle`'s slot back to [`Self::NONE`].
    #[inline]
    pub fn clear<Row>(&mut self, index: &DenseHandleIndex<Row>, handle: Handle<Row>) -> bool {
        let Some(dense_index) = index.dense_index(handle) else {
            return false;
        };
        self.clear_slot(dense_index)
    }

    /// Reads a 0-based encoded index for `handle`.
    #[inline]
    pub fn get_encoded_index<Row>(
        &self,
        index: &DenseHandleIndex<Row>,
        handle: Handle<Row>,
    ) -> Option<u32> {
        let dense_index = index.dense_index(handle)?;
        self.get_encoded_index_slot(dense_index)
    }

    /// Stores a 0-based `target_index` encoded as `target_index + 1` for `handle`.
    #[inline]
    pub fn set_encoded_index<Row>(
        &mut self,
        index: &DenseHandleIndex<Row>,
        handle: Handle<Row>,
        target_index: u32,
    ) -> bool {
        let Some(dense_index) = index.dense_index(handle) else {
            return false;
        };
        self.set_encoded_index_slot(dense_index, target_index)
    }

    /// Returns `true` when `handle` maps to a populated (nonzero) sentinel entry.
    #[inline]
    pub fn is_present<Row>(&self, index: &DenseHandleIndex<Row>, handle: Handle<Row>) -> bool {
        self.get_raw(index, handle).is_some()
    }
}
