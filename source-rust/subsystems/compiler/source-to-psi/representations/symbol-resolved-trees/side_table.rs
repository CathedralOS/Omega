//! Additive zero-copy Stage 02 symbol side-table over frozen [`SyntaxTrees`].
//!
//! Mirrors `source/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/resolved_syntax_side_table.omg`:
//! dense per-node symbol bindings live in flat [`DenseSentinelTable`] arrays (`0 = NONE`)
//! indexed through [`DenseSyntaxIndex`], while sparse resolution records (`call_routes`,
//! `file_aliases`, `machine_overloads`, `resolve_refusals`) live in flat vectors backed
//! by O(1) open-addressed `u32` bucket indices with zero `HashMap`/`BTreeMap` and zero
//! `Vec::insert` shifts.

use source_text::{SourceId, SourceSpan};
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::item::ItemHandle;
use syntax_trees::statement::StatementHandle;
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::{DenseSentinelTable, DenseSyntaxIndex, SyntaxTableCounts, SyntaxTrees};

#[cfg(test)]
mod tests;

/// Dense 1-based symbol identifier (`0` is reserved as [`Self::NONE`] in sentinel tables).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct SymbolId(u32);

impl SymbolId {
    /// Sentinel value marking an unbound or absent symbol in dense tables.
    pub const NONE: u32 = DenseSentinelTable::NONE;

    /// Canonical root namespace symbol (`1`, matching `ROOT_SYMBOL` in Omega).
    pub const ROOT: Self = Self(1);

    /// Wraps a raw 1-based symbol ID, returning `None` for `0` (`NONE`).
    #[inline]
    pub const fn new(raw: u32) -> Option<Self> {
        if raw == Self::NONE {
            None
        } else {
            Some(Self(raw))
        }
    }

    /// Converts a 0-based symbol table slot into its 1-based [`SymbolId`].
    #[inline]
    pub fn from_zero_based(slot_index: usize) -> Self {
        let one_based = u32::try_from(slot_index)
            .ok()
            .and_then(|value| value.checked_add(1))
            .expect("symbol id exceeds u32");
        Self(one_based)
    }

    /// Raw nonzero 1-based `u32` representation.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Zero-based table slot index (`raw - 1`).
    #[inline]
    pub const fn zero_based_index(self) -> usize {
        (self.0 - 1) as usize
    }
}

/// Dispatch route kind for a call expression (mirrors `CALL_*` in `resolved_syntax_side_table.omg`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
#[repr(u8)]
pub enum CallRouteKind {
    #[default]
    Ordinary = 0,
    PublicOnly = 1,
    RootPath = 2,
    RootDescription = 3,
    Product = 4,
}

/// Call dispatch route recorded for a call expression on a frozen syntax page.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct CallRoute {
    pub kind: CallRouteKind,
    pub operation: u8,
}

impl CallRoute {
    /// Returns `true` when this route designates a Build/Product selection operation.
    #[inline]
    pub const fn is_selection(self) -> bool {
        matches!(
            self.kind,
            CallRouteKind::RootPath | CallRouteKind::RootDescription | CallRouteKind::Product
        )
    }
}

/// Sparse call-route entry keyed by dense expression slot (`0..expression_count`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct CallRouteEntry {
    pub expression_slot: u32,
    pub route: CallRoute,
}

/// Selected file import alias scoped privately to its importing source unit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct FileAliasEntry {
    pub importer_source: SourceId,
    pub alias_name: u32,
    pub target_scope: SymbolId,
    pub same_instance: bool,
}

/// Overload group metadata for free machines declared in the same file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct MachineOverloadEntry {
    pub machine_symbol: SymbolId,
    pub free: bool,
    pub group: SymbolId,
    pub first_parameter_slot: u32,
}

/// Fail-closed Stage 02 resolution refusal kinds (mirrors `REFUSAL_*` in Omega).
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
#[repr(u8)]
pub enum ResolveRefusalKind {
    DuplicateDeclaration = 1,
    UndeclaredType = 2,
    UndeclaredIdentifier = 3,
    AmbiguousName = 4,
    Capacity = 5,
    InvalidHandle = 6,
    DepthLimit = 7,
    BindingNameConflict = 8,
    DuplicateParameter = 9,
    AmbiguousMembership = 10,
    DuplicateMember = 11,
    UnsupportedMathematics = 12,
    InvalidConstructorApplication = 13,
    DataOwnedMachine = 14,
    ConformanceArgumentCountMismatch = 15,
    InvalidDomainAccessPolicy = 16,
    InvalidRootBinding = 17,
    InvalidComputedMeasure = 18,
    InvalidCompilerMachineDeclaration = 19,
}

/// Structured Stage 02 resolution refusal anchored to an authored source span.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct ResolveRefusal {
    pub kind: ResolveRefusalKind,
    pub span: SourceSpan,
    pub existing_symbol: Option<SymbolId>,
    pub related_symbol: Option<SymbolId>,
}

#[inline]
const fn mix_hash_u64(mut value: u64) -> u64 {
    value ^= value >> 33;
    value = value.wrapping_mul(0xff51_afd7_ed55_8ccd);
    value ^= value >> 33;
    value = value.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    value ^ (value >> 33)
}

#[inline]
const fn hash_u32_key(key: u32) -> usize {
    mix_hash_u64(key as u64) as usize
}

#[inline]
const fn hash_file_alias_key(key: (usize, u32)) -> usize {
    mix_hash_u64((key.0 as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (key.1 as u64)) as usize
}

#[inline]
const fn hash_symbol_key(key: SymbolId) -> usize {
    mix_hash_u64(key.raw() as u64) as usize
}

/// Flat power-of-two open-addressed index (`0 = empty`, `1..=N = 1-based entry index`)
/// backing sparse side-table vectors in O(1) amortized time without `HashMap`/`BTreeMap`
/// or `Vec::insert` shifts.
#[derive(Debug, Clone, Default)]
struct SparseEntryIndex {
    buckets: Vec<u32>,
    indexed_len: usize,
}

impl SparseEntryIndex {
    fn rebuild<T, K: Copy + Eq>(
        &mut self,
        entries: &[T],
        min_entries: usize,
        key_of: impl Fn(&T) -> K,
        hash_key: impl Fn(K) -> usize,
    ) {
        let needed = entries.len().max(min_entries);
        let capacity = needed.saturating_mul(2).next_power_of_two().max(16);
        self.buckets.clear();
        self.buckets.resize(capacity, 0);
        let mask = capacity - 1;
        for (index, entry) in entries.iter().enumerate() {
            let key = key_of(entry);
            let mut bucket = hash_key(key) & mask;
            loop {
                let slot = self.buckets[bucket];
                if slot == 0 || key_of(&entries[(slot - 1) as usize]) == key {
                    // Later entries win on duplicate keys, matching reverse-linear fallback.
                    self.buckets[bucket] = (index as u32) + 1;
                    break;
                }
                bucket = (bucket + 1) & mask;
            }
        }
        self.indexed_len = entries.len();
    }

    fn record<T, K: Copy + Eq>(
        &mut self,
        entries: &mut Vec<T>,
        entry: T,
        key_of: impl Fn(&T) -> K,
        hash_key: impl Fn(K) -> usize,
    ) {
        assert!(
            entries.len() < u32::MAX as usize,
            "sparse resolved side-table exceeds u32"
        );
        if self.indexed_len != entries.len()
            || self.buckets.is_empty()
            || (entries.len() + 1).saturating_mul(2) > self.buckets.len()
        {
            self.rebuild(entries, entries.len() + 1, &key_of, &hash_key);
        }
        let key = key_of(&entry);
        let mask = self.buckets.len() - 1;
        let mut bucket = hash_key(key) & mask;
        loop {
            let slot = self.buckets[bucket];
            if slot == 0 {
                entries.push(entry);
                self.buckets[bucket] = entries.len() as u32;
                self.indexed_len = entries.len();
                return;
            }
            let position = (slot - 1) as usize;
            if key_of(&entries[position]) == key {
                entries[position] = entry;
                return;
            }
            bucket = (bucket + 1) & mask;
        }
    }

    #[inline]
    fn find<T, K: Copy + Eq>(
        &self,
        entries: &[T],
        key: K,
        key_of: impl Fn(&T) -> K,
        hash_key: impl Fn(K) -> usize,
    ) -> Option<usize> {
        if entries.is_empty() {
            return None;
        }
        if self.indexed_len == entries.len() && !self.buckets.is_empty() {
            let mask = self.buckets.len() - 1;
            let mut bucket = hash_key(key) & mask;
            loop {
                let slot = self.buckets[bucket];
                if slot == 0 {
                    return None;
                }
                let position = (slot - 1) as usize;
                if key_of(&entries[position]) == key {
                    return Some(position);
                }
                bucket = (bucket + 1) & mask;
            }
        }
        // Fallback when `entries` was decoded via `record_storage` or mutated directly.
        entries.iter().rposition(|entry| key_of(entry) == key)
    }
}

/// Additive Stage 02 symbol side-table over a frozen [`SyntaxTrees`].
///
/// Dense per-node symbol bindings (`expr_syms`, `type_syms`, `item_syms`, `local_syms`)
/// use [`DenseSentinelTable`] (`0 = NONE`) sized directly from [`SyntaxTableCounts`].
/// Sparse resolution records (`call_routes`, `file_aliases`, `machine_overloads`) are
/// backed by flat open-addressed `u32` bucket indices for O(1) amortized updates and
/// lookups with zero `HashMap`/`BTreeMap`.
#[derive(Debug, Clone, Default, record_storage::Record)]
pub struct ResolvedSideTable {
    pub expr_syms: DenseSentinelTable,
    pub type_syms: DenseSentinelTable,
    pub item_syms: DenseSentinelTable,
    pub local_syms: DenseSentinelTable,
    pub call_routes: Vec<CallRouteEntry>,
    pub file_aliases: Vec<FileAliasEntry>,
    pub machine_overloads: Vec<MachineOverloadEntry>,
    pub resolve_refusals: Vec<ResolveRefusal>,
    #[record(skip)]
    call_routes_index: SparseEntryIndex,
    #[record(skip)]
    file_aliases_index: SparseEntryIndex,
    #[record(skip)]
    machine_overloads_index: SparseEntryIndex,
}

impl PartialEq for ResolvedSideTable {
    fn eq(&self, other: &Self) -> bool {
        self.expr_syms == other.expr_syms
            && self.type_syms == other.type_syms
            && self.item_syms == other.item_syms
            && self.local_syms == other.local_syms
            && self.call_routes == other.call_routes
            && self.file_aliases == other.file_aliases
            && self.machine_overloads == other.machine_overloads
            && self.resolve_refusals == other.resolve_refusals
    }
}

impl Eq for ResolvedSideTable {}

impl ResolvedSideTable {
    /// Pre-sizes all dense sentinel tables in O(1) from frozen syntax arena counts.
    pub fn from_counts(counts: SyntaxTableCounts) -> Self {
        Self {
            expr_syms: DenseSentinelTable::new(counts.expression_count),
            type_syms: DenseSentinelTable::new(counts.type_reference_count),
            item_syms: DenseSentinelTable::new(counts.item_count),
            local_syms: DenseSentinelTable::new(counts.statement_count),
            call_routes: Vec::new(),
            file_aliases: Vec::new(),
            machine_overloads: Vec::new(),
            resolve_refusals: Vec::new(),
            call_routes_index: SparseEntryIndex::default(),
            file_aliases_index: SparseEntryIndex::default(),
            machine_overloads_index: SparseEntryIndex::default(),
        }
    }

    /// Pre-sizes all dense sentinel tables directly from a frozen [`DenseSyntaxIndex`].
    pub fn from_dense_index(dense_index: &DenseSyntaxIndex) -> Self {
        Self::from_counts(dense_index.table_counts())
    }

    /// Returns `true` when no resolution refusals have been recorded.
    #[inline]
    pub fn is_ok(&self) -> bool {
        self.resolve_refusals.is_empty()
    }

    /// Binds `expression` to `symbol` in `expr_syms`. Returns `false` if `expression`
    /// is not indexed in `dense_index`.
    #[inline]
    pub fn bind_expression_symbol(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        expression: ExpressionHandle,
        symbol: SymbolId,
    ) -> bool {
        self.expr_syms
            .set_raw(&dense_index.expressions, expression, symbol.raw())
    }

    /// Looks up the resolved symbol bound to `expression`, or `None` if unbound/unindexed.
    #[inline]
    pub fn expression_symbol(
        &self,
        dense_index: &DenseSyntaxIndex,
        expression: ExpressionHandle,
    ) -> Option<SymbolId> {
        self.expr_syms
            .get_raw(&dense_index.expressions, expression)
            .and_then(SymbolId::new)
    }

    /// Binds `type_reference` to `symbol` in `type_syms`.
    #[inline]
    pub fn bind_type_symbol(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        type_reference: TypeReferenceHandle,
        symbol: SymbolId,
    ) -> bool {
        self.type_syms
            .set_raw(&dense_index.type_references, type_reference, symbol.raw())
    }

    /// Looks up the resolved symbol bound to `type_reference`, or `None` if unbound/unindexed.
    #[inline]
    pub fn type_symbol(
        &self,
        dense_index: &DenseSyntaxIndex,
        type_reference: TypeReferenceHandle,
    ) -> Option<SymbolId> {
        self.type_syms
            .get_raw(&dense_index.type_references, type_reference)
            .and_then(SymbolId::new)
    }

    /// Binds `item` to `symbol` in `item_syms`.
    #[inline]
    pub fn bind_item_symbol(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        item: ItemHandle,
        symbol: SymbolId,
    ) -> bool {
        self.item_syms
            .set_raw(&dense_index.items, item, symbol.raw())
    }

    /// Looks up the resolved symbol bound to `item`, or `None` if unbound/unindexed.
    #[inline]
    pub fn item_symbol(
        &self,
        dense_index: &DenseSyntaxIndex,
        item: ItemHandle,
    ) -> Option<SymbolId> {
        self.item_syms
            .get_raw(&dense_index.items, item)
            .and_then(SymbolId::new)
    }

    /// Binds a local-declaration `statement` to `symbol` in `local_syms`.
    #[inline]
    pub fn bind_local_symbol(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        statement: StatementHandle,
        symbol: SymbolId,
    ) -> bool {
        self.local_syms
            .set_raw(&dense_index.statements, statement, symbol.raw())
    }

    /// Looks up the local symbol declared by `statement`, or `None` if unbound/unindexed.
    #[inline]
    pub fn local_symbol(
        &self,
        dense_index: &DenseSyntaxIndex,
        statement: StatementHandle,
    ) -> Option<SymbolId> {
        self.local_syms
            .get_raw(&dense_index.statements, statement)
            .and_then(SymbolId::new)
    }

    /// Records or updates the sparse [`CallRoute`] for `expression` in O(1) amortized time.
    pub fn record_call_route(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        expression: ExpressionHandle,
        route: CallRoute,
    ) -> bool {
        let Some(expression_slot) = dense_index.expression_slot(expression) else {
            return false;
        };
        self.call_routes_index.record(
            &mut self.call_routes,
            CallRouteEntry {
                expression_slot,
                route,
            },
            |existing| existing.expression_slot,
            hash_u32_key,
        );
        true
    }

    /// Looks up the [`CallRoute`] for `expression` in O(1).
    #[inline]
    pub fn call_route_for_expression(
        &self,
        dense_index: &DenseSyntaxIndex,
        expression: ExpressionHandle,
    ) -> Option<CallRoute> {
        let expression_slot = dense_index.expression_slot(expression)?;
        let position = self.call_routes_index.find(
            &self.call_routes,
            expression_slot,
            |entry| entry.expression_slot,
            hash_u32_key,
        )?;
        Some(self.call_routes[position].route)
    }

    /// Records or updates a file-import alias entry keyed by `(importer_source, alias_name)` in O(1) amortized time.
    pub fn record_file_alias(&mut self, entry: FileAliasEntry) {
        self.file_aliases_index.record(
            &mut self.file_aliases,
            entry,
            |existing| (existing.importer_source.0, existing.alias_name),
            hash_file_alias_key,
        );
    }

    /// Looks up a file alias scoped to `importer_source` in O(1).
    #[inline]
    pub fn file_alias(&self, importer_source: SourceId, alias_name: u32) -> Option<FileAliasEntry> {
        let position = self.file_aliases_index.find(
            &self.file_aliases,
            (importer_source.0, alias_name),
            |entry| (entry.importer_source.0, entry.alias_name),
            hash_file_alias_key,
        )?;
        Some(self.file_aliases[position])
    }

    /// Records or updates a machine overload entry keyed by `machine_symbol` in O(1) amortized time.
    pub fn record_machine_overload(&mut self, entry: MachineOverloadEntry) {
        self.machine_overloads_index.record(
            &mut self.machine_overloads,
            entry,
            |existing| existing.machine_symbol,
            hash_symbol_key,
        );
    }

    /// Looks up overload metadata for `machine_symbol` in O(1).
    #[inline]
    pub fn machine_overload(&self, machine_symbol: SymbolId) -> Option<MachineOverloadEntry> {
        let position = self.machine_overloads_index.find(
            &self.machine_overloads,
            machine_symbol,
            |entry| entry.machine_symbol,
            hash_symbol_key,
        )?;
        Some(self.machine_overloads[position])
    }

    /// Returns `true` when `machine_symbol` belongs to an overload group.
    #[inline]
    pub fn is_overloaded_machine(&self, machine_symbol: SymbolId) -> bool {
        self.machine_overload(machine_symbol).is_some()
    }

    /// Appends a fail-closed resolution refusal.
    pub fn record_refusal(&mut self, refusal: ResolveRefusal) {
        self.resolve_refusals.push(refusal);
    }

    /// Returns all recorded resolution refusals in insertion order.
    #[inline]
    pub fn refusals(&self) -> &[ResolveRefusal] {
        &self.resolve_refusals
    }
}

/// Zero-copy resolved syntax program pairing a frozen [`SyntaxTrees`] with its
/// [`DenseSyntaxIndex`] and additive [`ResolvedSideTable`].
#[derive(Debug, Clone)]
pub struct ResolvedSyntaxProgram {
    pub ast: SyntaxTrees,
    pub dense_index: DenseSyntaxIndex,
    pub side_table: ResolvedSideTable,
}

impl ResolvedSyntaxProgram {
    /// Moves a frozen [`SyntaxTrees`] into a [`ResolvedSyntaxProgram`] without copying
    /// any syntax nodes, pre-sizing all dense side-tables in O(1).
    pub fn from_syntax_trees(ast: SyntaxTrees) -> Self {
        let dense_index = ast.dense_index();
        let side_table = ResolvedSideTable::from_dense_index(&dense_index);
        Self {
            ast,
            dense_index,
            side_table,
        }
    }

    #[inline]
    pub fn is_ok(&self) -> bool {
        self.side_table.is_ok()
    }

    #[inline]
    pub fn bind_expression_symbol(
        &mut self,
        expression: ExpressionHandle,
        symbol: SymbolId,
    ) -> bool {
        self.side_table
            .bind_expression_symbol(&self.dense_index, expression, symbol)
    }

    #[inline]
    pub fn expression_symbol(&self, expression: ExpressionHandle) -> Option<SymbolId> {
        self.side_table
            .expression_symbol(&self.dense_index, expression)
    }

    #[inline]
    pub fn bind_type_symbol(
        &mut self,
        type_reference: TypeReferenceHandle,
        symbol: SymbolId,
    ) -> bool {
        self.side_table
            .bind_type_symbol(&self.dense_index, type_reference, symbol)
    }

    #[inline]
    pub fn type_symbol(&self, type_reference: TypeReferenceHandle) -> Option<SymbolId> {
        self.side_table
            .type_symbol(&self.dense_index, type_reference)
    }

    #[inline]
    pub fn bind_item_symbol(&mut self, item: ItemHandle, symbol: SymbolId) -> bool {
        self.side_table
            .bind_item_symbol(&self.dense_index, item, symbol)
    }

    #[inline]
    pub fn item_symbol(&self, item: ItemHandle) -> Option<SymbolId> {
        self.side_table.item_symbol(&self.dense_index, item)
    }

    #[inline]
    pub fn bind_local_symbol(&mut self, statement: StatementHandle, symbol: SymbolId) -> bool {
        self.side_table
            .bind_local_symbol(&self.dense_index, statement, symbol)
    }

    #[inline]
    pub fn local_symbol(&self, statement: StatementHandle) -> Option<SymbolId> {
        self.side_table.local_symbol(&self.dense_index, statement)
    }

    #[inline]
    pub fn record_call_route(&mut self, expression: ExpressionHandle, route: CallRoute) -> bool {
        self.side_table
            .record_call_route(&self.dense_index, expression, route)
    }

    #[inline]
    pub fn call_route_for_expression(&self, expression: ExpressionHandle) -> Option<CallRoute> {
        self.side_table
            .call_route_for_expression(&self.dense_index, expression)
    }
}
