//! Unresolved syntax trees retain authored structure, source text and arena identities.
//! `SyntaxTrees` owns roots and tables; follow their row types into the grammar domains.

#![deny(clippy::wildcard_enum_match_arm)]
// `SyntaxTrees` is a paged arena forest holding one or more parsed Omega source
// files. Each of the four grammar domains (`items`, `expressions`, `statements`,
// `type_references`) stores its rows in `PagedArenaSet` tables keyed by
// `(arena_index, generation)` handles, while `text` retains each file's raw
// source `Arc<str>` once so `Identifier` values borrow slices instead of
// copying strings.
//
// Files are combined through `adopt_page`, which transfers a standalone
// single-page forest into this forest in O(pages) without rewriting its
// handles, provided its generation is distinct (standalone `ParsedUnit` values
// first call `relocate_unit` to rebase onto the admitted `SourceId` and a fresh
// generation).
//
// Speculative parses snapshot table frontiers with `append_checkpoint` and
// discard failed suffixes with `rewind_appended`. Once parsing freezes, callers
// obtain dense 0..N handle mappings through `table_counts()` and `dense_index()`
// without walking the trees.

// Scope boundary: this crate represents unresolved syntax only. It does not
// perform name resolution, type checking, or cloned-AST rewrites; downstream
// compiler passes keep `SyntaxTrees` frozen and attach disjoint additive
// side-tables indexed through `DenseSyntaxIndex` and `DenseSideTable`.

// Provenance: cross-domain forest tests live in `forest_tests.rs` and
// `tests/{identifier_paths,page_roots}.rs`; table-local unit tests live beside
// their modules (`expressions/values/tests.rs`, `statements/control_flow/tests.rs`,
// `storage/side_table/tests.rs`, `text/owner/storage_tests.rs`).
#![forbid(unsafe_code)]

pub mod declarations;
pub mod dispatch;
mod expressions;
mod files;
mod statements;
mod storage;
mod text;
pub mod types;

#[cfg(test)]
mod forest_tests;

pub use declarations as item;
pub use expressions::{float_spelling, values as expression, visit};
pub use files::parsed as source_files;
pub use statements::{assembly, control_flow as statement, root_bindings};
pub use text::{identifiers as identifier, owner as text_owner};

pub(crate) use storage::{equality, paged_tables as paged_roster, relocation, side_table};

pub use equality::SyntaxEquivalent;
pub use float_spelling::FloatSpelling;
pub use language_core::operator_spelling;
pub use relocation::{PageRelocation, SyntaxRelocate};
pub use side_table::{
    DenseHandleIndex, DenseSentinelTable, DenseSideTable, DenseSyntaxIndex, SyntaxTableCounts,
};
pub use source_files::{ParsedRootItems, ParsedSource, ParsedSources, ParsedUnit};
pub use text_owner::{RetainedSource, SyntaxTextContext, SyntaxTextOwner};

use crate::expression::{ExpressionHandle, ExpressionNode, ExpressionTable};
use crate::item::{
    Item, ItemHandle, ItemTable, MathematicalDefinition, MathematicalDefinitionHandle,
};
use crate::statement::StatementTable;
use crate::types::TypeReferenceTable;
use source_text::SourceId;
use std::ops::{Deref, DerefMut};

#[derive(Debug, Clone, record_storage::Record)]
pub struct SyntaxTrees {
    pub source_id: SourceId, // Primary file identity; rewritten by `relocate_unit` on admission.
    pub roots: SyntaxTreeRoots, // Top-level entry handles into `tables`, in authored order.
    pub tables: SyntaxTreeTables, // Exposed directly via `Deref` / `DerefMut`.
}

#[derive(Debug, Clone, record_storage::Record)]
pub struct SyntaxTreeTables {
    pub text: crate::SyntaxTextOwner, // Process-wide generation-keyed source buffers shared across pages.
    pub items: ItemTable,             // Declarations, states, contracts, and signatures.
    pub expressions: ExpressionTable, // Expression nodes and parallel source spans.
    pub statements: StatementTable,   // Executable statements, dispatches, and inline assembly.
    pub type_references: TypeReferenceTable, // Authored type syntax and const-argument normalizations.
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct SyntaxTreeRoots {
    pub items: Vec<ItemHandle>, // Top-level declarations across all adopted pages.
    pub constant_extent_probes: Vec<(ExpressionHandle, bool)>, // `(expression, is_public)` probes retained for constant-extent checks.
    pub mathematical_definitions: Vec<MathematicalDefinitionHandle>, // Top-level mathematical definitions in authored order.
}

// Captures the exact frontier of every paged arena and root list so a failed
// speculative parse can roll back all arenas in lockstep.
pub struct SyntaxAppendCheckpoint {
    items: item::ItemTableAppendCheckpoint,
    expressions: expression::ExpressionTableAppendCheckpoint,
    statements: statement::StatementTableAppendCheckpoint,
    types: types::TypeReferenceTableAppendCheckpoint,
    root_items: usize,
    mathematical_definitions: usize,
    constant_extent_probes: usize,
}

impl SyntaxTrees {
    #[inline]
    pub fn append_checkpoint(&self) -> SyntaxAppendCheckpoint {
        SyntaxAppendCheckpoint {
            items: self.items.append_checkpoint(),
            expressions: self.expressions.append_checkpoint(),
            statements: self.statements.append_checkpoint(),
            types: self.type_references.append_checkpoint(),
            root_items: self.roots.items.len(),
            mathematical_definitions: self.roots.mathematical_definitions.len(),
            constant_extent_probes: self.roots.constant_extent_probes.len(),
        }
    }

    #[inline]
    pub fn rewind_appended(&mut self, checkpoint: SyntaxAppendCheckpoint) {
        self.items.rewind_appended(checkpoint.items);
        self.expressions.rewind_appended(checkpoint.expressions);
        self.statements.rewind_appended(checkpoint.statements);
        self.type_references.rewind_appended(checkpoint.types);
        self.roots.items.truncate(checkpoint.root_items);
        self.roots
            .mathematical_definitions
            .truncate(checkpoint.mathematical_definitions);
        self.roots
            .constant_extent_probes
            .truncate(checkpoint.constant_extent_probes);
    }

    /// Clears all syntax arenas and roots while retaining their backing `Vec`
    /// capacities for parsing another file without reallocating pages.
    pub fn reset_retain_capacity(&mut self, source_id: SourceId) {
        self.reset_retain_capacity_with_generation(source_id, 1);
    }

    /// Clears all syntax arenas and roots while retaining their backing `Vec`
    /// capacities and resetting the active page to `generation`.
    pub fn reset_retain_capacity_with_generation(&mut self, source_id: SourceId, generation: u32) {
        self.source_id = source_id;
        self.roots.clear_retain_capacity();
        self.tables
            .reset_retain_capacity_with_generation(generation);
    }

    pub fn share_pages(&mut self) {
        self.items.share_pages();
        self.expressions.share_pages();
        self.statements.share_pages();
        self.type_references.share_pages();
    }

    /// Drops expression and statement body arenas once Stage 05 has extracted
    /// all machine bodies, keeping declarations (`items`, `type_references`,
    /// `text`, and root handles) intact for post-lowering metadata assembly.
    pub fn release_body_arenas(&mut self) {
        self.tables.expressions = ExpressionTable::default();
        self.tables.statements = StatementTable::default();
        self.roots.constant_extent_probes = Vec::new();
    }

    /// Shrinks every owned syntax arena and root list to exact length,
    /// releasing empty pre-reserved buffers before pages enter the forest.
    pub fn shrink_to_fit_exact(&mut self) {
        self.roots.items.shrink_to_fit();
        self.roots.constant_extent_probes.shrink_to_fit();
        self.roots.mathematical_definitions.shrink_to_fit();
        self.tables.items.shrink_to_fit_exact();
        self.tables.expressions.shrink_to_fit_exact();
        self.tables.statements.shrink_to_fit_exact();
        self.tables.type_references.shrink_to_fit_exact();
    }

    pub fn new(source_id: SourceId) -> Self {
        Self::new_with_generation(source_id, 1)
    }

    pub fn new_with_generation(source_id: SourceId, generation: u32) -> Self {
        Self {
            source_id,
            roots: SyntaxTreeRoots::new_with_generation(generation),
            tables: SyntaxTreeTables::new_with_generation(generation),
        }
    }

    /// Pre-size hot syntax node arenas for `source_bytes` of Omega source so
    /// fresh parse pages avoid repeated early `Vec` growth reallocations.
    pub fn reserve_for_source_bytes(&mut self, source_bytes: usize) {
        self.roots
            .items
            .reserve(ParsedRootItems::estimated_count(source_bytes));
        self.tables.reserve_for_source_bytes(source_bytes);
    }

    pub fn display_expression_name(&self, handle: ExpressionHandle) -> String {
        self.expressions.expression(handle).display_name(self)
    }

    #[inline]
    pub fn push_root_item(&mut self, item: Item) -> ItemHandle {
        let handle = self.items.append_item(item);
        self.roots.items.push(handle);
        handle
    }

    pub fn const_expression_contains_name(&self, expression: ExpressionHandle) -> bool {
        match self.expressions.expression(expression) {
            ExpressionNode::Name { .. } => true,
            ExpressionNode::Binary(binary) => {
                self.const_expression_contains_name(binary.left)
                    || self.const_expression_contains_name(binary.right)
            }
            ExpressionNode::Unary(unary) => self.const_expression_contains_name(unary.operand),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => false,
        }
    }

    pub fn push_root_mathematical_definition(
        &mut self,
        definition: MathematicalDefinition,
    ) -> MathematicalDefinitionHandle {
        let handle = self.items.append_mathematical_definition(definition);
        self.roots.mathematical_definitions.push(handle);
        handle
    }

    pub fn root_mathematical_definition_handles(&self) -> &[MathematicalDefinitionHandle] {
        &self.roots.mathematical_definitions
    }

    pub fn root_mathematical_definition(
        &self,
        handle: MathematicalDefinitionHandle,
    ) -> &MathematicalDefinition {
        self.items.mathematical_definition(handle)
    }

    pub fn root_item_handles(&self) -> &[ItemHandle] {
        &self.roots.items
    }

    #[inline]
    pub fn root_item(&self, handle: ItemHandle) -> &Item {
        self.items.item(handle)
    }

    pub fn root_items(&self) -> impl Iterator<Item = &Item> {
        self.root_item_handles()
            .iter()
            .map(|handle| self.root_item(*handle))
    }

    pub fn root_item_count(&self) -> usize {
        self.roots.items.len()
    }

    /// Row counts for the four primary syntax arenas, for O(1) side-table sizing.
    #[inline]
    pub fn table_counts(&self) -> SyntaxTableCounts {
        self.tables.table_counts()
    }

    /// Builds O(1) bijective dense handle indices for all four primary syntax arenas.
    pub fn dense_index(&self) -> DenseSyntaxIndex {
        self.tables.dense_index()
    }

    /// Total allocated syntax nodes across the existing arenas without walking the tree.
    pub fn syntax_node_count(&self) -> usize {
        self.table_counts().total_count()
    }

    /// Named transition targets have no receiver. A member always adds
    /// at least one segment, so classification need not walk its receiver.
    pub fn has_empty_receiver_path(&self, receiver: ExpressionHandle) -> bool {
        !receiver.is_valid()
            || (self.expressions.contains_expression(receiver)
                && matches!(self.expressions.expression(receiver), ExpressionNode::Name { members, application: None } if members.is_empty()))
    }

    pub fn adopt_page(&mut self, other: SyntaxTrees) {
        self.roots.items.extend(other.roots.items);
        self.roots
            .constant_extent_probes
            .extend(other.roots.constant_extent_probes);
        self.roots
            .mathematical_definitions
            .extend(other.roots.mathematical_definitions);
        self.tables.adopt(other.tables);
    }

    pub fn begin_page(&mut self, generation: u32) {
        self.tables.begin_page(generation);
    }

    /// Moves a standalone single-page forest, parsed under private source
    /// coordinates, to the admitted `source_id` and to `generation`, a page
    /// the receiving forest has not used. A forest with more than one page,
    /// a zero generation, or rows rewritten after parsing is refused.
    pub fn relocate_unit(
        &mut self,
        source_id: SourceId,
        generation: u32,
    ) -> Result<PageRelocation, &'static str> {
        if generation == 0 {
            return Err("syntax page identity must be nonzero");
        }
        if self.page_count() != 1 {
            return Err("only a standalone unit page can be relocated");
        }
        let relocation = PageRelocation {
            from_generation: self.items.first_generation(),
            generation,
            from_source: self.source_id,
            source: source_id,
        };
        self.tables.items.relocate_page(&relocation)?;
        self.tables.expressions.relocate_page(&relocation)?;
        self.tables.statements.relocate_page(&relocation)?;
        self.tables.type_references.relocate_page(&relocation)?;
        self.roots.items.relocate(&relocation);
        self.roots.constant_extent_probes.relocate(&relocation);
        self.roots.mathematical_definitions.relocate(&relocation);
        self.source_id = source_id;
        Ok(relocation)
    }

    pub fn page_count(&self) -> usize {
        self.tables.page_count()
    }
}

impl SyntaxTreeTables {
    pub fn new() -> Self {
        Self::new_with_generation(1)
    }

    pub fn new_with_generation(generation: u32) -> Self {
        Self {
            text: crate::SyntaxTextOwner::default(),
            items: ItemTable::new_with_generation(generation),
            expressions: ExpressionTable::new_with_generation(generation),
            statements: StatementTable::new_with_generation(generation),
            type_references: TypeReferenceTable::new_with_generation(generation),
        }
    }

    fn reserve_for_source_bytes(&mut self, source_bytes: usize) {
        self.items.reserve_for_source_bytes(source_bytes);
        self.expressions.reserve_for_source_bytes(source_bytes);
        self.statements.reserve_for_source_bytes(source_bytes);
        self.type_references.reserve_for_source_bytes(source_bytes);
    }

    fn adopt(&mut self, other: Self) {
        self.text.adopt(other.text);
        self.items.adopt(other.items);
        self.expressions.adopt(other.expressions);
        self.statements.adopt(other.statements);
        self.type_references.adopt(other.type_references);
    }

    fn reset_retain_capacity_with_generation(&mut self, generation: u32) {
        self.text.clear_retain_capacity();
        self.items.reset_retain_capacity_with_generation(generation);
        self.expressions
            .reset_retain_capacity_with_generation(generation);
        self.statements
            .reset_retain_capacity_with_generation(generation);
        self.type_references
            .reset_retain_capacity_with_generation(generation);
    }

    fn begin_page(&mut self, generation: u32) {
        self.items.begin_page(generation);
        self.expressions.begin_page(generation);
        self.statements.begin_page(generation);
        self.type_references.begin_page(generation);
    }

    /// Row counts for the four primary syntax arenas, for O(1) side-table sizing.
    #[inline]
    pub fn table_counts(&self) -> SyntaxTableCounts {
        SyntaxTableCounts {
            item_count: self.items.item_count(),
            expression_count: self.expressions.expression_count(),
            statement_count: self.statements.statement_count(),
            type_reference_count: self.type_references.type_reference_count(),
        }
    }

    /// Builds O(1) bijective dense handle indices for all four primary syntax arenas.
    pub fn dense_index(&self) -> DenseSyntaxIndex {
        DenseSyntaxIndex::from_tables(self)
    }

    fn page_count(&self) -> usize {
        self.items.page_count()
    }
}

impl SyntaxTreeRoots {
    fn new_with_generation(_generation: u32) -> Self {
        Self {
            items: Vec::new(),
            constant_extent_probes: Vec::new(),
            mathematical_definitions: Vec::new(),
        }
    }

    fn clear_retain_capacity(&mut self) {
        self.items.clear();
        self.constant_extent_probes.clear();
        self.mathematical_definitions.clear();
    }
}

impl Default for SyntaxTreeTables {
    fn default() -> Self {
        Self::new()
    }
}

impl Deref for SyntaxTrees {
    type Target = SyntaxTreeTables;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.tables
    }
}

impl DerefMut for SyntaxTrees {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.tables
    }
}

impl Default for SyntaxTrees {
    fn default() -> Self {
        Self::new(SourceId::default())
    }
}

impl crate::SyntaxTextContext for SyntaxTrees {
    #[inline]
    fn source_text(&self, source: arena::Handle<crate::RetainedSource>) -> &str {
        self.text.source_text(source)
    }
}
