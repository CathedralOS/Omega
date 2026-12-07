//! Ordered declaration roots, arena storage and frozen source correspondence.

mod arena_tables;
#[cfg(test)]
mod continuation_storage_tests;
pub mod declaration_projection;
pub(crate) mod declaration_tables_and_index;
mod forest;
pub(crate) mod frozen;
pub mod handle_set;
pub(crate) mod selection_exclusions;
pub(crate) mod source_review;
pub(crate) mod symbol_rebinding;
pub use arena_tables::{TypedTreeRoots, TypedTreeTableCapacity, TypedTreeTables};
pub use handle_set::HandleSet;
