//! Resolve parsed syntax trees into symbol-resolved trees through one entry
//! point, [`resolve`].
//!
//! [`resolve`] accepts three sealed [`ResolutionInput`] requests:
//! - [`ResolutionRequest`] indexes declarations and retains pending machine bodies in a
//!   [`DeferredResolvedFrontier`].
//! - [`EntryFileResolution`] indexes declarations and eagerly completes the bodies owned by
//!   selected entry files into the first [`DeferredResolvedFrontier`].
//! - [`ExtensionRequest`] appends a later-stratum forest onto a retained resolved base as a
//!   [`DeferredResolvedExtension`].
//!
//! Stage 02's internal `resolver` module and legacy split entry points are not part of its
//! public surface:
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::resolution;
//! ```
//!
//! ```compile_fail,E0603
//! use syntax_trees_to_symbol_resolved_trees::resolver;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::resolve_deferred;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::resolve_deferred_with_entry_files;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::resolve_deferred_extension;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::resolve_extension;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::fixture_file_bindings;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::fixture_local_and_core_imports;
//! ```
//!
//! External crates cannot add custom [`ResolutionInput`] implementations:
//!
//! ```compile_fail,E0277
//! struct ForeignInput;
//! impl syntax_trees_to_symbol_resolved_trees::ResolutionInput for ForeignInput {}
//! ```
#![forbid(unsafe_code)]

#[path = "constants/constants.rs"]
mod constants;
#[path = "declarations/declarations.rs"]
mod declarations;
mod deferred_bodies;
#[cfg(any(test, feature = "test-support"))]
mod fixtures;
mod generated_source;
#[path = "lowering/lowering.rs"]
mod lowering;
mod names;
#[path = "../resolve.rs"]
mod resolver;
#[path = "selections/selections.rs"]
mod selections;
#[path = "side_table/side_table.rs"]
mod side_table;
mod tables;

use source_declarations::{declaration_selection, source_selections};
#[cfg(test)]
use source_lexer as lexing;
#[cfg(test)]
use source_parser as parsing;
use source_symbol_table::{source_inputs, source_symbols, source_tables};
use symbol_resolved_trees::source_resolved;
#[cfg(test)]
#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;
#[cfg(test)]
#[path = "../tests/mod.rs"]
mod tests;

pub use deferred_bodies::{DeferredBodyScope, DeferredResolvedFrontier, ResolvedBodyCompletion};
pub use generated_source::{DeferredResolvedExtension, ExtensionRequest};
pub use resolver::{EntryFileResolution, ResolutionInput, ResolutionRequest, resolve};
pub use side_table::resolve_to_side_table;

/// Fixture and complete-tree helpers exposed only for compiler tests and benchmarks.
#[cfg(any(test, feature = "test-support"))]
pub mod test_support {
    pub use crate::fixtures::{fixture_file_bindings, fixture_local_and_core_imports};
    pub use crate::resolver::resolve_complete;
}
