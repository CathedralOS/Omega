#![forbid(unsafe_code)]

//! Stage 02: resolve parsed `SyntaxTrees` into additive `ResolvedSideTable`
//! bindings over the frozen syntax arena.

pub use source_symbol_table::{source_inputs, source_symbols};

use source_inputs::SourceMap;
use std::sync::Arc;
use syntax_trees::SyntaxTrees;

/// One syntax forest and the custody it resolves under.
pub struct ResolutionRequest {
    pub syntax: SyntaxTrees,
    pub sources: Option<Arc<SourceMap>>,
    pub top_level_bindings: Vec<source_symbols::SourceScopedTopLevelBinding>,
}

impl ResolutionRequest {
    /// A source-free forest with no scoped top-level bindings.
    pub fn new(syntax: SyntaxTrees) -> Self {
        Self {
            syntax,
            sources: None,
            top_level_bindings: Vec::new(),
        }
    }
}

#[path = "side_table/side_table.rs"]
mod side_table;

pub use side_table::{
    MemberTypes, resolve_member_types, resolve_to_side_table,
    resolve_to_side_table_with_imported_interfaces,
};

pub use side_table::index_product_declarations;
