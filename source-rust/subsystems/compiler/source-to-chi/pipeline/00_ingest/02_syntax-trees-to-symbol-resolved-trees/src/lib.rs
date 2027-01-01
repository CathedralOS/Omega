#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Stage 02 resolves a parsed `SyntaxTrees` forest and its custody inputs
// (`ResolutionRequest`) into a zero-copy `ResolvedSyntaxProgram`. We move the
// syntax arena without cloning AST nodes, pre-size dense sentinel side-tables
// from `DenseSyntaxIndex`, and run the two-pass resolver in `side_table`
// (`declarations` then `bodies`) to bind every item, type reference, local,
// expression, and call route to a `SymbolId`.

// We resolve lexical names, file aliases, overload groups, and call routes
// only; type checking, constant folding, and proof obligations belong to Stage
// 03 and the lowered-form checker. The partial entry points
// (`resolve_member_types` and `index_product_declarations`) exist only for
// declaration-description queries and product indexing and must never replace
// full body resolution.

pub use source_symbol_table::{source_inputs, source_symbols};

use source_inputs::SourceMap;
use std::sync::Arc;
use syntax_trees::SyntaxTrees;

/// One syntax forest and the custody it resolves under.
pub struct ResolutionRequest {
    pub syntax: SyntaxTrees, // Frozen parsed forest moved zero-copy into the resolved program.
    pub sources: Option<Arc<SourceMap>>, // Package roots, toolchain/build scope flags, and selected-file custody; `None` in synthetic tests.
    pub top_level_bindings: Vec<source_symbols::SourceScopedTopLevelBinding>, // Loader-supplied file-import and prelude aliases that take precedence over authored `use` lookups.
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
    DeferredStdlibResolution, MemberQueryBase, MemberTypes, ResolutionOptions, TestGroupRequest,
    TestGroups, finish_deferred_stdlib_resolution, prepare_member_query_base, resolve_member_types,
    resolve_member_types_with_base, resolve_side_table, resolve_side_table_with_deferred_stdlib,
    resolve_to_side_table,
};

pub use side_table::{BuildPreludeSymbols, index_product_declarations};
