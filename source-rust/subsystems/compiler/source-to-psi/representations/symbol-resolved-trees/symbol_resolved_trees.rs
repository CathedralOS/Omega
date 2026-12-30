#![deny(clippy::wildcard_enum_match_arm)]
// We provide the additive side-table representation produced by Stage 02
// (`syntax-trees-to-symbol-resolved-trees`) over frozen `SyntaxTrees`. Rather
// than cloning the parsed AST to attach symbol handles, downstream stages read
// resolved bindings from `side_table` keyed by the original syntax handles and
// use the re-exported `declaration_selection` rules from `source-declarations`.

// Scope boundary: this crate holds read-only resolution results and does not
// own cloned syntax trees. Source catalogues and top-level import bindings
// live in `symbol-table`; AST nodes live in `syntax-trees`.
#![forbid(unsafe_code)]

pub mod const_eval;
pub mod side_table;

pub use side_table::*;
pub use source_declarations::declaration_selection;
pub mod schema;
