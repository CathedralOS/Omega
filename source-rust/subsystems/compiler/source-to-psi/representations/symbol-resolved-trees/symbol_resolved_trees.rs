#![forbid(unsafe_code)]

//! Additive side-table representation over frozen `SyntaxTrees` produced by
//! Stage 02 (`syntax-trees-to-symbol-resolved-trees`).

pub mod side_table;

pub use side_table::*;
pub use source_declarations::declaration_selection;
