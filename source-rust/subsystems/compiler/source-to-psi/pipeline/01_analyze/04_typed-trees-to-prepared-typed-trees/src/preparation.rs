#![forbid(unsafe_code)]

//! Stage 04: specialize generics, resolve conformances, and evaluate static
//! constants directly into an additive `PreparedSideTable` over frozen
//! `SyntaxTrees`.

mod side_table_preparation;

pub use side_table_preparation::*;
