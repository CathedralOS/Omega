#![forbid(unsafe_code)]

//! Stage 03: type-check frozen `SyntaxTrees` + `ResolvedSideTable` into an
//! additive `TypedSideTable`.

pub use source_symbol_table::source_inputs;

#[cfg(test)]
use source_lexer as lexing;
#[cfg(test)]
use source_parser as parsing;
#[cfg(test)]
#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;

pub mod side_table;
pub use side_table::*;
