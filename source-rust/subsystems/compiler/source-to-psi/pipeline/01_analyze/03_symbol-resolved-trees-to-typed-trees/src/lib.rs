#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Stage 03 type-checks frozen `SyntaxTrees` paired with Stage 02's
// `ResolvedSideTable` into an additive `TypedSideTable` without cloning syntax
// nodes. All typing passes live in `side_table` and its submodules, re-exported
// here as the crate's public entry points.

// We assign canonical `TypeId`s, record coercions and resolved member/call
// targets, and check type-level conformance and callback contracts; proof
// discharge, borrow/loan tracking, and Terminal Psi lowering belong to
// downstream stages.

pub use source_symbol_table::source_inputs;

#[cfg(test)]
use source_lexer as lexing;
#[cfg(test)]
use source_parser as parsing;
#[cfg(test)]
#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;

#[path = "side_table/side_table.rs"]
pub mod side_table;
pub use side_table::*;
