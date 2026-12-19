// Stage 04 turns frozen `SyntaxTrees` plus Stage 02/03 side-tables into an
// additive `PreparedSideTable`: we bind providers, fold compile-time constants,
// and close generic specializations without cloning any syntax nodes.
//
// This crate root stays a thin facade over `side_table_preparation`, which
// owns the multi-pass preparation pipeline and its layout-query helper.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod side_table_preparation;

pub use side_table_preparation::*;
