#![forbid(unsafe_code)]

//! Additive side-table preparation representation over frozen `SyntaxTrees`
//! produced by Stage 04 (`typed-trees-to-prepared-typed-trees`).

#[path = "issuer/issuer.rs"]
pub mod issuer;
pub mod side_table;

mod constant_reads;
pub use constant_reads::ConstantRead;
