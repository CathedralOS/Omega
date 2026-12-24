#![deny(clippy::wildcard_enum_match_arm)]
// Stage 04 prepared-source representation: an additive zero-copy side-table
// (`side_table::PreparedSideTable`) layered over frozen `SyntaxTrees` and
// typing slots by `typed-trees-to-prepared-typed-trees`, paired with the
// `issuer::PreparationIssuer` capability and `ConstantRead` summaries for
// cross-frontier constant transport.

// Scope boundary: this crate holds only pure `u32` slot indices and evaluated
// preparation tables. It does not depend on `syntax-trees` or
// `symbol-resolved-trees` so `./target/release/xtask check-boundary` keeps the additive
// side-table firewall intact and specializations never clone ASTs.
#![forbid(unsafe_code)]

#[path = "issuer/issuer.rs"]
pub mod issuer;
pub mod side_table;
pub mod view_policies;

mod constant_reads;
pub use constant_reads::ConstantRead;
