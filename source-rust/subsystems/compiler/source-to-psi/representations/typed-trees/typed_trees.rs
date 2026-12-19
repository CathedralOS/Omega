#![deny(clippy::wildcard_enum_match_arm)]
// Additive Stage 03 (`symbol-resolved-trees-to-typed-trees`) typed representation over
// frozen `SyntaxTrees`: exposes the dense `TypedSideTable` and canonical `TypePool`
// (`side_table.rs`), fixed-layout schema descriptors (`plan_laid_schema.rs`), existential
// package opening handles (`package_openings.rs`), and the retired opaque representation
// placeholder (`opaque_representations.rs`).

// Scope boundary: this crate carries zero Cargo dependency on `syntax-trees` or
// `symbol-resolved-trees` — every cross-reference is a pure dense `u32` slot index so
// downstream publication stages stay source-free and `check-boundary` stays green.

// Provenance: `side_table.rs` mirrors the Omega-written `typed_syntax_side_table.omg`
// layout (`TypeId` builtins `1..=18`, `TypeKind`, `TypeRefusalKind`, and `TypedMetrics`).
#![forbid(unsafe_code)]

pub use crate as source_state;

pub mod opaque_representations;
pub mod package_openings;
pub mod plan_laid_schema;
pub mod side_table;

pub use plan_laid_schema::*;
pub use side_table::{
    FixedArrayExtent, REFERENCE_ACCESS_MUTABLE, REFERENCE_ACCESS_SHARED, TypeId, TypeKind,
    TypePool, TypeRow, TypedSideTable,
};
