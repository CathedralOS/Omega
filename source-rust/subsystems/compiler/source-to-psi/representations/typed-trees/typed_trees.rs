#![forbid(unsafe_code)]

//! Additive side-table type representation over frozen `SyntaxTrees` produced
//! by Stage 03 (`symbol-resolved-trees-to-typed-trees`).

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
