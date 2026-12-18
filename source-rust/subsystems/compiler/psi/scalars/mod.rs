// Compile-time scalar evaluation, target-bound constant folding, and deferred
// scalar conditions in `Psi`. `ScalarDeclarations` bundles the per-module
// tables: `scalar_applications` holds `LayoutObservation` and `Evaluate`
// requests plus `ArrayExtent`, `scalar_conditions` holds deferred range bounds,
// Boolean predicates, and completion checks that resolve once target layout is
// known, and `folded_constants` holds target-specific realization commitments
// checked against provider candidates and preimage digests.

//! Scalar applications, folded constants and predicates.

mod declarations;
pub mod folded_constants;
pub mod scalar_applications;
pub mod scalar_conditions;

pub use declarations::ScalarDeclarations;
