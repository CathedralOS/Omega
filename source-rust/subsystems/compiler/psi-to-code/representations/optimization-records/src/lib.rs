#![deny(clippy::wildcard_enum_match_arm)]
// Anchor for native optimization records: work budgets, domain-separated
// identity digests, and the finalist-vs-ordinary emission cost gate.
//
// Each native optimization phase runs under an `OptimizationWorkBudget` (five
// nonzero ceilings calibrated for a `1 << 16`-unit reference extent, scaled
// linearly by started extents via `for_extent` so linear passes fit at every
// input size while superlinear passes stop deterministically) and reports its
// work via `OptimizationWorkUsage`. Cross-stage records bind to inputs and
// outputs through 32-byte digests in `identities` that hash a NUL-terminated
// domain string plus the length-prefixed canonical bytes, preventing collisions
// across identity kinds. When register allocation compares a spill-recovery
// finalist against ordinary recovery for one function, `emission::Cost` scores
// static throughput so a finalist replaces ordinary recovery only when it
// strictly beats the baseline score. We also
// re-export `optimization_selections` so downstream stages import the whole
// optimization-control vocabulary from one crate.
//
// Scope boundary: this crate owns work partitioning, budgets, identity digests, and the
// emission comparison gate. It intentionally does not carry rewrite rules,
// decision logs, or pass manifests for the abstract-operations optimizer.
//
// Provenance: unit tests live inline in `budget.rs`, `identities.rs`, and
// `emission.rs`. The rule contracts, decision logs, and pass manifests of the
// abstract-operations optimizer remain in Git history alongside native stage 03.
#![forbid(unsafe_code)]

mod budget;
pub mod emission;
pub mod function_ranges;
mod identities;
pub mod pgo;

pub use budget::{InvalidOptimizationWorkBudget, OptimizationWorkBudget, OptimizationWorkUsage};
pub use identities::{
    AcceptedObligationFactIdentity, CanonicalIdentityEncoder, NativeOptimizationProjectionIdentity,
    OptimizationUnitIdentity, OptimizationValidatorIdentity, OptimizedBoundaryOccurrenceIdentity,
    OptimizedOperatorOccurrenceIdentity,
};
pub use optimization_selections::{
    Optimization, OptimizationCatalogDescriptor, OptimizationExecutionPhase,
    OptimizationPhaseMismatch, OptimizationPhaseSelections, OptimizationSelectionIdentity,
    OptimizationSelections, PostTerminalOptimizationSelectionProjection,
    PostTerminalOptimizationSelections, PsiOptimizationSelectionProjection,
};
pub use pgo::{
    MAX_EMPIRICAL_BLOCK_WEIGHT, PGO_PROFILE_ENV_VAR, PgoEdgeCount, PgoEdgeKey, PgoProfile,
    PgoProfileParseError,
};
