// Shared target-adaptive loop optimization analyses over `SelectedInstructionPlan`.
//
// This module extracts the reusable cost model, Stage-03 dependence proofs, and
// dry-run decision diagnostics out of `auto_vectorize` so scalar vectorization
// and future `SelectedLoopOptimization` passes share one cost and legality
// authority. `cost` prices candidate `LoopShape` expansions in quarter cycles
// against `SimdProfile` port and register-file budgets; `dependence` proves
// Stage-03 non-aliasing between an exclusive destination and source places;
// `diagnostic` formats deterministic candidate comparison tables for dry-run
// inspection.
//
// Scope boundary: this module computes loop-optimization analyses and
// diagnostic summaries only. It does not mutate `SelectedFunction` CFGs,
// probe host CPUs, or emit target instructions.

pub mod cost;
pub mod dependence;
pub mod diagnostic;
pub mod legality;
pub mod pairing;
pub mod probe_diagnostics;
pub mod versioning;

#[cfg(test)]
mod tests;

pub use cost::{LoopCandidateEvaluation, LoopDemand, LoopScore, LoopShape};
pub use dependence::{
    DependenceRefusalReason, LoopDependenceVerdict, classify_stage03_disjointness,
    has_exclusive_structural_parameter, parameter_is_exclusive, proves_stage03_disjointness,
};
pub use diagnostic::{
    CandidateDiagnosticRow, FeatureRequirementStatus, LoopIndependenceSummary, LoopIterationKind,
    LoopMemoryTopology, LoopOptimizationDecision, SelectedCandidateSummary,
};
pub use legality::{
    LoopLegalityTarget, LoopRegisterConstraints, Tier2LegalityStatus, Tier2LegalityVerdict,
    extract_loop_register_constraints, validate_loop_shape_tier2,
};
pub use pairing::{
    JointShapeEvaluation, PairAccess, PairComputation, PairedLoopWorkload, classify_pair_access,
    evaluate_paired_shape, select_best_paired_shape,
};
pub use probe_diagnostics::{
    LoopFeatureProbeDiagnostic, diagnose_function_loop_feature_probes, diagnose_loop_feature_probes,
};
pub use versioning::{
    VersioningCostBreakdown, VersioningDispatchPlan, VersioningRefusalReason, plan_loop_versioning,
};
