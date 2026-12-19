#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Issuer-sealed analysis facts produced by selected optimization (`SelectedFacts`,
// `SelectedFactsParts`). After liveness, live-range, and optional allocation-legality
// analyses finish, the producer bundles the selected program, custody core, target register
// environment, optimization settings, rewrite history, and validated analysis receipts into
// `SelectedFacts::new(issuer, parts)`. Because `SelectedBodyIssuer` has a private field,
// consumers can read (`parts()`) or take ownership (`into_parts()`), but cannot construct a
// replacement `SelectedFacts` from unverified parts.
//
// Scope boundary: this crate intentionally excludes `physical_program::NativeBodyFacts`
// publication metadata so shared analysis crates can consume `SelectedFacts` without
// coupling to body publication. `selected-body` pairs `SelectedFacts` with `NativeBodyFacts`
// for the register-allocation handoff.

#[path = "../../issuer/src/lib.rs"]
pub mod issuer;
use optimization_core::{OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_homes::{AllocationLegalityPlan, AllocatorAvailabilityPlan};
use selected_instructions::{
    LiveRangePlan, LivenessPlan, SelectedProgram, StagedOptimizedCustodyCore,
};
use std::sync::Arc;
mod analysis_records;
mod history;
pub use analysis_records::*;
pub use history::SelectedOptimizationRecord;

#[derive(Debug)]
pub struct LivenessFacts {
    pub plan: Arc<LivenessPlan>,
    pub receipt: LivenessValidationReceipt,
}
#[derive(Debug)]
pub struct LiveRangeFacts {
    pub plan: Arc<LiveRangePlan>,
    pub receipt: LiveRangeValidationReceipt,
    pub function_counts: Arc<[LiveRangeFunctionCounts]>,
}
#[derive(Debug)]
pub struct AllocationLegalityFacts {
    pub plan: Arc<AllocationLegalityPlan>,
    pub receipt: AllocationLegalityValidationReceipt,
    pub function_counts: Arc<[LegalityFunctionCounts]>,
    pub availability: AllocatorAvailabilityPlan,
    pub availability_receipt: AllocatorAvailabilityValidationReceipt,
}

/// Unissued records assembled by the producer after its analyses complete.
#[derive(Debug)]
pub struct SelectedFactsParts {
    pub selected: SelectedProgram,
    pub custody: StagedOptimizedCustodyCore,
    pub environment: ValidatedTargetRegisterEnvironment,
    pub selections: OptimizationSelections,
    pub budget: OptimizationWorkBudget,
    pub history: SelectedOptimizationRecord,
    pub liveness: LivenessFacts,
    pub ranges: LiveRangeFacts,
    pub legality: Option<AllocationLegalityFacts>,
}

/// Completed facts issued by selected optimization.
/// Consumers can inspect or consume them, but cannot issue replacements.
/// ```compile_fail,E0277
/// fn bypass(parts: selected_analysis_facts::SelectedFactsParts)
///     -> selected_analysis_facts::SelectedFacts
/// {
///     parts.into()
/// }
/// ```
#[derive(Debug)]
pub struct SelectedFacts {
    parts: SelectedFactsParts,
}
impl SelectedFacts {
    pub fn new(_issuer: crate::issuer::SelectedBodyIssuer, parts: SelectedFactsParts) -> Self {
        Self { parts }
    }
    pub const fn parts(&self) -> &SelectedFactsParts {
        &self.parts
    }
    pub fn into_parts(self) -> SelectedFactsParts {
        self.parts
    }
}
