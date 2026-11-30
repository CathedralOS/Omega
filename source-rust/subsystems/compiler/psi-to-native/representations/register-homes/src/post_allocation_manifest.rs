/*
We define the in-process post-allocation optimization manifest
(`PostAllocationOptimizationManifest`) and its append-only selected-transformation
ledger (`PostAllocationSelectedTransformation`). Later stages share the manifest
and compare it structurally; nothing hashes it.
*/

use optimization_core::{
    OptimizationSelectionIdentity, OptimizationUnitIdentity, OptimizationWorkBudget,
};
use register_model::TargetRegisterEnvironmentIdentity;
use selected_instructions::SelectedInstructionPlan;
use std::sync::Arc;
use target::NativeTarget;

use crate::{AllocatorAvailabilityIdentity, RegisterHomePlan};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PostAllocationManifestStage {
    RegisterHomes,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PostAllocationSpillStatus {
    NotRequiredForValidatedHomePlan,
    RealizedInSelectedProgram,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PostAllocationUnavailableData {
    Unavailable,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PostAllocationStatistics {
    pub functions: u64,               // Ordinary selected functions
    pub assignments: u64,             // Virtual-register home assignments
    pub distinct_physical_views: u64, // Distinct physical views assigned
    pub virtual_interferences: u64,   // Virtual-register interferences
    pub fixed_view_transitions: u64,  // Remaining fixed-view transitions
}

/// One rewrite in the ordered ledger, recorded by kind. Each rewrite's plan
/// holds the programs it read and wrote; keeping those here would hold one
/// program copy per rewrite until the image is written. The manifest's
/// `selected` program and the phase outputs it names are what later checks
/// compare.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PostAllocationSelectedTransformation {
    RuntimeSpill,
    RuntimeRematerialization,
    RuntimeSplit,
    FixedOccurrences,
    FixedViewCopy,
    LiteralFold,
    PressureRematerialization,
    CopyRemoval,
    RedundantExtension,
    AddressFold,
    ConstantBoolean,
    ConstantBranch,
    DeadCompare,
    RedundantCompare,
    EquivalentCompare,
    CopiedCallOperand,
    StoredLoadForwarding,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PostAllocationOptimizationManifest {
    pub stage: PostAllocationManifestStage, // Manifest pipeline stage
    pub optimization_unit: OptimizationUnitIdentity, // Unit the selected program was lowered from
    pub selection: OptimizationSelectionIdentity, // Optimization selections it was lowered under
    pub budget_per_pass: OptimizationWorkBudget, // Per-pass work budget it was lowered under
    pub target: NativeTarget,               // Target architecture and format
    pub selected: Arc<SelectedInstructionPlan>, // Final selected plan
    pub selected_lowering_output: Option<Arc<SelectedInstructionPlan>>, // Program the selected-lowering phase ended with, if it ran
    pub pre_allocation_output: Option<Arc<SelectedInstructionPlan>>, // Program the pre-allocation phase ended with, if it ran
    pub selected_transformations: Vec<PostAllocationSelectedTransformation>, // Ordered physical-form rewrites
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub allocator_availability: AllocatorAvailabilityIdentity,   // Allocator availability digest
    pub homes: Arc<RegisterHomePlan>,                            // Validated register homes
    pub spills: PostAllocationSpillStatus,                       // Spill realization status
    pub frame: PostAllocationUnavailableData, // Frame status (unavailable at this stage)
    pub emission: PostAllocationUnavailableData, // Emission status (unavailable at this stage)
    pub publication: PostAllocationUnavailableData, // Publication status (unavailable at this stage)
    pub statistics: PostAllocationStatistics,       // Summary statistics
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PostAllocationOptimizationManifestError {
    RootMismatch,
    UnresolvedFixedViewTransitions,
    StatisticsOverflow,
    ContentMismatch,
}

crate::decode_error_display! { PostAllocationOptimizationManifestError, "invalid post-allocation optimization manifest" }

#[cfg(test)]
mod tests;
