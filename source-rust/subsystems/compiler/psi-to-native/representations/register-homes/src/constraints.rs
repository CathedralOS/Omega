/*
We define allocation candidate policies and exact precoloring/legality
constraints on physical register homes (`AllocatorAvailabilityPlan`,
`AllocationLegalityPlan`, `FixedPrecoloredIntervalPlan`, and
`FixedPrecoloredSplitRequirementPlan`).

These records capture analysis facts and candidate domains prior to home
assignment. Incompatible fixed views remain explicit transition or split
requirements rather than being silently reconciled, and allocator availability
policies restrict only unconstrained candidates.
*/

use std::sync::Arc;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::{
    PhysicalRegisterModelIdentity, RegisterClassId, RegisterViewId,
    TargetRegisterEnvironmentIdentity,
};
use selected_instructions::{
    LiveRangeEdgeConnector, LiveRangePoint, LivenessPosition, SelectedBlockId,
    SelectedInstructionId, SelectedInstructionPlan, VirtualFixedConstraintSite, VirtualRegisterId,
};
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use target::NativeTarget;

use crate::digest_encoder::DomainDigestEncoder;

crate::identity_newtype! { pub struct AllocatorAvailabilityIdentity(pub(crate) [u8; 32]); }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AllocatorAvailabilityPolicy {
    AllEnvironmentAllocatableViewsV1, // Every environment-allocatable view is available
    ExplicitUnconstrainedViewAllowlistV1 {
        views: Vec<RegisterViewId>, // Allowed unconstrained physical register views
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllocatorAvailabilityPlan {
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub physical: PhysicalRegisterModelIdentity,                 // Physical register model digest
    pub policy: AllocatorAvailabilityPolicy,                     // Availability selection policy
    pub classes: Vec<RegisterClassAvailability>, // Class-ID-sorted availability rows
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterClassAvailability {
    pub class: RegisterClassId, // Physical register class identity
    pub unconstrained_views: Vec<RegisterViewId>, // Sorted allocatable views for this class
}

pub fn allocator_availability_identity(
    plan: &AllocatorAvailabilityPlan,
) -> AllocatorAvailabilityIdentity {
    let mut encoder = DomainDigestEncoder::new(b"omega.terminal-allocator-availability.v1\0");
    encoder.raw(&plan.register_environment.bytes());
    encoder.raw(&plan.physical.bytes());
    match &plan.policy {
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1 => encoder.byte(0),
        AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views } => {
            encoder.byte(1);
            encoder.len(views.len());
            for view in views {
                encoder.u16(view.0);
            }
        }
    }
    encoder.len(plan.classes.len());
    for row in &plan.classes {
        encoder.u16(row.class.0);
        encoder.len(row.unconstrained_views.len());
        for view in &row.unconstrained_views {
            encoder.u16(view.0);
        }
    }
    AllocatorAvailabilityIdentity::from_bytes(encoder.finish())
}

#[derive(Debug, Clone, Eq)]
pub struct AllocationLegalityPlan {
    pub selected: Arc<SelectedInstructionPlan>, // Program whose live ranges this legality covers
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub allocator_availability: AllocatorAvailabilityIdentity, // Allocator availability digest
    pub functions: Vec<Arc<FunctionAllocationLegality>>, // Per-function legality rows
}

impl PartialEq for AllocationLegalityPlan {
    fn eq(&self, other: &Self) -> bool {
        self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.functions.len() == other.functions.len()
            && self.functions == other.functions
            && (Arc::ptr_eq(&self.selected, &other.selected) || *self.selected == *other.selected)
    }
}

impl AllocationLegalityPlan {
    pub fn virtual_registers(
        &self,
    ) -> impl Iterator<Item = &VirtualRegisterAllocationLegality> + '_ {
        self.functions
            .iter()
            .flat_map(|function| &function.virtual_registers)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionAllocationLegality {
    pub machine: MachineId, // Owning machine identity
    pub virtual_registers: Vec<VirtualRegisterAllocationLegality>, // Virtual-register legality rows
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VirtualRegisterAllocationLegality {
    pub virtual_register: VirtualRegisterId, // Virtual register identity
    pub class: RegisterClassId,              // Physical register class
    pub spans: Vec<VirtualLegalitySpan>,     // Legal candidate spans across source fragments
    pub early_clobber_points: Vec<VirtualEarlyClobberPointLegality>, // Early-clobber legality points
    pub entry_transitions: Vec<EntryFixedViewTransition>, // Incompatible fixed-view transitions
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VirtualLegalitySpan {
    pub block: SelectedBlockId,            // Containing block identity
    pub start: LiveRangePoint,             // Span start point (inclusive)
    pub end: LiveRangePoint,               // Span end point (exclusive)
    pub candidates: Arc<[RegisterViewId]>, // View-ID-sorted legal candidate views
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VirtualEarlyClobberPointLegality {
    pub block: SelectedBlockId,             // Containing block identity
    pub position: LivenessPosition,         // Liveness instruction position
    pub instruction: SelectedInstructionId, // Instruction identity
    pub operand: u16,                       // Operand ordinal
    pub point: LiveRangePoint,              // Early-clobber live-range point
    pub candidates: Arc<[RegisterViewId]>,  // View-ID-sorted legal early-phase views
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EntryFixedViewTransition {
    pub from_view: RegisterViewId,           // Entry fixed view
    pub to_site: VirtualFixedConstraintSite, // Conflicting fixed constraint site
    pub to_view: RegisterViewId,             // Conflicting fixed view
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FixedPrecoloredIntervalPolicy {
    FixedConstraintPointIntervalsV1, // Fixed constraints occupy [point, point + 1)
}

#[derive(Debug, Clone, Eq)]
pub struct FixedPrecoloredIntervalPlan {
    pub selected: Arc<SelectedInstructionPlan>, // Program the ranges and legality describe
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub allocator_availability: AllocatorAvailabilityIdentity, // Allocator availability digest
    pub optimization_unit: OptimizationUnitIdentity, // Optimization unit digest
    pub work_schedule: WorkScheduleIdentity,    // Work schedule identity
    pub policy: FixedPrecoloredIntervalPolicy,  // Interval derivation policy
    pub budget: OptimizationWorkBudget,         // Optimization work budget
    pub usage: OptimizationWorkUsage,           // Optimization work usage
    pub functions: Vec<FunctionFixedPrecoloredIntervals>, // Per-function intervals
}

impl PartialEq for FixedPrecoloredIntervalPlan {
    fn eq(&self, other: &Self) -> bool {
        self.policy == other.policy
            && self.work_schedule == other.work_schedule
            && self.budget == other.budget
            && self.usage == other.usage
            && self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.optimization_unit == other.optimization_unit
            && self.functions.len() == other.functions.len()
            && self.functions == other.functions
            && (Arc::ptr_eq(&self.selected, &other.selected) || *self.selected == *other.selected)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFixedPrecoloredIntervals {
    pub machine: MachineId,                      // Owning machine identity
    pub intervals: Vec<FixedPrecoloredInterval>, // Fixed precolored point intervals
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedPrecoloredInterval {
    pub virtual_register: VirtualRegisterId, // Virtual register identity
    pub class: RegisterClassId,              // Physical register class
    pub site: VirtualFixedConstraintSite,    // Fixed constraint site
    pub block: SelectedBlockId,              // Containing block identity
    pub start: LiveRangePoint,               // Interval start point (inclusive)
    pub end: LiveRangePoint,                 // Interval end point (exclusive)
    pub view: RegisterViewId,                // Required physical register view
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FixedPrecoloredSplitRequirementPolicy {
    FixedUseBoundaryRequirementsV1, // Partition acyclic fragment trees when a fixed use empties the domain
}

#[derive(Debug, Clone, Eq)]
pub struct FixedPrecoloredSplitRequirementPlan {
    pub selected: Arc<SelectedInstructionPlan>, // Program the ranges and legality describe
    pub register_environment: TargetRegisterEnvironmentIdentity, // Register environment digest
    pub allocator_availability: AllocatorAvailabilityIdentity, // Allocator availability digest
    pub optimization_unit: OptimizationUnitIdentity, // Optimization unit digest
    pub work_schedule: WorkScheduleIdentity,    // Work schedule identity
    pub target: NativeTarget,                   // Target architecture and format
    pub policy: FixedPrecoloredSplitRequirementPolicy, // Split requirement policy
    pub budget: OptimizationWorkBudget,         // Optimization work budget
    pub usage: OptimizationWorkUsage,           // Optimization work usage
    pub functions: Vec<FunctionFixedPrecoloredSplitRequirements>, // Per-function split requirements
}

impl PartialEq for FixedPrecoloredSplitRequirementPlan {
    fn eq(&self, other: &Self) -> bool {
        self.policy == other.policy
            && self.target == other.target
            && self.work_schedule == other.work_schedule
            && self.budget == other.budget
            && self.usage == other.usage
            && self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.optimization_unit == other.optimization_unit
            && self.functions.len() == other.functions.len()
            && self.functions == other.functions
            && (Arc::ptr_eq(&self.selected, &other.selected) || *self.selected == *other.selected)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFixedPrecoloredSplitRequirements {
    pub machine: MachineId, // Owning machine identity
    pub registers: Vec<FixedPrecoloredRegisterSplitRequirements>, // Per-register split partitions
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedPrecoloredRegisterSplitRequirements {
    pub virtual_register: VirtualRegisterId, // Virtual register identity
    pub class: RegisterClassId,              // Physical register class
    pub fragments: Vec<FixedPrecoloredSourceFragmentRequirements>, // Partitioned source fragments
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedPrecoloredSourceFragmentRequirements {
    pub block: SelectedBlockId,       // Containing block identity
    pub source_start: LiveRangePoint, // Original fragment start point
    pub source_end: LiveRangePoint,   // Original fragment end point
    pub segments: Vec<FixedPrecoloredSourceSegment>, // Contiguous compatible segments
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FixedPrecoloredSourceSegmentId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedPrecoloredSourceSegment {
    pub id: FixedPrecoloredSourceSegmentId, // Dense segment identity
    pub start: LiveRangePoint,              // Segment start point (inclusive)
    pub end: LiveRangePoint,                // Segment end point (exclusive)
    pub candidates: Vec<RegisterViewId>,    // Sorted compatible physical views
    pub opening: FixedPrecoloredSourceSegmentOpening, // Segment boundary opening cause
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixedPrecoloredSourceSegmentOpening {
    SourceRangeStartV1,
    IncomingSourceEdgeV1 {
        connector: LiveRangeEdgeConnector, // Incoming CFG edge connector
    },
    IncompatibleFixedUseDomainBoundaryV1 {
        incoming: Option<LiveRangeEdgeConnector>, // Optional incoming CFG edge connector
        site: VirtualFixedConstraintSite,         // Fixed use constraint site
        destination_view: RegisterViewId,         // Required destination physical view
    },
}

#[cfg(test)]
mod tests;
