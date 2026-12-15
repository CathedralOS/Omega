/*
We represent pressure-victim evidence (`SpillChoicePlan`), recovery
eligibility classification (`RecoveryClassificationPlan`), and in-process
fixed-view copy insertion (`FixedViewCopyPlan`). Later checks compare these
plans and the programs they share, not digests of them.
*/

use ::selected_instructions::{
    LiveRangePoint, SelectedBlockId, SelectedInstructionId, SelectedInstructionPlan,
    SelectedInstructionProvenance, VirtualFixedConstraintSite, VirtualRegisterId,
    VirtualRegisterOrigin,
};
use operation_evidence::provenance::ValueDefinitionSite;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterViewId, TargetRegisterEnvironmentIdentity,
};
use semantic_vocabulary::{IntegerValue, MachineId, ScalarType, ValueId, WorkScheduleIdentity};
use std::sync::Arc;

use crate::AllocatorAvailabilityIdentity;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RecoveryClassificationPolicy {
    SelectedVictimImmediateU64EligibilityV1, // Named bounded policy for classifying the already selected pressure victim
}

#[derive(Debug, Clone, Eq)]
pub struct RecoveryClassificationPlan {
    pub selected: Arc<SelectedInstructionPlan>,
    pub register_environment: TargetRegisterEnvironmentIdentity,
    pub allocator_availability: AllocatorAvailabilityIdentity,
    pub optimization_unit: OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub policy: RecoveryClassificationPolicy,
    pub budget: OptimizationWorkBudget,
    pub usage: OptimizationWorkUsage,
    pub functions: Vec<FunctionRecoveryClassification>,
}

impl PartialEq for RecoveryClassificationPlan {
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
pub struct FunctionRecoveryClassification {
    pub machine: MachineId,
    pub classification: Option<PressureRecoveryClassification>, // Present when the rooted spill-choice function selected a victim
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PressureRecoveryClassification {
    pub block: SelectedBlockId,
    pub point: LiveRangePoint,
    pub victim: VirtualRegisterId,
    pub role: RecoveryVictimRole,
    pub scalar_type: ScalarType,
    pub class: RegisterClassId,
    pub origin: VirtualRegisterOrigin,
    pub definition_site: Option<ValueDefinitionSite>,
    pub classification: RecoveryClassification,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecoveryVictimRole {
    Incoming,
    ActiveResident {
        current_view: RegisterViewId,
        reclaimed_view: RegisterViewId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecoveryClassification {
    ImmediateU64RematerializationCandidate {
        defining_instruction: SelectedInstructionId,
        source_value: ValueId,
        value: IntegerValue,
        provenance: SelectedInstructionProvenance,
        future_uses: Vec<RecoveryFutureUse>,
    },
    NoAdmittedRecovery {
        reason: NoAdmittedRecoveryReason,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct RecoveryFutureUse {
    pub block: SelectedBlockId,
    pub point: LiveRangePoint,
    pub instruction: SelectedInstructionId,
    pub operand: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NoAdmittedRecoveryReason {
    UnsupportedScalarType,
    EntryParameter,
    UnsupportedRangeShape,
    FutureFixedUse,
    NonMaterializeDefinition,
    ProofBearingDefinition,
    NoFutureUse,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SpillChoicePolicy {
    SingleBlockFarthestEndThenHighestVregV1, // Structural policy for the first locally witnessed pressure point
}

#[derive(Debug, Clone, Eq)]
pub struct SpillChoicePlan {
    pub selected: Arc<SelectedInstructionPlan>, // Program whose pressure points these choices cover
    pub register_environment: TargetRegisterEnvironmentIdentity,
    pub allocator_availability: AllocatorAvailabilityIdentity,
    pub policy: SpillChoicePolicy,
    pub budget: OptimizationWorkBudget,
    pub usage: OptimizationWorkUsage,
    pub functions: Vec<FunctionSpillChoices>,
}

impl PartialEq for SpillChoicePlan {
    fn eq(&self, other: &Self) -> bool {
        self.policy == other.policy
            && self.budget == other.budget
            && self.usage == other.usage
            && self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.functions.len() == other.functions.len()
            && self.functions == other.functions
            && (Arc::ptr_eq(&self.selected, &other.selected) || *self.selected == *other.selected)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionSpillChoices {
    pub machine: MachineId,
    pub choice: Option<SpillChoice>, // First pressure point only; None proves the bounded walk encountered no pressure
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpillChoice {
    pub block: SelectedBlockId,
    pub point: LiveRangePoint,
    pub incoming: VirtualRegisterId,
    pub incoming_class: RegisterClassId,
    pub incoming_common_candidates: Vec<RegisterViewId>,
    pub active_residents: Vec<PressureResident>,
    pub contenders: Vec<PressureContender>,
    pub selected_victim: VirtualRegisterId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PressureResident {
    pub virtual_register: VirtualRegisterId,
    pub class: RegisterClassId,
    pub start: LiveRangePoint,
    pub exclusive_end: LiveRangePoint,
    pub view: RegisterViewId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PressureContender {
    pub virtual_register: VirtualRegisterId,
    pub exclusive_end: LiveRangePoint,
    pub reclaimed_view: Option<RegisterViewId>, // Lowest legal incoming view recovered by evicting the active resident
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FixedViewCopyPolicy {
    LeafLocalBeforeFixedUseV1, // One copy immediately before each fixed leaf use
    SharedEntryAfterCompareBeforeBranchV1, // Shared-exit leg under entry-parameter admission gate
    ImmediateBeforeFixedUseV1, // One copy in the fixed-use site's own block immediately before the instruction
    SharedSourceExitBeforeFixedUseV1, // Shared copy at a dominating block terminator when leaving one source segment end
}

/// Where active-resident rematerialization places a chosen immediate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PressureRematerializationPolicy {
    SelectedActiveResidentImmediateU64BeforeSingleFutureFlexibleUseV1,
    SelectedActiveResidentImmediateU64BeforeFirstOfMultipleFutureFlexibleUsesV1,
}

#[derive(Debug, Clone, Eq)]
pub struct FixedViewCopyPlan {
    pub source_selected: Arc<SelectedInstructionPlan>,
    pub register_environment: TargetRegisterEnvironmentIdentity,
    pub allocator_availability: AllocatorAvailabilityIdentity,
    pub policy: FixedViewCopyPolicy,
    pub budget: OptimizationWorkBudget,
    pub usage: OptimizationWorkUsage,
    pub copies: Vec<FixedViewCopy>,
    pub transformed: Arc<SelectedInstructionPlan>,
}

impl PartialEq for FixedViewCopyPlan {
    fn eq(&self, other: &Self) -> bool {
        self.policy == other.policy
            && self.budget == other.budget
            && self.usage == other.usage
            && self.register_environment == other.register_environment
            && self.allocator_availability == other.allocator_availability
            && self.copies.len() == other.copies.len()
            && self.copies == other.copies
            && (Arc::ptr_eq(&self.source_selected, &other.source_selected)
                || *self.source_selected == *other.source_selected)
            && (Arc::ptr_eq(&self.transformed, &other.transformed)
                || *self.transformed == *other.transformed)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedViewCopy {
    pub function: u32,
    pub machine: MachineId,
    pub source_virtual_register: VirtualRegisterId,
    pub source_value: ValueId,
    pub source_definition_site: ValueDefinitionSite,
    pub from_view: RegisterViewId,
    pub to_view: RegisterViewId, // Common destination view repeated across every destination row
    pub insertion_block: SelectedBlockId,
    pub before_instruction: SelectedInstructionId,
    pub destinations: Vec<FixedViewCopyDestination>,
    pub copy_instruction: SelectedInstructionId,
    pub result_virtual_register: VirtualRegisterId,
    pub copy_constraint: RegisterConstraintKey,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedViewCopyDestination {
    pub site: VirtualFixedConstraintSite, // Exact fixed-use site rewritten to the copy result
    pub block: SelectedBlockId,           // Leaf containing `site`
    pub view: RegisterViewId, // Fixed view required by `site`; equal to the action-wide `to_view`
}

#[cfg(test)]
mod tests;
