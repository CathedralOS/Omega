#![deny(clippy::wildcard_enum_match_arm)]
// Anchor for the post-allocation physical machine representation that sits
// between register home assignment and concrete machine-code encoding.
//
// Once register allocation assigns every virtual register a physical register
// home or frame spill slot, each selected instruction resolves to its unique
// applicable `MachineAlternative` and materializes explicit physical
// register-unit footprints (`storage_units`, `read_units`, `write_units`, and
// implicit/total unit uses, defs, and clobbers) plus symbolic
// `PhysicalAddressOperation` payloads resolved once a frame layout is known.
// `PostAllocationMachinePlan` stores that resolved machine program without a
// content hash: later stages share it via `Arc` (or weak
// `PostAllocationMachinePlanHandle` when they need identity without keeping
// instruction rows alive) and compare pointer-first, then structurally.
// `PostAllocationMachineProgram` wraps the plan with its shared immutable
// selected-function contracts, register environment, callee-saved requirements,
// allocation publication facts, phase receipt, and a settled 32-byte root
// identity (`omega.physical-machine-program.v5\0`).
//
// Scope boundary: this crate owns the post-allocation physical representation,
// adapter operation effect summaries (`adapters`), and integrity/replay
// validation (`program_validation`). It does not assign concrete frame offsets,
// emit machine bytes, or retain earlier pre-selection program graphs.
//
// Provenance: integrity and replay tests live in `program_validation.rs`,
// adapter effect tests in `adapters.rs`, identity-encoding tests in
// `program.rs`, and the synthetic fixture in `test_support.rs` (behind
// `feature = "test-support"`).
#![forbid(unsafe_code)]

pub(crate) use ::wire::digest_encoder;

pub mod control_flow;
#[cfg(any(test, feature = "test-support"))]
pub mod editable;
pub mod evidence;
pub mod instructions;
pub mod operands;
pub mod program;
pub mod program_validation;
pub mod rows;
#[cfg(feature = "test-support")]
pub mod test_support;
pub use program::{PhysicalFunction, PostAllocationMachineProgram};

pub use control_flow::{
    MachineBlocks, MachineFunctions, MachineInstructions, PostAllocationMachineBlock,
    PostAllocationMachineFunction,
};
pub use evidence::PostAllocationMachinePhaseReceipt;
pub use instructions::{
    MachineAlternativeChoiceRule, PhysicalAddressOperation, PostAllocationMachineInstruction,
};
pub use operands::{PhysicalOperandFootprint, QualifiedPhysicalRead};
pub use rows::{
    InstructionUnitEffects, MachineRows, MachineRowsBuilder, NewMachineInstruction,
    TooManyMachineRows,
};

use register_homes::PostAllocationOptimizationManifest;
use register_model::{
    PhysicalRegisterModelIdentity, RegisterConstraintCatalogIdentity,
    TargetRegisterEnvironmentIdentity,
};
use selected_instructions::{MachineEffectCatalogIdentity, SelectedInstructionPlan};
use std::sync::Arc;
use target::NativeTarget;

#[derive(Debug, Clone, Eq)]
pub struct PostAllocationMachinePlan {
    /// The final selected program this plan assigns machine choices to. Its
    /// functions are the same shared rows the physical program keeps.
    pub selected: Arc<SelectedInstructionPlan>,
    pub homes: register_homes::RegisterHomePlanHandle,
    pub post_allocation_manifest: Arc<PostAllocationOptimizationManifest>,
    pub target: NativeTarget,
    pub register_environment: TargetRegisterEnvironmentIdentity,
    pub physical_register_model: PhysicalRegisterModelIdentity,
    pub register_constraints: RegisterConstraintCatalogIdentity,
    pub machine_effect_catalog: MachineEffectCatalogIdentity,
    pub choice_rule: MachineAlternativeChoiceRule,
    pub rows: MachineRows,
}

impl PartialEq for PostAllocationMachinePlan {
    fn eq(&self, other: &Self) -> bool {
        self.target == other.target
            && self.choice_rule == other.choice_rule
            && self.register_environment == other.register_environment
            && self.physical_register_model == other.physical_register_model
            && self.register_constraints == other.register_constraints
            && self.machine_effect_catalog == other.machine_effect_catalog
            && self.homes == other.homes
            && (Arc::ptr_eq(&self.selected, &other.selected) || self.selected == other.selected)
            && (Arc::ptr_eq(
                &self.post_allocation_manifest,
                &other.post_allocation_manifest,
            ) || self.post_allocation_manifest == other.post_allocation_manifest)
            && self.rows == other.rows
    }
}

impl PostAllocationMachinePlan {
    #[inline]
    pub fn functions(&self) -> MachineFunctions<'_> {
        self.rows.functions()
    }

    pub fn function(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<PostAllocationMachineFunction<'_>> {
        // Machine IDs are 1-based and dense in the common case; probe directly before scanning.
        let functions = self.functions();
        let probe = machine.get().saturating_sub(1) as usize;
        if let Some(function) = functions.get(probe)
            && function.machine == machine
        {
            return Some(function);
        }
        functions
            .iter()
            .find(|function| function.machine == machine)
    }

    pub fn instructions(
        &self,
    ) -> impl ExactSizeIterator<Item = PostAllocationMachineInstruction<'_>> + '_ {
        self.rows.instructions()
    }
}

/// Names a `PostAllocationMachinePlan` without keeping its machine instructions alive.
#[derive(Clone)]
pub struct PostAllocationMachinePlanHandle(std::sync::Weak<PostAllocationMachinePlan>);

impl PostAllocationMachinePlanHandle {
    pub fn of(plan: &Arc<PostAllocationMachinePlan>) -> Self {
        Self(Arc::downgrade(plan))
    }

    pub fn names(&self, plan: &PostAllocationMachinePlan) -> bool {
        std::ptr::eq(self.0.as_ptr(), plan) || self.0.upgrade().is_some_and(|named| *named == *plan)
    }

    pub fn upgrade(&self) -> Option<Arc<PostAllocationMachinePlan>> {
        self.0.upgrade()
    }
}

impl PartialEq for PostAllocationMachinePlanHandle {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Weak::ptr_eq(&self.0, &other.0)
            || match (self.0.upgrade(), other.0.upgrade()) {
                (Some(left), Some(right)) => left == right,
                _ => false,
            }
    }
}

impl Eq for PostAllocationMachinePlanHandle {}

impl std::fmt::Debug for PostAllocationMachinePlanHandle {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("PostAllocationMachinePlanHandle")
            .field(&self.0.as_ptr())
            .finish()
    }
}

pub mod adapters;
