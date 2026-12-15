#![forbid(unsafe_code)]

/*
We define the physical instruction representation (`PostAllocationMachinePlan`)
that stands between register home assignment and concrete machine-code encoding.

Once register allocation has assigned every virtual register a physical register
home or frame spill slot, instruction selection must resolve each selected
instruction to its unique applicable `MachineAlternative` and materialize
explicit physical register-unit footprints (`storage_units`, `read_units`,
`write_units`, `implicit_unit_uses`, `implicit_unit_defs`, and `implicit_unit_clobbers`).
We store that post-allocation machine program. Later stages share the plan
through an `Arc` and compare it directly; the plan carries no content hash.
*/

pub(crate) use ::wire::digest_encoder;

pub mod control_flow;
pub mod evidence;
pub mod instructions;
pub mod operands;
pub mod program;
pub mod program_validation;
#[cfg(feature = "test-support")]
pub mod test_support;
pub use program::{PhysicalFunction, PostAllocationMachineProgram};

pub use control_flow::{PostAllocationMachineBlock, PostAllocationMachineFunction};
pub use evidence::PostAllocationMachinePhaseReceipt;
pub use instructions::{
    MachineAlternativeChoiceRule, PhysicalAddressOperation, PostAllocationMachineInstruction,
};
pub use operands::{PhysicalOperandFootprint, QualifiedPhysicalRead};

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
    pub functions: Vec<PostAllocationMachineFunction>,
}

impl PartialEq for PostAllocationMachinePlan {
    fn eq(&self, other: &Self) -> bool {
        self.target == other.target
            && self.choice_rule == other.choice_rule
            && self.register_environment == other.register_environment
            && self.physical_register_model == other.physical_register_model
            && self.register_constraints == other.register_constraints
            && self.machine_effect_catalog == other.machine_effect_catalog
            && self.functions.len() == other.functions.len()
            && self.homes == other.homes
            && (Arc::ptr_eq(&self.selected, &other.selected) || self.selected == other.selected)
            && (Arc::ptr_eq(
                &self.post_allocation_manifest,
                &other.post_allocation_manifest,
            ) || self.post_allocation_manifest == other.post_allocation_manifest)
            && self.functions == other.functions
    }
}

impl PostAllocationMachinePlan {
    pub fn function(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<&PostAllocationMachineFunction> {
        let probe = machine.get().saturating_sub(1) as usize;
        if let Some(function) = self.functions.get(probe)
            && function.machine == machine
        {
            return Some(function);
        }
        self.functions
            .iter()
            .find(|function| function.machine == machine)
    }

    pub fn blocks(&self) -> impl Iterator<Item = &PostAllocationMachineBlock> + '_ {
        self.functions.iter().flat_map(|function| &function.blocks)
    }

    pub fn instructions(&self) -> impl Iterator<Item = &PostAllocationMachineInstruction> + '_ {
        self.functions
            .iter()
            .flat_map(|function| function.instructions())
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
