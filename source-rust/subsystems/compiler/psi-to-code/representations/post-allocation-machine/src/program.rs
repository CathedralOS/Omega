// Support module defining `PostAllocationMachineProgram`, pairing a machine plan with its settled contracts and roots.

use std::sync::Arc;

use register_environment::ValidatedTargetRegisterEnvironment;
use register_homes::AllocatedCalleeSavedRequirements;
use register_model::ValidatedPhysicalRegisterModel;
use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
use terminal_psi::TerminalPsiIdentity;

use crate::PostAllocationMachinePlan;

/// The physical plan owns chosen alternatives and operands. Functions retain
/// unchanged operation/control chunks and the contracts needed to publish their
/// bytes. No consumer can recover an earlier program from this form.
#[derive(Debug, Clone, Eq)]
pub struct PostAllocationMachineProgram {
    pub contracts: Arc<selected_instructions::SelectedProgramContracts>,
    pub psi: TerminalPsiIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub entry: MachineId,
    pub machine: Arc<PostAllocationMachinePlan>,
    pub environment: ValidatedTargetRegisterEnvironment,
    pub preservation: AllocatedCalleeSavedRequirements,
    pub publication: Arc<register_homes::AllocationPublicationFacts>,
    pub phase: crate::PostAllocationMachinePhaseReceipt,
    pub functions: selected_instructions::SelectedFunctions,
}

impl PartialEq for PostAllocationMachineProgram {
    fn eq(&self, other: &Self) -> bool {
        self.entry == other.entry
            && self.work_schedule == other.work_schedule
            && self.psi == other.psi
            && self.phase == other.phase
            && self.functions.len() == other.functions.len()
            && (Arc::ptr_eq(&self.contracts, &other.contracts) || self.contracts == other.contracts)
            && (Arc::ptr_eq(&self.machine, &other.machine) || self.machine == other.machine)
            && (Arc::ptr_eq(&self.publication, &other.publication)
                || self.publication == other.publication)
            && self.environment == other.environment
            && self.preservation == other.preservation
            && self.functions == other.functions
    }
}

impl PostAllocationMachineProgram {
    pub fn function(&self, machine: MachineId) -> Option<&selected_instructions::SelectedFunction> {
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

    pub fn physical(&self) -> &ValidatedPhysicalRegisterModel {
        self.environment.physical()
    }

    pub fn instruction_count(&self) -> u64 {
        self.machine.rows.instruction_count() as u64
    }
}

impl std::ops::Deref for PostAllocationMachineProgram {
    type Target = PostAllocationMachinePlan;

    fn deref(&self) -> &Self::Target {
        &self.machine
    }
}
