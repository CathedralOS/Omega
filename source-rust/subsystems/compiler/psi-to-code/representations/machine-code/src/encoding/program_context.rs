// Settled authority, target, and identity context carried past physical encoding;
// executable physical instructions are intentionally absent here and passed separately to audits.

use std::sync::Arc;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedProgramContext {
    pub contracts: Arc<selected_instructions::SelectedProgramContracts>,
    pub psi: terminal_psi::TerminalPsiIdentity,
    pub work_schedule: semantic_vocabulary::WorkScheduleIdentity,
    pub entry: semantic_vocabulary::MachineId,
    pub machine: Arc<crate::frame_demands::MachineFrameDemands>,
    pub environment: register_environment::ValidatedTargetRegisterEnvironment,
    pub preservation: register_homes::AllocatedCalleeSavedRequirements,
    pub publication: Arc<register_homes::AllocationPublicationFacts>,
    pub phase: post_allocation_machine::PostAllocationMachinePhaseReceipt,
    pub checked_encoding: crate::SelectedFormEncodingHandle,
}
impl EncodedProgramContext {
    pub fn physical(&self) -> &register_model::ValidatedPhysicalRegisterModel {
        self.environment.physical()
    }
}
impl std::ops::Deref for EncodedProgramContext {
    type Target = crate::frame_demands::MachineFrameDemands;
    fn deref(&self) -> &Self::Target {
        &self.machine
    }
}

/// Program roots, physical plan handle, and frame plan carried from encoding to object verification.
/// The contract digest covers the storage geometry, ABI, publication and execution facts;
/// the physical plan and frame are compared directly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundEncodingSubject {
    pub contracts: [u8; 32],
    pub target: target::NativeTarget,
    pub post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle,
    pub frame: Arc<crate::TargetFrameLayoutPlan>,
}

impl BoundEncodingSubject {
    pub fn from_encoded(
        encoded: &EncodedProgramContext,
        frame: Arc<crate::TargetFrameLayoutPlan>,
    ) -> Result<Self, &'static str> {
        let roots = encoded
            .contracts
            .execution()
            .ok_or("encoded program is missing its execution facts")?
            .roots();
        if roots.psi != encoded.psi
            || roots.entry != encoded.entry
            || roots.work_schedule != encoded.work_schedule
            || roots.optimization_unit != encoded.publication.record().optimization_unit
            || roots.selection != encoded.publication.record().selection
            || roots.budget_per_pass != encoded.publication.record().budget_per_pass
        {
            return Err("bound body contracts differ from the encoded program or its frame");
        }
        Ok(Self {
            contracts: encoded.contracts.identity_bytes(),
            target: encoded.target,
            post_allocation_machine: encoded.plan.clone(),
            frame,
        })
    }
}
