// Support module defining `PostAllocationMachineProgram`, pairing a machine plan with its settled contracts and root identity.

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
    pub identity: [u8; 32],
}

impl PartialEq for PostAllocationMachineProgram {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
            && self.entry == other.entry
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

/// Unchanged function-owned contract and operation columns. Physical choices
/// live in the matching machine rows; sharing this chunk does not retain an
/// earlier program root or a producer-stage object.
pub type PhysicalFunction = selected_instructions::SelectedFunction;

impl PostAllocationMachineProgram {
    pub fn function(&self, machine: MachineId) -> Option<&PhysicalFunction> {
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

    /// Compute the canonical program identity directly from settled roots
    /// without constructing synthetic single-function or stub plan structures.
    #[allow(clippy::too_many_arguments)]
    pub fn compute_identity(
        psi: TerminalPsiIdentity,
        work_schedule: WorkScheduleIdentity,
        entry: MachineId,
        contracts: &selected_instructions::SelectedProgramContracts,
        environment: &ValidatedTargetRegisterEnvironment,
        phase: &crate::PostAllocationMachinePhaseReceipt,
        function_count: usize,
    ) -> [u8; 32] {
        recompute_program_identity_bytes(
            psi.program_fingerprint.as_bytes(),
            psi.vocabulary_marker.get(),
            work_schedule.marker(),
            entry.get(),
            &contracts.identity_bytes(),
            &environment.identity().bytes(),
            &environment.physical().identity().bytes(),
            &phase.complete_selection().bytes(),
            &phase.phase_selections().bytes(),
            function_count as u64,
        )
    }

    /// Bind the settled roots. Neither the machine plan, the function rows,
    /// the preservation requirements nor the allocation publication are
    /// hashed: every record that meets them shares them and compares them
    /// directly.
    pub fn recomputed_identity(&self) -> [u8; 32] {
        Self::compute_identity(
            self.psi,
            self.work_schedule,
            self.entry,
            &self.contracts,
            &self.environment,
            &self.phase,
            self.functions.len(),
        )
    }
}

// @Volatile: domain tag and field order (including 4-byte `work_schedule_marker`) must match the Omega-side program identity encoder.
fn recompute_program_identity_bytes(
    psi_fingerprint: &[u8; 32],
    psi_vocabulary_marker: u16,
    work_schedule_marker: u32,
    entry_machine_id: u64,
    contracts_identity: &[u8; 32],
    environment_identity: &[u8; 32],
    physical_model_identity: &[u8; 32],
    complete_selection: &[u8; 32],
    phase_selections: &[u8; 32],
    function_count: u64,
) -> [u8; 32] {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(b"omega.physical-machine-program.v5\0");
    digest.raw(psi_fingerprint);
    digest.raw(&psi_vocabulary_marker.to_le_bytes());
    digest.raw(&work_schedule_marker.to_le_bytes());
    digest.raw(&entry_machine_id.to_le_bytes());
    digest.raw(contracts_identity);
    digest.raw(environment_identity);
    digest.raw(physical_model_identity);
    digest.raw(complete_selection);
    digest.raw(phase_selections);
    digest.u64(function_count);
    digest.finish()
}

impl std::ops::Deref for PostAllocationMachineProgram {
    type Target = PostAllocationMachinePlan;

    fn deref(&self) -> &Self::Target {
        &self.machine
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seeded_digest(seed: u8) -> [u8; 32] {
        std::array::from_fn(|byte_index| seed.wrapping_add(byte_index as u8))
    }

    #[test]
    fn recomputed_identity_encodes_four_byte_work_schedule_marker_matching_omega() {
        let digest = recompute_program_identity_bytes(
            &seeded_digest(0x20),
            1u16,
            1u32,
            1u64,
            &seeded_digest(0x10),
            &seeded_digest(0x30),
            &seeded_digest(0x40),
            &seeded_digest(0x80),
            &seeded_digest(0x90),
            1u64,
        );
        let different_schedule = recompute_program_identity_bytes(
            &seeded_digest(0x20),
            1u16,
            2u32,
            1u64,
            &seeded_digest(0x10),
            &seeded_digest(0x30),
            &seeded_digest(0x40),
            &seeded_digest(0x80),
            &seeded_digest(0x90),
            1u64,
        );
        assert_ne!(digest, different_schedule);
        // Verify against explicit flat byte stream (domain + 4-byte work_schedule_marker).
        let mut expected_stream = Vec::new();
        expected_stream.extend_from_slice(b"omega.physical-machine-program.v5\0");
        expected_stream.extend_from_slice(&seeded_digest(0x20));
        expected_stream.extend_from_slice(&1u16.to_le_bytes());
        expected_stream.extend_from_slice(&1u32.to_le_bytes());
        expected_stream.extend_from_slice(&1u64.to_le_bytes());
        expected_stream.extend_from_slice(&seeded_digest(0x10));
        expected_stream.extend_from_slice(&seeded_digest(0x30));
        expected_stream.extend_from_slice(&seeded_digest(0x40));
        expected_stream.extend_from_slice(&seeded_digest(0x80));
        expected_stream.extend_from_slice(&seeded_digest(0x90));
        expected_stream.extend_from_slice(&1u64.to_le_bytes());
        assert_eq!(
            digest,
            crate::digest_encoder::content_identity(&expected_stream)
        );
    }
}
