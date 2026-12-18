// Role: retains the settled program-entry boundary call, target machine, and provider plan digest for downstream native realization.
use semantic_vocabulary::{BoundaryMachineId, MachineId};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProgramEntryCall {
    boundary: BoundaryMachineId, // Boundary crossed by the program entry call.
    entry: psi_publication_records::CheckedProgramEntryTerminalReceipt, // Checked entry receipt carrying the source signature identity.
    callee: MachineId, // Concrete target machine invoked across `boundary`.
    provider_plan: semantic_vocabulary::provider_identity::ProviderPlanDigest, // Digest of the provider plan that settled this call.
}

impl SelectedProgramEntryCall {
    pub(crate) const fn settled(
        boundary: BoundaryMachineId,
        entry: psi_publication_records::CheckedProgramEntryTerminalReceipt,
        callee: MachineId,
        provider_plan: semantic_vocabulary::provider_identity::ProviderPlanDigest,
    ) -> Self {
        Self {
            boundary,
            entry,
            callee,
            provider_plan,
        }
    }
    pub const fn boundary(&self) -> BoundaryMachineId {
        self.boundary
    }
    pub const fn entry(&self) -> MachineId {
        self.callee
    }
    pub const fn source_signature(&self) -> [u8; 32] {
        self.entry.source_signature_identity()
    }
    pub const fn provider_plan(
        &self,
    ) -> semantic_vocabulary::provider_identity::ProviderPlanDigest {
        self.provider_plan
    }
}
