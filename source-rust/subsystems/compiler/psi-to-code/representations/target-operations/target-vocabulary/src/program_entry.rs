//! Entry facts consumed by frame planning and object publication.
use crate::{ProgramEntryPhysicalContractPlan, SelectedProgramEntrySignature};
use calling_conventions::ValidatedBoundaryEntryPlan;
use psi_publication_records::CheckedProgramEntryTerminalReceipt;
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramEntryFacts {
    pub source: SelectedProgramEntrySignature,
    pub checked_entry: CheckedProgramEntryTerminalReceipt,
    pub private_entry_ram: Vec<EntryRamFacts>,
    pub physical_contract: Option<ProgramEntryPhysicalContractPlan>,
    pub physical_calling: Option<ValidatedBoundaryEntryPlan>,
    pub physical_arrival: Option<(MachineId, Vec<u32>)>,
}
impl ProgramEntryFacts {
    pub fn physical_entry_machine(&self) -> Option<MachineId> {
        self.physical_arrival.as_ref().map(|arrival| arrival.0)
    }
}

/// The entry bridge consumes initialized bytes and checked parameter identities.
/// The admission-only layout resolver stays with the runtime provision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntryRamFacts {
    pub input: terminal_psi::TerminalAccessViewInput,
    pub parameter: terminal_psi::StructuralParameterDeclaration,
    pub schema: semantic_vocabulary::StructuralTypeId,
    pub alignment: u64,
    pub correspondence: terminal_psi::AccessRamCorrespondence,
    pub contents: Vec<u8>,
}
