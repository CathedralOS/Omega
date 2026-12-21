//! Entry facts consumed by frame planning and object publication.
use crate::{ProgramEntryPhysicalContractPlan, SelectedProgramEntrySignature};
use calling_conventions::ValidatedBoundaryEntryPlan;
use psi_publication_records::CheckedProgramEntryTerminalReceipt;
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramEntryFacts {
    pub source: SelectedProgramEntrySignature,
    pub checked_entry: CheckedProgramEntryTerminalReceipt,
    pub hosted_receiver: Option<AdmittedHostedReceiver>,
    pub physical_contract: Option<ProgramEntryPhysicalContractPlan>,
    pub physical_calling: Option<ValidatedBoundaryEntryPlan>,
    pub physical_arrival: Option<AdmittedPhysicalEntry>,
}
impl ProgramEntryFacts {
    pub fn physical_entry_machine(&self) -> Option<MachineId> {
        self.physical_arrival
            .as_ref()
            .map(|arrival| arrival.selection().adapter)
    }
}

/// The entry bridge consumes initialized bytes and checked parameter identities.
/// The admission-only layout resolver stays with the runtime provision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntryRamFacts {
    pub terminal: terminal_psi::TerminalPsiIdentity,
    pub target: &'static str,
    pub observation_header: Vec<u8>,
    pub input: terminal_psi::TerminalAccessViewInput,
    pub parameter: terminal_psi::StructuralParameterDeclaration,
    pub schema: semantic_vocabulary::StructuralTypeId,
    pub alignment: u64,
    pub correspondence: terminal_psi::AccessRamCorrespondence,
    pub contents: Vec<u8>,
}

impl EntryRamFacts {
    pub fn terminal(&self) -> terminal_psi::TerminalPsiIdentity {
        self.terminal
    }
    pub fn target(&self) -> &str {
        self.target
    }
    pub fn input(&self) -> &terminal_psi::TerminalAccessViewInput {
        &self.input
    }
    pub fn parameter(&self) -> &terminal_psi::StructuralParameterDeclaration {
        &self.parameter
    }
    pub fn contents(&self) -> &[u8] {
        &self.contents
    }
    pub fn alignment(&self) -> u64 {
        self.alignment
    }
    pub fn observation_header(&self) -> Vec<u8> {
        self.observation_header.clone()
    }
}

#[path = "entry_issuer.rs"]
pub mod issuer;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedHostedReceiver {
    source: SelectedProgramEntrySignature,
    checked_entry: psi_publication_records::CheckedProgramEntryTerminalReceipt,
    physical: ProgramEntryPhysicalContractPlan,
    private_entry_ram: Vec<EntryRamFacts>,
}

impl AdmittedHostedReceiver {
    pub fn issue(
        _issuer: issuer::ProgramEntryContractIssuer,
        source: SelectedProgramEntrySignature,
        checked_entry: psi_publication_records::CheckedProgramEntryTerminalReceipt,
        physical: ProgramEntryPhysicalContractPlan,
        private_entry_ram: Vec<EntryRamFacts>,
    ) -> Self {
        Self {
            source,
            checked_entry,
            physical,
            private_entry_ram,
        }
    }

    pub fn source(&self) -> &SelectedProgramEntrySignature {
        &self.source
    }

    pub fn checked_entry(&self) -> &psi_publication_records::CheckedProgramEntryTerminalReceipt {
        &self.checked_entry
    }

    pub fn physical_contract(&self) -> &ProgramEntryPhysicalContractPlan {
        &self.physical
    }

    pub fn private_entry_ram(&self) -> &[EntryRamFacts] {
        &self.private_entry_ram
    }
}

/// The semantic entry and physical adapter selected from the checked program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalEntrySelection {
    pub psi: terminal_psi::TerminalPsiIdentity,
    pub adapter: semantic_vocabulary::MachineId,
    pub semantic_entry: semantic_vocabulary::MachineId,
    pub inbound_ordinals: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedPhysicalEntry(PhysicalEntrySelection);

impl AdmittedPhysicalEntry {
    pub fn issue(
        _issuer: issuer::ProgramEntryContractIssuer,
        selection: PhysicalEntrySelection,
    ) -> Self {
        Self(selection)
    }

    pub const fn selection(&self) -> &PhysicalEntrySelection {
        &self.0
    }
}

impl AsRef<PhysicalEntrySelection> for AdmittedPhysicalEntry {
    fn as_ref(&self) -> &PhysicalEntrySelection {
        &self.0
    }
}
