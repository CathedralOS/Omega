//! The selected ProgramEntry declaration, target arrival contract and storage binding.
#![forbid(unsafe_code)]

#[path = "issuer/src/lib.rs"]
pub mod issuer;

mod entry_signature;
pub mod hosted_receiver;
mod physical_contract;
mod storage_binding;

pub use entry_signature::{ProgramEntryExtentFieldRole, ProgramEntryResultSignature};
pub use entry_signature::{ProgramEntryExtentValueLayout, SelectedProgramEntrySignature};
pub use entry_signature::{ProgramEntrySignatureIdentity, ProgramEntryVisibleParameterSignature};
pub use physical_contract::ProgramEntryPhysicalContractPlan;
pub use storage_binding::SelectedProgramStorageEntryPlan;
pub use target::ProgramStorageEntryRootRole;
pub use target::entry_contract::ProgramEntryPhysicalContractPackageSourceDigest;

/// The semantic entry and physical adapter selected from the checked program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalEntrySelection {
    pub psi: terminal_psi::TerminalPsiIdentity,
    pub adapter: semantic_vocabulary::MachineId,
    pub semantic_entry: semantic_vocabulary::MachineId,
    pub inbound_ordinals: Vec<u32>,
}

/// The final body and the selected physical adapter must be the same terminal
/// machine. Only `target-bound-program` holds the issuer token that seals it.
///
/// ```compile_fail,E0308
/// fn forge(selection: program_entry_contracts::PhysicalEntrySelection) {
///     let _ = program_entry_contracts::AdmittedPhysicalEntry::issue((), selection);
/// }
/// ```
///
/// ```compile_fail,E0308
/// fn forge_receiver(
///     source: program_entry_contracts::SelectedProgramEntrySignature,
///     checked_entry: psi_publication_records::CheckedProgramEntryTerminalReceipt,
///     physical: program_entry_contracts::ProgramEntryPhysicalContractPlan,
/// ) {
///     let _ = program_entry_contracts::hosted_receiver::AdmittedHostedReceiver::issue(
///         (),
///         source,
///         checked_entry,
///         physical,
///         Vec::new(),
///     );
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedPhysicalEntry(PhysicalEntrySelection);

impl AdmittedPhysicalEntry {
    pub fn issue(
        _issuer: crate::issuer::ProgramEntryContractIssuer,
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
