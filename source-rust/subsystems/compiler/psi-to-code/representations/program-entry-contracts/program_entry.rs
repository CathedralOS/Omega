#![deny(clippy::wildcard_enum_match_arm)]
// Anchor for program-entry contracts: the selected `ProgramEntry` signature,
// target physical arrival plan, storage-entry schema binding, and hosted
// receiver admission.
//
// `entry_signature` captures a source-independent declaration and `Extent`
// layout, hashing interned identity text (never frontend arena ordinals) into
// a durable `ProgramEntrySignatureIdentity`. `physical_contract` pairs the
// target slot with its interned physical arrival types and `BoundaryEntryPlan`,
// `storage_binding` links a `ProgramStorageEntry::enter` slot to its service
// schema, and `hosted_receiver` checks that a hosted receiver's semantic entry,
// legalized ABI, and private entry RAM recipes agree with the target profile.
// `AdmittedPhysicalEntry` and `hosted_receiver::AdmittedHostedReceiver` seal
// those validated records behind `issuer::ProgramEntryContractIssuer`, a
// capability token held only by `target-bound-program`.
//
// Scope boundary: this crate validates and seals entry contract records and
// hosted receiver argument placement; it does not emit entry trampolines or
// allocate private entry RAM.
//
// Provenance: unit tests live inline in `entry_signature.rs`,
// `physical_contract.rs`, and `storage_binding.rs`, and `compile_fail`
// doc-tests on `AdmittedPhysicalEntry` pin the issuer capability boundary.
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
