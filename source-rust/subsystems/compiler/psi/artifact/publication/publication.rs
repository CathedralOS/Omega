//! Source declaration custody and entry receipts associated with a published Psi program.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Mechanism:
// This crate defines the publication-side metadata records that travel beside
// a checked `TerminalModule`: `CheckedProgramEntryTerminalReceipt` binds a
// source entry declaration to its published `TerminalPsiIdentity` and entry
// `MachineId`; `TerminalMachineProvenance` maps machine IDs to source names,
// spans, and call-graph ancestors for diagnostics; and `PublishedEntryMetadata`
// carries declaration custody, calling-policy locations, and target-scoped
// exported data/machine tables.

// Scope boundary:
// We store and cross-validate publication metadata against `TerminalModule`,
// but we do not own the module's executable IR or its primary `PSITERM\0` wire
// format.

mod checked_program_entry;
mod machine_provenance;
mod published_entry;

pub use checked_program_entry::CheckedProgramEntryTerminalReceipt;
pub use machine_provenance::TerminalMachineProvenance;
pub use published_entry::{
    CallingRelationshipLocation, ExportedDataObject, ExportedDataRelocation, ExportedMachine,
    PublishedEntryMetadata, PublishedTargetCpuFeatures,
};
