// Joins a prepared nominal root and its source signature identity to one
// `CanonicalTerminalArtifact`, producing a `CheckedProgramEntryTerminalReceipt`.
// We resolve the declared entry inside the artifact's semantic module, verify
// its result shape (unit, except for the UEFI physical image structural entry),
// and bind the receipt to the artifact's semantic manifest identity.
//
// Scope boundary: receipts belong to the artifact boundary independently of
// which checker produced the artifact. Multi-root attachment, callback
// composition roots, and custody checks live in `application.rs`.
pub mod application;

use crate::CanonicalTerminalArtifact;
use psi_publication_records::CheckedProgramEntryTerminalReceipt;
use terminal_psi::{PreparedNominalRoot, TerminalMachineResult};

#[derive(Debug)]
pub enum ProgramEntryTerminalReceiptError {
    TerminalEntryMultiplicity(usize),
    NonUnitEntry,
    MissingEntryDeclaration,
}

impl std::fmt::Display for ProgramEntryTerminalReceiptError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{self:?}")
    }
}

impl std::error::Error for ProgramEntryTerminalReceiptError {}

impl From<terminal_psi::NominalRootError> for ProgramEntryTerminalReceiptError {
    fn from(error: terminal_psi::NominalRootError) -> Self {
        match error {
            terminal_psi::NominalRootError::MissingEntryDeclaration => {
                Self::MissingEntryDeclaration
            }
            terminal_psi::NominalRootError::TerminalEntryMultiplicity(count) => {
                Self::TerminalEntryMultiplicity(count)
            }
        }
    }
}

pub fn prepare_program_entry_receipt(
    declaration: &PreparedNominalRoot,
    source_signature_identity: [u8; 32],
    artifact: &CanonicalTerminalArtifact,
) -> Result<CheckedProgramEntryTerminalReceipt, ProgramEntryTerminalReceiptError> {
    let module = artifact.semantic_module();
    let entry = declaration
        .resolve(module)
        .map_err(ProgramEntryTerminalReceiptError::from)?;
    // Program entries must return Unit except for `UefiPhysicalImage`, whose
    // entry contract intentionally returns a structural image descriptor.
    let is_uefi_physical_entry = matches!(entry.result, TerminalMachineResult::Structural(_))
        && module
            .interfaces
            .program_entry_contracts
            .iter()
            .any(|contract| {
                contract.entry == entry.id
                    && module
                        .service_schema(contract.schema_declaration, contract.schema_application)
                        .is_ok_and(|schema| {
                            schema.surface.identity_text(schema.surface.trait_name)
                                == "targets::uefi_x86_64::UefiPhysicalImage"
                        })
            });
    if entry.result != TerminalMachineResult::Unit && !is_uefi_physical_entry {
        return Err(ProgramEntryTerminalReceiptError::NonUnitEntry);
    }
    let source_declaration = entry
        .declaration
        .as_ref()
        .ok_or(ProgramEntryTerminalReceiptError::MissingEntryDeclaration)?;
    Ok(CheckedProgramEntryTerminalReceipt::new(
        source_signature_identity,
        declaration.source_machine_name().to_owned(),
        source_declaration.machine.clone(),
        artifact.manifest().semantic(),
        entry.id,
    ))
}
