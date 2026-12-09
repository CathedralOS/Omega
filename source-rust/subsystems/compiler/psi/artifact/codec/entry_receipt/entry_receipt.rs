// A receipt joins an exact source declaration to one canonical artifact.
// It belongs to the artifact boundary, independently of which checker produced it.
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
