// We resolve whether a boundary completion dispatches to a checked local
// provider machine or returns control to an external completion handler.

use crate::boundary::errors::TerminalInterpretError;
use crate::embedding::program::AdmittedTerminalProgram;
use semantic_vocabulary::{BoundaryMachineId, MachineId};

pub(crate) fn completion_callee(
    program: &AdmittedTerminalProgram<'_>,
    supply: Option<crate::boundary::effects::AdmittedBoundarySupply>,
    boundary: BoundaryMachineId,
) -> Result<Option<MachineId>, TerminalInterpretError> {
    use crate::boundary::effects::AdmittedBoundarySupply;
    match supply {
        Some(AdmittedBoundarySupply::CheckedProvider(callee)) => Ok(Some(callee)),
        Some(AdmittedBoundarySupply::ExternalCompletion) => Ok(None),
        None if program.has_provider(&boundary) => Err(
            TerminalInterpretError::ProviderInstallationMissing(boundary),
        ),
        None => Ok(None),
        Some(_) => Err(crate::boundary::errors::malformed()),
    }
}
