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
    let Some(supply) = supply else {
        if program.has_provider(&boundary) {
            return Err(TerminalInterpretError::ProviderInstallationMissing(
                boundary,
            ));
        }
        return Ok(None);
    };
    match supply {
        AdmittedBoundarySupply::CheckedProvider(callee) => Ok(Some(callee)),
        AdmittedBoundarySupply::ExternalCompletion => Ok(None),
        AdmittedBoundarySupply::ComponentProvider { .. }
        | AdmittedBoundarySupply::DeferredComponent
        | AdmittedBoundarySupply::HostImport => Err(crate::boundary::errors::malformed()),
    }
}
