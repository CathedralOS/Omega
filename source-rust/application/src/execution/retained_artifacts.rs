//! Save the interpreted artifact for `omega run --keep`.

use super::RunError;
use super::compilation::RunProduct;
use std::path::Path;

pub(super) fn retain(product: &RunProduct, directory: &Path) -> Result<(), RunError> {
    let program = product.artifact().ok_or_else(|| {
        RunError::ReferenceOutput(std::io::Error::other(
            "run lost its produced Psi program before artifact retention",
        ))
    })?;
    // Re-project the exact admitted image, including dormant machines.
    // This is static evidence for the independent reader. The running
    // interpreter already validated each translation before using it.
    let retained = terminal_interpreter::TerminalProgram::borrow_admitted(program.artifact.view())
        .map_err(|_| {
            RunError::ReferenceOutput(std::io::Error::other(
                "cannot retain VM control for an unadmitted image",
            ))
        })?;
    let control = retained.synchronization_vm().map_err(|_| {
        RunError::ReferenceOutput(std::io::Error::other(
            "cannot retain an inconsistent Psi VM translation",
        ))
    })?;
    std::fs::write(directory.join("psi.vm"), control).map_err(RunError::ReferenceOutput)?;
    std::fs::write(directory.join("program.oterm"), program.artifact.to_bytes())
        .map_err(RunError::ReferenceOutput)?;
    Ok(())
}
