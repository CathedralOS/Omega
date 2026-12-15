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
    let control = terminal_runtime::retained_vm_control(program.artifact)
        .map_err(|error| RunError::ReferenceOutput(std::io::Error::other(error.to_string())))?;
    std::fs::write(directory.join("psi.vm"), control).map_err(RunError::ReferenceOutput)?;
    std::fs::write(directory.join("program.oterm"), program.artifact.to_bytes())
        .map_err(RunError::ReferenceOutput)?;
    Ok(())
}
