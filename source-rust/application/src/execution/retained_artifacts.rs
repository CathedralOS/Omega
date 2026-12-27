// Writes the `--keep` artifact bundle (`psi.identity`, optional `psi.receiver`, `psi.vm`, and `program.oterm`) for offline inspection.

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
    // Keep the two identities that bind runtime provisions to the publication
    // in a fixed 66-byte layout (2-byte LE vocabulary marker + 32-byte semantic
    // fingerprint + 32-byte manifest identity); consumers must still re-derive
    // both from `program.oterm`.
    let semantic_identity = program.artifact.view().identity();
    let mut identity_bytes = [0u8; 66];
    identity_bytes[..2].copy_from_slice(&semantic_identity.vocabulary_marker.get().to_le_bytes());
    identity_bytes[2..34].copy_from_slice(semantic_identity.program_fingerprint.as_bytes());
    identity_bytes[34..].copy_from_slice(program.artifact.manifest().identity().as_bytes());
    std::fs::write(directory.join("psi.identity"), identity_bytes)
        .map_err(RunError::ReferenceOutput)?;
    // A saved launch can use a separately reviewed receiver installation.
    // Record the consumed pin with this exact image for offline comparison.
    // Nothing in the compiler accepts this record as installation authority.
    if let Some(receiver_lock) = product.receiver_lock {
        let mut receiver_bytes = [0u8; 98];
        receiver_bytes[..66].copy_from_slice(&identity_bytes);
        receiver_bytes[66..].copy_from_slice(&receiver_lock);
        std::fs::write(directory.join("psi.receiver"), receiver_bytes)
            .map_err(RunError::ReferenceOutput)?;
    }
    std::fs::write(directory.join("psi.vm"), control).map_err(RunError::ReferenceOutput)?;
    std::fs::write(directory.join("program.oterm"), program.artifact.to_bytes())
        .map_err(RunError::ReferenceOutput)?;
    Ok(())
}
