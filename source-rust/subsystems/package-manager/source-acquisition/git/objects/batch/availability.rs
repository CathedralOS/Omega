// Exact-object availability probing via `git cat-file --batch-check`.

mod protocol;
#[cfg(test)]
mod tests;

use super::PendingGitBatchRequest;
use crate::source_acquisition::error::{SourceResolveError, cache_invalid};
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::execution::ResolverExecutionPhase;
use crate::source_acquisition::git::git_command::reconciliation::reconcile_git_cache_operation_result;
use crate::source_acquisition::git::git_command::{GitCommandCapture, run_git_output};
use crate::source_acquisition::git::objects::identity::{git_object_algorithm, git_object_invalid};
use crate::source_acquisition::tree::filesystem::IoResultAt;
use bounded_process::BoundedProcessInput;
use std::fs::File;
use std::io::{Seek, SeekFrom, Write};

const OPERATION: &str = "cat-file --batch-check";
// 64-hex SHA-256 OID + space + `"commit"` (6 bytes) + space + 20 digits (`u64::MAX`) + `\n`.
const MAXIMUM_RESPONSE_BYTES: usize = 64 + 1 + 6 + 1 + 20 + 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::source_acquisition::git) enum ExactGitObjectKind {
    Commit,
    Tree,
    Blob,
    Tag,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::source_acquisition::git) enum ExactGitObjectAvailability {
    Present { kind: ExactGitObjectKind, size: u64 },
    Missing,
}

// Object absence is only accepted from a clean, zero-exit `<oid> missing\n`
// response, never inferred from a failed command; object presence still
// requires full cryptographic authentication before any bytes are consumed.
pub(in crate::source_acquisition::git) fn probe_exact_git_object(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    oid: &str,
) -> Result<ExactGitObjectAvailability, SourceResolveError> {
    validate_requested_oid(oid)?;
    executor.verify_budget()?;
    repository.verify_identity()?;
    let cache_root = repository.entry_root.parent().ok_or_else(|| {
        cache_invalid(
            &repository.entry_root,
            "Git cache entry has no retained parent",
        )
    })?;
    // :BatchRequestInCacheParent
    let mut request = PendingGitBatchRequest::create(&repository.cache_parent, cache_root)?;
    let operation = (|| {
        let mut bytes = [0; 65];
        bytes[..oid.len()].copy_from_slice(oid.as_bytes());
        bytes[oid.len()] = b'\n';
        request
            .file_mut()
            .write_all(&bytes[..=oid.len()])
            .at(&request.display_path)?;
        request
            .file_mut()
            .seek(SeekFrom::Start(0))
            .at(&request.display_path)?;
        request.verify_current()?;
        let stdin = request.file().try_clone().at(&request.display_path)?;
        execute(executor, repository, oid, stdin)
    })();
    let namespace = repository
        .verify_identity()
        .and_then(|_| request.verify_current());
    let cleanup = request.remove();
    reconcile_git_cache_operation_result(operation, namespace, Some(cleanup))
}

fn validate_requested_oid(oid: &str) -> Result<(), SourceResolveError> {
    git_object_algorithm(oid)?;
    if oid.bytes().any(|byte| byte.is_ascii_uppercase()) {
        return Err(git_object_invalid(
            oid,
            "exact availability probe requires a canonical full object ID",
        ));
    }
    Ok(())
}

fn execute(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    oid: &str,
    request: File,
) -> Result<ExactGitObjectAvailability, SourceResolveError> {
    let output = run_git_output(
        executor,
        repository.path(),
        ResolverExecutionPhase::RepositoryInspection,
        ["cat-file", "--batch-check"],
        GitCommandCapture {
            operation: OPERATION,
            input: BoundedProcessInput::File(request),
            stdout_limit: MAXIMUM_RESPONSE_BYTES,
        },
    )?;
    let availability = protocol::response(
        oid,
        output.status.success(),
        output.status.code(),
        &output.stdout,
        &output.stderr,
    )?;
    executor.verify_budget()?;
    Ok(availability)
}
