// Bounded `git cat-file --batch` execution and request-file lifecycle
// orchestration.
//
// `read_git_blobs_batch` first calls `git_batch_plan` to compute the exact
// expected stdout byte ceiling (`response::git_batch_output_limit`) and the
// newline-delimited list of blob OIDs. When every entry is a directory tree,
// `git_batch_plan` returns `None` and no child process is launched. Otherwise
// we stage the OID list in a private `PendingGitBatchRequest` file (`request`),
// verify both repository and request-file identities before and after running
// `git cat-file --batch`, parse the response into zero-copy `GitBlobBytes`
// slices (`response::assign_git_batch_output`), and remove the request file
// before reconciling errors.

// Why we stage batch request files in `cache_parent` instead of the entry:
//
// :BatchRequestInCacheParent
// A verified cache entry directory is reopened under immutable custody, and on
// Windows a read-only directory handle cannot create children. We therefore
// allocate `PendingGitBatchRequest` in the retained mutable `cache_parent` lane
// beside the entry, re-verifying both handles before and after execution.

mod availability;
mod request;
mod response;

pub(in crate::source_acquisition::git) use availability::{
    ExactGitObjectAvailability, ExactGitObjectKind, probe_exact_git_object,
};
pub(crate) use request::PendingGitBatchRequest;
#[cfg(test)]
use request::TemporaryFileGuard;
pub(crate) use response::{assign_git_batch_output, git_batch_output_limit};

use std::fs::File;
#[cfg(test)]
use std::fs::OpenOptions;
use std::io::{Seek, SeekFrom, Write};
use std::path::Path;
#[cfg(test)]
use std::sync::atomic::Ordering;

use crate::source_acquisition::git::execution::ResolverExecutionPhase;

use crate::source_acquisition::error::{SourceResolveError, cache_invalid};
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::git_command::reconciliation::reconcile_git_cache_operation_result;
use crate::source_acquisition::git::git_command::{GitCommandCapture, run_git_output};
use crate::source_acquisition::git::objects::GitTreeEntry;
use crate::source_acquisition::limits::LocalSourceLimits;
#[cfg(test)]
use crate::source_acquisition::limits::STAGING_SEQUENCE;
use crate::source_acquisition::tree::filesystem::IoResultAt;
use bounded_process::BoundedProcessInput;

pub(in crate::source_acquisition::git::objects) fn read_git_blobs_batch(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    entries: &mut [GitTreeEntry],
    limits: LocalSourceLimits,
) -> Result<(), SourceResolveError> {
    let Some((stdout_limit, request_bytes)) = git_batch_plan(executor, entries, limits)? else {
        return Ok(());
    };
    repository.verify_identity()?;
    let cache_root = repository.entry_root.parent().ok_or_else(|| {
        cache_invalid(
            &repository.entry_root,
            "Git cache entry has no retained parent",
        )
    })?;
    let mut request = PendingGitBatchRequest::create(&repository.cache_parent, cache_root)?;
    let operation_result = (|| {
        let request_path = request.display_path.clone();
        write_git_batch_request(request.file_mut(), &request_path, &request_bytes)?;
        request.verify_current()?;
        let stdin = request.file().try_clone().at(&request.display_path)?;
        execute_git_blob_batch(executor, repository.path(), stdin, entries, stdout_limit)
    })();
    let namespace_result = repository
        .verify_identity()
        .and_then(|_| request.verify_current());
    let cleanup_result = request.remove();
    reconcile_git_cache_operation_result(operation_result, namespace_result, Some(cleanup_result))
}

#[cfg(test)]
pub(crate) fn read_git_blobs_batch_from_path(
    executor: &GitExecutor,
    repository: &Path,
    entries: &mut [GitTreeEntry],
    limits: LocalSourceLimits,
) -> Result<(), SourceResolveError> {
    let Some((stdout_limit, request_bytes)) = git_batch_plan(executor, entries, limits)? else {
        return Ok(());
    };
    let sequence = STAGING_SEQUENCE.fetch_add(1, Ordering::Relaxed);
    let request_path = repository
        .parent()
        .expect("validated bare repository has an entry root")
        .join(format!(
            ".omega-cat-file-batch.{}.{}",
            std::process::id(),
            sequence
        ));
    let request_guard = TemporaryFileGuard {
        path: request_path.clone(),
    };
    let mut request = OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .open(&request_path)
        .at(&request_path)?;
    write_git_batch_request(&mut request, &request_path, &request_bytes)?;

    let result = execute_git_blob_batch(executor, repository, request, entries, stdout_limit);
    drop(request_guard);
    result
}

fn git_batch_plan(
    executor: &GitExecutor,
    entries: &[GitTreeEntry],
    limits: LocalSourceLimits,
) -> Result<Option<(usize, Vec<u8>)>, SourceResolveError> {
    executor.verify_budget()?;
    let stdout_limit = git_batch_output_limit(entries, limits)?;
    let request_bytes = git_batch_request_bytes(entries);
    Ok((!request_bytes.is_empty()).then_some((stdout_limit, request_bytes)))
}

fn write_git_batch_request(
    request: &mut File,
    request_path: &Path,
    bytes: &[u8],
) -> Result<(), SourceResolveError> {
    request.write_all(bytes).at(request_path)?;
    request
        .seek(SeekFrom::Start(0))
        .map(|_| ())
        .at(request_path)
}

fn execute_git_blob_batch(
    executor: &GitExecutor,
    repository: &Path,
    request: File,
    entries: &mut [GitTreeEntry],
    stdout_limit: usize,
) -> Result<(), SourceResolveError> {
    let output = run_git_output(
        executor,
        repository,
        ResolverExecutionPhase::RepositoryInspection,
        ["cat-file", "--batch"],
        GitCommandCapture {
            operation: "cat-file --batch",
            input: BoundedProcessInput::File(request),
            stdout_limit,
        },
    )?;
    if !output.status.success() {
        return Err(SourceResolveError::Git {
            operation: "cat-file --batch".to_owned(),
            status: output.status.code(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        });
    }
    assign_git_batch_output(entries, output.stdout)?;
    executor.verify_budget()
}

fn git_batch_request_bytes(entries: &[GitTreeEntry]) -> Vec<u8> {
    let capacity: usize = entries
        .iter()
        .filter(|entry| entry.kind.carries_blob())
        .map(|entry| entry.oid.len() + 1)
        .sum();
    let mut bytes = Vec::with_capacity(capacity);
    for entry in entries.iter().filter(|entry| entry.kind.carries_blob()) {
        bytes.extend_from_slice(entry.oid.as_bytes());
        bytes.push(b'\n');
    }
    bytes
}
