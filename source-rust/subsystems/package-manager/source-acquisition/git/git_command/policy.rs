// Sealed Git command environment and `-c` configuration policy.
//
// `sealed_git_command` prepares a child command in an existing absolute working
// directory with a scrubbed locale, disabled terminal prompts, disabled system
// attributes and LFS smudge filters, disabled hooks (`core.hooksPath` pointed
// at the platform null device), explicit protocol allowlists (`https:ssh` or
// test `file`), disabled HTTP redirects and background maintenance/GC, and
// `fetch.fsckObjects=true` / `transfer.fsckObjects=true`. On Windows, we pass
// `-c core.longpaths=true` on every invocation because Git for Windows disables
// Win32 long-path handling by default and source custody uses deep, digest-
// bearing cache paths.

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::execution::ResolverExecutionPhase;
use crate::source_acquisition::git::request::GitExecutionTransport;
use crate::source_acquisition::tree::filesystem::IoResultAt;
use bounded_process::BoundedProcessPrepared;
use std::path::Path;

pub(crate) fn sealed_git_command(
    executor: &GitExecutor,
    working_directory: &Path,
    phase: ResolverExecutionPhase,
) -> Result<BoundedProcessPrepared, SourceResolveError> {
    if !working_directory.is_absolute() {
        return Err(SourceResolveError::Git {
            operation: "command configuration".to_owned(),
            status: None,
            stderr: format!(
                "working directory `{}` is not absolute",
                working_directory.display()
            ),
        });
    }
    let metadata = std::fs::metadata(working_directory).at(working_directory)?;
    if !metadata.is_dir() {
        return Err(SourceResolveError::NotDirectory {
            path: working_directory.to_path_buf(),
        });
    }

    let mut command = executor
        .execution_backend
        .prepare(phase, working_directory)
        .map_err(|error| SourceResolveError::GitExecutionBoundaryInvalid {
            message: error.to_string(),
        })?;
    command
        .env("LANG", "C")
        .env("LC_ALL", "C")
        .env(
            "GIT_ALLOW_PROTOCOL",
            executor.execution_transport.allowed_protocol(),
        )
        .env("GIT_ATTR_NOSYSTEM", "1")
        .env("GIT_LFS_SKIP_SMUDGE", "1")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_PROTOCOL_FROM_USER", "0")
        .env("GIT_TERMINAL_PROMPT", "0")
        .arg("--no-replace-objects")
        .args(windows_long_path_configuration())
        .arg("-c")
        .arg(format!("core.hooksPath={}", null_device()))
        .args(["-c", "protocol.allow=never"])
        .arg("-c")
        .arg(format!("protocol.file.allow={}", {
            #[cfg(any(test, feature = "test-fixtures"))]
            {
                executor
                    .execution_transport
                    .permits(GitExecutionTransport::File)
            }
            #[cfg(not(any(test, feature = "test-fixtures")))]
            {
                "never"
            }
        }))
        .args(["-c", "protocol.http.allow=never"])
        .arg("-c")
        .arg(format!(
            "protocol.https.allow={}",
            executor
                .execution_transport
                .permits(GitExecutionTransport::Https)
        ))
        .arg("-c")
        .arg(format!(
            "protocol.ssh.allow={}",
            executor
                .execution_transport
                .permits(GitExecutionTransport::Ssh)
        ))
        .args([
            "-c",
            "protocol.git.allow=never",
            "-c",
            "protocol.ext.allow=never",
            "-c",
            "http.followRedirects=false",
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.autocrlf=false",
            "-c",
            "gc.auto=0",
            "-c",
            "maintenance.auto=false",
            "-c",
            "fetch.fsckObjects=true",
            "-c",
            "transfer.fsckObjects=true",
            "-c",
            "fetch.recurseSubmodules=false",
            "-c",
            "submodule.recurse=false",
            "-c",
            "filter.lfs.smudge=",
            "-c",
            "filter.lfs.required=false",
        ]);
    Ok(command)
}

#[cfg(windows)]
fn windows_long_path_configuration() -> [&'static str; 2] {
    ["-c", "core.longpaths=true"]
}

#[cfg(not(windows))]
fn windows_long_path_configuration() -> [&'static str; 0] {
    []
}

#[cfg(unix)]
pub(crate) fn null_device() -> &'static str {
    "/dev/null"
}

#[cfg(windows)]
pub(crate) fn null_device() -> &'static str {
    "NUL"
}
