/*
Shared fixture construction for owner-local package-source tests.

`temp_root_at` pairs the system clock with a monotonic atomic counter so
parallel fixtures never share a directory, and avoids `canonicalize()` on
Windows because Git for Windows does not consistently accept the verbatim
`\\?\` prefix through configuration variables and `-C`. `remove_fixture` tears
down the source tree first and then makes the published read-only storage base
writable before removal.
*/

use crate::source_acquisition::PrimaryGitChoices;
use crate::source_acquisition::SourceResolver;
use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::git::cache::identity::git_cache_identity;
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::test_system_git_executor;
use crate::source_acquisition::git::request::GitSourceRequest;
use crate::source_acquisition::git::resolution::resolve_git_source;
use crate::source_acquisition::limits::LocalSourceLimits;
use crate::source_acquisition::local::resolution_observations::ResolvedLocalSnapshot;
use crate::source_acquisition::local::resolve_local_source_snapshot;
use crate::source_acquisition::observations::resolved::ResolvedGitSource;
use crate::source_acquisition::snapshot::permissions::make_tree_owner_writable;
use crate::source_acquisition::tree::filesystem::open_absolute_directory_nofollow;
use std::ffi::OsStr;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

pub(crate) fn temp_root(name: &str) -> PathBuf {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock")
        .as_nanos();
    temp_root_at(name, stamp)
}

fn temp_root_at(name: &str, stamp: u128) -> PathBuf {
    static NEXT_ROOT: AtomicU64 = AtomicU64::new(0);
    let ordinal = NEXT_ROOT.fetch_add(1, Ordering::Relaxed);
    #[cfg(not(windows))]
    let temporary_directory = std::env::temp_dir()
        .canonicalize()
        .expect("canonicalize test temporary directory");
    #[cfg(windows)]
    let temporary_directory = std::env::temp_dir();
    temporary_directory.join(format!(
        "omega-package-source-{name}-{}-{stamp}-{ordinal}",
        std::process::id()
    ))
}

/// Create a fixture directory, and any missing parents, private to the test's
/// user. Cache custody refuses a group- or world-writable cache entry or
/// ancestor, so a fixture that holds a cache must not take its mode from the
/// host's umask: under umask 002 an ordinary `create_dir_all` would make the
/// test fail on its fixture instead of the check it means to exercise.
pub(crate) fn create_private_dir_all(path: &Path) -> std::io::Result<()> {
    private_directory_builder(true).create(path)
}

/// Create one private fixture directory whose parent already exists, such as a
/// replacement standing at a path a test displaced.
pub(crate) fn create_private_dir(path: &Path) -> std::io::Result<()> {
    private_directory_builder(false).create(path)
}

fn private_directory_builder(recursive: bool) -> std::fs::DirBuilder {
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(recursive);
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder
}

pub(crate) fn remove_fixture(source_root: &Path, storage_base: &Path) {
    let _ = std::fs::remove_dir_all(source_root);
    make_tree_owner_writable(storage_base);
    let _ = std::fs::remove_dir_all(storage_base);
}

pub(crate) fn resolve_git_source_from_hardened_base(
    request: &GitSourceRequest,
    hardened_base: impl AsRef<Path>,
    limits: LocalSourceLimits,
) -> Result<ResolvedGitSource, SourceResolveError> {
    let primary_git = test_system_git_executor(request.execution_transport())?
        .execution_backend
        .executable()
        .to_path_buf();
    let storage = SourceResolver::for_hardened_base(
        hardened_base,
        PrimaryGitChoices {
            explicit_git: Some(primary_git.as_ref()),
            ..PrimaryGitChoices::default()
        },
    )?;
    resolve_git_source(request, &storage, limits)
}

pub(crate) fn primed_git_cache(stem: &str) -> (PathBuf, PathBuf, GitSourceRequest) {
    let (repository, _) = create_git_source(&format!("{stem}-source"));
    let store = temp_root(&format!("{stem}-cache"));
    let request = local_git_request(&repository, "HEAD");
    resolve_git_source_from_hardened_base(&request, &store, LocalSourceLimits::default())
        .expect("prime cache");
    (repository, store, request)
}

pub(crate) fn resolve_local_source_snapshot_from_hardened_base(
    root: impl AsRef<Path>,
    hardened_base: impl AsRef<Path>,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSnapshot, SourceResolveError> {
    let storage = SourceResolver::for_hardened_base(hardened_base, PrimaryGitChoices::default())?;
    resolve_local_source_snapshot(root, &storage, limits)
}

pub(crate) fn git_storage_lane(hardened_base: &Path) -> PathBuf {
    resolver_storage_root(hardened_base).join("git-sources")
}

#[cfg(unix)]
pub(crate) fn external_local_storage_lane(hardened_base: &Path) -> PathBuf {
    resolver_storage_root(hardened_base).join("external-local-sources")
}

fn resolver_storage_root(hardened_base: &Path) -> PathBuf {
    hardened_base
        .join("CathedralOS")
        .join("Omega")
        .join("source")
        .join("v1")
}

#[cfg(target_os = "macos")]
pub(crate) fn change_macos_acl(path: &Path, arguments: &[&str]) {
    let status = Command::new("/bin/chmod")
        .args(arguments)
        .arg(path)
        .status()
        .expect("run the concrete macOS ACL editor");
    assert!(
        status.success(),
        "macOS ACL edit failed for {}",
        path.display()
    );
}

pub(crate) fn local_git_request(repository: &Path, revision: &str) -> GitSourceRequest {
    GitSourceRequest::for_local_test_repository(repository, Some(revision.to_owned()), None)
        .expect("local Git fixture request")
}
pub(crate) fn run_test_git<I, S>(directory: &Path, arguments: I)
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let output = Command::new("git")
        .current_dir(directory)
        .args(arguments)
        .output()
        .expect("spawn git");
    assert!(
        output.status.success(),
        "git command failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

pub(crate) fn run_test_git_with_input<I, S>(directory: &Path, arguments: I, input: &[u8]) -> String
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let mut command = Command::new("git")
        .current_dir(directory)
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn git");
    let mut stdin = command.stdin.take().expect("capture git stdin");
    let output = std::thread::scope(|scope| {
        let writer = scope.spawn(move || {
            let result = stdin.write_all(input);
            drop(stdin);
            result
        });
        let output = command.wait_with_output().expect("wait for git");
        writer
            .join()
            .expect("git stdin writer panicked")
            .expect("write git input");
        output
    });
    assert!(
        output.status.success(),
        "git command failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout)
        .expect("Git test output is UTF-8")
        .trim()
        .to_owned()
}

pub(crate) fn create_git_source(name: &str) -> (PathBuf, String) {
    create_git_source_with_format(name, None)
}

pub(crate) fn create_git_source_with_format(
    name: &str,
    object_format: Option<&str>,
) -> (PathBuf, String) {
    let root = temp_root(name);
    std::fs::create_dir_all(&root).expect("create git source");
    let mut init_arguments = vec!["init", "--quiet"];
    let object_format_argument = object_format.map(|format| format!("--object-format={format}"));
    if let Some(argument) = object_format_argument.as_deref() {
        init_arguments.push(argument);
    }
    run_test_git(&root, init_arguments);
    run_test_git(&root, ["config", "user.email", "omega@example.invalid"]);
    run_test_git(&root, ["config", "user.name", "Omega Tests"]);
    std::fs::write(root.join("main.omg"), "machine Main::main() {}\n").expect("write source");
    run_test_git(&root, ["add", "main.omg"]);
    run_test_git(&root, ["commit", "--quiet", "-m", "initial"]);
    let output = Command::new("git")
        .current_dir(&root)
        .args(["rev-parse", "HEAD"])
        .output()
        .expect("read head");
    assert!(output.status.success());
    let commit = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    (root, commit)
}

pub(crate) fn git_cache_entry_root(store: &Path, request: &GitSourceRequest) -> PathBuf {
    git_storage_lane(store).join(git_cache_entry_name(request))
}

fn git_cache_entry_name(request: &GitSourceRequest) -> String {
    format!(
        "git-{}",
        git_cache_identity(
            request.locator_identity(),
            request.requested_revision(),
            request.execution_transport(),
        )
    )
}

pub(crate) fn open_verified_git_repository(
    store: &Path,
    request: &GitSourceRequest,
) -> VerifiedGitRepository {
    let canonical_store = git_storage_lane(store)
        .canonicalize()
        .expect("canonicalize Git cache");
    let store_directory =
        open_absolute_directory_nofollow(&canonical_store).expect("retain Git cache parent");
    let entry_root = canonical_store.join(git_cache_entry_name(request));
    let entry_name = entry_root.file_name().expect("Git cache entry has a name");
    VerifiedGitRepository::open(
        &store_directory,
        entry_name,
        &entry_root,
        request.locator_identity(),
        request.requested_revision(),
        request.execution_transport(),
        LocalSourceLimits::default(),
    )
    .expect("retain verified Git repository")
}

#[cfg(unix)]
pub(crate) fn first_regular_descendant(root: &Path) -> PathBuf {
    let mut pending = vec![root.to_path_buf()];
    while let Some(directory) = pending.pop() {
        for entry in std::fs::read_dir(&directory).expect("read test directory") {
            let path = entry.expect("read test entry").path();
            let metadata = std::fs::symlink_metadata(&path).expect("classify test entry");
            if metadata.is_file() {
                return path;
            }
            if metadata.is_dir() {
                pending.push(path);
            }
        }
    }
    panic!(
        "test tree contains no regular file beneath {}",
        root.display()
    );
}

#[cfg(unix)]
pub(crate) fn shell_command(script: &str) -> bounded_process::BoundedProcessPrepared {
    use crate::source_acquisition::git::execution::{
        ResolverExecutionBackend, ResolverExecutionPhase,
    };

    let temporary_root = std::env::temp_dir()
        .canonicalize()
        .expect("canonicalize test temporary directory");
    let shell = Path::new("/bin/sh")
        .canonicalize()
        .expect("canonicalize test shell");
    let backend = ResolverExecutionBackend::open(&shell, &[] as &[PathBuf])
        .expect("open test resolver backend");
    let mut command = backend
        .prepare(ResolverExecutionPhase::Fetch, temporary_root.as_path())
        .expect("prepare bounded test shell");
    command.args(["-c", script]);
    command
}
