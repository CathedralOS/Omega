//! Manage the `.agents/worktree/worker-N` checkout pool (`cargo xtask worktree`).
//!
//! Why a fixed-path `worker-1`, `worker-2`, ... pool instead of task-named directories:
//! Cargo embeds absolute source paths inside `target/debug/.fingerprint/*` and `*.d`
//! dependency files. Moving or renaming a worktree directory invalidates those path
//! fingerprints and forces a full workspace rebuild, whereas keeping a fixed slot path
//! (`.agents/worktree/worker-1`) and resetting `HEAD` in place (`git checkout --detach
//! origin/main && git clean -fd`) preserves 100% of Cargo's incremental cache.
//!
//! Each slot's current `<lane>-<topic>` label is stored in its Git administration
//! directory, so moving a checkout preserves ownership and keeps its files clean.
//!
//! Subcommands:
//! - `mbx xtask worktree status` — list pool slots, their active topic, state, and cache.
//! - `mbx xtask worktree acquire [<lane>-<topic>]` — reuse or create a `worker-N`
//!   slot, reset it to `origin/main` in place, and print its path.
//!   In a cloud session the slot starts at the commit its restored build was published
//!   for instead; see [`acquire_base`].
//! - `cargo xtask worktree release [worker-N]` — reset a finished slot to `origin/main`
//!   and clear its topic while keeping its warm `target/` cache.
//! - `cargo xtask worktree begin` — begin the next outcome's audit interval in the
//!   current warm slot, without changing its source, cache or pool lease.
//! - `mbx xtask worktree clean` — reset idle `worker-N` slots and prune
//!   registrations whose checkout directory is gone. The other
//!   subcommands skip prunable registrations with a notice. Locked archives keep
//!   their registration and ownership even when their checkout is offline.
//! - `cargo xtask worktree prune [--keep-warm <N>] [--dry-run] [--keep <name>]...`
//!   — remove excess unassigned, clean `worker-N` pool slots beyond the warm pool
//!   cap (default 8), refusing to touch any assigned, current, locked, dirty,
//!   unsaved, or open-PR worktree.
//!
//! Several sessions share this pool, and a reset (`checkout --detach origin/main` plus
//! `clean -fd`) or a removal destroys whatever a worktree holds. So nothing is reset,
//! moved or removed unless [`reset_refusal`] finds it safe: not locked, no tracked or
//! untracked changes, and no commit that exists only in that worktree. A slot with a
//! topic belongs to the session that acquired it until `release` clears the topic, so
//! `acquire`, `clean`, and `prune` never take an assigned checkout. A pool slot's own
//! topic can resume it explicitly.
//! Those commands hold [`PoolLock`] only while scanning slot metadata and
//! reserving a `worker-N` slot (writing its topic and taking its per-slot
//! [`SlotLock`]). All slow Git I/O runs outside [`PoolLock`] under [`SlotLock`],
//! so concurrent sessions never serialize on checkout/clean/prune I/O and can
//! never double-assign a slot.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{self, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use serde_json::Value;

use crate::repo_root;

#[derive(Debug, Clone)]
struct WorktreeInfo {
    path: PathBuf,
    git_dir: PathBuf,
    name: String,
    slot_index: usize,
    topic: Option<String>,
    head: String,
    locked: bool,
    at_main: bool,
    open_pr: bool,
    has_warm_target: bool,
}

impl WorktreeInfo {
    fn is_unassigned(&self) -> bool {
        self.topic.is_none()
    }
}

fn worker_slot_index(name: &str) -> Option<usize> {
    let slot_suffix = name.strip_prefix("worker-")?;
    let slot_index: usize = slot_suffix.parse().ok()?;
    (slot_index >= 1 && slot_suffix == slot_index.to_string()).then_some(slot_index)
}

fn strip_verbatim_prefix(path: &Path) -> PathBuf {
    let text = path.to_string_lossy();
    match text.strip_prefix(r"\\?\") {
        Some(stripped) => PathBuf::from(stripped),
        None => path.to_path_buf(),
    }
}

fn same_directory_path(left: &Path, right: &Path) -> bool {
    let left = strip_verbatim_prefix(left);
    let right = strip_verbatim_prefix(right);
    #[cfg(windows)]
    {
        let left_components: Vec<String> = left
            .components()
            .map(|component| component.as_os_str().to_string_lossy().to_ascii_lowercase())
            .collect();
        let right_components: Vec<String> = right
            .components()
            .map(|component| component.as_os_str().to_string_lossy().to_ascii_lowercase())
            .collect();
        if left_components == right_components {
            return true;
        }
    }
    #[cfg(not(windows))]
    {
        if left == right {
            return true;
        }
    }
    match (fs::canonicalize(&left), fs::canonicalize(&right)) {
        (Ok(left_canon), Ok(right_canon)) => left_canon == right_canon,
        _ => false,
    }
}

fn primary_root(current_root: &Path) -> PathBuf {
    if let Ok(canon) = crate::repository::common_git_dir(current_root) {
        let clean_path = strip_verbatim_prefix(&canon);
        if clean_path.file_name().and_then(|n| n.to_str()) == Some(".git")
            && let Some(parent) = clean_path.parent()
        {
            return parent.to_path_buf();
        }
    }
    current_root.to_path_buf()
}

fn worktree_git_dir(worktree_path: &Path) -> Result<PathBuf, String> {
    let out = Command::new("git")
        .args(["rev-parse", "--absolute-git-dir"])
        .current_dir(worktree_path)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| {
            format!(
                "cannot locate Git directory for {}: {error}",
                worktree_path.display()
            )
        })?;
    if !out.status.success() {
        return Err(format!(
            "cannot locate Git directory for {}: {}",
            worktree_path.display(),
            String::from_utf8_lossy(&out.stderr).trim(),
        ));
    }
    let directory = String::from_utf8(out.stdout).map_err(|error| {
        format!(
            "Git directory for {} is not UTF-8: {error}",
            worktree_path.display()
        )
    })?;
    let directory = PathBuf::from(directory.trim());
    if !directory.is_absolute() {
        return Err(format!(
            "Git returned a non-absolute directory for {}",
            worktree_path.display()
        ));
    }
    Ok(directory)
}

fn read_topic(git_dir: &Path) -> Result<Option<String>, String> {
    let path = git_dir.join("topic");
    let raw = match fs::read_to_string(&path) {
        Ok(raw) => raw,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => {
            return Err(format!(
                "cannot read worktree topic {}: {error}",
                path.display()
            ));
        }
    };
    let trimmed = raw.trim();
    Ok((!trimmed.is_empty()).then(|| trimmed.to_owned()))
}

fn write_topic(git_dir: &Path, topic: Option<&str>) -> Result<(), String> {
    let path = git_dir.join("topic");
    let result = match topic {
        Some(topic) if !topic.is_empty() => fs::write(&path, format!("{topic}\n")),
        _ => match fs::remove_file(&path) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
            result => result,
        },
    };
    result.map_err(|error| format!("cannot update worktree topic {}: {error}", path.display()))
}

/// OS-backed exclusive file lock that stays in place on disk so every process
/// locks the same inode/handle and the kernel releases ownership immediately on
/// drop or process exit — eliminating stale-lock breaking and double-assignment.
struct FileLock {
    file: File,
}

impl Drop for FileLock {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

/// Serializes slot reservation inside the worktree pool across sessions.
///
/// Held only while scanning `.git/worktrees/` metadata, picking an idle or new
/// `worker-N` slot, acquiring its per-slot lock, and recording its topic. All
/// slow Git I/O (`fetch`, `worktree add`, `checkout`, `clean`, `status`, and
/// `prune` deletions) runs outside this lock under a per-slot lock.
struct PoolLock(#[allow(dead_code)] FileLock);

/// Serializes operations on a single `worker-N` slot outside [`PoolLock`].
struct SlotLock(#[allow(dead_code)] FileLock);

const POOL_LOCK_WAIT: Duration = Duration::from_secs(120);
const SLOT_LOCK_WAIT: Duration = Duration::from_secs(180);
const LOCK_POLL_INTERVAL: Duration = Duration::from_millis(10);

fn open_lock_file(path: &Path) -> Result<File, String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|error| {
            format!("cannot create lock directory {}: {error}", parent.display())
        })?;
    }
    OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)
        .map_err(|error| format!("cannot open worktree lock {}: {error}", path.display()))
}

fn write_lock_pid(file: &mut File) {
    let _ = file.set_len(0);
    let _ = file.seek(SeekFrom::Start(0));
    let _ = writeln!(file, "{}", std::process::id());
    let _ = file.flush();
}

fn try_lock_file(path: &Path) -> Result<Option<FileLock>, String> {
    let mut file = open_lock_file(path)?;
    match file.try_lock() {
        Ok(()) => {
            write_lock_pid(&mut file);
            Ok(Some(FileLock { file }))
        }
        Err(TryLockError::WouldBlock) => Ok(None),
        Err(TryLockError::Error(error)) => Err(format!("cannot lock {}: {error}", path.display())),
    }
}

fn lock_file_at(path: &Path, wait: Duration, busy_message: &str) -> Result<FileLock, String> {
    let deadline = Instant::now() + wait;
    let mut file = open_lock_file(path)?;
    loop {
        match file.try_lock() {
            Ok(()) => {
                write_lock_pid(&mut file);
                return Ok(FileLock { file });
            }
            Err(TryLockError::WouldBlock) => {
                if Instant::now() >= deadline {
                    return Err(format!("{busy_message} {}", path.display()));
                }
                std::thread::sleep(LOCK_POLL_INTERVAL);
            }
            Err(TryLockError::Error(error)) => {
                return Err(format!("cannot lock {}: {error}", path.display()));
            }
        }
    }
}

fn lock_pool_in(common_git_dir: &Path) -> Result<PoolLock, String> {
    lock_pool_at(&common_git_dir.join("worktree-pool.lock"), POOL_LOCK_WAIT)
}

fn lock_pool_at(path: &Path, wait: Duration) -> Result<PoolLock, String> {
    lock_file_at(path, wait, "another session holds the worktree pool lock").map(PoolLock)
}

fn slot_lock_path(common_git_dir: &Path, slot_index: usize) -> PathBuf {
    common_git_dir
        .join("worktree-slot-locks")
        .join(format!("worker-{slot_index}.lock"))
}

fn try_lock_slot(common_git_dir: &Path, slot_index: usize) -> Result<Option<SlotLock>, String> {
    try_lock_file(&slot_lock_path(common_git_dir, slot_index)).map(|lock| lock.map(SlotLock))
}

fn lock_slot(common_git_dir: &Path, slot_index: usize) -> Result<SlotLock, String> {
    lock_file_at(
        &slot_lock_path(common_git_dir, slot_index),
        SLOT_LOCK_WAIT,
        "another session holds the worktree slot lock",
    )
    .map(SlotLock)
}

fn report_error(message: String) -> u8 {
    eprintln!("worktree: {message}");
    1
}

fn rev_parse(root: &Path, rev: &str) -> Option<String> {
    let out = Command::new("git")
        .args(["rev-parse", rev])
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

fn open_pr_commits(root: &Path) -> BTreeSet<String> {
    let mut oids = BTreeSet::new();
    let Ok(out) = Command::new("gh")
        .args(["pr", "list", "--state", "open", "--json", "headRefOid"])
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
    else {
        return oids;
    };
    if !out.status.success() {
        return oids;
    }
    if let Ok(items) = serde_json::from_slice::<Vec<Value>>(&out.stdout) {
        for item in items {
            if let Some(oid) = item["headRefOid"].as_str() {
                oids.insert(oid.to_owned());
            }
        }
    }
    oids
}

/// Tracked or untracked changes. Untracked files count because a reset ends with
/// `git clean -fd`, which deletes them; ignored files such as `target/` survive it.
/// A worktree whose status cannot be read counts as dirty, so it is left alone.
fn is_dirty(worktree_path: &Path) -> bool {
    let Ok(out) = Command::new("git")
        .args([
            "status",
            "--porcelain",
            "--untracked-files=normal",
            "--ignore-submodules=dirty",
        ])
        .current_dir(worktree_path)
        .stdin(Stdio::null())
        .output()
    else {
        return true;
    };
    !out.status.success() || !String::from_utf8_lossy(&out.stdout).trim().is_empty()
}

/// Compute the stable git patch-id of a unified diff piped on stdin.
fn patch_ids_for_diff(main_root: &Path, diff_bytes: &[u8]) -> Option<Vec<String>> {
    use std::io::Write as _;
    let mut child = Command::new("git")
        .args(["patch-id", "--stable"])
        .current_dir(main_root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(diff_bytes);
    }
    let out = child.wait_with_output().ok()?;
    if !out.status.success() {
        return None;
    }
    let ids = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| line.split_whitespace().next())
        .filter(|id| !id.is_empty() && !id.bytes().all(|b| b == b'0'))
        .map(ToOwned::to_owned)
        .collect();
    Some(ids)
}

/// Recognize commits already squash-merged into `origin/main` (whose remote PR
/// branch was deleted on merge, leaving the detached worktree HEAD on a
/// different commit OID than the squash commit on `origin/main`).
fn is_squash_merged_into_main(main_root: &Path, head: &str) -> bool {
    let Ok(mb_out) = Command::new("git")
        .args(["merge-base", "origin/main", head])
        .current_dir(main_root)
        .stdin(Stdio::null())
        .output()
    else {
        return false;
    };
    if !mb_out.status.success() {
        return false;
    }
    let merge_base = String::from_utf8_lossy(&mb_out.stdout).trim().to_owned();
    if merge_base.is_empty() {
        return false;
    }
    if merge_base == head {
        return true;
    }

    // 1. Compare the branch's squashed diff patch-id against commits landed on
    //    `origin/main` since `merge_base` (capped to 250 commits).
    let Ok(branch_diff) = Command::new("git")
        .args(["diff", "--binary", &merge_base, head])
        .current_dir(main_root)
        .stdin(Stdio::null())
        .output()
    else {
        return false;
    };
    // An empty diff supplies no patch to match. An unpublished checkpoint
    // can have exactly the same tree as its parent.
    if !branch_diff.status.success() || branch_diff.stdout.is_empty() {
        return false;
    }
    if let Some(branch_ids) = patch_ids_for_diff(main_root, &branch_diff.stdout)
        && let Some(target_id) = branch_ids.first()
        && let Ok(main_log) = Command::new("git")
            .args([
                "log",
                "-n",
                "250",
                "-p",
                "--binary",
                &format!("{merge_base}..origin/main"),
            ])
            .current_dir(main_root)
            .stdin(Stdio::null())
            .output()
        && main_log.status.success()
        && let Some(main_ids) = patch_ids_for_diff(main_root, &main_log.stdout)
        && main_ids.iter().any(|id| id == target_id)
    {
        return true;
    }

    // 2. Fallback: if every file touched by `merge_base..head` now matches
    //    `origin/main` byte-for-byte, the work is already on `origin/main`.
    let Ok(files_out) = Command::new("git")
        .args(["diff", "--name-only", &merge_base, head])
        .current_dir(main_root)
        .stdin(Stdio::null())
        .output()
    else {
        return false;
    };
    if !files_out.status.success() {
        return false;
    }
    let files: Vec<String> = String::from_utf8_lossy(&files_out.stdout)
        .lines()
        .filter(|l| !l.is_empty())
        .map(ToOwned::to_owned)
        .collect();
    if files.is_empty() {
        return false;
    }
    let mut cmd = Command::new("git");
    cmd.args(["diff", "--quiet", head, "origin/main", "--"])
        .args(&files)
        .current_dir(main_root)
        .stdin(Stdio::null());
    cmd.status().is_ok_and(|s| s.success())
}

/// Whether `head` holds commits that exist only in this worktree: not on
/// `origin/main`, not on any remote branch, and not squash-merged into
/// `origin/main`. Resetting such a worktree would leave those commits
/// unreachable. An unreadable answer counts as unsaved.
fn has_unsaved_commits(main_root: &Path, head: &str) -> bool {
    if head.is_empty() {
        return false;
    }
    let on_main = Command::new("git")
        .args(["merge-base", "--is-ancestor", head, "origin/main"])
        .current_dir(main_root)
        .stdin(Stdio::null())
        .status()
        .is_ok_and(|s| s.success());
    if on_main {
        return false;
    }
    let Ok(out) = Command::new("git")
        .args([
            "for-each-ref",
            "--count=1",
            "--contains",
            head,
            "--format=%(refname)",
            "refs/remotes",
        ])
        .current_dir(main_root)
        .stdin(Stdio::null())
        .output()
    else {
        return true;
    };
    let on_remote = out.status.success() && !String::from_utf8_lossy(&out.stdout).trim().is_empty();
    if on_remote {
        return false;
    }
    !is_squash_merged_into_main(main_root, head)
}

/// Restored checkouts may have fetched only main even though their detached
/// checkpoint was pushed. Retain its actual origin branch locally before the
/// normal reset guard runs; an advertised object ID alone is not a saved ref.
fn fetch_published_head(main_root: &Path, head: &str) -> Result<(), String> {
    let advertised = Command::new("git")
        .args(["ls-remote", "--heads", "origin"])
        .current_dir(main_root)
        .stdin(Stdio::null())
        .output()
        .map_err(|_| "cannot inspect published worktree checkpoints".to_owned())?;
    if !advertised.status.success() {
        return Err("cannot inspect published worktree checkpoints".to_owned());
    }
    let refs = String::from_utf8_lossy(&advertised.stdout);
    for line in refs.lines() {
        let mut fields = line.split_whitespace();
        if fields.next() != Some(head) {
            continue;
        }
        let Some(branch) = fields
            .next()
            .and_then(|name| name.strip_prefix("refs/heads/"))
        else {
            continue;
        };
        let refspec = format!("+refs/heads/{branch}:refs/remotes/origin/{branch}");
        let fetched = crate::repository::with_git_fetch(main_root, |command| {
            command.args(["--no-tags", "origin", &refspec]).output()
        })
        .map_err(|error| format!("cannot retain published worktree branch `{branch}`: {error}"))?;
        return if fetched.status.success() {
            Ok(())
        } else {
            Err(format!(
                "cannot retain published worktree branch `{branch}`"
            ))
        };
    }
    Ok(())
}

/// Why a worktree must not be reset, moved or removed, or `None` when doing so
/// loses nothing.
fn reset_refusal(locked: bool, dirty: bool, unsaved: bool) -> Option<&'static str> {
    if locked {
        Some("it is locked")
    } else if dirty {
        Some("it has uncommitted or untracked changes")
    } else if unsaved {
        Some("its HEAD has commits that are on no remote branch")
    } else {
        None
    }
}

fn refusal_for(main_root: &Path, wt: &WorktreeInfo) -> Option<&'static str> {
    reset_refusal(
        wt.locked,
        is_dirty(&wt.path),
        has_unsaved_commits(main_root, &wt.head),
    )
}

fn reset_slot_to_main(worktree_path: &Path) -> bool {
    reset_slot_to(worktree_path, "origin/main")
}

fn reset_slot_to(worktree_path: &Path, commit: &str) -> bool {
    let checkout_ok = Command::new("git")
        .args(["checkout", "--detach", commit])
        .current_dir(worktree_path)
        .stdin(Stdio::null())
        .status()
        .is_ok_and(|s| s.success());
    if !checkout_ok {
        return false;
    }
    // A recycled baseline may omit tracked fixtures through sparse checkout.
    // Workers need complete source; Git restores it without touching ignored builds.
    let source_complete = Command::new("git")
        .args(["sparse-checkout", "disable"])
        .current_dir(worktree_path)
        .stdin(Stdio::null())
        .status()
        .is_ok_and(|s| s.success());
    if !source_complete {
        eprintln!(
            "worktree: cannot restore all tracked files in `{}`",
            worktree_path.display()
        );
        return false;
    }
    let clean_ok = Command::new("git")
        .args(["clean", "-fd"])
        .current_dir(worktree_path)
        .stdin(Stdio::null())
        .status()
        .is_ok_and(|s| s.success());
    if !clean_ok {
        return false;
    }
    // Remove gitignored host-local package locks and build directories under
    // source trees so a recycled worktree never carries stale omega.lock or
    // pending package-manager proposals across revisions, while keeping /target/.
    for dir in ["samples", "tests", "source"] {
        if worktree_path.join(dir).is_dir() {
            let clean_ignored_ok = Command::new("git")
                .args(["clean", "-fdx", "--", dir])
                .current_dir(worktree_path)
                .stdin(Stdio::null())
                .status()
                .is_ok_and(|s| s.success());
            if !clean_ignored_ok {
                return false;
            }
        }
    }
    if let Err(error) = remove_dangling_target(&worktree_path.join("target")) {
        eprintln!(
            "worktree: cannot recover the cached target for `{}`: {error}",
            worktree_path.display()
        );
        return false;
    }
    true
}

fn remove_dangling_target(target: &Path) -> io::Result<()> {
    // mbx may collect a managed target after its checkout goes idle. Cargo
    // cannot recreate the target directory while the dangling link occupies it.
    let link = match fs::symlink_metadata(target) {
        Ok(entry) if entry.is_symlink() => entry.file_type(),
        Ok(_) => return Ok(()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error),
    };
    match fs::metadata(target) {
        Ok(_) => return Ok(()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::FileTypeExt;
        if link.is_symlink_dir() {
            return fs::remove_dir(target);
        }
    }
    #[cfg(not(windows))]
    let _ = link;
    fs::remove_file(target)
}

/// The commit a restored build was published for, read from the manifest
/// `tools/warm_build.sh restore` leaves at `target/.warm-build.txt`.
fn published_build_commit(manifest: &str) -> Option<&str> {
    let commit = manifest.lines().find_map(|l| l.strip_prefix("commit="))?;
    let commit = commit.trim();
    (commit.len() == 40 && commit.bytes().all(|b| b.is_ascii_hexdigit())).then_some(commit)
}

fn is_ancestor(main_root: &Path, commit: &str, of: &str) -> bool {
    Command::new("git")
        .args(["merge-base", "--is-ancestor", commit, of])
        .current_dir(main_root)
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

fn cloud_session(claude_remote: Option<&str>, codex_environment: Option<&str>) -> bool {
    // A local Codex process also has session markers. Only its managed
    // environment marker opts into preserving a restored cloud build's base.
    claude_remote == Some("true") || codex_environment.is_some_and(|id| !id.is_empty())
}

/// The commit `acquire` starts a slot at, announced on stderr when it is not
/// `origin/main`.
///
/// A cloud session is a fresh container whose only built compiler is the one
/// the SessionStart hook restored, and that build is reused only at the commit
/// it was published for: a few commits later, with a foundation crate changed,
/// the first build takes as long as a cold one (about 11 minutes on 4 CPUs
/// against under a minute). So in a cloud session a slot holding a restored
/// build starts at that build's commit, and the worker rebases onto main only
/// when the task needs something newer; the squash merge integrates the rest.
///
/// The SessionStart hook creates `worker-1` at that commit. Once the slot has
/// moved (released to main, or checked out elsewhere), its `target/` holds a
/// later build and no longer matches the stamp, so it resets to `origin/main`.
/// Everywhere else, and for a slot with no restored build, the base stays
/// `origin/main`: a local slot's `target/` was built by the previous task there
/// and is already close to main. A published commit that is not an ancestor of
/// `origin/main` is never used, so work cannot start from a commit main dropped.
fn acquire_base(main_root: &Path, slot_path: &Path, head: &str, cloud_session: bool) -> String {
    let main = "origin/main".to_owned();
    if !cloud_session {
        return main;
    }
    // mbx may have turned `target` into a link; the manifest is read through it.
    let Ok(manifest) = fs::read_to_string(slot_path.join("target/.warm-build.txt")) else {
        return main;
    };
    let Some(commit) = published_build_commit(&manifest) else {
        return main;
    };
    if commit != head {
        return main;
    }
    let main_oid = rev_parse(main_root, "origin/main").unwrap_or_default();
    if commit == main_oid {
        return main;
    }
    let slot = slot_path.file_name().unwrap_or_default().to_string_lossy();
    if !is_ancestor(main_root, commit, "origin/main") {
        eprintln!(
            "worktree acquire: `{slot}` holds a build restored for {}, which is not an ancestor of origin/main in this clone; starting at origin/main, so the first build recompiles what differs",
            &commit[..12]
        );
        return main;
    }
    let behind = Command::new("git")
        .args(["rev-list", "--count", &format!("{commit}..origin/main")])
        .current_dir(main_root)
        .stdin(Stdio::null())
        .output()
        .ok()
        .map(|out| String::from_utf8_lossy(&out.stdout).trim().to_owned())
        .unwrap_or_default();
    eprintln!(
        "worktree acquire: `{slot}` starts at {}, the commit its restored build was published for; origin/main is {}, {behind} commit(s) ahead. Rebase onto origin/main only if the task needs something newer",
        &commit[..12],
        &main_oid[..main_oid.len().min(12)]
    );
    commit.to_owned()
}

fn read_worktree_head(common_git_dir: &Path, git_dir: &Path, checkout_path: &Path) -> String {
    let Ok(raw) = fs::read_to_string(git_dir.join("HEAD")) else {
        return String::new();
    };
    let trimmed = raw.trim();
    if let Some(reference) = trimmed.strip_prefix("ref: ") {
        let loose_ref = common_git_dir.join(reference);
        if let Ok(oid) = fs::read_to_string(&loose_ref) {
            let oid = oid.trim();
            if !oid.is_empty() {
                return oid.to_owned();
            }
        }
        return rev_parse(checkout_path, "HEAD").unwrap_or_default();
    }
    trimmed.to_owned()
}

/// Scan `.git/worktrees/` directly without spawning Git subprocesses so
/// [`PoolLock`] critical sections stay in the ~1 ms range even with dozens of
/// registered worktrees.
fn scan_pool_slots(
    main_root: &Path,
    common_git_dir: &Path,
    open_prs: &BTreeSet<String>,
    main_oid: &str,
) -> Result<Vec<WorktreeInfo>, String> {
    let registrations = common_git_dir.join("worktrees");
    let entries = match fs::read_dir(&registrations) {
        Ok(entries) => entries,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => {
            return Err(format!(
                "cannot list Git worktree registrations {}: {error}",
                registrations.display()
            ));
        }
    };
    let pool = main_root.join(".agents/worktree");
    let mut result = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|error| format!("cannot read Git registration: {error}"))?;
        let git_dir = entry.path();
        if !git_dir.is_dir() {
            continue;
        }
        let pointer = git_dir.join("gitdir");
        let target = match fs::read_to_string(&pointer) {
            Ok(target) => target,
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => {
                return Err(format!(
                    "cannot read Git registration {}: {error}",
                    pointer.display()
                ));
            }
        };
        let gitfile_path = PathBuf::from(target.trim_end_matches(['\r', '\n']));
        let Some(checkout_path) = gitfile_path.parent() else {
            continue;
        };
        let Some(checkout_parent) = checkout_path.parent() else {
            continue;
        };
        if !same_directory_path(checkout_parent, &pool) {
            continue;
        }
        let name = checkout_path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("")
            .to_owned();
        let Some(slot_index) = worker_slot_index(&name) else {
            continue;
        };
        let locked = git_dir.join("locked").exists();
        let normalized_path = pool.join(&name);
        // A session's scratch directory can vanish with the session, leaving Git a
        // registration whose checkout is gone. Unlocked missing checkouts are
        // prunable and skipped; locked archives retain their registration and
        // topic even while offline.
        if !locked
            && !normalized_path.join(".git").try_exists().map_err(|error| {
                format!(
                    "cannot inspect checkout {}: {error}",
                    normalized_path.display()
                )
            })?
        {
            eprintln!(
                "worktree: ignoring `{}`: its directory is gone (`cargo xtask worktree clean` prunes it)",
                normalized_path.display()
            );
            continue;
        }
        let topic = read_topic(&git_dir)?;
        let head = read_worktree_head(common_git_dir, &git_dir, &normalized_path);
        let at_main = !head.is_empty() && head == main_oid;
        let open_pr = open_prs.contains(&head);
        let has_warm_target = normalized_path.join("target/debug").is_dir();
        result.push(WorktreeInfo {
            path: normalized_path,
            git_dir,
            name,
            slot_index,
            topic,
            head,
            locked,
            at_main,
            open_pr,
            has_warm_target,
        });
    }
    result.sort_by_key(|slot| slot.slot_index);
    Ok(result)
}

fn list_worktrees(main_root: &Path) -> Result<Vec<WorktreeInfo>, String> {
    let common_git_dir = crate::repository::common_git_dir(main_root)?;
    let open_prs = open_pr_commits(main_root);
    let main_oid = rev_parse(main_root, "origin/main").unwrap_or_default();
    scan_pool_slots(main_root, &common_git_dir, &open_prs, &main_oid)
}

pub(crate) fn is_valid_topic_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 48
        && name
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        && !name.starts_with('-')
        && !name.ends_with('-')
}

fn remove_dir_all_force(path: &Path) -> bool {
    if !path.exists() {
        return true;
    }
    if fs::remove_dir_all(path).is_ok() {
        return true;
    }
    if cfg!(windows) {
        let _ = Command::new("cmd")
            .args(["/C", "rmdir", "/S", "/Q", &path.to_string_lossy()])
            .stdin(Stdio::null())
            .status();
    }
    !path.exists()
}

const DEFAULT_WARM_POOL_SIZE: usize = 8;

#[derive(Debug, PartialEq, Eq)]
struct PruneArgs {
    keep_warm: usize,
    dry_run: bool,
    keep: BTreeSet<String>,
}

fn parse_prune_args(args: &[String]) -> Result<PruneArgs, String> {
    let mut keep_warm = DEFAULT_WARM_POOL_SIZE;
    let mut dry_run = false;
    let mut keep = BTreeSet::new();
    let mut argument_index = 1;
    while argument_index < args.len() {
        match args[argument_index].as_str() {
            "--dry-run" => dry_run = true,
            "--keep-warm" => {
                argument_index += 1;
                let Some(raw) = args.get(argument_index) else {
                    return Err("--keep-warm requires a non-negative integer".to_owned());
                };
                keep_warm = raw
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --keep-warm value `{raw}`"))?;
            }
            "--keep" => {
                argument_index += 1;
                let Some(name) = args
                    .get(argument_index)
                    .filter(|name| !name.is_empty() && !name.starts_with("--"))
                else {
                    return Err("--keep requires a worktree name".to_owned());
                };
                keep.insert(name.clone());
            }
            other => return Err(format!("unknown argument `{other}`")),
        }
        argument_index += 1;
    }
    Ok(PruneArgs {
        keep_warm,
        dry_run,
        keep,
    })
}

struct PruneSelection<'a> {
    keep_warm: Vec<&'a WorktreeInfo>,
    remove: Vec<&'a WorktreeInfo>,
    protected: Vec<(&'a WorktreeInfo, &'static str)>,
}

fn select_prune_targets<'a>(
    items: &'a [WorktreeInfo],
    keep: &BTreeSet<String>,
    keep_warm_limit: usize,
    mut refusal: impl FnMut(&WorktreeInfo) -> Option<&'static str>,
) -> PruneSelection<'a> {
    let mut eligible = Vec::new();
    let mut protected = Vec::new();
    for wt in items {
        if keep.contains(&wt.name) {
            protected.push((wt, "it is protected"));
            continue;
        }
        if wt.open_pr {
            protected.push((wt, "it has an open PR"));
            continue;
        }
        if !wt.is_unassigned() {
            protected.push((wt, "its topic is assigned"));
            continue;
        }
        if let Some(reason) = refusal(wt) {
            protected.push((wt, reason));
            continue;
        }
        eligible.push(wt);
    }
    eligible.sort_by_key(|w| (!w.has_warm_target, w.slot_index));
    let split = eligible.len().min(keep_warm_limit);
    let remove = eligible.split_off(split);
    PruneSelection {
        keep_warm: eligible,
        remove,
        protected,
    }
}

fn remove_directories_parallel(main_root: &Path, to_delete_dirs: &[(String, PathBuf)]) {
    if to_delete_dirs.is_empty() {
        return;
    }
    let workers = std::thread::available_parallelism()
        .map(|n| n.get().min(16))
        .unwrap_or(8);
    let chunk_size = to_delete_dirs.len().div_ceil(workers);
    std::thread::scope(|scope| {
        for chunk in to_delete_dirs.chunks(chunk_size) {
            scope.spawn(move || {
                for (name, path) in chunk {
                    remove_dir_all_force(path);
                    println!("removed `{name}`");
                }
            });
        }
    });
    let _ = Command::new("git")
        .args(["worktree", "prune"])
        .current_dir(main_root)
        .stdin(Stdio::null())
        .status();
}

struct AcquireOptions<'a> {
    topic: Option<&'a str>,
    cloud_session: bool,
    fetch_origin: bool,
    check_open_prs: bool,
}

enum SlotReservation {
    ResumeExisting {
        slot: WorktreeInfo,
        slot_lock: SlotLock,
    },
    WaitForExistingTopic {
        slot_index: usize,
    },
    ReuseIdle {
        slot: WorktreeInfo,
        slot_lock: SlotLock,
    },
    CreateNew {
        slot_name: String,
        slot_path: PathBuf,
        slot_lock: SlotLock,
    },
}

/// Reserve a pool slot while holding [`PoolLock`].
///
/// Only fast metadata reads, non-blocking per-slot `try_lock`, and writing
/// the slot's `topic` happen here — no `git` or `gh` subprocesses run under
/// [`PoolLock`].
fn reserve_slot_under_pool_lock(
    main_root: &Path,
    common_git_dir: &Path,
    wt_base: &Path,
    open_prs: &BTreeSet<String>,
    main_oid: &str,
    topic: Option<&str>,
    skipped_slots: &BTreeSet<usize>,
) -> Result<SlotReservation, String> {
    let items = scan_pool_slots(main_root, common_git_dir, open_prs, main_oid)?;

    // 1. If a worker-N slot already carries this topic, resume it in place.
    if let Some(topic_name) = topic
        && let Some(existing) = items
            .iter()
            .find(|slot| slot.topic.as_deref() == Some(topic_name))
    {
        return match try_lock_slot(common_git_dir, existing.slot_index)? {
            Some(slot_lock) => Ok(SlotReservation::ResumeExisting {
                slot: existing.clone(),
                slot_lock,
            }),
            None => Ok(SlotReservation::WaitForExistingTopic {
                slot_index: existing.slot_index,
            }),
        };
    }

    // 2. Reuse a released `worker-N` slot in place (preserving its fixed path
    // and warm `target/`). Take its per-slot lock and write its topic before
    // releasing `PoolLock` so no second caller can pick the same slot.
    let mut idle_slots: Vec<&WorktreeInfo> = items
        .iter()
        .filter(|slot| {
            slot.is_unassigned()
                && !slot.open_pr
                && !slot.locked
                && !skipped_slots.contains(&slot.slot_index)
        })
        .collect();
    idle_slots.sort_by_key(|slot| (!slot.has_warm_target, slot.slot_index));

    for slot in idle_slots {
        let Some(slot_lock) = try_lock_slot(common_git_dir, slot.slot_index)? else {
            continue;
        };
        if topic.is_some() {
            write_topic(&slot.git_dir, topic)?;
        }
        return Ok(SlotReservation::ReuseIdle {
            slot: slot.clone(),
            slot_lock,
        });
    }

    // 3. Allocate the lowest free `worker-N` slot whose per-slot lock is free.
    let registered_slot_indexes: BTreeSet<usize> =
        items.iter().map(|slot| slot.slot_index).collect();
    let mut candidate_slot_index = 1usize;
    loop {
        if !registered_slot_indexes.contains(&candidate_slot_index)
            && !skipped_slots.contains(&candidate_slot_index)
            && !wt_base
                .join(format!("worker-{candidate_slot_index}"))
                .exists()
            && let Some(slot_lock) = try_lock_slot(common_git_dir, candidate_slot_index)?
        {
            let slot_name = format!("worker-{candidate_slot_index}");
            let slot_path = wt_base.join(&slot_name);
            return Ok(SlotReservation::CreateNew {
                slot_name,
                slot_path,
                slot_lock,
            });
        }
        candidate_slot_index += 1;
    }
}

fn acquire_slot(main_root: &Path, options: AcquireOptions<'_>) -> Result<PathBuf, String> {
    let wt_base = main_root.join(".agents/worktree");
    let _ = fs::create_dir_all(&wt_base);
    if options.fetch_origin {
        let _ = crate::repository::with_git_fetch(main_root, |command| {
            command.args(["origin", "main"]).status()
        });
    }

    let common_git_dir = crate::repository::common_git_dir(main_root)?;
    let _ = fs::create_dir_all(common_git_dir.join("worktrees"));
    let _ = fs::create_dir_all(common_git_dir.join("worktree-slot-locks"));
    let open_prs = if options.check_open_prs {
        open_pr_commits(main_root)
    } else {
        BTreeSet::new()
    };
    let main_oid = rev_parse(main_root, "origin/main").unwrap_or_default();

    let mut skipped_slots = BTreeSet::new();
    loop {
        let reservation = {
            let _pool = lock_pool_in(&common_git_dir)?;
            reserve_slot_under_pool_lock(
                main_root,
                &common_git_dir,
                &wt_base,
                &open_prs,
                &main_oid,
                options.topic,
                &skipped_slots,
            )?
        };

        match reservation {
            SlotReservation::WaitForExistingTopic { slot_index } => {
                // Wait for the in-flight operation on this slot to finish, then
                // re-scan under `PoolLock` in case the slot was just released.
                let _slot_lock = lock_slot(&common_git_dir, slot_index)?;
            }
            SlotReservation::ResumeExisting {
                slot,
                slot_lock: _slot_lock,
            } => {
                if let Some(reason) = refusal_for(main_root, &slot) {
                    return Err(format!(
                        "`{}` carries topic `{}` but {reason}; push or discard that work first",
                        slot.path.display(),
                        options.topic.unwrap_or("-")
                    ));
                }
                let base = acquire_base(main_root, &slot.path, &slot.head, options.cloud_session);
                if !reset_slot_to(&slot.path, &base) {
                    return Err(format!("cannot reset worktree `{}`", slot.path.display()));
                }
                crate::work_interval::begin(&slot.path)?;
                return Ok(slot.path);
            }
            SlotReservation::ReuseIdle {
                slot,
                slot_lock: _slot_lock,
            } => {
                if refusal_for(main_root, &slot).is_some() {
                    if options.topic.is_some() {
                        let _ = write_topic(&slot.git_dir, None);
                    }
                    skipped_slots.insert(slot.slot_index);
                    continue;
                }
                let base = acquire_base(main_root, &slot.path, &slot.head, options.cloud_session);
                if !reset_slot_to(&slot.path, &base) {
                    if options.topic.is_some() {
                        let _ = write_topic(&slot.git_dir, None);
                    }
                    skipped_slots.insert(slot.slot_index);
                    continue;
                }
                crate::work_interval::begin(&slot.path)?;
                eprintln!(
                    "worktree acquire: assigned `{}` (topic: {})",
                    slot.name,
                    options.topic.unwrap_or("-")
                );
                return Ok(slot.path);
            }
            SlotReservation::CreateNew {
                slot_name,
                slot_path,
                slot_lock: _slot_lock,
            } => {
                let status = Command::new("git")
                    .args([
                        "worktree",
                        "add",
                        "--detach",
                        &slot_path.to_string_lossy(),
                        "origin/main",
                    ])
                    .current_dir(main_root)
                    .stdin(Stdio::null())
                    .status()
                    .map_err(|error| format!("cannot run `git worktree add`: {error}"))?;
                if !status.success() {
                    return Err(format!("`git worktree add` failed for `{slot_name}`"));
                }
                let git_dir = worktree_git_dir(&slot_path)?;
                write_topic(&git_dir, options.topic)?;
                crate::work_interval::begin(&slot_path)?;
                eprintln!(
                    "worktree acquire: created `{}` (topic: {})",
                    slot_name,
                    options.topic.unwrap_or("-")
                );
                return Ok(slot_path);
            }
        }
    }
}

/// Acquire (or reuse) an isolated `.agents/worktree/worker-N` slot for `topic`,
/// resetting it to `origin/main` in place and returning its checkout path.
pub(crate) fn acquire_for_topic(topic: &str) -> Result<PathBuf, String> {
    if !is_valid_topic_name(topic) {
        return Err(format!(
            "invalid worktree lane/topic `{topic}`; use lowercase letters, digits, and hyphens (e.g. `tooling-codex-run`)"
        ));
    }
    let current = crate::repository::current()?;
    let main_root = primary_root(&current);
    acquire_slot(
        &main_root,
        AcquireOptions {
            topic: Some(topic),
            cloud_session: false,
            fetch_origin: true,
            check_open_prs: true,
        },
    )
}

pub fn run(args: &[String]) -> Result<(), u8> {
    let sub = args.first().map(String::as_str).unwrap_or("status");
    let current = repo_root()?;
    let main_root = primary_root(&current);
    let current_name = current
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("")
        .to_owned();

    match sub {
        "-h" | "--help" | "help" => {
            println!(
                "usage:\n  cargo xtask worktree status\n  cargo xtask worktree acquire [<lane>-<topic>]\n  cargo xtask worktree begin\n  cargo xtask worktree release [worker-N]\n  cargo xtask worktree clean [--dry-run] [--keep <name>]...\n  cargo xtask worktree prune [--keep-warm <N>] [--dry-run] [--keep <name>]..."
            );
            Ok(())
        }
        "status" => {
            let items = list_worktrees(&main_root).map_err(report_error)?;
            crate::write_status(|output| {
                writeln!(
                    output,
                    "{:<16} {:<24} {:<12} {:<10} {:<6} PATH",
                    "SLOT", "TOPIC", "HEAD", "STATE", "CACHE"
                )?;
                for item in &items {
                    let state = if item.name == current_name {
                        "current"
                    } else if item.open_pr {
                        "open-pr"
                    } else if item.is_unassigned() && item.at_main {
                        "idle"
                    } else {
                        "assigned"
                    };
                    let topic = item.topic.as_deref().unwrap_or("-");
                    let cache = if item.has_warm_target { "warm" } else { "-" };
                    let short_head = &item.head[..item.head.len().min(11)];
                    writeln!(
                        output,
                        "{:<16} {:<24} {:<12} {:<10} {:<6} {}",
                        item.name,
                        topic,
                        short_head,
                        state,
                        cache,
                        item.path.display()
                    )?;
                }
                writeln!(output, "worktree: {} registered worktree(s)", items.len())
            })
        }
        "begin" => {
            let Some(slot_index) = (args.len() == 1)
                .then(|| worker_slot_index(&current_name))
                .flatten()
            else {
                eprintln!(
                    "worktree begin: run without arguments in your assigned worker-N checkout"
                );
                return Err(2);
            };
            let common_git_dir =
                crate::repository::common_git_dir(&main_root).map_err(report_error)?;
            let _slot_lock = lock_slot(&common_git_dir, slot_index).map_err(report_error)?;
            let git_dir = worktree_git_dir(&current).map_err(report_error)?;
            let detached = Command::new("git")
                .args(["symbolic-ref", "--quiet", "HEAD"])
                .current_dir(&current)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .is_ok_and(|status| status.code() == Some(1));
            if read_topic(&git_dir).map_err(report_error)?.is_none()
                || is_dirty(&current)
                || !detached
            {
                eprintln!(
                    "worktree begin: the current slot must be assigned, clean and detached; no work was reset"
                );
                return Err(1);
            }
            crate::work_interval::begin(&current).map_err(report_error)?;
            println!(
                "began a new work interval in `{current_name}`; source, cache and lease unchanged"
            );
            Ok(())
        }
        "acquire" => {
            let topic = args.get(1).map(String::as_str);
            if let Some(topic_name) = topic
                && !is_valid_topic_name(topic_name)
            {
                eprintln!(
                    "worktree acquire: invalid topic `{topic_name}`; use lowercase letters, digits, and hyphens (e.g. `cli-arguments`)"
                );
                return Err(2);
            }
            let cloud_session = cloud_session(
                std::env::var("CLAUDE_CODE_REMOTE").ok().as_deref(),
                std::env::var("CODEX_ENVIRONMENT_ID").ok().as_deref(),
            );
            let slot_path = acquire_slot(
                &main_root,
                AcquireOptions {
                    topic,
                    cloud_session,
                    fetch_origin: true,
                    check_open_prs: true,
                },
            )
            .map_err(report_error)?;
            println!("{}", slot_path.display());
            Ok(())
        }
        "release" => {
            let target_name = args.get(1).cloned().unwrap_or_else(|| current_name.clone());
            let Some(slot_index) = worker_slot_index(&target_name) else {
                eprintln!("worktree release: unknown worktree `{target_name}`");
                return Err(1);
            };
            let _ = crate::repository::with_git_fetch(&main_root, |command| {
                command.args(["origin", "main"]).status()
            });
            let common_git_dir =
                crate::repository::common_git_dir(&main_root).map_err(report_error)?;
            let empty_prs = BTreeSet::new();
            // Network access stays outside any lock. The per-slot locked check
            // below rereads the slot and still refuses any dirty, locked or
            // unsaved work.
            let before = scan_pool_slots(&main_root, &common_git_dir, &empty_prs, "")
                .map_err(report_error)?;
            if let Some(wt) = before.iter().find(|w| w.name == target_name)
                && !wt.locked
                && !is_dirty(&wt.path)
                && has_unsaved_commits(&main_root, &wt.head)
            {
                fetch_published_head(&main_root, &wt.head).map_err(report_error)?;
            }
            let _slot_lock = lock_slot(&common_git_dir, slot_index).map_err(report_error)?;
            let items = scan_pool_slots(&main_root, &common_git_dir, &empty_prs, "")
                .map_err(report_error)?;
            let Some(wt) = items.iter().find(|w| w.name == target_name) else {
                eprintln!("worktree release: unknown worktree `{target_name}`");
                return Err(1);
            };
            if let Some(reason) = refusal_for(&main_root, wt) {
                eprintln!(
                    "worktree release: `{}` not released because {reason}; push or discard that work first",
                    wt.path.display()
                );
                return Err(1);
            }
            if !reset_slot_to_main(&wt.path) {
                return Err(1);
            }
            crate::work_interval::clear(&wt.path).map_err(report_error)?;
            write_topic(&wt.git_dir, None).map_err(report_error)?;
            println!("released `{}` back to idle pool at origin/main", wt.name);
            Ok(())
        }
        "clean" => {
            let mut dry_run = false;
            let mut keep = BTreeSet::new();
            let mut argument_index = 1;
            while argument_index < args.len() {
                match args[argument_index].as_str() {
                    "--dry-run" => dry_run = true,
                    "--keep" => {
                        argument_index += 1;
                        let Some(name) = args
                            .get(argument_index)
                            .filter(|name| !name.is_empty() && !name.starts_with("--"))
                        else {
                            eprintln!("worktree clean: --keep requires a worktree name");
                            return Err(2);
                        };
                        keep.insert(name.clone());
                    }
                    other => {
                        eprintln!("worktree clean: unknown argument `{other}`");
                        return Err(2);
                    }
                }
                argument_index += 1;
            }
            if !current_name.is_empty() {
                keep.insert(current_name.clone());
            }
            let common_git_dir =
                crate::repository::common_git_dir(&main_root).map_err(report_error)?;
            let open_prs = open_pr_commits(&main_root);
            let main_oid = rev_parse(&main_root, "origin/main").unwrap_or_default();

            // Git only prunes a registration whose checkout directory is missing and
            // that is not locked, so this can never discard work.
            if !dry_run {
                let _ = Command::new("git")
                    .args(["worktree", "prune"])
                    .current_dir(&main_root)
                    .stdin(Stdio::null())
                    .status();
            }

            let items = scan_pool_slots(&main_root, &common_git_dir, &open_prs, &main_oid)
                .map_err(report_error)?;
            let mut reset_slots = 0usize;
            for slot in &items {
                if keep.contains(&slot.name) || slot.open_pr {
                    continue;
                }
                if !slot.is_unassigned() {
                    println!(
                        "kept worktree `{}` because its topic is assigned",
                        slot.name
                    );
                    continue;
                }
                if slot.at_main {
                    continue;
                }
                if dry_run {
                    if refusal_for(&main_root, slot).is_some() {
                        continue;
                    }
                    println!("would reset pool slot `{}` to origin/main", slot.name);
                } else {
                    let Some(_slot_lock) =
                        try_lock_slot(&common_git_dir, slot.slot_index).map_err(report_error)?
                    else {
                        continue;
                    };
                    if read_topic(&slot.git_dir).map_err(report_error)?.is_some() {
                        println!(
                            "kept worktree `{}` because its topic is assigned",
                            slot.name
                        );
                        continue;
                    }
                    if refusal_for(&main_root, slot).is_some() {
                        continue;
                    }
                    if !reset_slot_to_main(&slot.path) {
                        return Err(1);
                    }
                    println!("reset pool slot `{}` to origin/main", slot.name);
                }
                reset_slots += 1;
            }
            let action = if dry_run {
                "selected for reset"
            } else {
                "reset"
            };
            println!("worktree clean: {reset_slots} pool slot(s) {action}");
            Ok(())
        }
        "prune" => {
            let mut parsed = parse_prune_args(args).map_err(|error| {
                eprintln!("worktree prune: {error}");
                2u8
            })?;
            if !current_name.is_empty() {
                parsed.keep.insert(current_name.clone());
            }
            let common_git_dir =
                crate::repository::common_git_dir(&main_root).map_err(report_error)?;
            let open_prs = open_pr_commits(&main_root);
            let main_oid = rev_parse(&main_root, "origin/main").unwrap_or_default();
            let items = scan_pool_slots(&main_root, &common_git_dir, &open_prs, &main_oid)
                .map_err(report_error)?;
            let mut held_slot_locks: BTreeMap<usize, SlotLock> = BTreeMap::new();
            let selection = select_prune_targets(&items, &parsed.keep, parsed.keep_warm, |wt| {
                if !parsed.dry_run {
                    let slot_lock = match try_lock_slot(&common_git_dir, wt.slot_index) {
                        Ok(Some(lock)) => lock,
                        Ok(None) => return Some("it is currently in use"),
                        Err(_) => return Some("its slot lock cannot be acquired"),
                    };
                    match read_topic(&wt.git_dir) {
                        Ok(Some(_)) => return Some("its topic is assigned"),
                        Ok(None) => {}
                        Err(_) => return Some("its topic cannot be read"),
                    }
                    if let Some(reason) = refusal_for(&main_root, wt) {
                        return Some(reason);
                    }
                    held_slot_locks.insert(wt.slot_index, slot_lock);
                    None
                } else {
                    refusal_for(&main_root, wt)
                }
            });

            // Release per-slot locks for slots that we decided to keep warm.
            for wt in &selection.keep_warm {
                held_slot_locks.remove(&wt.slot_index);
            }

            for (wt, reason) in &selection.protected {
                println!("kept pool slot `{}` because {reason}", wt.name);
            }
            for wt in &selection.keep_warm {
                println!("kept warm pool slot `{}`", wt.name);
            }

            let mut to_delete_dirs: Vec<(String, PathBuf)> = Vec::new();
            for wt in &selection.remove {
                if parsed.dry_run {
                    println!(
                        "would remove idle pool slot `{}` ({})",
                        wt.name,
                        wt.path.display()
                    );
                } else {
                    fs::remove_dir_all(&wt.git_dir).map_err(|error| {
                        report_error(format!(
                            "cannot remove Git directory {}: {error}",
                            wt.git_dir.display(),
                        ))
                    })?;
                    to_delete_dirs.push((wt.name.clone(), wt.path.clone()));
                }
            }

            if !parsed.dry_run {
                remove_directories_parallel(&main_root, &to_delete_dirs);
            }
            drop(held_slot_locks);

            println!(
                "worktree prune: {} idle pool slot(s) {}, {} kept warm, {} protected",
                selection.remove.len(),
                if parsed.dry_run {
                    "selected"
                } else {
                    "removed"
                },
                selection.keep_warm.len(),
                selection.protected.len(),
            );
            Ok(())
        }
        other => {
            eprintln!("worktree: unknown subcommand `{other}`");
            Err(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AcquireOptions, SlotReservation, acquire_base, acquire_slot, cloud_session,
        fetch_published_head, has_unsaved_commits, list_worktrees, lock_pool_at, lock_pool_in,
        published_build_commit, read_topic, reserve_slot_under_pool_lock, reset_refusal,
        scan_pool_slots, try_lock_slot, worktree_git_dir, write_topic,
    };
    use std::collections::BTreeSet;
    use std::fs;
    use std::path::Path;
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};

    #[test]
    fn recycled_worker_restores_tracked_inputs_without_removing_its_build() {
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        fn git(root: &Path, arguments: &[&str]) -> String {
            let output = Command::new("git")
                .args([
                    "-c",
                    "user.name=Worktree test",
                    "-c",
                    "user.email=worktree@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/nonexistent",
                ])
                .args(arguments)
                .current_dir(root)
                .stdin(Stdio::null())
                .output()
                .expect("run temporary repository command");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            String::from_utf8_lossy(&output.stdout).trim().to_owned()
        }
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = Scratch(std::env::temp_dir().join(format!(
            "omega-worker-inputs-{}-{unique}",
            std::process::id(),
        )));
        let repository = scratch.0.join("repository");
        let worker = scratch.0.join("worker-1");
        fs::create_dir_all(repository.join("src")).unwrap();
        fs::create_dir_all(repository.join("samples")).unwrap();
        fs::write(
            repository.join(".gitignore"),
            "/target/\n/samples/**/omega.lock\n/samples/**/build/\n",
        )
        .unwrap();
        // Pin checkout line endings as the repository's own `.gitattributes`
        // does, so a host `core.autocrlf` cannot rewrite the restored bytes.
        fs::write(repository.join(".gitattributes"), "* text=auto eol=lf\n").unwrap();
        fs::write(repository.join("src/lib.rs"), "// source\n").unwrap();
        fs::write(
            repository.join("samples/input.omg"),
            "// retained test input\n",
        )
        .unwrap();
        git(&repository, &["init"]);
        git(&repository, &["add", "."]);
        git(&repository, &["commit", "-m", "tracked inputs"]);
        let head = git(&repository, &["rev-parse", "HEAD"]);
        git(
            &repository,
            &[
                "worktree",
                "add",
                "--detach",
                worker.to_str().unwrap(),
                "HEAD",
            ],
        );
        git(&worker, &["sparse-checkout", "set", "src"]);
        assert!(!worker.join("samples/input.omg").exists());
        assert!(git(&worker, &["status", "--porcelain"]).is_empty());
        fs::create_dir(worker.join("target")).unwrap();
        fs::write(worker.join("target/keep"), "warm build").unwrap();
        fs::create_dir_all(worker.join("samples/app/build/package-manager")).unwrap();
        fs::write(worker.join("samples/app/omega.lock"), "stale lock").unwrap();
        fs::write(
            worker.join("samples/app/build/package-manager/proposal"),
            "stale proposal",
        )
        .unwrap();

        assert!(super::reset_slot_to(&worker, &head));
        assert!(
            !worker.join("samples/app/omega.lock").exists(),
            "a recycled worker must discard stale gitignored omega.lock files"
        );
        assert!(
            !worker.join("samples/app/build").exists(),
            "a recycled worker must discard stale gitignored sample build state"
        );
        assert!(
            worker.join("samples/input.omg").is_file(),
            "a worker must restore every tracked test input"
        );
        assert_eq!(
            fs::read_to_string(worker.join("samples/input.omg")).unwrap(),
            "// retained test input\n"
        );
        assert_eq!(
            fs::read_to_string(worker.join("target/keep")).unwrap(),
            "warm build"
        );
        assert!(git(&worker, &["status", "--porcelain"]).is_empty());
        assert_eq!(git(&worker, &["rev-parse", "HEAD"]), head);
        assert!(repository.join("samples/input.omg").is_file());
        assert!(super::reset_slot_to(&worker, &head));
        assert_eq!(
            fs::read_to_string(worker.join("target/keep")).unwrap(),
            "warm build"
        );
        fs::write(worker.join("keep-work"), "untracked work").unwrap();
        assert!(!super::reset_slot_to(&worker, "refs/heads/missing"));
        assert_eq!(
            fs::read_to_string(worker.join("keep-work")).unwrap(),
            "untracked work"
        );
    }

    #[cfg(unix)]
    #[test]
    fn recycled_target_keeps_live_storage_and_discards_only_a_dangling_link() {
        use std::os::unix::fs::symlink;
        use std::time::{SystemTime, UNIX_EPOCH};

        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = std::env::temp_dir().join(format!("omega-worktree-target-{unique}"));
        let cached = scratch.join("cache");
        let target = scratch.join("target");
        fs::create_dir_all(&cached).unwrap();
        fs::write(cached.join("keep"), "warm").unwrap();
        symlink(&cached, &target).unwrap();
        super::remove_dangling_target(&target).unwrap();
        assert_eq!(fs::read_to_string(target.join("keep")).unwrap(), "warm");

        fs::remove_dir_all(&cached).unwrap();
        super::remove_dangling_target(&target).unwrap();
        assert_eq!(
            fs::symlink_metadata(&target).unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );
        fs::create_dir(&target).unwrap();
        super::remove_dangling_target(&target).unwrap();
        assert!(target.is_dir());
        fs::remove_dir_all(scratch).unwrap();
    }

    #[test]
    fn managed_cloud_markers_enable_warm_builds() {
        for (claude, codex, expected) in [
            (None, None, false),
            (Some("false"), None, false),
            (None, Some(""), false),
            (Some("true"), None, true),
            (None, Some("environment-id"), true),
            (Some("false"), Some("environment-id"), true),
        ] {
            assert_eq!(cloud_session(claude, codex), expected);
        }
    }

    // Run the real startup script with local manifests and already-built slots:
    // exercise host detection without fetching archives or changing a user's cache.
    #[cfg(unix)]
    #[test]
    fn warm_startup_recognizes_managed_codex_and_keeps_local_sessions_idle() {
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = Scratch(
            std::env::temp_dir().join(format!("omega-warm-start-{}-{unique}", std::process::id(),)),
        );
        let root = &scratch.0;
        for slot in ["target", ".agents/worktree/worker-1/target"] {
            fs::create_dir_all(root.join(slot)).unwrap();
            fs::write(root.join(slot).join("keep"), "existing build").unwrap();
        }
        fs::create_dir(root.join("tools")).unwrap();
        fs::write(
            root.join("tools/warm_build.sh"),
            include_str!("../../warm_build.sh"),
        )
        .unwrap();
        let init = Command::new("git").arg("init").arg(root).output().unwrap();
        assert!(init.status.success());
        let manifests = root.join("manifests");
        fs::create_dir(&manifests).unwrap();
        for slot in ["primary", "worker"] {
            fs::write(
                manifests.join(format!("warm-build-{slot}.txt")),
                "schema=omega-warm-build-v2\ncommit=0000000000000000000000000000000000000000\n",
            )
            .unwrap();
        }
        // Report an existing floor without accessing the user's mbx settings.
        fs::create_dir(root.join("bin")).unwrap();
        let mbx = root.join("bin/mbx");
        fs::write(
            &mbx,
            "#!/bin/sh\n[ \"$*\" = 'settings get gc.min_free_size' ] || exit 1\necho 5GiB\n",
        )
        .unwrap();
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(mbx, fs::Permissions::from_mode(0o755)).unwrap();
        let paths = std::env::join_paths(
            std::iter::once(root.join("bin"))
                .chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
        )
        .unwrap();
        for (claude, codex, expected) in [
            ("", "", false),
            ("false", "", false),
            ("true", "", true),
            ("", "managed-environment", true),
        ] {
            let output = Command::new("bash")
                .arg(root.join("tools/warm_build.sh"))
                .arg("session-start")
                .env("PATH", &paths)
                .env("CLAUDE_CODE_REMOTE", claude)
                .env("CODEX_ENVIRONMENT_ID", codex)
                .env("CODEX_SESSION_ID", "also-present-locally")
                .env(
                    "OMEGA_WARM_BUILD_SOURCE",
                    format!("file://{}", manifests.display()),
                )
                .output()
                .unwrap();
            assert!(output.status.success());
            let stdout = String::from_utf8(output.stdout).unwrap();
            assert_eq!(
                stdout.contains("warm build: primary kept"),
                expected,
                "{stdout}"
            );
            assert_eq!(
                stdout.contains("warm build: worker kept"),
                expected,
                "{stdout}"
            );
        }
    }

    #[test]
    fn ownership_follows_moved_and_offline_locked_worktrees() {
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        fn git(root: &Path, arguments: &[&str]) {
            let output = Command::new("git")
                .args(arguments)
                .current_dir(root)
                .stdin(Stdio::null())
                .output()
                .expect("run temporary repository command");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = Scratch(std::env::temp_dir().join(format!(
            "omega-worktree-topic-{}-{unique}",
            std::process::id(),
        )));
        fs::create_dir(&scratch.0).unwrap();
        let repository = scratch.0.join("repository");
        fs::create_dir(&repository).unwrap();
        let hooks = scratch.0.join("empty-hooks");
        fs::create_dir(&hooks).unwrap();
        git(&repository, &["init"]);
        let repository = super::primary_root(&repository);
        git(
            &repository,
            &[
                "-c",
                "user.name=Worktree test",
                "-c",
                "user.email=worktree@example.invalid",
                "-c",
                "commit.gpgsign=false",
                "-c",
                &format!("core.hooksPath={}", hooks.display()),
                "commit",
                "--allow-empty",
                "-m",
                "initial",
            ],
        );
        let pool = repository.join(".agents/worktree");
        fs::create_dir_all(&pool).unwrap();
        let original = pool.join("worker-2");
        let moved = pool.join("worker-1");
        git(
            &repository,
            &[
                "worktree",
                "add",
                "--detach",
                original.to_str().unwrap(),
                "HEAD",
            ],
        );
        let git_dir = worktree_git_dir(&original).unwrap();
        write_topic(&git_dir, Some("tools-before-move")).unwrap();
        git(
            &repository,
            &[
                "worktree",
                "move",
                original.to_str().unwrap(),
                moved.to_str().unwrap(),
            ],
        );

        let moved_git_dir = worktree_git_dir(&moved).unwrap();
        assert_eq!(moved_git_dir, git_dir);
        assert_eq!(
            read_topic(&moved_git_dir).unwrap().as_deref(),
            Some("tools-before-move")
        );
        write_topic(&moved_git_dir, Some("tools-after-move")).unwrap();
        assert_eq!(
            fs::read_to_string(git_dir.join("topic")).unwrap(),
            "tools-after-move\n"
        );
        write_topic(&moved_git_dir, None).unwrap();
        assert_eq!(read_topic(&moved_git_dir).unwrap(), None);
        write_topic(&moved_git_dir, None).unwrap();

        write_topic(&moved_git_dir, Some("tools-retained-archive")).unwrap();
        git(
            &repository,
            &[
                "worktree",
                "lock",
                moved.to_str().unwrap(),
                "--reason",
                "offline archive",
            ],
        );
        // An archive's source is retained elsewhere while Git intentionally
        // keeps the locked registration at its original restoration location.
        let archive = repository.with_file_name("offline-source");
        fs::rename(&moved, &archive).unwrap();
        assert!(
            worktree_git_dir(&moved)
                .unwrap_err()
                .contains("cannot locate Git directory")
        );
        let registration_head = fs::read(moved_git_dir.join("HEAD")).unwrap();
        let registration_lock = fs::read(moved_git_dir.join("locked")).unwrap();
        let worktrees = list_worktrees(&repository).unwrap();
        assert_eq!(worktrees.len(), 1);
        let retained = &worktrees[0];
        assert_eq!(retained.path, moved);
        assert_eq!(retained.git_dir, fs::canonicalize(&moved_git_dir).unwrap());
        assert_eq!(retained.slot_index, 1);
        assert_eq!(retained.topic.as_deref(), Some("tools-retained-archive"));
        assert!(retained.locked);
        assert!(!moved.exists());
        assert!(archive.join(".git").is_file());
        assert_eq!(
            fs::read(moved_git_dir.join("HEAD")).unwrap(),
            registration_head
        );
        assert_eq!(
            fs::read(moved_git_dir.join("locked")).unwrap(),
            registration_lock
        );
        assert!(reset_refusal(retained.locked, false, false).is_some());

        // A filesystem failure must remain an error, never an unowned slot or a
        // successful assignment. A directory blocks both reading and writing.
        write_topic(&moved_git_dir, None).unwrap();
        fs::create_dir(git_dir.join("topic")).unwrap();
        assert!(read_topic(&moved_git_dir).is_err());
        assert!(list_worktrees(&repository).is_err());
        let error = write_topic(&moved_git_dir, Some("tools-refused")).unwrap_err();
        assert!(error.contains("cannot update worktree topic"));
    }

    // A cloud slot still at the commit its restored build was published for
    // stays there, because that is the only commit the build is reused at.
    // Every other case keeps `origin/main`: a local session, a slot with no
    // restored build, a slot that has moved since, and a published commit that
    // main does not contain.
    #[test]
    fn a_cloud_slot_starts_at_its_restored_builds_commit() {
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        fn git(root: &Path, arguments: &[&str]) -> String {
            let output = Command::new("git")
                .args([
                    "-c",
                    "user.name=Worktree test",
                    "-c",
                    "user.email=worktree@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/nonexistent",
                ])
                .args(arguments)
                .current_dir(root)
                .stdin(Stdio::null())
                .output()
                .expect("run temporary repository command");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            String::from_utf8_lossy(&output.stdout).trim().to_owned()
        }
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = Scratch(std::env::temp_dir().join(format!(
            "omega-worktree-base-{}-{unique}",
            std::process::id(),
        )));
        let repository = scratch.0.join("repository");
        fs::create_dir_all(&repository).unwrap();
        git(&repository, &["init"]);
        git(&repository, &["commit", "--allow-empty", "-m", "published"]);
        let published = git(&repository, &["rev-parse", "HEAD"]);
        git(
            &repository,
            &["commit", "--allow-empty", "-m", "newer main"],
        );
        git(
            &repository,
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        git(&repository, &["checkout", "--orphan", "elsewhere"]);
        git(
            &repository,
            &["commit", "--allow-empty", "-m", "not on main"],
        );
        let off_main = git(&repository, &["rev-parse", "HEAD"]);

        let slot = scratch.0.join("worker-1");
        fs::create_dir_all(slot.join("target")).unwrap();
        let manifest = slot.join("target/.warm-build.txt");
        let restore = |commit: &str| {
            fs::write(
                &manifest,
                format!("schema=omega-warm-build-v2\ncommit={commit}\n"),
            )
            .unwrap();
        };

        let base = |head: &str, cloud| acquire_base(&repository, &slot, head, cloud);
        assert_eq!(base(&published, true), "origin/main");
        restore(&published);
        assert_eq!(base(&published, true), published);
        assert_eq!(base(&published, false), "origin/main");
        // The slot moved after the restore, so its build is no longer the stamp's.
        assert_eq!(base(&off_main, true), "origin/main");
        restore(&off_main);
        assert_eq!(base(&off_main, true), "origin/main");
        restore("not-a-commit");
        assert_eq!(base("not-a-commit", true), "origin/main");

        assert_eq!(published_build_commit("slot=worker\n"), None);
        assert_eq!(published_build_commit("commit=abc123\n"), None);
    }

    // Only one pool command holds the OS file lock at a time; a live holder can
    // never have its lock stolen by a timeout, and dropping the handle releases
    // it immediately for the next caller.
    #[test]
    fn pool_lock_admits_one_holder_and_never_steals_live_lock() {
        let path = std::env::temp_dir().join(format!(
            "omega-worktree-pool-lock-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos(),
        ));
        let held = lock_pool_at(&path, Duration::ZERO).unwrap();
        std::thread::sleep(Duration::from_millis(50));
        let error = lock_pool_at(&path, Duration::from_millis(100))
            .err()
            .expect("a second holder is refused while the first lock is alive");
        assert!(error.contains("another session holds"));
        drop(held);
        let reacquired = lock_pool_at(&path, Duration::ZERO).unwrap();
        drop(reacquired);
        let _ = fs::remove_file(&path);
    }

    // A registration whose checkout directory is gone and unlocked is skipped
    // during scanning instead of failing on its missing directory.
    #[test]
    fn scan_skips_unlocked_registration_whose_directory_is_gone() {
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        fn git(root: &Path, arguments: &[&str]) {
            let output = Command::new("git")
                .args([
                    "-c",
                    "user.name=Worktree test",
                    "-c",
                    "user.email=worktree@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/nonexistent",
                ])
                .args(arguments)
                .current_dir(root)
                .stdin(Stdio::null())
                .output()
                .expect("run temporary repository command");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = Scratch(std::env::temp_dir().join(format!(
            "omega-worktree-prunable-{}-{unique}",
            std::process::id(),
        )));
        let repository = scratch.0.join("repository");
        fs::create_dir_all(&repository).unwrap();
        git(&repository, &["init", "-b", "main"]);
        let repository = super::primary_root(&repository);
        git(&repository, &["commit", "--allow-empty", "-m", "initial"]);
        let pool = repository.join(".agents/worktree");
        fs::create_dir_all(&pool).unwrap();
        let alive = pool.join("worker-1");
        let vanished = pool.join("worker-2");
        git(
            &repository,
            &[
                "worktree",
                "add",
                "--detach",
                alive.to_str().unwrap(),
                "HEAD",
            ],
        );
        git(
            &repository,
            &[
                "worktree",
                "add",
                "--detach",
                vanished.to_str().unwrap(),
                "HEAD",
            ],
        );
        fs::remove_dir_all(&vanished).unwrap();
        let common_git_dir = crate::repository::common_git_dir(&repository).unwrap();
        let slots = scan_pool_slots(&repository, &common_git_dir, &BTreeSet::new(), "").unwrap();
        assert_eq!(slots.len(), 1);
        assert_eq!(slots[0].name, "worker-1");
    }

    #[test]
    fn concurrent_acquires_never_double_assign_idle_or_new_slots() {
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        fn git(root: &Path, arguments: &[&str]) {
            let output = Command::new("git")
                .args([
                    "-c",
                    "user.name=Worktree test",
                    "-c",
                    "user.email=worktree@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/nonexistent",
                ])
                .args(arguments)
                .current_dir(root)
                .stdin(Stdio::null())
                .output()
                .expect("run temporary repository command");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = Scratch(std::env::temp_dir().join(format!(
            "omega-worktree-concurrent-{}-{unique}",
            std::process::id(),
        )));
        let repository = scratch.0.join("repository");
        fs::create_dir_all(&repository).unwrap();
        git(&repository, &["init", "-b", "main"]);
        let repository = super::primary_root(&repository);
        fs::write(repository.join("README.md"), "pool test\n").unwrap();
        git(&repository, &["add", "."]);
        git(&repository, &["commit", "-m", "initial"]);
        git(
            &repository,
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        let pool = repository.join(".agents/worktree");
        fs::create_dir_all(&pool).unwrap();
        // Pre-seed two idle slots so concurrent acquires exercise both idle
        // reuse and new-slot creation simultaneously.
        for slot_index in 1..=2 {
            let slot_path = pool.join(format!("worker-{slot_index}"));
            git(
                &repository,
                &[
                    "worktree",
                    "add",
                    "--detach",
                    slot_path.to_str().unwrap(),
                    "origin/main",
                ],
            );
        }

        let worker_count = 6usize;
        let barrier = std::sync::Arc::new(std::sync::Barrier::new(worker_count));
        let results: Vec<(String, std::path::PathBuf)> = std::thread::scope(|scope| {
            let handles: Vec<_> = (1..=worker_count)
                .map(|worker_number| {
                    let repo_ref = &repository;
                    let barrier_ref = std::sync::Arc::clone(&barrier);
                    scope.spawn(move || {
                        let topic = format!("tools-concurrent-{worker_number}");
                        barrier_ref.wait();
                        let path = acquire_slot(
                            repo_ref,
                            AcquireOptions {
                                topic: Some(&topic),
                                cloud_session: false,
                                fetch_origin: false,
                                check_open_prs: false,
                            },
                        )
                        .unwrap_or_else(|error| panic!("acquire for {topic} failed: {error}"));
                        (topic, path)
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|handle| handle.join().expect("worker thread panicked"))
                .collect()
        });

        let mut assigned_paths = BTreeSet::new();
        for (topic, path) in &results {
            assert!(
                assigned_paths.insert(path.clone()),
                "duplicate slot assignment for {}: {:?}",
                path.display(),
                results
            );
            let git_dir = worktree_git_dir(path).unwrap();
            assert_eq!(
                read_topic(&git_dir).unwrap().as_deref(),
                Some(topic.as_str())
            );
        }
        assert_eq!(assigned_paths.len(), worker_count);
    }

    #[test]
    fn fast_slot_reservation_skips_busy_slots_without_blocking_pool_lock() {
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        fn git(root: &Path, arguments: &[&str]) {
            let output = Command::new("git")
                .args([
                    "-c",
                    "user.name=Worktree test",
                    "-c",
                    "user.email=worktree@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/nonexistent",
                ])
                .args(arguments)
                .current_dir(root)
                .stdin(Stdio::null())
                .output()
                .expect("run temporary repository command");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = Scratch(std::env::temp_dir().join(format!(
            "omega-worktree-fast-reserve-{}-{unique}",
            std::process::id(),
        )));
        let repository = scratch.0.join("repository");
        fs::create_dir_all(&repository).unwrap();
        git(&repository, &["init", "-b", "main"]);
        let repository = super::primary_root(&repository);
        fs::write(repository.join("README.md"), "fast reserve\n").unwrap();
        git(&repository, &["add", "."]);
        git(&repository, &["commit", "-m", "initial"]);
        git(
            &repository,
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        let pool = repository.join(".agents/worktree");
        fs::create_dir_all(&pool).unwrap();
        for slot_index in 1..=2 {
            let slot_path = pool.join(format!("worker-{slot_index}"));
            git(
                &repository,
                &[
                    "worktree",
                    "add",
                    "--detach",
                    slot_path.to_str().unwrap(),
                    "origin/main",
                ],
            );
        }

        let common_git_dir = crate::repository::common_git_dir(&repository).unwrap();
        let empty_prs = BTreeSet::new();
        let empty_skipped = BTreeSet::new();

        // Hold SlotLock(1) to simulate slow checkout/release I/O on worker-1
        // without holding PoolLock.
        let busy_slot_1 = try_lock_slot(&common_git_dir, 1)
            .unwrap()
            .expect("worker-1 slot lock should be free");

        // Reserving a slot under PoolLock must complete rapidly and skip busy
        // worker-1 in favor of idle worker-2.
        let started = Instant::now();
        let reservation = {
            let _pool = lock_pool_in(&common_git_dir).unwrap();
            reserve_slot_under_pool_lock(
                &repository,
                &common_git_dir,
                &pool,
                &empty_prs,
                "",
                Some("tools-second-caller"),
                &empty_skipped,
            )
            .unwrap()
        };
        let elapsed = started.elapsed();
        assert!(
            elapsed < Duration::from_secs(1),
            "PoolLock reservation took unexpectedly long: {elapsed:?}"
        );
        let (reserved_slot, _slot_lock_2) = match reservation {
            SlotReservation::ReuseIdle { slot, slot_lock } => (slot, slot_lock),
            _ => panic!("expected ReuseIdle for worker-2"),
        };
        assert_eq!(reserved_slot.name, "worker-2");
        assert_eq!(
            read_topic(&reserved_slot.git_dir).unwrap().as_deref(),
            Some("tools-second-caller")
        );

        // With worker-1 busy and worker-2 now reserved (topic written + SlotLock
        // held), a third reservation allocates worker-3 without waiting.
        let third = {
            let _pool = lock_pool_in(&common_git_dir).unwrap();
            reserve_slot_under_pool_lock(
                &repository,
                &common_git_dir,
                &pool,
                &empty_prs,
                "",
                Some("tools-third-caller"),
                &empty_skipped,
            )
            .unwrap()
        };
        let _slot_lock_3 = match third {
            SlotReservation::CreateNew {
                slot_name,
                slot_lock,
                ..
            } => {
                assert_eq!(slot_name, "worker-3");
                slot_lock
            }
            _ => panic!("expected CreateNew for worker-3"),
        };

        // While worker-3 is being created outside PoolLock (SlotLock(3) held,
        // directory not yet created), a fourth reservation must allocate
        // worker-4 rather than double-assigning worker-3.
        let fourth = {
            let _pool = lock_pool_in(&common_git_dir).unwrap();
            reserve_slot_under_pool_lock(
                &repository,
                &common_git_dir,
                &pool,
                &empty_prs,
                "",
                Some("tools-fourth-caller"),
                &empty_skipped,
            )
            .unwrap()
        };
        match fourth {
            SlotReservation::CreateNew { slot_name, .. } => {
                assert_eq!(slot_name, "worker-4");
            }
            _ => panic!("expected CreateNew for worker-4"),
        }

        drop(busy_slot_1);
    }

    #[test]
    fn dirty_idle_slot_is_rolled_back_and_skipped_for_next_clean_slot() {
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        fn git(root: &Path, arguments: &[&str]) {
            let output = Command::new("git")
                .args([
                    "-c",
                    "user.name=Worktree test",
                    "-c",
                    "user.email=worktree@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/nonexistent",
                ])
                .args(arguments)
                .current_dir(root)
                .stdin(Stdio::null())
                .output()
                .expect("run temporary repository command");
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = Scratch(std::env::temp_dir().join(format!(
            "omega-worktree-dirty-rollback-{}-{unique}",
            std::process::id(),
        )));
        let repository = scratch.0.join("repository");
        fs::create_dir_all(&repository).unwrap();
        git(&repository, &["init", "-b", "main"]);
        let repository = super::primary_root(&repository);
        fs::write(repository.join("README.md"), "dirty test\n").unwrap();
        git(&repository, &["add", "."]);
        git(&repository, &["commit", "-m", "initial"]);
        git(
            &repository,
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        let pool = repository.join(".agents/worktree");
        fs::create_dir_all(&pool).unwrap();
        let worker_1 = pool.join("worker-1");
        let worker_2 = pool.join("worker-2");
        for slot_path in [&worker_1, &worker_2] {
            git(
                &repository,
                &[
                    "worktree",
                    "add",
                    "--detach",
                    slot_path.to_str().unwrap(),
                    "origin/main",
                ],
            );
        }
        // Dirty worker-1 without a topic; acquire must skip it, roll back its
        // tentative topic, preserve its untracked file, and assign worker-2.
        fs::write(worker_1.join("untracked.txt"), "keep me\n").unwrap();

        let acquired = acquire_slot(
            &repository,
            AcquireOptions {
                topic: Some("tools-clean-task"),
                cloud_session: false,
                fetch_origin: false,
                check_open_prs: false,
            },
        )
        .unwrap();
        assert_eq!(acquired, worker_2);
        let git_dir_1 = worktree_git_dir(&worker_1).unwrap();
        let git_dir_2 = worktree_git_dir(&worker_2).unwrap();
        assert_eq!(read_topic(&git_dir_1).unwrap(), None);
        assert_eq!(
            fs::read_to_string(worker_1.join("untracked.txt")).unwrap(),
            "keep me\n"
        );
        assert_eq!(
            read_topic(&git_dir_2).unwrap().as_deref(),
            Some("tools-clean-task")
        );
    }

    #[test]
    fn published_checkpoint_without_tracking_ref_is_retained() {
        struct Scratch(std::path::PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        fn git(root: &Path, arguments: &[&str]) -> String {
            let output = Command::new("git")
                .args([
                    "-c",
                    "user.name=Worktree test",
                    "-c",
                    "user.email=worktree@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/nonexistent",
                ])
                .args(arguments)
                .current_dir(root)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            String::from_utf8_lossy(&output.stdout).trim().to_owned()
        }
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = Scratch(std::env::temp_dir().join(format!(
            "omega-worktree-publication-{}-{unique}",
            std::process::id(),
        )));
        fs::create_dir_all(&scratch.0).unwrap();
        let root = scratch.0.join("checkout");
        let origin = scratch.0.join("origin.git");
        git(&scratch.0, &["init", "--bare", origin.to_str().unwrap()]);
        git(&scratch.0, &["init", "-b", "main", root.to_str().unwrap()]);
        git(
            &root,
            &["remote", "add", "origin", origin.to_str().unwrap()],
        );
        git(&root, &["commit", "--allow-empty", "-m", "main"]);
        git(&root, &["push", "origin", "main"]);
        git(&root, &["checkout", "--detach"]);
        git(&root, &["commit", "--allow-empty", "-m", "published"]);
        let published = git(&root, &["rev-parse", "HEAD"]);
        git(
            &root,
            &["push", "origin", "HEAD:refs/heads/work/checkpoint"],
        );
        // Reproduce a restored checkout that only retained origin/main.
        git(
            &root,
            &["update-ref", "-d", "refs/remotes/origin/work/checkpoint"],
        );
        assert!(has_unsaved_commits(&root, &published));
        fetch_published_head(&root, &published).unwrap();
        assert!(!has_unsaved_commits(&root, &published));
        assert_eq!(
            git(&root, &["rev-parse", "refs/remotes/origin/work/checkpoint"]),
            published
        );

        // A real unpublished descendant remains protected, and no checkout or
        // working file is changed by consulting the remote.
        git(&root, &["commit", "--allow-empty", "-m", "unpublished"]);
        let unpublished = git(&root, &["rev-parse", "HEAD"]);
        fs::write(root.join("keep"), "untracked work").unwrap();
        fetch_published_head(&root, &unpublished).unwrap();
        assert!(has_unsaved_commits(&root, &unpublished));
        assert_eq!(git(&root, &["rev-parse", "HEAD"]), unpublished);
        assert_eq!(
            fs::read_to_string(root.join("keep")).unwrap(),
            "untracked work"
        );

        git(
            &root,
            &[
                "remote",
                "set-url",
                "origin",
                origin.join("missing").to_str().unwrap(),
            ],
        );
        assert!(fetch_published_head(&root, &unpublished).is_err());
        assert!(has_unsaved_commits(&root, &unpublished));
    }

    // Every way a worktree can hold work blocks a reset; only an empty one passes.
    #[test]
    fn reset_is_refused_whenever_work_would_be_lost() {
        assert_eq!(reset_refusal(false, false, false), None);
        for (locked, dirty, unsaved) in [
            (true, false, false),
            (false, true, false),
            (false, false, true),
            (true, true, true),
        ] {
            assert!(reset_refusal(locked, dirty, unsaved).is_some());
        }
    }

    #[test]
    fn prune_keeps_warmest_lowest_idle_slots_and_protects_active_or_dirty_slots() {
        use std::collections::BTreeSet;
        use std::path::PathBuf;

        let slot = |name: &str,
                    slot_index: usize,
                    topic: Option<&str>,
                    open_pr: bool,
                    has_warm_target: bool| super::WorktreeInfo {
            path: PathBuf::from(format!("/repo/.agents/worktree/{name}")),
            git_dir: PathBuf::from(format!("/repo/.git/worktrees/{name}")),
            name: name.to_owned(),
            slot_index,
            topic: topic.map(str::to_owned),
            head: "aaaa".to_owned(),
            locked: false,
            at_main: true,
            open_pr,
            has_warm_target,
        };

        let items = vec![
            slot("worker-1", 1, None, false, false), // idle, cold
            slot("worker-2", 2, Some("active-task"), false, true), // assigned
            slot("worker-3", 3, None, false, true),  // idle, warm
            slot("worker-4", 4, None, true, true),   // open PR
            slot("worker-5", 5, None, false, true),  // idle, warm (dirty via refusal)
            slot("worker-6", 6, None, false, true),  // idle, warm
            slot("worker-7", 7, None, false, false), // idle, cold (protected by --keep)
            slot("worker-8", 8, None, false, false), // idle, cold
        ];

        let keep: BTreeSet<String> = ["worker-7".to_owned()].into_iter().collect();
        let selection = super::select_prune_targets(&items, &keep, 2, |wt| {
            if wt.name == "worker-5" {
                Some("it has uncommitted or untracked changes")
            } else {
                None
            }
        });

        let kept_names: Vec<&str> = selection
            .keep_warm
            .iter()
            .map(|w| w.name.as_str())
            .collect();
        let removed_names: Vec<&str> = selection.remove.iter().map(|w| w.name.as_str()).collect();
        let protected_names: Vec<(&str, &str)> = selection
            .protected
            .iter()
            .map(|(w, reason)| (w.name.as_str(), *reason))
            .collect();

        // Warm idle slots worker-3 and worker-6 fill the cap of 2; cold idle worker-1 and worker-8 are pruned.
        assert_eq!(kept_names, vec!["worker-3", "worker-6"]);
        assert_eq!(removed_names, vec!["worker-1", "worker-8"]);
        assert_eq!(
            protected_names,
            vec![
                ("worker-2", "its topic is assigned"),
                ("worker-4", "it has an open PR"),
                ("worker-5", "it has uncommitted or untracked changes"),
                ("worker-7", "it is protected"),
            ]
        );
    }

    #[test]
    fn prune_with_zero_cap_removes_all_eligible_idle_slots_but_never_protected_ones() {
        use std::collections::BTreeSet;
        use std::path::PathBuf;

        let slot = |name: &str, slot_index: usize, topic: Option<&str>| super::WorktreeInfo {
            path: PathBuf::from(format!("/repo/.agents/worktree/{name}")),
            git_dir: PathBuf::from(format!("/repo/.git/worktrees/{name}")),
            name: name.to_owned(),
            slot_index,
            topic: topic.map(str::to_owned),
            head: "aaaa".to_owned(),
            locked: false,
            at_main: true,
            open_pr: false,
            has_warm_target: true,
        };

        let items = vec![
            slot("worker-1", 1, None),
            slot("worker-2", 2, Some("leased")),
            slot("worker-3", 3, None),
        ];
        let selection = super::select_prune_targets(&items, &BTreeSet::new(), 0, |_| None);
        assert!(selection.keep_warm.is_empty());
        assert_eq!(
            selection
                .remove
                .iter()
                .map(|w| w.name.as_str())
                .collect::<Vec<_>>(),
            vec!["worker-1", "worker-3"]
        );
        assert_eq!(selection.protected.len(), 1);
        assert_eq!(selection.protected[0].0.name, "worker-2");
    }

    #[test]
    fn parse_prune_args_validates_flags() {
        let args = |xs: &[&str]| xs.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
        let default = super::parse_prune_args(&args(&["prune"])).unwrap();
        assert_eq!(default.keep_warm, super::DEFAULT_WARM_POOL_SIZE);
        assert!(!default.dry_run);
        assert!(default.keep.is_empty());

        let custom = super::parse_prune_args(&args(&[
            "prune",
            "--keep-warm",
            "4",
            "--dry-run",
            "--keep",
            "worker-2",
        ]))
        .unwrap();
        assert_eq!(custom.keep_warm, 4);
        assert!(custom.dry_run);
        assert!(custom.keep.contains("worker-2"));

        assert!(super::parse_prune_args(&args(&["prune", "--keep-warm"])).is_err());
        assert!(super::parse_prune_args(&args(&["prune", "--keep-warm", "abc"])).is_err());
        assert!(super::parse_prune_args(&args(&["prune", "--keep"])).is_err());
        assert!(super::parse_prune_args(&args(&["prune", "--unknown"])).is_err());
    }

    #[test]
    fn has_unsaved_commits_recognizes_squash_merged_branch_after_remote_delete() {
        let scratch = std::env::temp_dir().join(format!(
            "omega-wt-squash-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir_all(&scratch).unwrap();
        let run_git = |args: &[&str]| -> String {
            let out = Command::new("git")
                .arg("-C")
                .arg(&scratch)
                .args(args)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "git {args:?} failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            String::from_utf8_lossy(&out.stdout).trim().to_owned()
        };

        run_git(&["init", "-b", "main"]);
        run_git(&["config", "user.name", "Test"]);
        run_git(&["config", "user.email", "test@example.com"]);
        fs::write(scratch.join("lib.rs"), "fn base() {}\n").unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "base"]);
        run_git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);

        // Create a 2-commit topic whose commits will be squash-merged onto origin/main.
        run_git(&["checkout", "-b", "topic"]);
        fs::write(scratch.join("lib.rs"), "fn base() {}\nfn part1() {}\n").unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "wip 1"]);
        fs::write(
            scratch.join("lib.rs"),
            "fn base() {}\nfn part1() {}\nfn part2() {}\n",
        )
        .unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "wip 2"]);
        let squashed_head = run_git(&["rev-parse", "HEAD"]);

        // Before merge, the local commits must be treated as unsaved.
        assert!(super::has_unsaved_commits(&scratch, &squashed_head));

        // Simulate `gh pr merge --squash --delete-branch`: squash onto main,
        // then advance main one more commit on an unrelated file.
        run_git(&["checkout", "main"]);
        fs::write(
            scratch.join("lib.rs"),
            "fn base() {}\nfn part1() {}\nfn part2() {}\n",
        )
        .unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "tools: squash landed (#1)"]);
        fs::write(scratch.join("other.rs"), "fn later() {}\n").unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "later unrelated commit"]);
        run_git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);

        // Squash-merged HEAD is now safe to release even with no remote topic branch.
        assert!(!super::has_unsaved_commits(&scratch, &squashed_head));

        // A genuinely unmerged commit on top must still be protected as unsaved.
        run_git(&["checkout", "--detach", &squashed_head]);
        fs::write(scratch.join("unmerged.rs"), "fn unsaved() {}\n").unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "unmerged local work"]);
        let unmerged_head = run_git(&["rev-parse", "HEAD"]);
        assert!(super::has_unsaved_commits(&scratch, &unmerged_head));

        let _ = fs::remove_dir_all(&scratch);
    }
}
