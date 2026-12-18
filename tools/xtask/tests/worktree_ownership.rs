/*
Integration tests for `xtask worktree` pool ownership: exercises `acquire`,
`clean`, `release`, `--keep`, and warm `target/debug` preservation against
isolated scratch Git repositories rather than live workers.
*/

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

const ORIGINAL: &str = "source owned by the assigned session\n";
const CURRENT: &str = "later published main\n";
const POOL_TOPIC: &str = "psi-pool-work";

fn git(root: &Path, arguments: &[&str]) -> String {
    let output = Command::new("git")
        .args([
            "-c",
            "user.name=Worktree ownership fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "-c",
            "core.hooksPath=/nonexistent",
        ])
        .args(arguments)
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .expect("run scratch repository command");
    assert!(
        output.status.success(),
        "git {arguments:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

struct Repository {
    scratch: PathBuf,
    root: PathBuf,
    pool: PathBuf,
    admin: PathBuf,
    original: String,
}

impl Repository {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let scratch = std::env::temp_dir().join(format!(
            "omega-pool-ownership-{}-{nonce}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let root = scratch.join("repository");
        fs::create_dir_all(&root).unwrap();
        git(&root, &["init", "-q", "-b", "main"]);
        let hooks = scratch.join("empty-hooks");
        fs::create_dir(&hooks).unwrap();
        git(
            &root,
            &["config", "core.hooksPath", hooks.to_str().unwrap()],
        );
        for marker in ["Cargo.toml", "tools/xtask/Cargo.toml", "build.omg"] {
            let path = root.join(marker);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "").unwrap();
        }
        fs::write(root.join(".gitignore"), "/.agents/\n/target/\n").unwrap();
        fs::write(root.join(".gitattributes"), "payload -text\n").unwrap();
        fs::write(root.join("payload"), ORIGINAL).unwrap();
        git(&root, &["add", "."]);
        git(&root, &["commit", "-qm", "original source"]);
        let original = git(&root, &["rev-parse", "HEAD"]);
        let remote = scratch.join("remote.git");
        git(&root, &["init", "--bare", "-q", remote.to_str().unwrap()]);
        git(
            &root,
            &["remote", "add", "origin", remote.to_str().unwrap()],
        );
        git(&root, &["push", "-q", "-u", "origin", "main"]);

        let worktrees = root.join(".agents/worktree");
        let pool = worktrees.join("worker-1");
        git(
            &root,
            &[
                "worktree",
                "add",
                "-q",
                "--detach",
                pool.to_str().unwrap(),
                &original,
            ],
        );
        let admin = PathBuf::from(git(&pool, &["rev-parse", "--absolute-git-dir"]));
        fs::write(admin.join("topic"), format!("{POOL_TOPIC}\n")).unwrap();
        fs::create_dir_all(pool.join("target/debug")).unwrap();
        fs::write(pool.join("target/debug/keep"), "warm cache").unwrap();

        fs::write(root.join("payload"), CURRENT).unwrap();
        git(&root, &["add", "payload"]);
        git(&root, &["commit", "-qm", "later main"]);
        git(&root, &["push", "-q", "origin", "main"]);
        assert!(git(&pool, &["status", "--porcelain"]).is_empty());
        Self {
            scratch,
            root,
            pool,
            admin,
            original,
        }
    }

    fn run(&self, current: &Path, arguments: &[&str]) -> Output {
        let output = self.output(current, arguments);
        assert!(
            output.status.success(),
            "worktree {arguments:?}: stdout={} stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output
    }

    fn output(&self, current: &Path, arguments: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_xtask"))
            .arg("worktree")
            .args(arguments)
            .current_dir(current)
            .env_remove("GH_REPO")
            .env("GH_PROMPT_DISABLED", "1")
            .env("CLAUDE_CODE_REMOTE", "")
            .env("CODEX_ENVIRONMENT_ID", "")
            .stdin(Stdio::null())
            .output()
            .expect("run worktree command in scratch repository")
    }

    fn assert_warm(&self) {
        assert_eq!(
            fs::read_to_string(self.pool.join("target/debug/keep")).unwrap(),
            "warm cache"
        );
    }
}

impl Drop for Repository {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.scratch);
    }
}

#[test]
fn assigned_slot_survives_acquisition_and_cleanup() {
    let repository = Repository::new();
    let output = repository.run(&repository.root, &["acquire", "repo-next"]);
    let text = String::from_utf8(output.stdout).unwrap();
    let selected = PathBuf::from(text.lines().last().unwrap());
    assert_eq!(selected.file_name().unwrap(), "worker-2");
    assert_eq!(
        fs::read_to_string(selected.join("payload")).unwrap(),
        CURRENT
    );
    repository.run(&repository.root, &["clean"]);
    assert_eq!(
        git(&repository.pool, &["rev-parse", "HEAD"]),
        repository.original
    );
    assert_eq!(
        fs::read_to_string(repository.admin.join("topic")).unwrap(),
        format!("{POOL_TOPIC}\n")
    );
    repository.assert_warm();
}

#[test]
fn clean_respects_keep_and_resets_idle_slots_in_place() {
    let repository = Repository::new();
    fs::remove_file(repository.admin.join("topic")).unwrap();
    for arguments in [
        vec!["clean", "--keep", "worker-1"],
        vec!["clean", "--dry-run"],
    ] {
        repository.run(&repository.root, &arguments);
        assert_eq!(
            fs::read_to_string(repository.pool.join("payload")).unwrap(),
            ORIGINAL
        );
    }
    repository.run(&repository.root, &["clean"]);
    assert_eq!(
        fs::read_to_string(repository.pool.join("payload")).unwrap(),
        CURRENT
    );
    repository.assert_warm();
}

#[test]
fn resuming_or_reusing_a_slot_preserves_its_cache() {
    let repository = Repository::new();
    repository.run(&repository.pool, &["acquire", POOL_TOPIC]);
    assert_eq!(
        fs::read_to_string(repository.pool.join("payload")).unwrap(),
        CURRENT
    );
    repository.run(&repository.pool, &["release"]);
    assert!(!repository.admin.join("topic").exists());
    repository.run(&repository.root, &["acquire", "repo-next"]);
    assert_eq!(
        fs::read_to_string(repository.admin.join("topic")).unwrap(),
        "repo-next\n"
    );
    repository.assert_warm();
}

#[test]
fn clean_requires_a_worktree_name_after_each_keep() {
    let repository = Repository::new();
    for arguments in [
        vec!["clean", "--dry-run", "--keep"],
        vec!["clean", "--keep", "--dry-run"],
        vec!["clean", "--keep", ""],
        vec!["clean", "--keep", "worker-1", "--keep"],
    ] {
        let output = repository.output(&repository.root, &arguments);
        assert_eq!(output.status.code(), Some(2), "{arguments:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("--keep requires a worktree name")
        );
    }
}

#[test]
fn pool_commands_ignore_unmanaged_entries_and_reject_list() {
    let repository = Repository::new();
    let worktrees = repository.root.join(".agents/worktree");
    let other = worktrees.join("other");
    git(
        &repository.root,
        &[
            "worktree",
            "add",
            "--detach",
            other.to_str().unwrap(),
            "HEAD",
        ],
    );
    fs::write(worktrees.join("notes"), "keep").unwrap();
    let status = repository.run(&repository.root, &["status"]);
    let status = String::from_utf8(status.stdout).unwrap();
    assert!(status.contains("worker-1"));
    assert!(!status.contains("other"));
    assert_eq!(
        repository.output(&repository.root, &["list"]).status.code(),
        Some(2)
    );
    repository.run(&repository.root, &["clean"]);
    assert!(other.join(".git").is_file());
    assert_eq!(fs::read(worktrees.join("notes")).unwrap(), b"keep");
}
