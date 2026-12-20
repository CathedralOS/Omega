/*
Support module for `worktree` and `provenance`: records where a checkout's
current work interval started (`<git-dir>/omega-work-interval.json`) so
attribution boundaries stay independent of remote refs and rewritten commits.
*/

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

const FILE: &str = "omega-work-interval.json";

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WorkInterval {
    version: u32,       // Schema version; currently must be `1`.
    source: String,     // Exact 40- or 64-hex commit OID of `HEAD` when the interval began.
    started_epoch: i64, // Positive Unix timestamp in seconds; never carries model counts.
}

fn git(root: &Path, arguments: &[&str]) -> Result<String, String> {
    let output = Command::new("git")
        .args(arguments)
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("cannot inspect work interval source: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "cannot inspect work interval source: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    String::from_utf8(output.stdout)
        .map(|text| text.trim().to_owned())
        .map_err(|error| format!("work interval source is not UTF-8: {error}"))
}

fn directory(root: &Path) -> Result<PathBuf, String> {
    let directory = PathBuf::from(git(root, &["rev-parse", "--absolute-git-dir"])?);
    if !directory.is_absolute() {
        return Err("work interval Git directory is not absolute".to_owned());
    }
    Ok(directory)
}

fn validate(root: &Path, interval: &WorkInterval) -> Result<(), String> {
    if interval.version != 1
        || interval.started_epoch <= 0
        || !matches!(interval.source.len(), 40 | 64)
        || !interval.source.bytes().all(|byte| byte.is_ascii_hexdigit())
    {
        return Err("invalid work interval source identity or version".to_owned());
    }
    let resolved = git(
        root,
        &[
            "rev-parse",
            "--verify",
            &format!("{}^{{commit}}", interval.source),
        ],
    )?;
    if resolved != interval.source {
        return Err("work interval source does not name its exact commit".to_owned());
    }
    Ok(())
}

fn write(root: &Path, interval: &WorkInterval) -> Result<(), String> {
    validate(root, interval)?;
    let path = directory(root)?.join(FILE);
    let bytes = serde_json::to_vec(interval)
        .map_err(|error| format!("cannot encode work interval: {error}"))?;
    static NEXT_TEMP: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let sequence = NEXT_TEMP.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let unique = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|error| format!("cannot read work interval clock: {error}"))?
        .as_nanos();
    let temporary = path.with_extension(format!("tmp-{}-{unique}-{sequence}", std::process::id()));
    fs::write(&temporary, bytes)
        .map_err(|error| format!("cannot record work interval {}: {error}", path.display()))?;
    if let Err(error) = fs::rename(&temporary, &path) {
        let _ = fs::remove_file(&temporary);
        return Err(format!(
            "cannot publish work interval {}: {error}",
            path.display()
        ));
    }
    Ok(())
}

/// Start a new attribution interval without changing HEAD, files or pool lease.
pub(crate) fn begin(root: &Path) -> Result<(), String> {
    let source = git(root, &["rev-parse", "--verify", "HEAD^{commit}"])?;
    let started_epoch = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|error| format!("cannot read work interval clock: {error}"))?
        .as_secs();
    let started_epoch = i64::try_from(started_epoch)
        .map_err(|_| "work interval clock is out of range".to_owned())?;
    write(
        root,
        &WorkInterval {
            version: 1,
            source,
            started_epoch,
        },
    )
}

pub(crate) fn clear(root: &Path) -> Result<(), String> {
    let path = directory(root)?.join(FILE);
    match fs::remove_file(&path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(format!(
            "cannot clear work interval {}: {error}",
            path.display()
        )),
    }
}

/// Neither remote refs nor rewritten topic commits can move the recorded boundary.
pub(crate) fn since_epoch(root: &Path) -> Result<i64, String> {
    let path = directory(root)?.join(FILE);
    let bytes = fs::read(&path)
        .map_err(|error| format!("cannot read work interval {}: {error}", path.display()))?;
    let interval = serde_json::from_slice::<WorkInterval>(&bytes)
        .map_err(|error| format!("invalid work interval {}: {error}", path.display()))?;
    validate(root, &interval)?;
    Ok(interval.started_epoch)
}
