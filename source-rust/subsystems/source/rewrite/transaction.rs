// Durable multi-file rewrite commit journal with concurrent-edit detection and rollback recovery.

use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

const RECOVERY_DIR_NAME: &str = ".omega-rewrite-recovery";
const MANIFEST_NAME: &str = "manifest.txt";
const MAX_STACK_BACKUP_INDEX: usize = 999_999;

// Format `backup_000000.orig`..`backup_999999.orig` on the stack to avoid per-file heap
// formatting in the common case; callers fall back to a reusable `String` above 999,999.
fn format_backup_name_stack(backup_index: usize) -> Option<[u8; 18]> {
    if backup_index > MAX_STACK_BACKUP_INDEX {
        return None;
    }
    let mut name = *b"backup_000000.orig";
    let mut value = backup_index;
    for position in (7..13).rev() {
        name[position] = b'0' + (value % 10) as u8;
        value /= 10;
    }
    Some(name)
}

fn read_file_into(path: &Path, buffer: &mut Vec<u8>) -> std::io::Result<()> {
    buffer.clear();
    let mut file = File::open(path)?;
    file.read_to_end(buffer)?;
    Ok(())
}

/// One file participating in a logical rewrite commit.
#[derive(Debug, Clone)]
pub struct FileRewriteCommit {
    pub path: PathBuf,
    pub original_bytes: Vec<u8>, // Exact bytes observed at planning time; re-checked before writing to reject concurrent edits.
    pub updated_text: String,    // Full replacement text written and synced on commit.
}

/// Check whether an unfinished rewrite recovery journal exists under `root_dir`.
///
/// Per `wiki/spec/build/command_line.md#source-rewriting`, recovery must finish
/// or roll back before another rewrite can proceed.
pub fn pending_recovery_journal(root_dir: &Path) -> Option<PathBuf> {
    let dir = root_dir.join(RECOVERY_DIR_NAME);
    dir.exists().then_some(dir)
}

// Manifest lines are tab-delimited (`<backup_name>\t<target_path>\n`), so target paths
// cannot contain delimiters, control bytes, or non-UTF-8 sequences.
fn validate_manifest_target_path(path: &Path) -> Result<&str, String> {
    let Some(path_text) = path.to_str() else {
        return Err(format!(
            "cannot record non-UTF-8 rewrite target path {} in recovery manifest",
            path.display()
        ));
    };
    if path_text.is_empty()
        || path_text
            .bytes()
            .any(|byte| matches!(byte, b'\t' | b'\n' | b'\r' | b'\0'))
    {
        return Err(format!(
            "cannot record rewrite target path {} containing control or delimiter characters in recovery manifest",
            path.display()
        ));
    }
    Ok(path_text)
}

// Reject path separators, `.`, and `..` so a corrupted manifest can never direct rollback
// to read a backup file outside `.omega-rewrite-recovery/`.
fn validate_backup_name(backup_name: &str) -> bool {
    let bytes = backup_name.as_bytes();
    if bytes.is_empty() || bytes == b"." {
        return false;
    }
    let mut previous_was_dot = false;
    for &byte in bytes {
        if matches!(byte, b'/' | b'\\' | b'\t' | b'\n' | b'\r' | b'\0')
            || (previous_was_dot && byte == b'.')
        {
            return false;
        }
        previous_was_dot = byte == b'.';
    }
    true
}

fn parse_manifest_entry(line: &str) -> Option<(&str, &str)> {
    let (backup_name, target_path) = line.split_once('\t')?;
    if !validate_backup_name(backup_name)
        || target_path.is_empty()
        || target_path
            .bytes()
            .any(|byte| matches!(byte, b'\t' | b'\n' | b'\r' | b'\0'))
    {
        return None;
    }
    Some((backup_name, target_path))
}

/// Roll back an interrupted rewrite transaction from its durable journal,
/// restoring every original file and removing the recovery directory.
pub fn rollback_recovery_journal(root_dir: &Path) -> Result<usize, String> {
    let dir = root_dir.join(RECOVERY_DIR_NAME);
    if !dir.exists() {
        return Ok(0);
    }
    let manifest_path = dir.join(MANIFEST_NAME);
    let manifest = fs::read_to_string(&manifest_path).map_err(|error| {
        format!(
            "cannot read rewrite recovery manifest {}: {error}",
            manifest_path.display()
        )
    })?;
    let mut restored = 0usize;
    let mut backup_path = dir.clone();
    let mut original_bytes = Vec::new();
    for line in manifest.lines() {
        if line.is_empty() {
            continue;
        }
        let Some((backup_name, target_path)) = parse_manifest_entry(line) else {
            return Err(format!(
                "corrupted rewrite recovery manifest entry in {}",
                manifest_path.display()
            ));
        };
        backup_path.push(backup_name);
        let read_result = read_file_into(&backup_path, &mut original_bytes);
        if let Err(error) = read_result {
            return Err(format!(
                "cannot read rewrite recovery backup {}: {error}",
                backup_path.display()
            ));
        }
        backup_path.pop();
        write_and_sync(Path::new(target_path), &original_bytes)?;
        restored += 1;
    }
    fs::remove_dir_all(&dir).map_err(|error| {
        format!(
            "cannot remove completed rewrite recovery directory {}: {error}",
            dir.display()
        )
    })?;
    Ok(restored)
}

/// Commit a set of validated file rewrites as one logical transaction:
/// 1. Refuses if a previous unfinished recovery journal exists under `root_dir`.
/// 2. Validates manifest-safe target paths and re-reads every target file to
///    verify it still matches `original_bytes` exactly (refusing concurrent edits).
/// 3. Persists synced backup copies + manifest under `<root_dir>/.omega-rewrite-recovery/`.
/// 4. Writes and syncs every updated file; if any write fails, restores every
///    original file from the backup journal before returning the error.
/// 5. Removes the recovery directory once all writes succeed.
pub fn commit_file_edits(root_dir: &Path, commits: &[FileRewriteCommit]) -> Result<(), String> {
    if commits.is_empty() {
        return Ok(());
    }
    if let Some(journal) = pending_recovery_journal(root_dir) {
        return Err(format!(
            "unfinished rewrite recovery journal exists at {}; recover or roll back before running another rewrite",
            journal.display()
        ));
    }

    // Validate manifest-safe paths and check every file for intervening concurrent edits
    // before creating the recovery journal on disk.
    let mut validated_target_paths = Vec::with_capacity(commits.len());
    let mut manifest_byte_capacity = 0usize;
    let mut current_bytes = Vec::new();
    for file_edit in commits {
        let target_path_text = validate_manifest_target_path(&file_edit.path)?;
        read_file_into(&file_edit.path, &mut current_bytes).map_err(|error| {
            format!(
                "cannot verify current contents of {} before rewrite commit: {error}",
                file_edit.path.display()
            )
        })?;
        if current_bytes != file_edit.original_bytes {
            return Err(format!(
                "concurrent edit detected in {}; refusing to overwrite modified file",
                file_edit.path.display()
            ));
        }
        manifest_byte_capacity = manifest_byte_capacity
            .saturating_add(20)
            .saturating_add(target_path_text.len());
        validated_target_paths.push(target_path_text);
    }

    let journal_dir = root_dir.join(RECOVERY_DIR_NAME);
    fs::create_dir(&journal_dir).map_err(|error| {
        format!(
            "cannot create rewrite recovery journal {}: {error}",
            journal_dir.display()
        )
    })?;

    // Persist backups and manifest durably before modifying any original file.
    let mut manifest = String::with_capacity(manifest_byte_capacity);
    let mut backup_path = journal_dir.clone();
    let mut fallback_name = String::new();
    for (backup_index, (file_edit, target_path_text)) in commits
        .iter()
        .zip(validated_target_paths.iter())
        .enumerate()
    {
        let stack_name = format_backup_name_stack(backup_index);
        let backup_name: &str = match &stack_name {
            Some(bytes) => std::str::from_utf8(bytes).expect("ASCII backup name"),
            None => {
                fallback_name.clear();
                use std::fmt::Write as _;
                let _ = write!(&mut fallback_name, "backup_{backup_index:06}.orig");
                fallback_name.as_str()
            }
        };
        backup_path.push(backup_name);
        if let Err(error) = write_and_sync(&backup_path, &file_edit.original_bytes) {
            let _ = fs::remove_dir_all(&journal_dir);
            return Err(error);
        }
        backup_path.pop();
        manifest.push_str(backup_name);
        manifest.push('\t');
        manifest.push_str(target_path_text);
        manifest.push('\n');
    }
    backup_path.push(MANIFEST_NAME);
    if let Err(error) = write_and_sync(&backup_path, manifest.as_bytes()) {
        let _ = fs::remove_dir_all(&journal_dir);
        return Err(error);
    }

    // Apply all edits; roll back every original on any write failure.
    for file_edit in commits {
        if let Err(write_error) = write_and_sync(&file_edit.path, file_edit.updated_text.as_bytes())
        {
            let rollback_result = rollback_recovery_journal(root_dir);
            return match rollback_result {
                Ok(_) => Err(format!(
                    "rewrite commit failed and all original files were restored: {write_error}"
                )),
                Err(rollback_error) => Err(format!(
                    "rewrite commit failed ({write_error}) and rollback failed ({rollback_error}); recovery journal retained at {}",
                    journal_dir.display()
                )),
            };
        }
    }

    fs::remove_dir_all(&journal_dir).map_err(|error| {
        format!(
            "rewrites succeeded, but cleanup of recovery journal {} failed: {error}",
            journal_dir.display()
        )
    })?;
    Ok(())
}

fn write_and_sync(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let mut file = File::create(path)
        .map_err(|error| format!("cannot open {} for writing: {error}", path.display()))?;
    file.write_all(bytes)
        .map_err(|error| format!("cannot write {}: {error}", path.display()))?;
    file.sync_all()
        .map_err(|error| format!("cannot sync {}: {error}", path.display()))?;
    Ok(())
}
