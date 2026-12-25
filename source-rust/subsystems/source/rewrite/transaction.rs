// Durable multi-file rewrite commit journal with concurrent-edit detection and rollback recovery.

use platform_custody::capability::{
    ambient_authority,
    fs::{Dir as CapabilityDir, FollowSymlinks, OpenOptions as CapabilityOpenOptions},
};
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

const RECOVERY_DIR_NAME: &str = ".omega-rewrite-recovery";
const MANIFEST_NAME: &str = "manifest.txt";
const MAX_STACK_BACKUP_INDEX: usize = 999_999;
pub(super) static TEMP_FILE_COUNTER: AtomicU64 = AtomicU64::new(0);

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

fn split_parent_and_normal_file_name<'a>(
    path: &'a Path,
    description: &str,
) -> std::io::Result<(&'a Path, &'a OsStr)> {
    let raw_text = path.to_str().unwrap_or("");
    if raw_text == "."
        || raw_text.ends_with(['/', '\\'])
        || raw_text.ends_with("/.")
        || raw_text.ends_with("\\.")
    {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{description} must end in a normal file name"),
        ));
    }
    let Some(Component::Normal(file_name)) = path.components().next_back() else {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{description} must end in a normal file name"),
        ));
    };
    let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    Ok((parent, file_name))
}

// Open `path` only if it is a regular non-symlink file, anchoring on the parent
// directory handle with no-follow and non-blocking flags and re-verifying file
// kind and object identity after opening to catch TOCTOU swaps and raced FIFOs.
fn open_regular_file(path: &Path, description: &str) -> std::io::Result<File> {
    let (parent, file_name) = split_parent_and_normal_file_name(path, description)?;
    let parent_dir = CapabilityDir::open_ambient_dir(parent, ambient_authority())?;
    let link_meta = parent_dir.symlink_metadata(file_name)?;
    if link_meta.is_symlink() || !link_meta.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{description} is not a regular file"),
        ));
    }
    let mut open_options = CapabilityOpenOptions::new();
    open_options
        .read(true)
        .follow(FollowSymlinks::No)
        .nonblock(true);
    let capability_file = parent_dir.open_with(file_name, &open_options)?;
    let opened_meta = capability_file.metadata()?;
    if !opened_meta.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{description} is not a regular file"),
        ));
    }
    #[cfg(unix)]
    {
        if (opened_meta.dev(), opened_meta.ino()) != (link_meta.dev(), link_meta.ino()) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("{description} changed while opening"),
            ));
        }
    }
    #[cfg(windows)]
    {
        if let (Some(link_volume), Some(link_index), Some(open_volume), Some(open_index)) = (
            link_meta.volume_serial_number(),
            link_meta.file_index(),
            opened_meta.volume_serial_number(),
            opened_meta.file_index(),
        ) && (open_volume, open_index) != (link_volume, link_index)
        {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("{description} changed while opening"),
            ));
        }
    }
    Ok(capability_file.into_std())
}

// A short read is not EOF. After matching the last expected byte, one more
// read distinguishes an unchanged file from one that grew during analysis.
fn matches_original(
    path: &Path,
    mut remaining: &[u8],
    scratch: &mut [u8; 8192],
) -> std::io::Result<bool> {
    let mut file = open_regular_file(path, "rewrite target")?;
    loop {
        let count = match file.read(scratch) {
            Ok(0) => return Ok(remaining.is_empty()),
            Ok(count) => count,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        };
        let Some(rest) = remaining.strip_prefix(&scratch[..count]) else {
            return Ok(false);
        };
        remaining = rest;
    }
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
    match fs::symlink_metadata(&dir) {
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Ok(_) | Err(_) => Some(dir),
    }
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
            || (cfg!(windows) && byte == b':')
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

fn canonicalize_root_dir(root_dir: &Path) -> Result<PathBuf, String> {
    fs::canonicalize(root_dir).map_err(|error| {
        format!(
            "cannot resolve writable rewrite root {}: {error}",
            root_dir.display()
        )
    })
}

// Resolve `target_path` and verify it names a regular (non-symlink) file strictly inside
// `canonical_root` and outside the recovery journal directory itself.
fn resolve_target_within_root(
    canonical_root: &Path,
    canonical_journal: &Path,
    target_path: &Path,
    require_existing_file: bool,
) -> Result<PathBuf, String> {
    let canonical_target = match fs::symlink_metadata(target_path) {
        Ok(metadata) => {
            if metadata.file_type().is_symlink() {
                return Err(format!(
                    "rewrite target path {} must not be a symbolic link",
                    target_path.display()
                ));
            }
            if !metadata.file_type().is_file() {
                return Err(format!(
                    "rewrite target path {} is not a regular file",
                    target_path.display()
                ));
            }
            fs::canonicalize(target_path).map_err(|error| {
                format!(
                    "cannot resolve rewrite target path {}: {error}",
                    target_path.display()
                )
            })?
        }
        Err(error) if !require_existing_file && error.kind() == std::io::ErrorKind::NotFound => {
            let raw_text = target_path.to_str().unwrap_or("");
            if raw_text == "."
                || raw_text.ends_with(['/', '\\'])
                || raw_text.ends_with("/.")
                || raw_text.ends_with("\\.")
            {
                return Err(format!(
                    "rewrite target path {} must end in a normal file name",
                    target_path.display()
                ));
            }
            let Some(Component::Normal(file_name)) = target_path.components().next_back() else {
                return Err(format!(
                    "rewrite target path {} must end in a normal file name",
                    target_path.display()
                ));
            };
            let parent = target_path
                .parent()
                .filter(|dir| !dir.as_os_str().is_empty())
                .unwrap_or(canonical_root);
            let canonical_parent = fs::canonicalize(parent).map_err(|parent_error| {
                format!(
                    "cannot resolve parent directory of rewrite target path {}: {parent_error}",
                    target_path.display()
                )
            })?;
            canonical_parent.join(file_name)
        }
        Err(error) => {
            return Err(format!(
                "cannot inspect rewrite target path {}: {error}",
                target_path.display()
            ));
        }
    };

    if !canonical_target.starts_with(canonical_root)
        || canonical_target == canonical_root
        || canonical_target.starts_with(canonical_journal)
    {
        return Err(format!(
            "rewrite target path {} escapes writable root {}",
            target_path.display(),
            canonical_root.display()
        ));
    }
    Ok(canonical_target)
}

struct RecoveryEntry<'manifest> {
    backup_name: &'manifest str,
    target: PathBuf,
}

fn first_duplicate<'value, T: Ord + ?Sized>(
    items: impl IntoIterator<Item = &'value T>,
) -> Option<(usize, &'value T)> {
    let mut indexed: Vec<(&'value T, usize)> = items
        .into_iter()
        .enumerate()
        .map(|(index, item)| (item, index))
        .collect();
    indexed.sort_unstable_by(|left, right| left.0.cmp(right.0).then_with(|| left.1.cmp(&right.1)));
    let mut first: Option<(usize, &'value T)> = None;
    for pair in indexed.windows(2) {
        if pair[0].0 == pair[1].0 {
            let duplicate_index = pair[1].1;
            if first.is_none_or(|(best, _)| duplicate_index < best) {
                first = Some((duplicate_index, pair[1].0));
            }
        }
    }
    first
}

fn recovery_entries<'manifest>(
    manifest: &'manifest str,
    manifest_path: &Path,
    canonical_root: &Path,
    canonical_journal: &Path,
) -> Result<Vec<RecoveryEntry<'manifest>>, String> {
    let lines = manifest.lines().filter(|line| !line.is_empty());
    let count = lines.clone().count();
    if count == 0 {
        return Err(format!(
            "corrupted rewrite recovery manifest {}: manifest contains no entries",
            manifest_path.display()
        ));
    }
    let mut entries = Vec::with_capacity(count);
    for line in lines {
        let Some((backup_name, target_path)) = parse_manifest_entry(line) else {
            return Err(format!(
                "corrupted rewrite recovery manifest entry in {}",
                manifest_path.display()
            ));
        };
        // Committed journals use absolute paths. Resolve relative rows from the
        // same writable root even when recovery runs from another directory.
        let path = Path::new(target_path);
        let rooted;
        let path = if path.is_absolute() {
            path
        } else {
            rooted = canonical_root.join(path);
            &rooted
        };
        let target = resolve_target_within_root(canonical_root, canonical_journal, path, false)
            .map_err(|error| {
                format!(
                    "corrupted rewrite recovery manifest entry in {}: {error}",
                    manifest_path.display()
                )
            })?;
        entries.push(RecoveryEntry {
            backup_name,
            target,
        });
    }
    if let Some((_, backup_name)) = first_duplicate(entries.iter().map(|entry| entry.backup_name)) {
        return Err(format!(
            "corrupted rewrite recovery manifest entry in {}: duplicate backup {backup_name}",
            manifest_path.display()
        ));
    }
    if let Some((_, target)) = first_duplicate(entries.iter().map(|entry| entry.target.as_path())) {
        return Err(format!(
            "corrupted rewrite recovery manifest entry in {}: duplicate target {}",
            manifest_path.display(),
            target.display()
        ));
    }
    Ok(entries)
}

fn append_regular_backup(path: &Path, originals: &mut Vec<u8>) -> Result<(), String> {
    open_regular_file(path, "rewrite recovery backup")
        .and_then(|mut file| file.read_to_end(originals))
        .map_err(|error| {
            format!(
                "cannot read rewrite recovery backup {}: {error}",
                path.display()
            )
        })?;
    Ok(())
}

/// Roll back an interrupted rewrite transaction from its durable journal,
/// restoring every original file and removing the recovery directory.
pub fn rollback_recovery_journal(root_dir: &Path) -> Result<usize, String> {
    let dir = root_dir.join(RECOVERY_DIR_NAME);
    let dir_metadata = match fs::symlink_metadata(&dir) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(0),
        Err(error) => {
            return Err(format!(
                "cannot inspect rewrite recovery journal {}: {error}",
                dir.display()
            ));
        }
    };
    if dir_metadata.file_type().is_symlink() || !dir_metadata.file_type().is_dir() {
        return Err(format!(
            "rewrite recovery journal {} must be a directory and not a symbolic link",
            dir.display()
        ));
    }
    let canonical_root = canonicalize_root_dir(root_dir)?;
    let canonical_journal = canonical_root.join(RECOVERY_DIR_NAME);
    let canonical_journal_meta = fs::symlink_metadata(&canonical_journal).map_err(|error| {
        format!(
            "cannot inspect rewrite recovery journal {}: {error}",
            canonical_journal.display()
        )
    })?;
    if canonical_journal_meta.file_type().is_symlink()
        || !canonical_journal_meta.file_type().is_dir()
    {
        return Err(format!(
            "rewrite recovery journal {} must be a directory and not a symbolic link",
            canonical_journal.display()
        ));
    }
    let manifest_path = canonical_journal.join(MANIFEST_NAME);
    let mut manifest_file = open_regular_file(&manifest_path, "rewrite recovery manifest")
        .map_err(|error| {
            format!(
                "corrupted rewrite recovery manifest {}: {error}",
                manifest_path.display()
            )
        })?;
    let mut manifest = String::new();
    manifest_file
        .read_to_string(&mut manifest)
        .map_err(|error| {
            format!(
                "cannot read rewrite recovery manifest {}: {error}",
                manifest_path.display()
            )
        })?;

    let entries = recovery_entries(
        &manifest,
        &manifest_path,
        &canonical_root,
        &canonical_journal,
    )?;

    // Read all originals before writing any target. Each pair of adjacent
    // offsets bounds one file, including empty files with equal offsets.
    let mut originals = Vec::new();
    let mut offsets = Vec::with_capacity(entries.len() + 1);
    let mut backup_path = canonical_journal.clone();
    offsets.push(0);
    for entry in &entries {
        backup_path.push(entry.backup_name);
        append_regular_backup(&backup_path, &mut originals)?;
        offsets.push(originals.len());
        backup_path.pop();
    }
    for (entry, bounds) in entries.iter().zip(offsets.windows(2)) {
        write_and_sync_atomic(&entry.target, &originals[bounds[0]..bounds[1]])?;
    }
    fs::remove_dir_all(&canonical_journal).map_err(|error| {
        format!(
            "cannot remove completed rewrite recovery directory {}: {error}",
            canonical_journal.display()
        )
    })?;
    Ok(entries.len())
}

/// Commit a set of validated file rewrites as one logical transaction:
/// 1. Refuses if a previous unfinished recovery journal exists under `root_dir`.
/// 2. Validates manifest-safe target paths, root containment, uniqueness, and
///    re-reads every target file to verify it still matches `original_bytes`
///    exactly (refusing concurrent edits).
/// 3. Persists synced backup copies + manifest atomically under
///    `<root_dir>/.omega-rewrite-recovery/`.
/// 4. Atomically writes and syncs every updated file; if any write fails,
///    restores every original file from the backup journal before returning.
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

    let canonical_root = canonicalize_root_dir(root_dir)?;
    let canonical_journal = canonical_root.join(RECOVERY_DIR_NAME);

    // Validate manifest-safe paths, containment, uniqueness, and check every file
    // for intervening concurrent edits before creating the recovery journal on disk.
    let mut validated_targets: Vec<PathBuf> = Vec::with_capacity(commits.len());
    let mut manifest_byte_capacity = 0usize;
    let mut scratch = [0u8; 8192];
    for file_edit in commits {
        let _ = validate_manifest_target_path(&file_edit.path)?;
        let canonical_target =
            resolve_target_within_root(&canonical_root, &canonical_journal, &file_edit.path, true)?;
        let canonical_target_text = validate_manifest_target_path(&canonical_target)?;
        let unchanged =
            matches_original(&canonical_target, &file_edit.original_bytes, &mut scratch).map_err(
                |error| {
                    format!(
                        "cannot verify current contents of {} before rewrite commit: {error}",
                        file_edit.path.display()
                    )
                },
            )?;
        if !unchanged {
            return Err(format!(
                "concurrent edit detected in {}; refusing to overwrite modified file",
                file_edit.path.display()
            ));
        }
        manifest_byte_capacity = manifest_byte_capacity
            .saturating_add(20)
            .saturating_add(canonical_target_text.len());
        validated_targets.push(canonical_target);
    }
    if let Some((duplicate_index, _)) =
        first_duplicate(validated_targets.iter().map(PathBuf::as_path))
    {
        return Err(format!(
            "duplicate rewrite target path {} in commit batch",
            commits[duplicate_index].path.display()
        ));
    }

    let journal_dir = canonical_journal;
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
    for (backup_index, (file_edit, canonical_target)) in
        commits.iter().zip(validated_targets.iter()).enumerate()
    {
        let canonical_target_text = canonical_target
            .to_str()
            .expect("canonical target path validated as UTF-8");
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
        if let Err(error) = write_and_sync_atomic(&backup_path, &file_edit.original_bytes) {
            let _ = fs::remove_dir_all(&journal_dir);
            return Err(error);
        }
        backup_path.pop();
        manifest.push_str(backup_name);
        manifest.push('\t');
        manifest.push_str(canonical_target_text);
        manifest.push('\n');
    }
    backup_path.push(MANIFEST_NAME);
    if let Err(error) = write_and_sync_atomic(&backup_path, manifest.as_bytes()) {
        let _ = fs::remove_dir_all(&journal_dir);
        return Err(error);
    }

    // Apply all edits atomically; roll back every original on any write failure.
    for (file_edit, canonical_target) in commits.iter().zip(validated_targets.iter()) {
        if let Err(write_error) =
            write_and_sync_atomic(canonical_target, file_edit.updated_text.as_bytes())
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

// Write to a unique sibling temp file via an open parent directory handle, fsync
// it, preserve existing permissions, and atomically rename into place so crashes
// never leave truncated manifests or targets and symlink races cannot redirect writes.
fn write_and_sync_atomic(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let (parent, file_name) = split_parent_and_normal_file_name(path, "rewrite target path")
        .map_err(|error| {
            format!(
                "cannot inspect rewrite target path {}: {error}",
                path.display()
            )
        })?;
    let parent_dir =
        CapabilityDir::open_ambient_dir(parent, ambient_authority()).map_err(|error| {
            format!(
                "cannot open parent directory for rewrite target path {}: {error}",
                path.display()
            )
        })?;
    let existing_permissions = match parent_dir.symlink_metadata(file_name) {
        Ok(meta) => {
            if meta.is_symlink() || !meta.is_file() {
                return Err(format!(
                    "rewrite target path {} must be a regular file and not a symbolic link",
                    path.display()
                ));
            }
            Some(meta.permissions())
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => {
            return Err(format!(
                "cannot inspect rewrite target path {}: {error}",
                path.display()
            ));
        }
    };
    let pid = std::process::id();
    let mut create_options = CapabilityOpenOptions::new();
    create_options
        .write(true)
        .create_new(true)
        .follow(FollowSymlinks::No);

    let mut temp_name = String::new();
    let mut temp_file = None;
    for _ in 0..64 {
        let sequence = TEMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
        temp_name = format!(".omega-rewrite-tmp-{pid}-{sequence}");
        match parent_dir.open_with(&temp_name, &create_options) {
            Ok(file) => {
                temp_file = Some(file);
                break;
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => {
                return Err(format!(
                    "cannot create staging file for {}: {error}",
                    path.display()
                ));
            }
        }
    }
    let mut file = temp_file
        .ok_or_else(|| format!("cannot allocate unique staging file for {}", path.display()))?;

    let write_result = (|| -> Result<(), String> {
        file.write_all(bytes)
            .map_err(|error| format!("cannot write {}: {error}", path.display()))?;
        file.sync_all()
            .map_err(|error| format!("cannot sync {}: {error}", path.display()))?;
        if let Some(permissions) = existing_permissions {
            file.set_permissions(permissions).map_err(|error| {
                format!("cannot preserve permissions on {}: {error}", path.display())
            })?;
        }
        Ok(())
    })();

    drop(file);
    if let Err(error) = write_result {
        let _ = parent_dir.remove_file(&temp_name);
        return Err(error);
    }

    if let Err(error) = parent_dir.rename(&temp_name, &parent_dir, file_name) {
        #[cfg(windows)]
        #[allow(clippy::permissions_set_readonly_false)]
        if let Ok(mut permissions) = parent_dir
            .symlink_metadata(&temp_name)
            .map(|metadata| metadata.permissions())
            && permissions.readonly()
        {
            permissions.set_readonly(false);
            let _ = parent_dir.set_permissions(&temp_name, permissions);
        }
        let _ = parent_dir.remove_file(&temp_name);
        return Err(format!(
            "cannot atomically replace {}: {error}",
            path.display()
        ));
    }

    let _ = parent_dir.sync_all();

    Ok(())
}
