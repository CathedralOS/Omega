// Materializes a retained `BuildStagedOutputTree` into an existing empty concrete
// host directory (`materialize_retained_tree`) and verifies retained tree
// invariants (`checked_retained_commitment`), rejecting executable modes and
// symlinks cleanly on non-Unix hosts instead of dropping their semantics.

#[cfg(windows)]
use crate::build_output::portable_paths::canonical_relative_path;
use crate::build_output::portable_paths::{
    validate_canonical_symlink_target, validate_portable_component,
};
use crate::build_output::staged_output_tree::{
    MAX_STAGED_OUTPUT_ENTRIES, MAX_STAGED_OUTPUT_PATH_BYTES, MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES,
    commitment_for_retained_entries,
};
use crate::build_output::staged_output_tree::{
    RetainedStagedOutputEntry, RetainedStagedOutputEntryKind,
};
use crate::build_output::{
    BuildStagedOutputMaterializationError, BuildStagedOutputTree, BuildStagedOutputTreeCommitment,
};
use diagnostics::Diagnostic;
use platform_custody::capability::{
    ambient_authority,
    fs::{Dir, FollowSymlinks, OpenOptions as CapabilityOpenOptions},
};
use std::io::Write;
use std::path::{Path, PathBuf};

pub(crate) fn materialize_retained_tree(
    tree: &BuildStagedOutputTree,
    destination: &Path,
) -> Result<BuildStagedOutputTreeCommitment, BuildStagedOutputMaterializationError> {
    let destination_dir = open_empty_destination(destination)?;

    for entry in &tree.entries {
        let relative = retained_native_path(&entry.relative_path)?;
        let path = destination.join(&relative);
        match &entry.kind {
            RetainedStagedOutputEntryKind::Directory => {
                destination_dir.create_dir(&relative).map_err(|error| {
                    materialization_error(format!(
                        "cannot create staged-output directory `{}`: {error}",
                        path.display()
                    ))
                })?;
            }
            RetainedStagedOutputEntryKind::File { bytes, executable } => {
                let mut options = CapabilityOpenOptions::new();
                options
                    .write(true)
                    .create_new(true)
                    .follow(FollowSymlinks::No);
                let mut file = destination_dir
                    .open_with(&relative, &options)
                    .map_err(|error| {
                        materialization_error(format!(
                            "cannot create staged-output file `{}`: {error}",
                            path.display()
                        ))
                    })?
                    .into_std();
                file.write_all(bytes).map_err(|error| {
                    materialization_error(format!(
                        "cannot write staged-output file `{}`: {error}",
                        path.display()
                    ))
                })?;
                set_materialized_file_mode(&file, &path, *executable)?;
            }
            RetainedStagedOutputEntryKind::Symlink { target } => {
                create_materialized_symlink(&destination_dir, &relative, target, &path)?;
            }
        }
    }

    Ok(tree.commitment)
}

pub(crate) fn checked_retained_commitment(
    entries: &[RetainedStagedOutputEntry],
) -> Result<BuildStagedOutputTreeCommitment, BuildStagedOutputMaterializationError> {
    if entries.len() > MAX_STAGED_OUTPUT_ENTRIES {
        return Err(materialization_error(format!(
            "retained staged-output tree exceeds its {MAX_STAGED_OUTPUT_ENTRIES}-entry ceiling"
        )));
    }
    let mut previous_path: Option<&[u8]> = None;
    let mut last_verified_parent: Option<&[u8]> = None;
    let mut total_path_bytes = 0usize;
    for (entry_index, entry) in entries.iter().enumerate() {
        if previous_path.is_some_and(|previous| previous >= entry.relative_path.as_slice()) {
            return Err(materialization_error(
                "retained staged-output paths are not in strict canonical order",
            ));
        }
        previous_path = Some(&entry.relative_path);
        let spelling = validate_canonical_relative_bytes(&entry.relative_path)?;
        total_path_bytes =
            reserve_materialization_path_bytes(total_path_bytes, entry.relative_path.len())?;

        if let Some(separator) = entry.relative_path.iter().rposition(|byte| *byte == b'/') {
            let parent = &entry.relative_path[..separator];
            // Consecutive siblings share a parent in canonical order, so caching
            // the last confirmed directory skips the binary search on runs of siblings.
            if last_verified_parent != Some(parent) {
                let has_directory_parent = lookup_sorted_by(&entries[..entry_index], |candidate| {
                    candidate.relative_path.as_slice().cmp(parent)
                })
                .is_some_and(|parent_index| {
                    matches!(
                        entries[parent_index].kind,
                        RetainedStagedOutputEntryKind::Directory
                    )
                });
                if !has_directory_parent {
                    return Err(materialization_error(format!(
                        "retained staged-output entry `{}` has a missing or non-directory parent",
                        String::from_utf8_lossy(&entry.relative_path)
                    )));
                }
                last_verified_parent = Some(parent);
            }
        }
        if matches!(entry.kind, RetainedStagedOutputEntryKind::Directory) {
            last_verified_parent = Some(entry.relative_path.as_slice());
        }

        match &entry.kind {
            RetainedStagedOutputEntryKind::Directory => {}
            RetainedStagedOutputEntryKind::File { bytes, .. } => {
                let length = u64::try_from(bytes.len()).map_err(|_| {
                    materialization_error("retained staged-output file length exceeds u64")
                })?;
                if length > MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES {
                    return Err(materialization_error(format!(
                        "retained staged-output file exceeds its {MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES}-byte object ceiling"
                    )));
                }
            }
            RetainedStagedOutputEntryKind::Symlink { target } => {
                validate_canonical_symlink_target(
                    target,
                    &entry.relative_path,
                    Path::new(spelling),
                )
                .map_err(materialization_diagnostics)?;
                total_path_bytes =
                    reserve_materialization_path_bytes(total_path_bytes, target.len())?;
            }
        }
    }
    commitment_for_retained_entries(entries).ok_or_else(|| {
        materialization_error(format!(
            "retained staged-output tree exceeds its {MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES}-byte unique-content ceiling"
        ))
    })
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

#[cfg(test)]
pub(crate) fn validate_retained_tree(
    tree: &BuildStagedOutputTree,
) -> Result<(), BuildStagedOutputMaterializationError> {
    if checked_retained_commitment(&tree.entries)? != tree.commitment {
        return Err(materialization_error(
            "retained staged-output content disagrees with its commitment",
        ));
    }
    for entry in &tree.entries {
        match &entry.kind {
            RetainedStagedOutputEntryKind::Directory => {}
            RetainedStagedOutputEntryKind::File { executable, .. } => {
                validate_retained_executable_mode(*executable)?
            }
            RetainedStagedOutputEntryKind::Symlink { .. } => {
                validate_retained_symlink_materialization()?
            }
        }
    }
    Ok(())
}

fn open_empty_destination(
    destination: &Path,
) -> Result<Dir, BuildStagedOutputMaterializationError> {
    let metadata = std::fs::symlink_metadata(destination).map_err(|error| {
        materialization_error(format!(
            "cannot inspect staged-output destination `{}`: {error}",
            destination.display()
        ))
    })?;
    if metadata.file_type().is_symlink() || !metadata.is_dir() {
        return Err(materialization_error(format!(
            "staged-output destination `{}` must be an existing concrete directory",
            destination.display()
        )));
    }
    let destination_dir =
        Dir::open_ambient_dir(destination, ambient_authority()).map_err(|error| {
            materialization_error(format!(
                "cannot open staged-output destination `{}`: {error}",
                destination.display()
            ))
        })?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let opened = destination_dir.dir_metadata().map_err(|error| {
            materialization_error(format!(
                "cannot inspect opened staged-output destination `{}`: {error}",
                destination.display()
            ))
        })?;
        if opened.dev() != metadata.dev() || opened.ino() != metadata.ino() {
            return Err(materialization_error(format!(
                "staged-output destination `{}` changed while opening",
                destination.display()
            )));
        }
    }
    let mut children = destination_dir.entries().map_err(|error| {
        materialization_error(format!(
            "cannot enumerate staged-output destination `{}`: {error}",
            destination.display()
        ))
    })?;
    if let Some(entry) = children.next() {
        return match entry {
            Ok(_) => Err(materialization_error(format!(
                "staged-output destination `{}` must be empty",
                destination.display()
            ))),
            Err(error) => Err(materialization_error(format!(
                "cannot enumerate staged-output destination `{}`: {error}",
                destination.display()
            ))),
        };
    }
    Ok(destination_dir)
}

fn validate_canonical_relative_bytes(
    relative_path: &[u8],
) -> Result<&str, BuildStagedOutputMaterializationError> {
    let spelling = std::str::from_utf8(relative_path)
        .map_err(|_| materialization_error("retained staged-output path is not canonical UTF-8"))?;
    if spelling.is_empty() || spelling.starts_with('/') || spelling.ends_with('/') {
        return Err(materialization_error(
            "retained staged-output path is not a nonempty relative slash path",
        ));
    }
    let diagnostic_path = Path::new(spelling);
    for component in spelling.split('/') {
        validate_portable_component(component.as_bytes(), diagnostic_path)
            .map_err(materialization_diagnostics)?;
    }
    Ok(spelling)
}

pub(crate) fn retained_native_path(
    relative_path: &[u8],
) -> Result<PathBuf, BuildStagedOutputMaterializationError> {
    let spelling = validate_canonical_relative_bytes(relative_path)?;
    #[cfg(not(windows))]
    {
        Ok(PathBuf::from(spelling))
    }
    #[cfg(windows)]
    {
        let mut native = PathBuf::with_capacity(spelling.len());
        for component in spelling.split('/') {
            native.push(component);
        }
        let canonical =
            canonical_relative_path(&native, &native).map_err(materialization_diagnostics)?;
        if canonical != relative_path {
            return Err(materialization_error(
                "retained staged-output path is not canonical",
            ));
        }
        Ok(native)
    }
}

#[cfg(unix)]
fn retained_symlink_target(
    target: &[u8],
) -> Result<PathBuf, BuildStagedOutputMaterializationError> {
    let spelling = std::str::from_utf8(target).map_err(|_| {
        materialization_error("retained staged-output symlink target is not canonical UTF-8")
    })?;
    Ok(PathBuf::from(spelling))
}

fn reserve_materialization_path_bytes(
    current: usize,
    additional: usize,
) -> Result<usize, BuildStagedOutputMaterializationError> {
    current
        .checked_add(additional)
        .filter(|total| *total <= MAX_STAGED_OUTPUT_PATH_BYTES)
        .ok_or_else(|| {
            materialization_error(format!(
                "retained staged-output tree exceeds its {MAX_STAGED_OUTPUT_PATH_BYTES}-byte path and symlink-target ceiling"
            ))
        })
}

#[cfg(not(unix))]
fn reject_unsupported_executable_mode(
    executable: bool,
) -> Result<(), BuildStagedOutputMaterializationError> {
    if executable {
        Err(materialization_error(
            "this host cannot represent retained executable file mode",
        ))
    } else {
        Ok(())
    }
}

#[cfg(all(test, unix))]
fn validate_retained_executable_mode(
    _executable: bool,
) -> Result<(), BuildStagedOutputMaterializationError> {
    Ok(())
}

#[cfg(all(test, not(unix)))]
fn validate_retained_executable_mode(
    executable: bool,
) -> Result<(), BuildStagedOutputMaterializationError> {
    reject_unsupported_executable_mode(executable)
}

#[cfg(unix)]
fn set_materialized_file_mode(
    file: &std::fs::File,
    path: &Path,
    executable: bool,
) -> Result<(), BuildStagedOutputMaterializationError> {
    use std::os::unix::fs::PermissionsExt;
    let mode = if executable { 0o755 } else { 0o644 };
    file.set_permissions(std::fs::Permissions::from_mode(mode))
        .map_err(|error| {
            materialization_error(format!(
                "cannot set staged-output file mode for `{}`: {error}",
                path.display()
            ))
        })
}

#[cfg(not(unix))]
fn set_materialized_file_mode(
    _file: &std::fs::File,
    _path: &Path,
    executable: bool,
) -> Result<(), BuildStagedOutputMaterializationError> {
    reject_unsupported_executable_mode(executable)
}

#[cfg(all(test, unix))]
fn validate_retained_symlink_materialization() -> Result<(), BuildStagedOutputMaterializationError>
{
    Ok(())
}

#[cfg(all(test, not(unix)))]
fn validate_retained_symlink_materialization() -> Result<(), BuildStagedOutputMaterializationError>
{
    Err(materialization_error(
        "this host cannot faithfully materialize retained symlink kind",
    ))
}

#[cfg(unix)]
fn create_materialized_symlink(
    destination_dir: &Dir,
    relative: &Path,
    target: &[u8],
    path: &Path,
) -> Result<(), BuildStagedOutputMaterializationError> {
    let target = retained_symlink_target(target)?;
    destination_dir
        .symlink_contents(&target, relative)
        .map_err(|error| {
            materialization_error(format!(
                "cannot create staged-output symlink `{}`: {error}",
                path.display()
            ))
        })
}

#[cfg(not(unix))]
fn create_materialized_symlink(
    _destination_dir: &Dir,
    _relative: &Path,
    _target: &[u8],
    path: &Path,
) -> Result<(), BuildStagedOutputMaterializationError> {
    Err(materialization_error(format!(
        "this host cannot materialize staged-output symlink `{}`",
        path.display()
    )))
}

fn materialization_diagnostics(
    diagnostics: Vec<Diagnostic>,
) -> BuildStagedOutputMaterializationError {
    materialization_error(diagnostics::join_messages(&diagnostics))
}

fn materialization_error(message: impl Into<Box<str>>) -> BuildStagedOutputMaterializationError {
    BuildStagedOutputMaterializationError {
        message: message.into(),
    }
}
