// Physical host-directory capture for sponsored build outputs: walks the private
// output directory bound to a `FilesystemSponsor` once, enforces sponsor and crate
// ceilings, refuses symlinks, hard-link aliases (`nlink != 1`), and mid-read
// mutations, and seals the immutable `Arc<[u8]>` slices into `BuildStagedOutputTree`.

use crate::build_output::BuildStagedOutputTree;
use crate::build_output::portable_paths::{canonical_relative_path, reserve_path_bytes};
use crate::build_output::staged_output_tree::{
    MAX_STAGED_OUTPUT_ENTRIES, MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES, diagnostics, finish_commitment,
};
use crate::filesystem_authority::FilesystemSponsor;
use diagnostics::Diagnostic;
#[cfg(windows)]
use platform_custody::capability::fs::Metadata;
use platform_custody::capability::{
    ambient_authority,
    fs::{Dir, FollowSymlinks, OpenOptions as CapabilityOpenOptions},
};
use platform_custody::source_slab::SlabBytes;
#[cfg(not(windows))]
use std::fs::Metadata;
use std::io::Read;
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CapturedFileContent {
    pub(crate) executable: bool, // Always `false` on non-Unix hosts; derived from `mode & 0o111 != 0` on Unix.
    pub(crate) bytes: SlabBytes,
}
#[derive(Debug)]
pub(crate) enum StagedOutputEntryKind {
    Directory,
    File(CapturedFileContent),
}
#[derive(Debug)]
pub(crate) struct StagedOutputEntry {
    pub(crate) relative_path: Vec<u8>, // Canonical slash-separated relative path bytes under the sponsor root.
    pub(crate) kind: StagedOutputEntryKind,
}

pub fn capture(
    root: &Path,
    sponsor: &FilesystemSponsor,
) -> Result<BuildStagedOutputTree, Vec<Diagnostic>> {
    sponsor.bind_path(root).map_err(|error| {
        diagnostics(format!(
            "cannot bind build staged-output root `{}` to its sponsor: {error}",
            root.display()
        ))
    })?;
    let mut entries = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    let mut total_path_bytes = 0usize;
    let mut total_file_bytes = 0u64;
    let limits = sponsor
        .limits()
        .map_err(|error| diagnostics(format!("cannot read staged-output limits: {error}")))?;
    while let Some(directory) = pending.pop() {
        let metadata = std::fs::symlink_metadata(&directory).map_err(|error| {
            diagnostics(format!(
                "cannot inspect build staged-output directory `{}`: {error}",
                directory.display()
            ))
        })?;
        if metadata.file_type().is_symlink() || !metadata.is_dir() {
            return Err(diagnostics(format!(
                "build staged-output directory `{}` must be a concrete directory",
                directory.display()
            )));
        }
        // Open the directory handle so child opens stay bound to this directory
        // without following symlinks and Windows stats carry volume/index/nlink.
        let parent = Dir::open_ambient_dir(&directory, ambient_authority()).map_err(|error| {
            diagnostics(format!(
                "cannot open staged-output directory {}: {error}",
                directory.display()
            ))
        })?;
        let children = std::fs::read_dir(&directory).map_err(|error| {
            diagnostics(format!(
                "cannot enumerate build staged-output directory `{}`: {error}",
                directory.display()
            ))
        })?;
        for child in children {
            if entries.len() >= MAX_STAGED_OUTPUT_ENTRIES
                || u64::try_from(entries.len())
                    .map_or(true, |count| count >= limits.maximum_entries)
            {
                return Err(diagnostics(format!(
                    "build staged-output tree exceeds its {}-entry ceiling",
                    limits.maximum_entries.min(MAX_STAGED_OUTPUT_ENTRIES as u64)
                )));
            }
            let child = child.map_err(|error| {
                diagnostics(format!(
                    "cannot enumerate build staged-output entry: {error}"
                ))
            })?;
            let path = child.path();
            let relative = path.strip_prefix(root).map_err(|_| {
                diagnostics(format!(
                    "build staged-output entry `{}` escaped root `{}`",
                    path.display(),
                    root.display()
                ))
            })?;
            let relative_path = canonical_relative_path(relative, &path)?;
            total_path_bytes = reserve_path_bytes(total_path_bytes, relative_path.len())?;
            #[cfg(windows)]
            let metadata = parent.symlink_metadata(child.file_name());
            #[cfg(not(windows))]
            let metadata = std::fs::symlink_metadata(&path);
            let metadata = metadata.map_err(|error| {
                diagnostics(format!(
                    "cannot inspect build staged-output entry `{}`: {error}",
                    path.display()
                ))
            })?;
            let kind = if metadata.file_type().is_symlink() {
                return Err(diagnostics(format!(
                    "build staging does not permit symlink entry `{}`",
                    path.display()
                )));
            } else if metadata.is_dir() {
                pending.push(path);
                StagedOutputEntryKind::Directory
            } else if metadata.is_file() {
                let extent = metadata.len();
                if extent > limits.maximum_object_extent {
                    return Err(diagnostics(format!(
                        "build staged-output file `{}` exceeds its {}-byte object ceiling",
                        path.display(),
                        limits.maximum_object_extent
                    )));
                }
                total_file_bytes = total_file_bytes
                    .checked_add(extent)
                    .filter(|total| {
                        *total <= MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES
                            && *total <= limits.maximum_total_logical_bytes
                    })
                    .ok_or_else(|| {
                        diagnostics(format!(
                            "build staged-output tree exceeds its {}-byte ceiling",
                            limits
                                .maximum_total_logical_bytes
                                .min(MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES)
                        ))
                    })?;
                StagedOutputEntryKind::File(capture_file(
                    &parent,
                    &child.file_name(),
                    &relative_path,
                    &metadata,
                    extent,
                )?)
            } else {
                return Err(diagnostics(format!(
                    "build staged-output entry `{}` is not a regular file or directory",
                    path.display()
                )));
            };
            entries.push(StagedOutputEntry {
                relative_path,
                kind,
            });
        }
    }
    Ok(finish_commitment(entries))
}

fn open_captured_file(parent: &Dir, leaf: &std::ffi::OsStr) -> std::io::Result<std::fs::File> {
    let mut options = CapabilityOpenOptions::new();
    options.read(true).follow(FollowSymlinks::No).nonblock(true);
    Ok(parent.open_with(leaf, &options)?.into_std())
}

fn capture_file(
    parent: &Dir,
    leaf: &std::ffi::OsStr,
    relative_path: &[u8],
    path_metadata: &Metadata,
    expected_extent: u64,
) -> Result<CapturedFileContent, Vec<Diagnostic>> {
    let relative_path = String::from_utf8_lossy(relative_path);
    let mut file = open_captured_file(parent, leaf).map_err(|error| {
        diagnostics(format!(
            "cannot open build staged-output file `{}`: {error}",
            relative_path
        ))
    })?;
    let before = observe(&file).map_err(|error| {
        diagnostics(format!(
            "cannot inspect opened build staged-output file `{}`: {error}",
            relative_path
        ))
    })?;
    if !same_file_observation(path_metadata, &before) || before.len() != expected_extent {
        return Err(diagnostics(format!(
            "build staged-output file `{}` changed before content capture",
            relative_path
        )));
    }
    if !has_single_link(&before) {
        return Err(diagnostics(format!(
            "build staged-output file `{}` is a hard-link alias or lacks link-count custody",
            relative_path
        )));
    }
    let capacity = usize::try_from(expected_extent).map_err(|_| {
        diagnostics(format!(
            "build staged-output file `{}` is too large for this compiler host",
            relative_path
        ))
    })?;
    let mut bytes = Vec::with_capacity(capacity);
    let mut buffer = [0u8; 64 * 1024];
    loop {
        let count = match file.read(&mut buffer) {
            Ok(count) => count,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => {
                return Err(diagnostics(format!(
                    "cannot read build staged-output file `{}`: {error}",
                    relative_path
                )));
            }
        };
        if count == 0 {
            break;
        }
        let total = bytes
            .len()
            .checked_add(count)
            .filter(|length| *length <= capacity)
            .ok_or_else(|| {
                diagnostics(format!(
                    "build staged-output file `{}` grew during capture",
                    relative_path
                ))
            })?;
        bytes.extend_from_slice(&buffer[..count]);
        debug_assert_eq!(bytes.len(), total);
    }
    let after = observe(&file).map_err(|error| {
        diagnostics(format!(
            "cannot inspect captured build staged-output file `{}`: {error}",
            relative_path
        ))
    })?;
    if bytes.len() != capacity
        || !same_file_observation(&before, &after)
        || !has_single_link(&after)
    {
        return Err(diagnostics(format!(
            "build staged-output file `{}` changed during content capture",
            relative_path
        )));
    }
    Ok(CapturedFileContent {
        executable: is_executable(&before),
        bytes: SlabBytes::from(bytes),
    })
}

#[cfg(windows)]
fn observe(file: &std::fs::File) -> std::io::Result<Metadata> {
    Metadata::from_file(file)
}
#[cfg(not(windows))]
fn observe(file: &std::fs::File) -> std::io::Result<Metadata> {
    file.metadata()
}

#[cfg(unix)]
fn has_single_link(metadata: &std::fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    metadata.nlink() == 1
}
#[cfg(windows)]
fn has_single_link(metadata: &Metadata) -> bool {
    metadata.number_of_links() == Some(1)
}
#[cfg(not(any(unix, windows)))]
fn has_single_link(_metadata: &std::fs::Metadata) -> bool {
    false
}

#[cfg(unix)]
pub(crate) fn is_executable(metadata: &std::fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    metadata.mode() & 0o111 != 0
}
#[cfg(not(unix))]
pub(crate) fn is_executable(_metadata: &Metadata) -> bool {
    false
}

#[cfg(unix)]
pub(crate) fn same_file_observation(left: &std::fs::Metadata, right: &std::fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    left.is_file()
        && right.is_file()
        && left.dev() == right.dev()
        && left.ino() == right.ino()
        && left.len() == right.len()
        && left.mode() == right.mode()
        && left.mtime() == right.mtime()
        && left.mtime_nsec() == right.mtime_nsec()
        && left.ctime() == right.ctime()
        && left.ctime_nsec() == right.ctime_nsec()
}
#[cfg(windows)]
pub(crate) fn same_file_observation(left: &Metadata, right: &Metadata) -> bool {
    left.is_file()
        && right.is_file()
        && left.same_identity(right)
        && left.len() == right.len()
        && left.file_attributes() == right.file_attributes()
        && matches!((left.modified(), right.modified()), (Ok(left_time), Ok(right_time)) if left_time == right_time)
}
#[cfg(not(any(unix, windows)))]
pub(crate) fn same_file_observation(_left: &std::fs::Metadata, _right: &std::fs::Metadata) -> bool {
    false
}

#[cfg(all(test, unix))]
#[test]
fn capture_file_open_rejects_symlinks_and_fifos_without_blocking() {
    use std::ffi::OsStr;
    use std::os::unix::fs::symlink;

    let root = platform_custody::temporary_directory::TemporaryDirectory::create(
        "capture-nofollow",
        false,
    )
    .unwrap();
    let parent = Dir::open_ambient_dir(root.path(), ambient_authority()).unwrap();
    let target = root.path().join("target.bin");
    std::fs::write(&target, b"payload").unwrap();
    let link = root.path().join("link.bin");
    symlink(&target, &link).unwrap();
    let target_meta = std::fs::symlink_metadata(&target).unwrap();
    assert!(open_captured_file(&parent, OsStr::new("link.bin")).is_err());
    assert!(
        capture_file(
            &parent,
            OsStr::new("link.bin"),
            b"link.bin",
            &target_meta,
            7
        )
        .is_err()
    );

    let fifo = root.path().join("pipe");
    let status = std::process::Command::new("mkfifo")
        .arg(&fifo)
        .status()
        .expect("invoke mkfifo");
    assert!(status.success(), "mkfifo failed with {status}");
    let fifo_meta = std::fs::symlink_metadata(&fifo).unwrap();
    assert!(capture_file(&parent, OsStr::new("pipe"), b"pipe", &fifo_meta, 0).is_err());

    let captured = capture_file(
        &parent,
        OsStr::new("target.bin"),
        b"target.bin",
        &target_meta,
        7,
    )
    .unwrap();
    assert_eq!(&*captured.bytes, b"payload");
}

#[cfg(all(test, windows))]
#[test]
fn captured_handle_detects_replacement_and_hard_links() {
    let root = platform_custody::temporary_directory::TemporaryDirectory::create("capture", false)
        .unwrap();
    let dir = Dir::open_ambient_dir(root.path(), ambient_authority()).unwrap();
    let path = root.path().join("input");
    std::fs::write(&path, b"same").unwrap();
    let classified = dir.symlink_metadata("input").unwrap();
    let file = std::fs::File::open(&path).unwrap();
    let before = observe(&file).unwrap();
    assert!(same_file_observation(&classified, &before));
    assert!(has_single_link(&before));
    std::fs::hard_link(&path, root.path().join("alias")).unwrap();
    assert!(!has_single_link(&observe(&file).unwrap()));
    std::fs::remove_file(&path).unwrap();
    std::fs::write(&path, b"same").unwrap();
    assert!(!same_file_observation(
        &before,
        &dir.symlink_metadata("input").unwrap()
    ));
}
