// Capability-relative verification of an existing `<build_dir>/completed/<hex>`
// directory before reusing its published completed-output set. Uses
// `open_dir_nofollow` and `FollowSymlinks::No` to prevent symlink substitution,
// rejects hard-link aliases (`nlink != 1`), and compares `manifest.bin` plus
// every file's mode, length, bytes, and before/after device/inode/timestamp
// identity against the authoritative `BuildStagedOutputTree`.

use crate::build_execution::message;
use build_consent::build_output::{BuildStagedOutputEntryKind, BuildStagedOutputTree};
use platform_custody::capability::fs::FollowSymlinks;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, Metadata as CapabilityMetadata,
    OpenOptions as CapabilityOpenOptions,
};
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::io::Read;
use std::path::Path;

enum ExpectedEntry<'tree> {
    Directory,
    File {
        bytes: &'tree [u8],
        executable: bool,
    },
}

pub(super) fn verify_existing_set(
    build_directory: &Path,
    name: &str,
    tree: &BuildStagedOutputTree,
    manifest: &[u8],
) -> Result<(), String> {
    let check = || -> Result<(), String> {
        let build = CapabilityDirectory::open_ambient_dir(
            build_directory,
            platform_custody::capability::ambient_authority(),
        )
        .map_err(|error| error.to_string())?;
        let sets = message(build.open_dir_nofollow("completed"))?;
        let sets_metadata = sets.dir_metadata().map_err(|error| error.to_string())?;
        let directory = message(sets.open_dir_nofollow(name))?;
        let initial = message(directory.dir_metadata())?;
        require_same(&initial, &message(sets.symlink_metadata(name))?)?;
        let mut expected = BTreeMap::from([
            (b"files".to_vec(), ExpectedEntry::Directory),
            (
                b"manifest.bin".to_vec(),
                ExpectedEntry::File {
                    bytes: manifest,
                    executable: false,
                },
            ),
        ]);
        for entry in tree.entries() {
            let rel = entry.relative_path();
            let mut path = Vec::with_capacity(6 + rel.len());
            path.extend_from_slice(b"files/");
            path.extend_from_slice(rel);
            let kind = match entry.kind() {
                BuildStagedOutputEntryKind::Directory => ExpectedEntry::Directory,
                BuildStagedOutputEntryKind::File { bytes, executable } => {
                    ExpectedEntry::File { bytes, executable }
                }
                BuildStagedOutputEntryKind::Symlink { .. } => {
                    return Err("completed file products cannot contain symbolic links".into());
                }
            };
            expected.insert(path, kind);
        }
        let mut path_buf = Vec::new();
        let mut chunk = vec![0u8; 64 * 1024];
        verify_directory(&directory, &mut path_buf, &mut expected, &mut chunk)?;
        if let Some((missing, _)) = expected.first_key_value() {
            return Err(format!(
                "missing entry `{}`",
                String::from_utf8_lossy(missing)
            ));
        }
        require_same(&initial, &message(sets.symlink_metadata(name))?)?;
        require_same(
            &sets_metadata,
            &message(build.symlink_metadata("completed"))?,
        )
    };
    check().map_err(|reason| format!(
        "existing completed-output set `{}` does not match its retained manifest and files: {reason}",
        build_directory.join("completed").join(name).display()
    ))
}

fn verify_directory(
    directory: &CapabilityDirectory,
    path_buf: &mut Vec<u8>,
    expected: &mut BTreeMap<Vec<u8>, ExpectedEntry<'_>>,
    chunk: &mut [u8],
) -> Result<(), String> {
    let initial = message(directory.dir_metadata())?;
    let prefix_len = path_buf.len();
    for entry in directory.entries().map_err(|error| error.to_string())? {
        let entry = entry.map_err(|error| error.to_string())?;
        let name = entry.file_name();
        let spelling = name.to_str().ok_or("existing output name is not UTF-8")?;
        path_buf.truncate(prefix_len);
        if prefix_len > 0 {
            path_buf.push(b'/');
        }
        path_buf.extend_from_slice(spelling.as_bytes());
        let kind = expected
            .remove(path_buf.as_slice())
            .ok_or_else(|| format!("unexpected entry `{}`", String::from_utf8_lossy(path_buf)))?;
        let metadata = message(directory.symlink_metadata(&name))?;
        match kind {
            ExpectedEntry::Directory => {
                if metadata.file_type().is_symlink() || !metadata.is_dir() {
                    return Err(format!("entry `{spelling}` is not a concrete directory"));
                }
                let child = message(directory.open_dir_nofollow(&name))?;
                require_same(
                    &metadata,
                    &child.dir_metadata().map_err(|error| error.to_string())?,
                )?;
                verify_directory(&child, path_buf, expected, chunk)?;
                require_same(&metadata, &message(directory.symlink_metadata(&name))?)?;
            }
            ExpectedEntry::File { bytes, executable } => {
                verify_file(directory, &name, &metadata, bytes, executable, chunk)?;
            }
        }
    }
    path_buf.truncate(prefix_len);
    require_same(&initial, &message(directory.dir_metadata())?)
}

fn verify_file(
    directory: &CapabilityDirectory,
    name: &OsStr,
    classified: &CapabilityMetadata,
    expected: &[u8],
    executable: bool,
    chunk: &mut [u8],
) -> Result<(), String> {
    if classified.file_type().is_symlink() || !classified.is_file() {
        return Err(format!(
            "entry `{}` is not a regular file",
            name.to_string_lossy()
        ));
    }
    let mut options = CapabilityOpenOptions::new();
    options.read(true).follow(FollowSymlinks::No);
    let mut file = message(directory.open_with(name, &options))?;
    let initial = file.metadata().map_err(|error| error.to_string())?;
    require_same(classified, &initial)?;
    if initial.len() != expected.len() as u64 || is_executable(&initial) != executable {
        return Err(format!(
            "entry `{}` has different length or executable mode",
            name.to_string_lossy()
        ));
    }
    if !has_single_link(&initial)? {
        return Err("existing completed-output file is a hard-link alias".into());
    }
    let mut offset = 0usize;
    loop {
        let count = file.read(chunk).map_err(|error| error.to_string())?;
        if count == 0 {
            break;
        }
        let end = offset.checked_add(count).ok_or("output length overflow")?;
        if expected.get(offset..end) != Some(&chunk[..count]) {
            return Err(format!(
                "entry `{}` has different bytes",
                name.to_string_lossy()
            ));
        }
        offset = end;
    }
    if offset != expected.len() {
        return Err("existing output was truncated while reading".into());
    }
    require_same(
        &initial,
        &file.metadata().map_err(|error| error.to_string())?,
    )?;
    require_same(&initial, &message(directory.symlink_metadata(name))?)
}

fn require_same(initial: &CapabilityMetadata, observed: &CapabilityMetadata) -> Result<(), String> {
    #[cfg(not(windows))]
    let identity_matches = initial.dev() == observed.dev() && initial.ino() == observed.ino();
    #[cfg(windows)]
    let identity_matches = {
        let (Some(left_volume), Some(left_index), Some(right_volume), Some(right_index)) = (
            initial.volume_serial_number(),
            initial.file_index(),
            observed.volume_serial_number(),
            observed.file_index(),
        ) else {
            return Err("cannot verify completed-output identity: Windows by-handle metadata is unavailable".into());
        };
        left_volume == right_volume && left_index == right_index
    };
    #[cfg(unix)]
    let change_time_matches =
        { initial.ctime() == observed.ctime() && initial.ctime_nsec() == observed.ctime_nsec() };
    #[cfg(not(unix))]
    let change_time_matches = true;
    if !identity_matches
        || !change_time_matches
        || initial.file_type() != observed.file_type()
        || initial.len() != observed.len()
        || initial.permissions() != observed.permissions()
        || initial.modified().map_err(|error| error.to_string())?
            != observed.modified().map_err(|error| error.to_string())?
    {
        return Err("existing completed-output entry changed during verification".into());
    }
    Ok(())
}

#[cfg(unix)]
fn is_executable(metadata: &CapabilityMetadata) -> bool {
    metadata.mode() & 0o111 != 0
}

#[cfg(not(unix))]
fn is_executable(_metadata: &CapabilityMetadata) -> bool {
    false
}

#[cfg(not(windows))]
fn has_single_link(metadata: &CapabilityMetadata) -> Result<bool, String> {
    Ok(metadata.nlink() == 1)
}

#[cfg(windows)]
fn has_single_link(metadata: &CapabilityMetadata) -> Result<bool, String> {
    metadata
        .number_of_links()
        .map(|count| count == 1)
        .ok_or_else(|| {
            "cannot verify completed-output link count: Windows by-handle metadata is unavailable"
                .into()
        })
}
