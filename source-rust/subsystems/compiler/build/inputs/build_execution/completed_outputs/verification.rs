// Capability-relative byte-for-byte and metadata verification of an existing `<build_dir>/completed/<hex>` directory before reuse in `completed_outputs`.

use crate::build_execution::message;
use build_consent::build_output::{BuildStagedOutputEntryKind, BuildStagedOutputTree};
use platform_custody::capability::fs::FollowSymlinks;
use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, Metadata as CapabilityMetadata,
    OpenOptions as CapabilityOpenOptions,
};
use std::ffi::OsStr;
use std::io::Read;
use std::path::Path;

#[derive(Debug, PartialEq, Eq)]
enum ExpectedEntry<'tree> {
    Directory,
    File {
        bytes: &'tree [u8],
        executable: bool,
    },
}

struct ExpectedEntryTable<'tree> {
    entries: Vec<(Vec<u8>, Option<ExpectedEntry<'tree>>)>, // Sorted unique relative paths; `None` once matched on disk.
}

impl<'tree> ExpectedEntryTable<'tree> {
    // Fast-path skips sorting when the caller already passed strictly ascending
    // keys; otherwise sorts and deduplicates in place with last-write-wins.
    fn from_entries(mut entries: Vec<(Vec<u8>, Option<ExpectedEntry<'tree>>)>) -> Self {
        if !entries
            .windows(2)
            .all(|pair| pair[0].0.as_slice() < pair[1].0.as_slice())
        {
            entries.sort_by(|left, right| left.0.cmp(&right.0));
            let mut write = 0usize;
            for read in 0..entries.len() {
                if write > 0 && entries[write - 1].0 == entries[read].0 {
                    entries[write - 1].1 = entries[read].1.take();
                } else {
                    if write != read {
                        entries.swap(write, read);
                    }
                    write += 1;
                }
            }
            entries.truncate(write);
        }
        Self { entries }
    }

    fn take(&mut self, path: &[u8]) -> Option<ExpectedEntry<'tree>> {
        let index = lookup_sorted_by(&self.entries, |(key, _)| key.as_slice().cmp(path))?;
        self.entries[index].1.take()
    }

    fn first_missing(&self) -> Option<&[u8]> {
        self.entries
            .iter()
            .find_map(|(key, entry)| entry.is_some().then_some(key.as_slice()))
    }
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
        let mut expected_entries = Vec::with_capacity(2 + tree.entries().len());
        expected_entries.push((b"files".to_vec(), Some(ExpectedEntry::Directory)));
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
            expected_entries.push((path, Some(kind)));
        }
        expected_entries.push((
            b"manifest.bin".to_vec(),
            Some(ExpectedEntry::File {
                bytes: manifest,
                executable: false,
            }),
        ));
        let mut expected = ExpectedEntryTable::from_entries(expected_entries);
        let mut path_buf = Vec::new();
        let mut chunk = vec![0u8; 64 * 1024];
        verify_directory(&directory, &mut path_buf, &mut expected, &mut chunk)?;
        if let Some(missing) = expected.first_missing() {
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
    expected: &mut ExpectedEntryTable<'_>,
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
            .take(path_buf.as_slice())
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
    options.read(true).follow(FollowSymlinks::No).nonblock(true);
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

// Re-check device/inode (or Windows volume serial + file index), ctime, size,
// permissions, and mtime before and after reading so concurrent swaps or
// in-place edits during verification fail closed.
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

#[cfg(test)]
mod expected_entry_table_tests {
    use super::*;

    #[test]
    fn sorted_fast_path_takes_once_and_reports_lexicographically_first_missing() {
        let mut table = ExpectedEntryTable::from_entries(vec![
            (b"files".to_vec(), Some(ExpectedEntry::Directory)),
            (
                b"files/a.bin".to_vec(),
                Some(ExpectedEntry::File {
                    bytes: b"aaa",
                    executable: false,
                }),
            ),
            (
                b"files/b.bin".to_vec(),
                Some(ExpectedEntry::File {
                    bytes: b"bbb",
                    executable: true,
                }),
            ),
            (
                b"manifest.bin".to_vec(),
                Some(ExpectedEntry::File {
                    bytes: b"m",
                    executable: false,
                }),
            ),
        ]);

        assert_eq!(table.first_missing(), Some(b"files".as_slice()));
        assert_eq!(table.take(b"files"), Some(ExpectedEntry::Directory));
        // Second take of same entry fails closed (None).
        assert_eq!(table.take(b"files"), None);
        // Unexpected entry fails closed (None).
        assert_eq!(table.take(b"files/extra.bin"), None);
        // Lexicographically first remaining entry is reported next.
        assert_eq!(table.first_missing(), Some(b"files/a.bin".as_slice()));
        assert_eq!(
            table.take(b"manifest.bin"),
            Some(ExpectedEntry::File {
                bytes: b"m",
                executable: false,
            })
        );
        assert_eq!(table.first_missing(), Some(b"files/a.bin".as_slice()));
        assert!(table.take(b"files/a.bin").is_some());
        assert_eq!(table.first_missing(), Some(b"files/b.bin".as_slice()));
        assert!(table.take(b"files/b.bin").is_some());
        assert_eq!(table.first_missing(), None);
    }

    #[test]
    fn unsorted_and_duplicate_entries_sort_with_last_write_wins() {
        let mut table = ExpectedEntryTable::from_entries(vec![
            (
                b"manifest.bin".to_vec(),
                Some(ExpectedEntry::File {
                    bytes: b"old",
                    executable: false,
                }),
            ),
            (b"files".to_vec(), Some(ExpectedEntry::Directory)),
            (
                b"manifest.bin".to_vec(),
                Some(ExpectedEntry::File {
                    bytes: b"new",
                    executable: true,
                }),
            ),
        ]);
        assert_eq!(table.entries.len(), 2);
        assert_eq!(table.take(b"files"), Some(ExpectedEntry::Directory));
        assert_eq!(
            table.take(b"manifest.bin"),
            Some(ExpectedEntry::File {
                bytes: b"new",
                executable: true,
            })
        );
        assert_eq!(table.first_missing(), None);
    }

    #[cfg(unix)]
    #[test]
    fn verify_file_rejects_named_pipe_swap_without_blocking() {
        let scratch =
            platform_custody::temporary_directory::TemporaryDirectory::create("verify-fifo", false)
                .unwrap();
        let file_path = scratch.path().join("artifact.bin");
        std::fs::write(&file_path, b"hello").unwrap();
        let dir = CapabilityDirectory::open_ambient_dir(
            scratch.path(),
            platform_custody::capability::ambient_authority(),
        )
        .unwrap();
        let classified = dir.symlink_metadata("artifact.bin").unwrap();
        std::fs::remove_file(&file_path).unwrap();
        let status = std::process::Command::new("mkfifo")
            .arg(&file_path)
            .status()
            .unwrap();
        assert!(status.success(), "mkfifo failed");
        let mut chunk = [0u8; 64];
        let error = verify_file(
            &dir,
            OsStr::new("artifact.bin"),
            &classified,
            b"hello",
            false,
            &mut chunk,
        )
        .unwrap_err();
        assert!(
            error.contains("changed during verification") || error.contains("not a regular file"),
            "unexpected error: {error}"
        );
    }
}
