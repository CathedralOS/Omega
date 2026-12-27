// Retained staged-output tree, its content commitment, and selection of completed
// outputs.
//
// We represent a captured build-output tree as canonical slash-separated relative
// paths sorted in unsigned byte order, paired with directory, regular-file
// (`Arc<[u8]>` + executable flag), or relative-symlink payloads. Hashing entries
// in strict canonical path order under `OMEGA-BUILD-STAGED-OUTPUT-TREE\0`
// (schema v2) yields a `BuildStagedOutputTreeCommitment` whose `file_bytes`
// deduplicates identical `(content_digest, content_length)` payloads and enforces
// the entry, path-byte, and unique-file-byte ceilings.

// We intentionally exclude physical host roots, inodes, timestamps, and hard-link
// topology from retained trees. `select_files` publishes only non-executable
// regular files (synthesizing their ancestor directories), and `source_files`
// exposes only regular `.omg` entries as compiler inputs.

// Unit tests for commitment binding, directory rebasing, and file selection live
// in `tests.rs` and `tests/file_selection.rs`.

use crate::build_output::capture::{StagedOutputEntry, StagedOutputEntryKind};
use crate::build_output::materialization::{
    checked_retained_commitment, materialize_retained_tree,
};
use diagnostics::Diagnostic;

use platform_custody::source_slab::SlabBytes;
use std::fmt;
use std::path::Path;

// @Volatile: changing the domain tag, schema version, root tag, or POSIX mode
// constants below invalidates persisted `BuildStagedOutputTreeCommitment` digests.
const STAGED_OUTPUT_TREE_COMMITMENT_DOMAIN: &[u8] = b"OMEGA-BUILD-STAGED-OUTPUT-TREE\0";

const STAGED_OUTPUT_TREE_SCHEMA_VERSION: u32 = 2;

const STAGED_OUTPUT_ROOT_TAG: u8 = 1;

const DIRECTORY_MODE: u32 = 0o040000;

const FILE_MODE: u32 = 0o100644;

const EXECUTABLE_FILE_MODE: u32 = 0o100755;

const SYMLINK_MODE: u32 = 0o120000;

pub(crate) const MAX_STAGED_OUTPUT_ENTRIES: usize = 4_096;

pub(crate) const MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES: u64 = 256 * 1024 * 1024;

pub(crate) const MAX_STAGED_OUTPUT_PATH_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct BuildStagedOutputTreeCommitment {
    digest: [u8; 32], // Domain-separated commitment over sorted canonical entries.
    entry_count: u64, // Total retained entries, capped at `MAX_STAGED_OUTPUT_ENTRIES`.
    file_bytes: u64,  // Sum of deduplicated `(digest, len)` file payloads, capped at 256 MiB.
}

impl BuildStagedOutputTreeCommitment {
    #[doc(hidden)]
    pub const fn from_retained_parts(digest: [u8; 32], entry_count: u64, file_bytes: u64) -> Self {
        Self {
            digest,
            entry_count,
            file_bytes,
        }
    }

    pub const fn digest(self) -> [u8; 32] {
        self.digest
    }

    pub const fn entry_count(self) -> u64 {
        self.entry_count
    }

    pub const fn file_bytes(self) -> u64 {
        self.file_bytes
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildStagedOutputTree {
    pub(crate) commitment: BuildStagedOutputTreeCommitment, // Always matches `commitment_for_retained_entries(&entries)`.
    pub(crate) entries: Vec<RetainedStagedOutputEntry>, // Strictly sorted by unsigned byte order of `relative_path`.
}

impl record_storage::Record for BuildStagedOutputTree {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.commitment.write(output)?;
            self.entries.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let commitment = BuildStagedOutputTreeCommitment::read(input)?;
            let entries = Vec::<RetainedStagedOutputEntry>::read(input)?;
            let verified = checked_retained_commitment(&entries)
                .map_err(|error| input.error(error.to_string()))?;
            if verified != commitment {
                return Err(input.error(
                    "retained staged-output entries do not reproduce the recorded commitment",
                ));
            }
            Ok(Self {
                commitment,
                entries,
            })
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageGeneratedSource {
    relative_path: Vec<u8>, // Validated package-relative `.omg` path.
    bytes: SlabBytes,       // Shared UTF-8 source bytes from the retained tree.
    digest: [u8; 32],       // `content_identity(bytes)`.
}

impl record_storage::Record for PackageGeneratedSource {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.relative_path.write(output)?;
            self.bytes.write(output)?;
            self.digest.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let relative_path = Vec::<u8>::read(input)?;
            let bytes = SlabBytes::read(input)?;
            let digest = <[u8; 32]>::read(input)?;
            Self::validate_publication(&relative_path, &bytes)
                .map_err(|error| input.error(error))?;
            let expected_digest =
                crate::build_output::digest_encoder::content_identity(bytes.as_ref());
            if digest != expected_digest {
                return Err(input.error("generated source digest does not match its content"));
            }
            Ok(Self {
                relative_path,
                bytes,
                digest,
            })
        })
    }
}

impl PackageGeneratedSource {
    pub fn validate_publication(logical_name: &[u8], bytes: &[u8]) -> Result<(), String> {
        let valid_name =
            std::str::from_utf8(logical_name).is_ok_and(language_core::logical_filename::is_valid);
        if !valid_name
            || !crate::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
                logical_name,
                false,
            )
        {
            return Err(format!(
                "invalid generated source filename `{}`: expected a package-relative .omg filename",
                logical_name.escape_ascii()
            ));
        }
        std::str::from_utf8(bytes).map_err(|_| {
            format!(
                "generated source `{}` must contain UTF-8 bytes",
                logical_name.escape_ascii()
            )
        })?;
        Ok(())
    }

    #[doc(hidden)]
    pub fn from_retained_parts(relative_path: Vec<u8>, bytes: impl Into<SlabBytes>) -> Self {
        let bytes = bytes.into();
        let digest: [u8; 32] =
            crate::build_output::digest_encoder::content_identity(bytes.as_ref());
        Self {
            relative_path,
            bytes,
            digest,
        }
    }

    pub fn relative_path(&self) -> &[u8] {
        &self.relative_path
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub const fn slab_bytes(&self) -> &SlabBytes {
        &self.bytes
    }

    pub const fn digest(&self) -> [u8; 32] {
        self.digest
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BuildStagedOutputEntryInput {
    Directory,
    File { bytes: SlabBytes, executable: bool },
    Symlink { target: Vec<u8> },
}

impl BuildStagedOutputTree {
    #[doc(hidden)]
    pub fn from_retained_parts(
        expected_commitment: &BuildStagedOutputTreeCommitment,
        entries: impl IntoIterator<Item = (Vec<u8>, BuildStagedOutputEntryInput)>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let entries = entries.into_iter();
        let mut retained = Vec::with_capacity(entries.size_hint().0.min(MAX_STAGED_OUTPUT_ENTRIES));
        for (relative_path, kind) in entries {
            if retained.len() == MAX_STAGED_OUTPUT_ENTRIES {
                return Err(diagnostics(format!(
                    "retained staged-output tree exceeds its {MAX_STAGED_OUTPUT_ENTRIES}-entry ceiling"
                )));
            }
            if relative_path.is_empty()
                || !crate::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
                    &relative_path,
                    false,
                )
            {
                return Err(diagnostics(format!(
                    "retained staged-output entry is not a canonical relative path: {relative_path:?}"
                )));
            }
            let kind = match kind {
                BuildStagedOutputEntryInput::Directory => RetainedStagedOutputEntryKind::Directory,
                BuildStagedOutputEntryInput::File { bytes, executable } => {
                    RetainedStagedOutputEntryKind::File { bytes, executable }
                }
                BuildStagedOutputEntryInput::Symlink { target } => {
                    RetainedStagedOutputEntryKind::Symlink { target }
                }
            };
            retained.push(RetainedStagedOutputEntry {
                relative_path,
                kind,
            });
        }
        if !retained.is_sorted_by(|left, right| left.relative_path <= right.relative_path) {
            retained.sort_unstable_by(|left, right| left.relative_path.cmp(&right.relative_path));
        }
        let commitment = checked_retained_commitment(&retained)
            .map_err(|error| diagnostics(error.to_string()))?;
        if &commitment != expected_commitment {
            return Err(diagnostics(
                "retained staged-output entries do not reproduce the recorded commitment",
            ));
        }
        Ok(Self {
            commitment,
            entries: retained,
        })
    }

    pub const fn commitment(&self) -> BuildStagedOutputTreeCommitment {
        self.commitment
    }

    pub const fn digest(&self) -> [u8; 32] {
        self.commitment.digest()
    }

    pub const fn entry_count(&self) -> u64 {
        self.commitment.entry_count()
    }

    pub const fn file_bytes(&self) -> u64 {
        self.commitment.file_bytes()
    }

    pub fn materialize_into(
        &self,
        destination: impl AsRef<Path>,
    ) -> Result<BuildStagedOutputTreeCommitment, BuildStagedOutputMaterializationError> {
        materialize_retained_tree(self, destination.as_ref())
    }

    /// Freeze the selected directory under its own logical root, retaining
    /// regular bytes, executable bits, directories and inert links together.
    pub fn select_directory(&self, directory: &[u8]) -> Result<Self, Vec<Diagnostic>> {
        if directory.is_empty() {
            return Ok(self.clone());
        }
        if !self
            .sealed_entry(directory)
            .is_some_and(|entry| matches!(entry.kind(), BuildStagedOutputEntryKind::Directory))
        {
            return Err(diagnostics(format!(
                "selected Product source directory `{}` is absent from private staging",
                directory.escape_ascii()
            )));
        }
        // Find the first entry with prefix `directory/` without matching siblings
        // like `directory-extra` that share the prefix bytes but not the slash.
        let start = first_sorted_index_by(&self.entries, |entry| {
            let path = entry.relative_path.as_slice();
            match path.get(..directory.len()) {
                Some(head) => match head.cmp(directory) {
                    std::cmp::Ordering::Less => true,
                    std::cmp::Ordering::Greater => false,
                    std::cmp::Ordering::Equal => {
                        path.get(directory.len()).is_none_or(|&byte| byte < b'/')
                    }
                },
                None => path < directory,
            }
        });
        let entries = self.entries[start..]
            .iter()
            .map_while(|entry| {
                let path = entry
                    .relative_path
                    .strip_prefix(directory)?
                    .strip_prefix(b"/")?;
                Some(RetainedStagedOutputEntry {
                    relative_path: path.to_vec(),
                    kind: entry.kind.clone(),
                })
            })
            .collect();
        Self::from_selection(entries)
    }

    /// Only regular Omega files in the selected frozen view are compiler inputs.
    pub fn source_files(&self) -> Result<Vec<PackageGeneratedSource>, Vec<Diagnostic>> {
        let mut sources = Vec::new();
        for entry in &self.entries {
            if !entry.relative_path.ends_with(b".omg") {
                continue;
            }
            if let RetainedStagedOutputEntryKind::File { bytes, .. } = &entry.kind {
                PackageGeneratedSource::validate_publication(&entry.relative_path, bytes)
                    .map_err(diagnostics)?;
                sources.push(PackageGeneratedSource::from_retained_parts(
                    entry.relative_path.clone(),
                    bytes.clone(),
                ));
            }
        }
        Ok(sources)
    }

    pub fn entries(&self) -> impl ExactSizeIterator<Item = BuildStagedOutputEntry<'_>> {
        self.entries.iter().map(|entry| {
            let kind = match &entry.kind {
                RetainedStagedOutputEntryKind::Directory => BuildStagedOutputEntryKind::Directory,
                RetainedStagedOutputEntryKind::File { bytes, executable } => {
                    BuildStagedOutputEntryKind::File {
                        bytes: bytes.as_ref(),
                        executable: *executable,
                    }
                }
                RetainedStagedOutputEntryKind::Symlink { target } => {
                    BuildStagedOutputEntryKind::Symlink {
                        target: target.as_slice(),
                    }
                }
            };
            BuildStagedOutputEntry {
                relative_path: entry.relative_path.as_slice(),
                kind,
            }
        })
    }

    /// Share immutable rows with an acquisition that consumes this directory.
    pub fn into_source_entries(
        self,
    ) -> impl Iterator<Item = (Vec<u8>, crate::build_output::CapturedSourceEntry)> {
        self.entries.into_iter().map(|entry| {
            let kind = match entry.kind {
                RetainedStagedOutputEntryKind::Directory => {
                    crate::build_output::CapturedSourceEntry::Directory
                }
                RetainedStagedOutputEntryKind::File { bytes, executable } => {
                    crate::build_output::CapturedSourceEntry::file(bytes, executable)
                }
                RetainedStagedOutputEntryKind::Symlink { target } => {
                    crate::build_output::CapturedSourceEntry::symlink(target)
                }
            };
            (entry.relative_path, kind)
        })
    }

    pub fn sealed_entry(&self, relative_path: &[u8]) -> Option<BuildStagedOutputEntry<'_>> {
        let index = lookup_sorted_by(&self.entries, |entry| {
            entry.relative_path.as_slice().cmp(relative_path)
        })?;
        let entry = &self.entries[index];
        let kind = match &entry.kind {
            RetainedStagedOutputEntryKind::Directory => BuildStagedOutputEntryKind::Directory,
            RetainedStagedOutputEntryKind::File { bytes, executable } => {
                BuildStagedOutputEntryKind::File {
                    bytes: bytes.as_ref(),
                    executable: *executable,
                }
            }
            RetainedStagedOutputEntryKind::Symlink { target } => {
                BuildStagedOutputEntryKind::Symlink {
                    target: target.as_slice(),
                }
            }
        };
        Some(BuildStagedOutputEntry {
            relative_path: entry.relative_path.as_slice(),
            kind,
        })
    }

    /// Each `(output_name, staged_file)` pair publishes immutable bytes under the reserved name.
    pub fn select_files(&self, files: &[(&[u8], &[u8])]) -> Result<Self, Vec<Diagnostic>> {
        let mut staged: Vec<(&[u8], Option<RetainedStagedOutputEntryKind>)> =
            Vec::with_capacity(files.len());
        for &(name, staged_file) in files {
            let index = lookup_sorted_by(&self.entries, |entry| {
                entry.relative_path.as_slice().cmp(staged_file)
            })
            .ok_or_else(|| {
                diagnostics(format!(
                    "selected build output `{}` is absent from the retained tree",
                    String::from_utf8_lossy(staged_file)
                ))
            })?;
            let kind = &self.entries[index].kind;
            if !matches!(
                kind,
                RetainedStagedOutputEntryKind::File {
                    executable: false,
                    ..
                }
            ) {
                return Err(diagnostics(
                    "selected build output must be a non-executable regular file",
                ));
            }
            staged.push((name, Some(kind.clone())));
            // Emit implicit ancestor directory markers (`None`) so sorting
            // collapses duplicate ancestors and catches file/directory collisions.
            for (separator, _) in name.iter().enumerate().filter(|(_, byte)| **byte == b'/') {
                staged.push((&name[..separator], None));
            }
        }
        if !staged.is_sorted_by(|left, right| left.0 <= right.0) {
            staged.sort_unstable_by(|left, right| left.0.cmp(right.0));
        }
        let mut path_bytes = 0usize;
        let mut entries = Vec::with_capacity(staged.len().min(MAX_STAGED_OUTPUT_ENTRIES));
        let mut staged_iter = staged.into_iter().peekable();
        while let Some((name, kind)) = staged_iter.next() {
            let resolved_kind = kind;
            while let Some((next_name, _)) = staged_iter.peek() {
                if *next_name != name {
                    break;
                }
                let (_, next_kind) = staged_iter.next().expect("peeked duplicate entry");
                match (&resolved_kind, next_kind) {
                    (Some(_), Some(_)) => {
                        return Err(diagnostics("completed build output names collide"));
                    }
                    (Some(_), None) | (None, Some(_)) => {
                        return Err(diagnostics(
                            "completed build output has a non-directory ancestor",
                        ));
                    }
                    (None, None) => {}
                }
            }
            if entries.len() == MAX_STAGED_OUTPUT_ENTRIES {
                return Err(diagnostics(
                    "completed build outputs exceed the retained entry limit",
                ));
            }
            path_bytes =
                crate::build_output::portable_paths::reserve_path_bytes(path_bytes, name.len())?;
            entries.push(RetainedStagedOutputEntry {
                relative_path: name.to_vec(),
                kind: resolved_kind.unwrap_or(RetainedStagedOutputEntryKind::Directory),
            });
        }
        Self::from_selection(entries)
    }

    fn from_selection(entries: Vec<RetainedStagedOutputEntry>) -> Result<Self, Vec<Diagnostic>> {
        let commitment = checked_retained_commitment(&entries)
            .map_err(|error| diagnostics(error.to_string()))?;
        Ok(Self {
            commitment,
            entries,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildStagedOutputEntryKind<'a> {
    Directory,
    File { bytes: &'a [u8], executable: bool },
    Symlink { target: &'a [u8] },
}

#[derive(Debug, Clone, Copy)]
pub struct BuildStagedOutputEntry<'a> {
    relative_path: &'a [u8],
    kind: BuildStagedOutputEntryKind<'a>,
}

impl<'a> BuildStagedOutputEntry<'a> {
    pub fn relative_path(&self) -> &'a [u8] {
        self.relative_path
    }

    pub const fn kind(&self) -> BuildStagedOutputEntryKind<'a> {
        self.kind
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildStagedOutputMaterializationError {
    pub(crate) message: Box<str>,
}

impl BuildStagedOutputMaterializationError {
    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for BuildStagedOutputMaterializationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)
    }
}

impl std::error::Error for BuildStagedOutputMaterializationError {}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub(crate) struct RetainedStagedOutputEntry {
    pub(crate) relative_path: Vec<u8>,
    pub(crate) kind: RetainedStagedOutputEntryKind,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub(crate) enum RetainedStagedOutputEntryKind {
    Directory,
    File { bytes: SlabBytes, executable: bool },
    Symlink { target: Vec<u8> },
}

pub fn empty() -> BuildStagedOutputTree {
    finish_commitment(Vec::new())
}

pub(crate) fn finish_commitment(mut entries: Vec<StagedOutputEntry>) -> BuildStagedOutputTree {
    if !entries.is_sorted_by(|left, right| left.relative_path <= right.relative_path) {
        entries.sort_unstable_by(|left, right| left.relative_path.cmp(&right.relative_path));
    }
    let mut retained_entries = Vec::with_capacity(entries.len());
    for entry in entries {
        let retained_kind = match entry.kind {
            StagedOutputEntryKind::Directory => RetainedStagedOutputEntryKind::Directory,
            StagedOutputEntryKind::File(content) => RetainedStagedOutputEntryKind::File {
                bytes: content.bytes,
                executable: content.executable,
            },
        };
        retained_entries.push(RetainedStagedOutputEntry {
            relative_path: entry.relative_path,
            kind: retained_kind,
        });
    }
    BuildStagedOutputTree {
        commitment: commitment_for_retained_entries(&retained_entries)
            .expect("captured staged-output content remains within its byte ceiling"),
        entries: retained_entries,
    }
}

pub(crate) fn commitment_for_retained_entries(
    entries: &[RetainedStagedOutputEntry],
) -> Option<BuildStagedOutputTreeCommitment> {
    let entry_count = u64::try_from(entries.len()).expect("staged-output entry ceiling fits u64");
    let mut digest = crate::build_output::digest_encoder::DomainDigestEncoder::new(
        STAGED_OUTPUT_TREE_COMMITMENT_DOMAIN,
    );
    let mut distinct_content: Vec<([u8; 32], u64)> = Vec::new();
    digest.u32(STAGED_OUTPUT_TREE_SCHEMA_VERSION);
    digest.byte(STAGED_OUTPUT_ROOT_TAG);
    digest.u64(entry_count);
    for entry in entries {
        hash_field(&mut digest, &entry.relative_path);
        match &entry.kind {
            RetainedStagedOutputEntryKind::Directory => {
                digest.byte(0);
                digest.u32(DIRECTORY_MODE);
            }
            RetainedStagedOutputEntryKind::File { bytes, executable } => {
                let content_digest: [u8; 32] =
                    crate::build_output::digest_encoder::content_identity(bytes);
                let content_length = u64::try_from(bytes.len()).ok()?;
                distinct_content.push((content_digest, content_length));
                digest.byte(1);
                digest.u32(if *executable {
                    EXECUTABLE_FILE_MODE
                } else {
                    FILE_MODE
                });
                digest.u64(content_length);
                digest.raw(&content_digest);
            }
            RetainedStagedOutputEntryKind::Symlink { target } => {
                digest.byte(2);
                digest.u32(SYMLINK_MODE);
                hash_field(&mut digest, target);
            }
        }
    }
    let file_bytes = match distinct_content.as_slice() {
        [] => 0u64,
        [(_, length)] => (*length <= MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES).then_some(*length)?,
        _ => {
            if !distinct_content.windows(2).all(|pair| pair[0] < pair[1]) {
                if !distinct_content.is_sorted() {
                    distinct_content.sort_unstable();
                }
                distinct_content.dedup();
            }
            let mut total = 0u64;
            for (_, length) in distinct_content {
                total = total
                    .checked_add(length)
                    .filter(|sum| *sum <= MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES)?;
            }
            total
        }
    };
    Some(BuildStagedOutputTreeCommitment {
        digest: digest.finish(),
        entry_count,
        file_bytes,
    })
}

fn hash_field(digest: &mut crate::build_output::digest_encoder::DomainDigestEncoder, bytes: &[u8]) {
    digest.bytes(bytes);
}

pub(crate) fn diagnostics(message: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(message)
            .with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid),
    ]
}

// Endpoint checks handle small or boundary-hit slices before binary search.
fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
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
mod tests;
