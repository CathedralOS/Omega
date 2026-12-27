// We retain a complete, immutable snapshot of one build-source root
// (`CapturedBuildSourceInput`) captured before a build activation runs: every
// directory, regular file's exact bytes + content digest, and relative symlink's
// inert target spelling, cross-checked against `CanonicalFilesystemMetadataIndex`.
//
// `from_capture_rows` verifies every non-root entry against the metadata index
// and stores `entries` sorted in strict unsigned canonical byte order so lookup
// (`retained_entry`) uses binary search and subset checks (`is_subset_of`) run
// as a single lockstep scan.

// Why `is_subset_of` compares full `CapturedSourceEntry` values rather than
// counts or lengths:
// Narrowed views handed to a build activation must prove that every retained
// entry came byte-for-byte from the package's authenticated source capture;
// matching paths, kinds, and lengths alone would allow substituted file bytes.

// Provenance:
// - Non-following snapshot lookup, reads, and directory listing: `snapshot.rs`.
// - Inventory summary projection: `inventory.rs`.
// - Unit tests: `tests.rs`.

mod snapshot;
pub use snapshot::{SourceSnapshotEntry, SourceSnapshotError, SourceSnapshotMetadata};

mod inventory;
pub use inventory::{BuildCanonicalSourceMetadataIdentity, BuildCapturedSourceInventory};

use crate::filesystem_authority::{
    CanonicalFilesystemMetadataIndex, CanonicalFilesystemMetadataRowKind,
    canonical_filesystem_metadata_path_is_canonical,
};
use diagnostics::Diagnostic;
use platform_custody::source_slab::SlabBytes;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CapturedSourceEntry {
    Directory,
    File {
        bytes: SlabBytes,
        digest: [u8; 32],
        executable: bool,
    },
    Symlink {
        target: Arc<[u8]>,
        digest: [u8; 32],
    },
}

impl record_storage::Record for CapturedSourceEntry {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| match self {
            Self::Directory => output.write_var_u32(0),
            Self::File {
                bytes,
                digest,
                executable,
            } => {
                output.write_var_u32(1)?;
                bytes.write(output)?;
                digest.write(output)?;
                executable.write(output)
            }
            Self::Symlink { target, digest } => {
                output.write_var_u32(2)?;
                target.write(output)?;
                digest.write(output)
            }
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| match input.read_var_u32()? {
            0 => Ok(Self::Directory),
            1 => {
                let bytes = SlabBytes::read(input)?;
                let digest = <[u8; 32]>::read(input)?;
                let executable = bool::read(input)?;
                if digest != crate::build_output::digest_encoder::content_identity(bytes.as_ref()) {
                    return Err(
                        input.error("captured source file digest does not match its content")
                    );
                }
                Ok(Self::File {
                    bytes,
                    digest,
                    executable,
                })
            }
            2 => {
                let target = Arc::<[u8]>::read(input)?;
                let digest = <[u8; 32]>::read(input)?;
                if digest != crate::build_output::digest_encoder::content_identity(target.as_ref())
                {
                    return Err(
                        input.error("captured source symlink digest does not match its target")
                    );
                }
                Ok(Self::Symlink { target, digest })
            }
            _ => Err(input.error("unknown CapturedSourceEntry variant")),
        })
    }
}

impl CapturedSourceEntry {
    pub fn file(bytes: impl Into<SlabBytes>, executable: bool) -> Self {
        let bytes = bytes.into();
        Self::File {
            digest: crate::build_output::digest_encoder::content_identity(bytes.as_ref()),
            bytes,
            executable,
        }
    }

    /// Construct a file entry reusing a BLAKE3 digest already computed and bound
    /// to these exact immutable bytes by `CapturedSourceTree::content_digest_at`.
    pub fn file_verified(
        bytes: impl Into<SlabBytes>,
        digest: crate::source_acquisition::capture::VerifiedContentDigest,
        executable: bool,
    ) -> Self {
        let bytes = bytes.into();
        let digest = digest.as_bytes();
        debug_assert_eq!(
            digest,
            crate::build_output::digest_encoder::content_identity(bytes.as_ref())
        );
        Self::File {
            bytes,
            digest,
            executable,
        }
    }

    pub fn symlink(target: impl Into<Arc<[u8]>>) -> Self {
        let target = target.into();
        Self::Symlink {
            digest: crate::build_output::digest_encoder::content_identity(target.as_ref()),
            target,
        }
    }

    pub fn content_digest(&self) -> Option<[u8; 32]> {
        match self {
            Self::File { digest, .. } | Self::Symlink { digest, .. } => Some(*digest),
            Self::Directory => None,
        }
    }

    fn matches_row_kind(&self, kind: CanonicalFilesystemMetadataRowKind) -> bool {
        match (self, kind) {
            (Self::Directory, CanonicalFilesystemMetadataRowKind::Directory) => true,
            (
                Self::File {
                    bytes, executable, ..
                },
                CanonicalFilesystemMetadataRowKind::File {
                    executable: row_executable,
                    logical_byte_length,
                },
            ) => *executable == row_executable && bytes.len() as u64 == logical_byte_length,
            (
                Self::Symlink { target, .. },
                CanonicalFilesystemMetadataRowKind::Symlink {
                    target_spelling_logical_byte_length,
                },
            ) => target.len() as u64 == target_spelling_logical_byte_length,
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CapturedSourceEntryKind<'a> {
    Directory,
    File { byte_length: u64, executable: bool },
    Symlink { target: &'a [u8] },
}

#[derive(Debug, Clone, Copy)]
pub struct CapturedSourceEntryRef<'a> {
    relative_path: &'a [u8],
    kind: CapturedSourceEntryKind<'a>,
}

impl<'a> CapturedSourceEntryRef<'a> {
    pub fn relative_path(&self) -> &'a [u8] {
        self.relative_path
    }

    pub const fn kind(&self) -> CapturedSourceEntryKind<'a> {
        self.kind
    }
}

#[derive(Debug, Clone, Copy)]
pub struct CapturedSourceFile<'a> {
    bytes: &'a [u8],
    executable: bool,
}

impl<'a> CapturedSourceFile<'a> {
    pub fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    pub const fn executable(&self) -> bool {
        self.executable
    }
}

#[derive(Debug, Clone, Eq)]
pub struct CapturedBuildSourceInput {
    canonical_source_metadata: Arc<CanonicalFilesystemMetadataIndex>,
    entries: Arc<[(Vec<u8>, CapturedSourceEntry)]>, // Non-root entries only, sorted in strict unsigned canonical byte order.
    file_bytes: u64, // Sum of regular-file byte lengths across `entries`.
}

impl record_storage::Record for CapturedBuildSourceInput {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.canonical_source_metadata.write(output)?;
            self.entries.write(output)?;
            self.file_bytes.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let canonical_source_metadata = Arc::<CanonicalFilesystemMetadataIndex>::read(input)?;
            let entries = Arc::<[(Vec<u8>, CapturedSourceEntry)]>::read(input)?;
            let file_bytes = u64::read(input)?;
            Self::validate_decoded(&canonical_source_metadata, &entries, file_bytes)
                .map_err(|reason| input.error(reason))?;
            Ok(Self {
                canonical_source_metadata,
                entries,
                file_bytes,
            })
        })
    }
}

impl PartialEq for CapturedBuildSourceInput {
    fn eq(&self, other: &Self) -> bool {
        self.file_bytes == other.file_bytes
            && (Arc::ptr_eq(
                &self.canonical_source_metadata,
                &other.canonical_source_metadata,
            ) || self.canonical_source_metadata == other.canonical_source_metadata)
            && (Arc::ptr_eq(&self.entries, &other.entries) || self.entries == other.entries)
    }
}

impl CapturedBuildSourceInput {
    pub fn hash_structural(&self, digest: &mut ::wire::digest_encoder::DomainDigestEncoder) {
        digest.u64(self.file_bytes);
        let index = &self.canonical_source_metadata;
        digest.u32(index.policy_version());
        digest.raw(index.source_content_commitment());
        digest.u64(index.rows().len() as u64);
        for row in index.rows() {
            digest.bytes(row.relative_path());
            match row.kind() {
                CanonicalFilesystemMetadataRowKind::Directory => digest.byte(0),
                CanonicalFilesystemMetadataRowKind::File {
                    logical_byte_length,
                    executable,
                } => {
                    digest.byte(1);
                    digest.u64(logical_byte_length);
                    digest.bool(executable);
                }
                CanonicalFilesystemMetadataRowKind::Symlink {
                    target_spelling_logical_byte_length,
                } => {
                    digest.byte(2);
                    digest.u64(target_spelling_logical_byte_length);
                }
            }
        }
        digest.u64(self.entries.len() as u64);
        for (path, entry) in self.entries.iter() {
            digest.bytes(path);
            match entry {
                CapturedSourceEntry::Directory => digest.byte(0),
                CapturedSourceEntry::File {
                    digest: content_digest,
                    executable,
                    ..
                } => {
                    digest.byte(1);
                    digest.raw(content_digest);
                    digest.bool(*executable);
                }
                CapturedSourceEntry::Symlink {
                    digest: target_digest,
                    ..
                } => {
                    digest.byte(2);
                    digest.raw(target_digest);
                }
            }
        }
    }

    #[doc(hidden)]
    pub fn from_capture_rows(
        canonical_source_metadata: CanonicalFilesystemMetadataIndex,
        entries: impl IntoIterator<Item = (Vec<u8>, CapturedSourceEntry)>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut retained = Vec::<(Vec<u8>, CapturedSourceEntry)>::with_capacity(
            canonical_source_metadata.row_count(),
        );
        let mut needs_sort = false;
        let mut file_bytes = 0u64;
        for (relative_path, entry) in entries {
            if relative_path.is_empty()
                || !canonical_filesystem_metadata_path_is_canonical(&relative_path, false)
            {
                return Err(diagnostics(format!(
                    "captured build input contains a noncanonical relative path: {relative_path:?}"
                )));
            }
            let Some(row_kind) = canonical_source_metadata.row(&relative_path) else {
                return Err(diagnostics(format!(
                    "captured build input entry `{}` is absent from its canonical source metadata index",
                    String::from_utf8_lossy(&relative_path)
                )));
            };
            if !entry.matches_row_kind(row_kind) {
                return Err(diagnostics(format!(
                    "captured build input entry `{}` disagrees with its canonical source metadata kind or extent",
                    String::from_utf8_lossy(&relative_path)
                )));
            }
            if let CapturedSourceEntry::File { bytes, .. } = &entry {
                file_bytes = file_bytes
                    .checked_add(bytes.len() as u64)
                    .ok_or_else(|| diagnostics("captured build input file bytes exceed u64"))?;
            }
            if let Some((last_path, _)) = retained.last() {
                match last_path.cmp(&relative_path) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => {
                        return Err(diagnostics(format!(
                            "captured build input duplicates relative path: {relative_path:?}"
                        )));
                    }
                    std::cmp::Ordering::Greater => needs_sort = true,
                }
            }
            retained.push((relative_path, entry));
        }
        if needs_sort {
            retained.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
            for pair in retained.windows(2) {
                if pair[0].0 == pair[1].0 {
                    return Err(diagnostics(format!(
                        "captured build input duplicates relative path: {:?}",
                        pair[0].0
                    )));
                }
            }
        }
        let expected_non_empty = canonical_source_metadata
            .row_count()
            .saturating_sub(usize::from(canonical_source_metadata.row(b"").is_some()));
        if retained.len() != expected_non_empty {
            for (relative_path, kind) in canonical_source_metadata.row_entries() {
                if !relative_path.is_empty()
                    && lookup_sorted_by(&retained, |(existing, _)| {
                        existing.as_slice().cmp(relative_path)
                    })
                    .is_none()
                {
                    let kind_name = match kind {
                        CanonicalFilesystemMetadataRowKind::Directory => "directory",
                        CanonicalFilesystemMetadataRowKind::File { .. } => "file",
                        CanonicalFilesystemMetadataRowKind::Symlink { .. } => "symlink",
                    };
                    return Err(diagnostics(format!(
                        "captured build input omits canonical source {kind_name} `{}`",
                        String::from_utf8_lossy(relative_path)
                    )));
                }
            }
        }
        Ok(Self {
            canonical_source_metadata: Arc::new(canonical_source_metadata),
            entries: Arc::from(retained),
            file_bytes,
        })
    }

    fn validate_decoded(
        canonical_source_metadata: &CanonicalFilesystemMetadataIndex,
        entries: &[(Vec<u8>, CapturedSourceEntry)],
        recorded_file_bytes: u64,
    ) -> Result<(), &'static str> {
        let mut previous_path: Option<&[u8]> = None;
        let mut computed_file_bytes = 0u64;
        for (relative_path, entry) in entries {
            if relative_path.is_empty()
                || !canonical_filesystem_metadata_path_is_canonical(relative_path, false)
            {
                return Err("captured build input contains a noncanonical relative path");
            }
            if previous_path.is_some_and(|previous| previous >= relative_path.as_slice()) {
                return Err("captured build input entries are not strictly sorted");
            }
            previous_path = Some(relative_path.as_slice());
            let Some(row_kind) = canonical_source_metadata.row(relative_path) else {
                return Err("captured build input entry is absent from canonical source metadata");
            };
            if !entry.matches_row_kind(row_kind) {
                return Err("captured build input entry disagrees with canonical source metadata");
            }
            if let CapturedSourceEntry::File { bytes, .. } = entry {
                computed_file_bytes = computed_file_bytes
                    .checked_add(bytes.len() as u64)
                    .ok_or("captured build input file bytes exceed u64")?;
            }
        }
        let expected_non_empty = canonical_source_metadata
            .row_count()
            .saturating_sub(usize::from(canonical_source_metadata.row(b"").is_some()));
        if entries.len() != expected_non_empty {
            return Err("captured build input omits canonical source entries");
        }
        if computed_file_bytes != recorded_file_bytes {
            return Err("captured build input file_bytes disagrees with entry lengths");
        }
        Ok(())
    }

    /// Validate the selected view after narrowing the package inventory.
    pub fn validate_snapshot_paths(&self) -> Result<(), Vec<Diagnostic>> {
        if let Some((path, _)) = self.entries.iter().find(|(path, _)| {
            !crate::filesystem_authority::source_snapshot_path_is_canonical(path, false)
        }) {
            return Err(diagnostics(format!(
                "captured Build input contains an invalid snapshot path: {}",
                path.escape_ascii()
            )));
        }
        Ok(())
    }

    pub fn canonical_source_metadata(&self) -> &CanonicalFilesystemMetadataIndex {
        &self.canonical_source_metadata
    }

    pub fn entry_count(&self) -> u64 {
        self.canonical_source_metadata.row_count() as u64
    }

    pub const fn file_bytes(&self) -> u64 {
        self.file_bytes
    }

    pub fn is_subset_of(&self, complete: &Self) -> bool {
        if Arc::ptr_eq(&self.entries, &complete.entries) {
            return true;
        }
        if self.entries.len() > complete.entries.len() {
            return false;
        }
        let mut complete_index = 0usize;
        for (path, entry) in self.entries.iter() {
            loop {
                let Some((complete_path, complete_entry)) = complete.entries.get(complete_index)
                else {
                    return false;
                };
                match path.cmp(complete_path) {
                    std::cmp::Ordering::Less => return false,
                    std::cmp::Ordering::Greater => complete_index += 1,
                    std::cmp::Ordering::Equal => {
                        if entry != complete_entry {
                            return false;
                        }
                        complete_index += 1;
                        break;
                    }
                }
            }
        }
        true
    }

    pub fn entries(&self) -> impl ExactSizeIterator<Item = CapturedSourceEntryRef<'_>> {
        self.entries.iter().map(|(relative_path, entry)| {
            let kind = match entry {
                CapturedSourceEntry::Directory => CapturedSourceEntryKind::Directory,
                CapturedSourceEntry::File {
                    bytes, executable, ..
                } => CapturedSourceEntryKind::File {
                    byte_length: bytes.len() as u64,
                    executable: *executable,
                },
                CapturedSourceEntry::Symlink { target, .. } => {
                    CapturedSourceEntryKind::Symlink { target }
                }
            };
            CapturedSourceEntryRef {
                relative_path,
                kind,
            }
        })
    }

    pub fn retained_entry(&self, path: &[u8]) -> Option<&CapturedSourceEntry> {
        let entry_index =
            lookup_sorted_by(&self.entries, |(existing, _)| existing.as_slice().cmp(path))?;
        Some(&self.entries[entry_index].1)
    }

    pub fn retained_entries(&self) -> impl ExactSizeIterator<Item = (&[u8], &CapturedSourceEntry)> {
        self.entries
            .iter()
            .map(|(relative_path, entry)| (relative_path.as_slice(), entry))
    }

    pub fn file(&self, relative_path: &[u8]) -> Option<CapturedSourceFile<'_>> {
        match self.retained_entry(relative_path) {
            Some(CapturedSourceEntry::File {
                bytes, executable, ..
            }) => Some(CapturedSourceFile {
                bytes,
                executable: *executable,
            }),
            _ => None,
        }
    }
}

fn diagnostics(message: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(message.into())
            .with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid),
    ]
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
