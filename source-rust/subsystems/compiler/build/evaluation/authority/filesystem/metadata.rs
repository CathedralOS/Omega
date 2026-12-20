// Validated, lexicographically sorted `CanonicalFilesystemMetadataIndex` used to narrow Build filesystem grants against captured source trees.

use crate::source_acquisition::selection::{
    FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT, canonical_filesystem_metadata_path_is_canonical,
};

pub const CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION: u32 = 1;
pub const CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT: usize = 262_145;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CanonicalFilesystemMetadataRowKind {
    Directory,
    File {
        executable: bool,
        logical_byte_length: u64,
    },
    Symlink {
        target_spelling_logical_byte_length: u64,
    },
}

impl CanonicalFilesystemMetadataRowKind {
    pub const fn logical_byte_length(self) -> u64 {
        match self {
            Self::Directory => 0,
            Self::File {
                logical_byte_length,
                ..
            } => logical_byte_length,
            Self::Symlink {
                target_spelling_logical_byte_length,
            } => target_spelling_logical_byte_length,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalFilesystemMetadataRow {
    relative_path: Vec<u8>,
    kind: CanonicalFilesystemMetadataRowKind,
}

impl CanonicalFilesystemMetadataRow {
    pub fn new(
        relative_path: impl Into<Vec<u8>>,
        kind: CanonicalFilesystemMetadataRowKind,
    ) -> Self {
        Self {
            relative_path: relative_path.into(),
            kind,
        }
    }

    pub fn relative_path(&self) -> &[u8] {
        &self.relative_path
    }

    pub const fn kind(&self) -> CanonicalFilesystemMetadataRowKind {
        self.kind
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonicalFilesystemMetadataIndexError {
    UnsupportedPolicyVersion(u32),
    RowLimitExceeded { limit: usize, attempted: usize },
    InvalidRelativePath(Vec<u8>),
    DuplicateRelativePath(Vec<u8>),
    AggregatePathBytesLimitExceeded { limit: usize, attempted: usize },
    LogicalByteLengthExceedsI64(Vec<u8>),
    MissingRootDirectory,
    RootIsNotDirectory,
    MissingParentDirectory(Vec<u8>),
    ParentIsNotDirectory(Vec<u8>),
}

impl std::fmt::Display for CanonicalFilesystemMetadataIndexError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedPolicyVersion(version) => {
                write!(
                    formatter,
                    "unsupported canonical filesystem metadata policy {version}"
                )
            }
            Self::RowLimitExceeded { limit, attempted } => write!(
                formatter,
                "canonical filesystem metadata rows exceed {limit}: attempted {attempted}"
            ),
            Self::InvalidRelativePath(path) => write!(
                formatter,
                "canonical filesystem metadata contains an invalid relative path: {path:?}"
            ),
            Self::DuplicateRelativePath(path) => write!(
                formatter,
                "canonical filesystem metadata duplicates relative path: {path:?}"
            ),
            Self::AggregatePathBytesLimitExceeded { limit, attempted } => write!(
                formatter,
                "canonical filesystem metadata path bytes exceed {limit}: attempted {attempted}"
            ),
            Self::LogicalByteLengthExceedsI64(path) => write!(
                formatter,
                "canonical filesystem metadata length does not fit i64 at path: {path:?}"
            ),
            Self::MissingRootDirectory => {
                write!(
                    formatter,
                    "canonical filesystem metadata omits the root directory"
                )
            }
            Self::RootIsNotDirectory => {
                write!(
                    formatter,
                    "canonical filesystem metadata root is not a directory"
                )
            }
            Self::MissingParentDirectory(path) => write!(
                formatter,
                "canonical filesystem metadata omits a parent directory for path: {path:?}"
            ),
            Self::ParentIsNotDirectory(path) => write!(
                formatter,
                "canonical filesystem metadata parent is not a directory for path: {path:?}"
            ),
        }
    }
}

impl std::error::Error for CanonicalFilesystemMetadataIndexError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalFilesystemMetadataIndex {
    policy_version: u32,
    source_content_commitment: [u8; 32],
    rows: Vec<(Vec<u8>, CanonicalFilesystemMetadataRowKind)>, // Strictly sorted by relative path; index 0 is always root `""` (`Directory`).
}

impl record_storage::Record for CanonicalFilesystemMetadataIndex {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.policy_version.write(output)?;
        self.source_content_commitment.write(output)?;
        output.sequence(self.rows.len())?;
        for (path, kind) in &self.rows {
            path.write(output)?;
            kind.write(output)?;
        }
        Ok(())
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let policy_version = u32::read(input)?;
        let source_content_commitment = <[u8; 32]>::read(input)?;
        let length = input.sequence::<(Vec<u8>, CanonicalFilesystemMetadataRowKind)>()?;
        if length > CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT {
            return Err(input.error("canonical filesystem metadata row limit exceeded"));
        }
        let mut rows = Vec::with_capacity(length);
        for _ in 0..length {
            let path = Vec::<u8>::read(input)?;
            let kind = CanonicalFilesystemMetadataRowKind::read(input)?;
            rows.push(CanonicalFilesystemMetadataRow::new(path, kind));
        }
        Self::new(policy_version, source_content_commitment, rows)
            .map_err(|error| input.error(error.to_string()))
    }
}

impl CanonicalFilesystemMetadataIndex {
    pub fn version_1(
        source_content_commitment: [u8; 32],
        rows: impl IntoIterator<Item = CanonicalFilesystemMetadataRow>,
    ) -> Result<Self, CanonicalFilesystemMetadataIndexError> {
        Self::new(
            CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION,
            source_content_commitment,
            rows,
        )
    }

    pub fn new(
        policy_version: u32,
        source_content_commitment: [u8; 32],
        rows: impl IntoIterator<Item = CanonicalFilesystemMetadataRow>,
    ) -> Result<Self, CanonicalFilesystemMetadataIndexError> {
        if policy_version != CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION {
            return Err(
                CanonicalFilesystemMetadataIndexError::UnsupportedPolicyVersion(policy_version),
            );
        }
        let rows = rows.into_iter();
        let initial_capacity = rows
            .size_hint()
            .0
            .min(CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT);
        let mut total_path_bytes = 0usize;
        let mut canonical_rows: Vec<(Vec<u8>, CanonicalFilesystemMetadataRowKind)> =
            Vec::with_capacity(initial_capacity);
        let mut needs_sort = false;
        for (row_index, row) in rows.enumerate() {
            if row_index >= CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT {
                return Err(CanonicalFilesystemMetadataIndexError::RowLimitExceeded {
                    limit: CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT,
                    attempted: row_index.saturating_add(1),
                });
            }
            if !canonical_filesystem_metadata_path_is_canonical(&row.relative_path, true) {
                return Err(CanonicalFilesystemMetadataIndexError::InvalidRelativePath(
                    row.relative_path,
                ));
            }
            total_path_bytes = total_path_bytes
                .checked_add(row.relative_path.len())
                .filter(|total| *total <= FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT)
                .ok_or(
                    CanonicalFilesystemMetadataIndexError::AggregatePathBytesLimitExceeded {
                        limit: FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT,
                        attempted: total_path_bytes.saturating_add(row.relative_path.len()),
                    },
                )?;
            if row.kind.logical_byte_length() > i64::MAX as u64 {
                return Err(
                    CanonicalFilesystemMetadataIndexError::LogicalByteLengthExceedsI64(
                        row.relative_path,
                    ),
                );
            }
            if let Some((last, _)) = canonical_rows.last() {
                match last.cmp(&row.relative_path) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => {
                        return Err(
                            CanonicalFilesystemMetadataIndexError::DuplicateRelativePath(
                                row.relative_path,
                            ),
                        );
                    }
                    std::cmp::Ordering::Greater => needs_sort = true,
                }
            }
            canonical_rows.push((row.relative_path, row.kind));
        }
        if needs_sort {
            canonical_rows.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
            for pair in canonical_rows.windows(2) {
                if pair[0].0 == pair[1].0 {
                    return Err(
                        CanonicalFilesystemMetadataIndexError::DuplicateRelativePath(
                            pair[0].0.clone(),
                        ),
                    );
                }
            }
        }
        match canonical_rows.first() {
            Some((path, CanonicalFilesystemMetadataRowKind::Directory)) if path.is_empty() => {}
            Some((path, _)) if path.is_empty() => {
                return Err(CanonicalFilesystemMetadataIndexError::RootIsNotDirectory);
            }
            _ => return Err(CanonicalFilesystemMetadataIndexError::MissingRootDirectory),
        }
        // Because `canonical_rows` is strictly sorted by byte path, every parent
        // directory is a strict prefix of its children and always appears before
        // `row_index`. Caching `last_verified_parent` skips repeated binary
        // searches across sibling entries in the same directory.
        let mut last_verified_parent: Option<&[u8]> = None;
        for (row_index, (path, _)) in canonical_rows.iter().enumerate().skip(1) {
            let Some(separator) = path.iter().rposition(|byte| *byte == b'/') else {
                // Top-level entries have root `""` as parent, already verified as Directory above.
                continue;
            };
            let parent = &path[..separator];
            if last_verified_parent == Some(parent) {
                continue;
            }
            match lookup_sorted_metadata_row(&canonical_rows[..row_index], parent)
                .map(|slot| canonical_rows[slot].1)
            {
                None => {
                    return Err(
                        CanonicalFilesystemMetadataIndexError::MissingParentDirectory(path.clone()),
                    );
                }
                Some(CanonicalFilesystemMetadataRowKind::Directory) => {
                    last_verified_parent = Some(parent);
                }
                Some(_) => {
                    return Err(CanonicalFilesystemMetadataIndexError::ParentIsNotDirectory(
                        path.clone(),
                    ));
                }
            }
        }
        Ok(Self {
            policy_version,
            source_content_commitment,
            rows: canonical_rows,
        })
    }

    pub const fn policy_version(&self) -> u32 {
        self.policy_version
    }

    pub const fn source_content_commitment(&self) -> &[u8; 32] {
        &self.source_content_commitment
    }

    pub const fn row_count(&self) -> usize {
        self.rows.len()
    }

    pub fn row_entries(
        &self,
    ) -> impl ExactSizeIterator<Item = (&[u8], CanonicalFilesystemMetadataRowKind)> + '_ {
        self.rows
            .iter()
            .map(|(relative_path, kind)| (relative_path.as_slice(), *kind))
    }

    pub fn rows(&self) -> impl ExactSizeIterator<Item = CanonicalFilesystemMetadataRow> + '_ {
        self.rows.iter().map(|(relative_path, kind)| {
            CanonicalFilesystemMetadataRow::new(relative_path.clone(), *kind)
        })
    }

    pub fn row(&self, relative_path: &[u8]) -> Option<CanonicalFilesystemMetadataRowKind> {
        lookup_sorted_metadata_row(&self.rows, relative_path).map(|slot| self.rows[slot].1)
    }
}

fn lookup_sorted_metadata_row(
    rows: &[(Vec<u8>, CanonicalFilesystemMetadataRowKind)],
    target: &[u8],
) -> Option<usize> {
    let first = rows.first()?;
    match first.0.as_slice().cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = rows.len() - 1;
    if last_index == 0 {
        return None;
    }
    match rows[last_index].0.as_slice().cmp(target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                rows[1..last_index]
                    .binary_search_by(|(existing, _)| existing.as_slice().cmp(target))
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};

    #[test]
    fn canonical_metadata_index_sorts_looks_up_and_roundtrips_record_bytes() {
        let index = CanonicalFilesystemMetadataIndex::version_1(
            [7u8; 32],
            [
                CanonicalFilesystemMetadataRow::new(
                    b"src/z.omg".to_vec(),
                    CanonicalFilesystemMetadataRowKind::File {
                        executable: false,
                        logical_byte_length: 12,
                    },
                ),
                CanonicalFilesystemMetadataRow::new(
                    b"src/main.omg".to_vec(),
                    CanonicalFilesystemMetadataRowKind::File {
                        executable: false,
                        logical_byte_length: 42,
                    },
                ),
                CanonicalFilesystemMetadataRow::new(
                    b"src".to_vec(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
                CanonicalFilesystemMetadataRow::new(
                    Vec::new(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
            ],
        )
        .unwrap();

        assert_eq!(
            index.row(b""),
            Some(CanonicalFilesystemMetadataRowKind::Directory)
        );
        assert_eq!(
            index.row(b"src/main.omg"),
            Some(CanonicalFilesystemMetadataRowKind::File {
                executable: false,
                logical_byte_length: 42,
            })
        );
        assert_eq!(
            index.row(b"src/z.omg"),
            Some(CanonicalFilesystemMetadataRowKind::File {
                executable: false,
                logical_byte_length: 12,
            })
        );
        assert_eq!(index.row(b"missing"), None);

        let mut writer = RecordWriter::new(RecordLimits::default());
        index.write(&mut writer).unwrap();
        let bytes = writer.finish();
        let mut reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
        let restored = CanonicalFilesystemMetadataIndex::read(&mut reader).unwrap();
        reader.finish().unwrap();
        assert_eq!(restored, index);
    }

    #[test]
    fn canonical_metadata_index_rejects_duplicates_and_invalid_parents() {
        let dup_sorted = CanonicalFilesystemMetadataIndex::version_1(
            [1u8; 32],
            [
                CanonicalFilesystemMetadataRow::new(
                    Vec::new(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
                CanonicalFilesystemMetadataRow::new(
                    b"src".to_vec(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
                CanonicalFilesystemMetadataRow::new(
                    b"src".to_vec(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
            ],
        );
        assert_eq!(
            dup_sorted,
            Err(CanonicalFilesystemMetadataIndexError::DuplicateRelativePath(b"src".to_vec()))
        );

        let dup_unsorted = CanonicalFilesystemMetadataIndex::version_1(
            [1u8; 32],
            [
                CanonicalFilesystemMetadataRow::new(
                    b"src".to_vec(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
                CanonicalFilesystemMetadataRow::new(
                    Vec::new(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
                CanonicalFilesystemMetadataRow::new(
                    b"src".to_vec(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
            ],
        );
        assert_eq!(
            dup_unsorted,
            Err(CanonicalFilesystemMetadataIndexError::DuplicateRelativePath(b"src".to_vec()))
        );

        let missing_parent = CanonicalFilesystemMetadataIndex::version_1(
            [1u8; 32],
            [
                CanonicalFilesystemMetadataRow::new(
                    Vec::new(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
                CanonicalFilesystemMetadataRow::new(
                    b"src/main.omg".to_vec(),
                    CanonicalFilesystemMetadataRowKind::File {
                        executable: false,
                        logical_byte_length: 1,
                    },
                ),
            ],
        );
        assert_eq!(
            missing_parent,
            Err(
                CanonicalFilesystemMetadataIndexError::MissingParentDirectory(
                    b"src/main.omg".to_vec()
                )
            )
        );

        let file_parent = CanonicalFilesystemMetadataIndex::version_1(
            [1u8; 32],
            [
                CanonicalFilesystemMetadataRow::new(
                    Vec::new(),
                    CanonicalFilesystemMetadataRowKind::Directory,
                ),
                CanonicalFilesystemMetadataRow::new(
                    b"src".to_vec(),
                    CanonicalFilesystemMetadataRowKind::File {
                        executable: false,
                        logical_byte_length: 1,
                    },
                ),
                CanonicalFilesystemMetadataRow::new(
                    b"src/main.omg".to_vec(),
                    CanonicalFilesystemMetadataRowKind::File {
                        executable: false,
                        logical_byte_length: 1,
                    },
                ),
            ],
        );
        assert_eq!(
            file_parent,
            Err(CanonicalFilesystemMetadataIndexError::ParentIsNotDirectory(
                b"src/main.omg".to_vec()
            ))
        );

        // Unsorted wire payload with duplicate keys is still rejected by Record::read.
        let mut writer = RecordWriter::new(RecordLimits::default());
        CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION
            .write(&mut writer)
            .unwrap();
        [0u8; 32].write(&mut writer).unwrap();
        writer.sequence(3).unwrap();
        b"b".to_vec().write(&mut writer).unwrap();
        CanonicalFilesystemMetadataRowKind::Directory
            .write(&mut writer)
            .unwrap();
        b"a".to_vec().write(&mut writer).unwrap();
        CanonicalFilesystemMetadataRowKind::Directory
            .write(&mut writer)
            .unwrap();
        b"b".to_vec().write(&mut writer).unwrap();
        CanonicalFilesystemMetadataRowKind::Directory
            .write(&mut writer)
            .unwrap();
        let bytes = writer.finish();
        let mut reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
        assert!(CanonicalFilesystemMetadataIndex::read(&mut reader).is_err());
    }

    #[test]
    fn canonical_metadata_index_record_read_revalidates_all_invariants() {
        let encode_raw =
            |policy_version: u32, rows: &[(&[u8], CanonicalFilesystemMetadataRowKind)]| {
                let mut writer = RecordWriter::new(RecordLimits::default());
                policy_version.write(&mut writer).unwrap();
                [0u8; 32].write(&mut writer).unwrap();
                writer.sequence(rows.len()).unwrap();
                for (path, kind) in rows {
                    path.to_vec().write(&mut writer).unwrap();
                    kind.write(&mut writer).unwrap();
                }
                writer.finish()
            };

        // Unsupported policy version.
        let bad_version = encode_raw(2, &[(b"", CanonicalFilesystemMetadataRowKind::Directory)]);
        let mut reader = RecordReader::<()>::new(&bad_version, RecordLimits::default()).unwrap();
        assert!(CanonicalFilesystemMetadataIndex::read(&mut reader).is_err());

        // Missing root directory.
        let missing_root = encode_raw(
            CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION,
            &[(b"src", CanonicalFilesystemMetadataRowKind::Directory)],
        );
        let mut reader = RecordReader::<()>::new(&missing_root, RecordLimits::default()).unwrap();
        assert!(CanonicalFilesystemMetadataIndex::read(&mut reader).is_err());

        // Non-canonical path (`..`).
        let bad_path = encode_raw(
            CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION,
            &[
                (b"", CanonicalFilesystemMetadataRowKind::Directory),
                (b"../escape", CanonicalFilesystemMetadataRowKind::Directory),
            ],
        );
        let mut reader = RecordReader::<()>::new(&bad_path, RecordLimits::default()).unwrap();
        assert!(CanonicalFilesystemMetadataIndex::read(&mut reader).is_err());

        // Missing parent directory.
        let missing_parent = encode_raw(
            CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION,
            &[
                (b"", CanonicalFilesystemMetadataRowKind::Directory),
                (
                    b"src/main.omg",
                    CanonicalFilesystemMetadataRowKind::File {
                        executable: false,
                        logical_byte_length: 1,
                    },
                ),
            ],
        );
        let mut reader = RecordReader::<()>::new(&missing_parent, RecordLimits::default()).unwrap();
        assert!(CanonicalFilesystemMetadataIndex::read(&mut reader).is_err());

        // Logical byte length exceeding i64::MAX.
        let oversized_len = encode_raw(
            CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION,
            &[
                (b"", CanonicalFilesystemMetadataRowKind::Directory),
                (
                    b"huge.bin",
                    CanonicalFilesystemMetadataRowKind::File {
                        executable: false,
                        logical_byte_length: (i64::MAX as u64) + 1,
                    },
                ),
            ],
        );
        let mut reader = RecordReader::<()>::new(&oversized_len, RecordLimits::default()).unwrap();
        assert!(CanonicalFilesystemMetadataIndex::read(&mut reader).is_err());
    }
}
