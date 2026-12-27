// Unit tests for `CapturedBuildSourceInput` subset verification, canonical entry
// ordering, non-following snapshot reads, and sibling-prefix directory listing.

use super::{
    CanonicalFilesystemMetadataIndex, CanonicalFilesystemMetadataRowKind, CapturedBuildSourceInput,
    CapturedSourceEntry, CapturedSourceEntryKind,
};
use crate::filesystem_authority::CanonicalFilesystemMetadataRow;

fn index(rows: &[(&[u8], CanonicalFilesystemMetadataRowKind)]) -> CanonicalFilesystemMetadataIndex {
    CanonicalFilesystemMetadataIndex::version_1(
        [0x42; 32],
        rows.iter()
            .map(|(path, kind)| CanonicalFilesystemMetadataRow::new(*path, *kind)),
    )
    .expect("construct canonical source metadata")
}

fn input_with_template() -> CapturedBuildSourceInput {
    CapturedBuildSourceInput::from_capture_rows(
        index(&[
            (b"", CanonicalFilesystemMetadataRowKind::Directory),
            (b"templates", CanonicalFilesystemMetadataRowKind::Directory),
            (
                b"templates/banner.tmpl",
                CanonicalFilesystemMetadataRowKind::File {
                    executable: false,
                    logical_byte_length: 11,
                },
            ),
            (
                b"tools/run.sh",
                CanonicalFilesystemMetadataRowKind::File {
                    executable: true,
                    logical_byte_length: 3,
                },
            ),
            (b"tools", CanonicalFilesystemMetadataRowKind::Directory),
            (
                b"link",
                CanonicalFilesystemMetadataRowKind::Symlink {
                    target_spelling_logical_byte_length: 9,
                },
            ),
        ]),
        [
            (b"templates".to_vec(), CapturedSourceEntry::Directory),
            (
                b"templates/banner.tmpl".to_vec(),
                CapturedSourceEntry::file(b"HELLO WORLD".to_vec(), false),
            ),
            (b"tools".to_vec(), CapturedSourceEntry::Directory),
            (
                b"tools/run.sh".to_vec(),
                CapturedSourceEntry::file(b"RUN".to_vec(), true),
            ),
            (
                b"link".to_vec(),
                CapturedSourceEntry::symlink(b"templates".to_vec()),
            ),
        ],
    )
    .expect("assemble captured build source input")
}

#[test]
fn capture_subset_compares_exact_bytes_not_only_paths_and_lengths() {
    let complete = input_with_template();
    let subset = |bytes: &[u8]| {
        CapturedBuildSourceInput::from_capture_rows(
            index(&[
                (b"", CanonicalFilesystemMetadataRowKind::Directory),
                (b"templates", CanonicalFilesystemMetadataRowKind::Directory),
                (
                    b"templates/banner.tmpl",
                    CanonicalFilesystemMetadataRowKind::File {
                        executable: false,
                        logical_byte_length: 11,
                    },
                ),
            ]),
            [
                (b"templates".to_vec(), CapturedSourceEntry::Directory),
                (
                    b"templates/banner.tmpl".to_vec(),
                    CapturedSourceEntry::file(bytes.to_vec(), false),
                ),
            ],
        )
        .unwrap()
    };
    assert!(subset(b"HELLO WORLD").is_subset_of(&complete));
    assert!(!subset(b"OTHER BYTES").is_subset_of(&complete));
    assert!(!complete.is_subset_of(&subset(b"HELLO WORLD")));
}

#[test]
fn captured_inventory_lists_entries_in_deterministic_canonical_order() {
    let input = input_with_template();
    assert_eq!(input.entry_count(), 6, "inventory includes the root row");
    assert_eq!(input.file_bytes(), 14);
    let inventory = input.inventory();
    assert_eq!(inventory.entry_count(), input.entry_count());
    assert_eq!(inventory.file_bytes(), input.file_bytes());
    assert_eq!(
        inventory
            .source_metadata_identity()
            .source_content_commitment(),
        [0x42; 32]
    );
    let listed = input
        .entries()
        .map(|entry| {
            (
                entry.relative_path().to_vec(),
                match entry.kind() {
                    CapturedSourceEntryKind::Directory => "dir",
                    CapturedSourceEntryKind::File { .. } => "file",
                    CapturedSourceEntryKind::Symlink { .. } => "link",
                },
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        listed,
        vec![
            (b"link".to_vec(), "link"),
            (b"templates".to_vec(), "dir"),
            (b"templates/banner.tmpl".to_vec(), "file"),
            (b"tools".to_vec(), "dir"),
            (b"tools/run.sh".to_vec(), "file"),
        ],
        "entries list in unsigned canonical byte order"
    );
    let template = input
        .file(b"templates/banner.tmpl")
        .expect("exact captured file lookup");
    assert_eq!(template.bytes(), b"HELLO WORLD");
    assert!(!template.executable());
    assert!(
        input.file(b"link").is_none(),
        "a captured link is inert data, not a file"
    );
    assert!(input.file(b"absent").is_none());
}

#[test]
fn snapshot_reads_retained_bytes_and_leaves_links_inert() {
    use super::{SourceSnapshotEntry, SourceSnapshotError, SourceSnapshotMetadata};

    let input = input_with_template();
    assert_eq!(
        input.read(b"templates/banner.tmpl", 6, 20),
        Ok(&b"WORLD"[..])
    );
    assert_eq!(
        input.read(b"tools/run.sh", u64::MAX, 1),
        Err(SourceSnapshotError::InvalidRange)
    );
    assert_eq!(
        input.metadata(b"link"),
        Ok(SourceSnapshotMetadata::Symlink {
            target_byte_length: 9
        })
    );
    assert_eq!(input.read_link(b"link"), Ok(&b"templates"[..]));
    assert_eq!(
        input.lookup(b"link/banner.tmpl"),
        Err(SourceSnapshotError::SymlinkTraversal)
    );
    assert_eq!(
        input.lookup(b"templates/banner.tmpl/child"),
        Err(SourceSnapshotError::NotDirectory)
    );
    assert_eq!(
        input.lookup(b"ghost/child"),
        Err(SourceSnapshotError::NotFound)
    );
    assert_eq!(
        input.lookup(b"templates/banner.tmpl"),
        Ok(SourceSnapshotEntry::File(b"HELLO WORLD"))
    );
    assert_eq!(
        input.read(b"link", 0, 1),
        Err(SourceSnapshotError::SymlinkTraversal)
    );
    assert_eq!(
        input.lookup(b"templates/../tools"),
        Err(SourceSnapshotError::InvalidPath)
    );
    assert_eq!(
        input.list(b"templates").unwrap(),
        vec![(
            &b"banner.tmpl"[..],
            SourceSnapshotEntry::File(b"HELLO WORLD")
        )]
    );
}

#[test]
fn list_handles_sibling_prefixes_around_slash_byte() {
    use super::SourceSnapshotEntry;

    let input = CapturedBuildSourceInput::from_capture_rows(
        index(&[
            (b"", CanonicalFilesystemMetadataRowKind::Directory),
            (b"dir", CanonicalFilesystemMetadataRowKind::Directory),
            (
                b"dir-a",
                CanonicalFilesystemMetadataRowKind::File {
                    executable: false,
                    logical_byte_length: 1,
                },
            ),
            (
                b"dir.b",
                CanonicalFilesystemMetadataRowKind::File {
                    executable: false,
                    logical_byte_length: 1,
                },
            ),
            (b"dir/sub", CanonicalFilesystemMetadataRowKind::Directory),
            (
                b"dir/sub/deep",
                CanonicalFilesystemMetadataRowKind::File {
                    executable: false,
                    logical_byte_length: 4,
                },
            ),
            (
                b"dir/top",
                CanonicalFilesystemMetadataRowKind::File {
                    executable: false,
                    logical_byte_length: 3,
                },
            ),
            (
                b"dir0",
                CanonicalFilesystemMetadataRowKind::File {
                    executable: false,
                    logical_byte_length: 1,
                },
            ),
        ]),
        [
            (b"dir".to_vec(), CapturedSourceEntry::Directory),
            (
                b"dir-a".to_vec(),
                CapturedSourceEntry::file(b"a".to_vec(), false),
            ),
            (
                b"dir.b".to_vec(),
                CapturedSourceEntry::file(b"b".to_vec(), false),
            ),
            (b"dir/sub".to_vec(), CapturedSourceEntry::Directory),
            (
                b"dir/sub/deep".to_vec(),
                CapturedSourceEntry::file(b"deep".to_vec(), false),
            ),
            (
                b"dir/top".to_vec(),
                CapturedSourceEntry::file(b"top".to_vec(), false),
            ),
            (
                b"dir0".to_vec(),
                CapturedSourceEntry::file(b"0".to_vec(), false),
            ),
        ],
    )
    .expect("construct input with sibling prefixes");

    assert_eq!(
        input.list(b"dir").unwrap(),
        vec![
            (&b"sub"[..], SourceSnapshotEntry::Directory),
            (&b"top"[..], SourceSnapshotEntry::File(b"top")),
        ]
    );
    assert_eq!(
        input.list(b"").unwrap(),
        vec![
            (&b"dir"[..], SourceSnapshotEntry::Directory),
            (&b"dir-a"[..], SourceSnapshotEntry::File(b"a")),
            (&b"dir.b"[..], SourceSnapshotEntry::File(b"b")),
            (&b"dir0"[..], SourceSnapshotEntry::File(b"0")),
        ]
    );
}

#[test]
fn captured_source_records_round_trip_and_reject_forged_digests_or_metadata_mismatch() {
    use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};
    use std::sync::Arc;

    let input = input_with_template();
    let mut writer = RecordWriter::new(RecordLimits::default());
    input.write(&mut writer).unwrap();
    let bytes = writer.finish();
    let mut reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
    assert_eq!(
        <CapturedBuildSourceInput as Record>::read(&mut reader).unwrap(),
        input
    );
    reader.finish().unwrap();

    // Tampering with trailing file_bytes u64 must be rejected on read.
    let mut wrong_total = bytes.clone();
    *wrong_total.last_mut().unwrap() ^= 0x01;
    let mut wrong_reader = RecordReader::<()>::new(&wrong_total, RecordLimits::default()).unwrap();
    assert!(<CapturedBuildSourceInput as Record>::read(&mut wrong_reader).is_err());

    // Tampering with a file entry digest must be rejected on read.
    let mut forged_entry_writer = RecordWriter::new(RecordLimits::default());
    CapturedSourceEntry::File {
        bytes: platform_custody::source_slab::SlabBytes::from(b"payload".as_slice()),
        digest: [0x11; 32],
        executable: false,
    }
    .write(&mut forged_entry_writer)
    .unwrap();
    let forged_entry_bytes = forged_entry_writer.finish();
    let mut forged_entry_reader =
        RecordReader::<()>::new(&forged_entry_bytes, RecordLimits::default()).unwrap();
    assert!(CapturedSourceEntry::read(&mut forged_entry_reader).is_err());

    // Tampering with a symlink entry digest must be rejected on read.
    let mut forged_link_writer = RecordWriter::new(RecordLimits::default());
    CapturedSourceEntry::Symlink {
        target: Arc::from(b"target".as_slice()),
        digest: [0x22; 32],
    }
    .write(&mut forged_link_writer)
    .unwrap();
    let forged_link_bytes = forged_link_writer.finish();
    let mut forged_link_reader =
        RecordReader::<()>::new(&forged_link_bytes, RecordLimits::default()).unwrap();
    assert!(CapturedSourceEntry::read(&mut forged_link_reader).is_err());

    // Forged CapturedBuildSourceInput omitting an entry present in metadata must be rejected.
    let meta = Arc::new(index(&[
        (b"", CanonicalFilesystemMetadataRowKind::Directory),
        (b"templates", CanonicalFilesystemMetadataRowKind::Directory),
    ]));
    let empty_entries: Arc<[(Vec<u8>, CapturedSourceEntry)]> = Arc::from([]);
    let mut omitted_writer = RecordWriter::new(RecordLimits::default());
    meta.write(&mut omitted_writer).unwrap();
    empty_entries.write(&mut omitted_writer).unwrap();
    0u64.write(&mut omitted_writer).unwrap();
    let omitted_bytes = omitted_writer.finish();
    let mut omitted_reader =
        RecordReader::<()>::new(&omitted_bytes, RecordLimits::default()).unwrap();
    assert!(<CapturedBuildSourceInput as Record>::read(&mut omitted_reader).is_err());
}
