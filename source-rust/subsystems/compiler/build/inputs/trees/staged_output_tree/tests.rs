// We test `BuildStagedOutputTree` commitment binding, parent-directory recovery,
// directory rebasing, and symlink confinement.

mod file_selection;

use super::BuildStagedOutputTree;
use crate::build_output::tree_from_entries::{OutputTreeEntry, from_entries};

fn baseline_tree() -> BuildStagedOutputTree {
    from_entries(&[
        OutputTreeEntry::directory(b"docs"),
        OutputTreeEntry::directory(b"docs/inner"),
        OutputTreeEntry::regular_file(b"docs/inner/a.txt", b"alpha", false),
        OutputTreeEntry::regular_file(b"docs/inner/gen.omg", b"data Generated {}\n", false),
        OutputTreeEntry::regular_file(b"report.txt", b"report-body", false),
        OutputTreeEntry::regular_file(b"z-last.bin", b"z", false),
    ])
    .expect("baseline retained tree")
}

#[test]
fn an_explicit_output_tree_binds_its_symbolic_link_target() {
    use super::BuildStagedOutputEntryInput as Entry;
    use super::{
        RetainedStagedOutputEntry, RetainedStagedOutputEntryKind, commitment_for_retained_entries,
    };
    let entries = vec![
        RetainedStagedOutputEntry {
            relative_path: b"file".to_vec(),
            kind: RetainedStagedOutputEntryKind::File {
                bytes: b"value".as_slice().into(),
                executable: false,
            },
        },
        RetainedStagedOutputEntry {
            relative_path: b"link".to_vec(),
            kind: RetainedStagedOutputEntryKind::Symlink {
                target: b"file".to_vec(),
            },
        },
    ];
    let tree = BuildStagedOutputTree {
        commitment: commitment_for_retained_entries(&entries).unwrap(),
        entries,
    };
    let reopen = |target: &[u8]| {
        BuildStagedOutputTree::from_retained_parts(
            &tree.commitment(),
            [
                (
                    b"link".to_vec(),
                    Entry::Symlink {
                        target: target.to_vec(),
                    },
                ),
                (
                    b"file".to_vec(),
                    Entry::File {
                        bytes: b"value".as_slice().into(),
                        executable: false,
                    },
                ),
            ],
        )
    };
    assert_eq!(reopen(b"file").unwrap(), tree);
    assert!(reopen(b"other").is_err());
}

#[test]
fn recovery_requires_each_recorded_parent_to_be_a_directory() {
    use super::{
        BuildStagedOutputEntryInput, RetainedStagedOutputEntry, RetainedStagedOutputEntryKind,
        commitment_for_retained_entries,
    };
    use platform_custody::source_slab::SlabBytes;
    let path = b"docs/notes.txt".to_vec();
    let contents = SlabBytes::from(b"notes".as_slice());
    let child = RetainedStagedOutputEntry {
        relative_path: path.clone(),
        kind: RetainedStagedOutputEntryKind::File {
            bytes: contents.clone(),
            executable: false,
        },
    };
    let commitment = commitment_for_retained_entries(&[child]).unwrap();
    let recovered = BuildStagedOutputTree::from_retained_parts(
        &commitment,
        [(
            path,
            BuildStagedOutputEntryInput::File {
                bytes: contents,
                executable: false,
            },
        )],
    );
    assert!(
        recovered.is_err(),
        "recovery accepted a file whose parent directory is missing"
    );
}

#[test]
fn selecting_a_directory_retains_data_and_compiles_only_its_regular_omega_files() {
    let source = baseline_tree().select_directory(b"docs").unwrap();
    let names: Vec<_> = source
        .entries()
        .map(|entry| entry.relative_path())
        .collect();
    assert_eq!(
        names,
        [b"inner".as_slice(), b"inner/a.txt", b"inner/gen.omg"]
    );
    let files = source.source_files().unwrap();
    assert_eq!(files.len(), 1);
    assert_eq!(files[0].relative_path(), b"inner/gen.omg");
    assert_eq!(files[0].bytes(), b"data Generated {}\n");
    assert_eq!(
        source.digest(),
        source.select_directory(b"").unwrap().digest()
    );
    assert!(source.select_directory(b"inner/a.txt").is_err());
    assert!(source.select_directory(b"missing").is_err());
}

#[cfg(unix)]
#[test]
fn rebasing_a_source_directory_preserves_link_confinement() {
    let tree = from_entries(&[
        OutputTreeEntry::directory(b"generated"),
        OutputTreeEntry::regular_file(b"outside.txt", b"external", false),
        OutputTreeEntry::symbolic_link(b"generated/escape.omg", b"../outside.txt"),
    ])
    .unwrap();
    assert!(tree.select_directory(b"generated").is_err());

    let tree = from_entries(&[
        OutputTreeEntry::directory(b"generated"),
        OutputTreeEntry::regular_file(b"generated/data.txt", b"ordinary data", false),
        OutputTreeEntry::symbolic_link(b"generated/alias.omg", b"data.txt"),
    ])
    .unwrap();
    let selected = tree.select_directory(b"generated").unwrap();
    assert!(matches!(
        selected.sealed_entry(b"alias.omg").unwrap().kind(),
        super::BuildStagedOutputEntryKind::Symlink {
            target: b"data.txt"
        }
    ));
    assert!(selected.source_files().unwrap().is_empty());
}

#[cfg(not(unix))]
#[test]
fn rebasing_a_source_directory_preserves_link_confinement() {
    let err = from_entries(&[
        OutputTreeEntry::directory(b"generated"),
        OutputTreeEntry::regular_file(b"outside.txt", b"external", false),
        OutputTreeEntry::symbolic_link(b"generated/escape.omg", b"../outside.txt"),
    ])
    .unwrap_err();
    assert!(
        err.iter().any(|diag| diag
            .message
            .contains("cannot faithfully materialize retained symlink kind")),
        "expected retained symlink refusal on non-Unix host, got: {err:?}"
    );
}

#[test]
fn staged_output_tree_and_generated_source_records_verify_invariants_on_read() {
    use super::{
        BuildStagedOutputTreeCommitment, PackageGeneratedSource, RetainedStagedOutputEntry,
        RetainedStagedOutputEntryKind, commitment_for_retained_entries,
    };
    use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};

    let tree = baseline_tree();
    let mut writer = RecordWriter::new(RecordLimits::default());
    tree.write(&mut writer).unwrap();
    let mut bytes = writer.finish();
    let mut reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
    assert_eq!(BuildStagedOutputTree::read(&mut reader).unwrap(), tree);
    reader.finish().unwrap();

    // Flipping a commitment byte must be rejected on read.
    bytes[0] ^= 0x01;
    let mut bad_reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
    assert!(BuildStagedOutputTree::read(&mut bad_reader).is_err());

    // Forged tree with matching commitment digest but escaping symlink target must be rejected.
    let escaping_entries = vec![RetainedStagedOutputEntry {
        relative_path: b"escape".to_vec(),
        kind: RetainedStagedOutputEntryKind::Symlink {
            target: b"../secret".to_vec(),
        },
    }];
    let escaping_commitment = commitment_for_retained_entries(&escaping_entries).unwrap();
    let mut forged_writer = RecordWriter::new(RecordLimits::default());
    escaping_commitment.write(&mut forged_writer).unwrap();
    escaping_entries.write(&mut forged_writer).unwrap();
    let forged_bytes = forged_writer.finish();
    let mut forged_reader =
        RecordReader::<()>::new(&forged_bytes, RecordLimits::default()).unwrap();
    assert!(BuildStagedOutputTree::read(&mut forged_reader).is_err());

    // Forged tree with missing parent directory must be rejected even with matching commitment.
    let orphan_entries = vec![RetainedStagedOutputEntry {
        relative_path: b"missing/child.txt".to_vec(),
        kind: RetainedStagedOutputEntryKind::File {
            bytes: platform_custody::source_slab::SlabBytes::from(b"x".as_slice()),
            executable: false,
        },
    }];
    let orphan_commitment = commitment_for_retained_entries(&orphan_entries).unwrap();
    let mut orphan_writer = RecordWriter::new(RecordLimits::default());
    orphan_commitment.write(&mut orphan_writer).unwrap();
    orphan_entries.write(&mut orphan_writer).unwrap();
    let orphan_bytes = orphan_writer.finish();
    let mut orphan_reader =
        RecordReader::<()>::new(&orphan_bytes, RecordLimits::default()).unwrap();
    assert!(BuildStagedOutputTree::read(&mut orphan_reader).is_err());

    // Valid PackageGeneratedSource round-trips cleanly.
    let generated = PackageGeneratedSource::from_retained_parts(
        b"gen/item.omg".to_vec(),
        b"data Item {}\n".as_slice(),
    );
    let mut gen_writer = RecordWriter::new(RecordLimits::default());
    generated.write(&mut gen_writer).unwrap();
    let mut gen_bytes = gen_writer.finish();
    let mut gen_reader = RecordReader::<()>::new(&gen_bytes, RecordLimits::default()).unwrap();
    assert_eq!(
        PackageGeneratedSource::read(&mut gen_reader).unwrap(),
        generated
    );
    gen_reader.finish().unwrap();

    // Tampering with the trailing digest byte must fail on read.
    *gen_bytes.last_mut().unwrap() ^= 0xff;
    let mut bad_gen_reader = RecordReader::<()>::new(&gen_bytes, RecordLimits::default()).unwrap();
    assert!(PackageGeneratedSource::read(&mut bad_gen_reader).is_err());

    // Invalid generated source path (not `.omg`) must fail on read even with matching digest.
    let bad_path_source = PackageGeneratedSource::from_retained_parts(
        b"not_omega.txt".to_vec(),
        b"data Item {}\n".as_slice(),
    );
    let mut bad_path_writer = RecordWriter::new(RecordLimits::default());
    bad_path_source.write(&mut bad_path_writer).unwrap();
    let bad_path_bytes = bad_path_writer.finish();
    let mut bad_path_reader =
        RecordReader::<()>::new(&bad_path_bytes, RecordLimits::default()).unwrap();
    assert!(PackageGeneratedSource::read(&mut bad_path_reader).is_err());

    // Non-matching commitment count must fail on read.
    let mismatched_commitment =
        BuildStagedOutputTreeCommitment::from_retained_parts([0u8; 32], 1, 0);
    let mut mismatch_writer = RecordWriter::new(RecordLimits::default());
    mismatched_commitment.write(&mut mismatch_writer).unwrap();
    Vec::<RetainedStagedOutputEntry>::new()
        .write(&mut mismatch_writer)
        .unwrap();
    let mismatch_bytes = mismatch_writer.finish();
    let mut mismatch_reader =
        RecordReader::<()>::new(&mismatch_bytes, RecordLimits::default()).unwrap();
    assert!(BuildStagedOutputTree::read(&mut mismatch_reader).is_err());
}
