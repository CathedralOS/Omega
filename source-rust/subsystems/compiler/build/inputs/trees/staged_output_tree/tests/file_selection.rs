// We test `BuildStagedOutputTree::select_files` for ancestor directory
// synthesis, canonical ordering, `Arc<[u8]>` byte sharing, and collision
// rejection.

use super::baseline_tree;
use crate::build_output::empty;
use crate::build_output::staged_output_tree::RetainedStagedOutputEntryKind;
use crate::build_output::tree_from_entries::{OutputTreeEntry, from_entries};

#[test]
fn selects_only_requested_files_and_ancestors_in_canonical_order() {
    let tree = baseline_tree();
    let selected = tree
        .select_files(&[
            (b"report.txt", b"report.txt"),
            (b"docs/inner/a.txt", b"docs/inner/a.txt"),
        ])
        .unwrap();
    let expected = from_entries(&[
        OutputTreeEntry::directory(b"docs"),
        OutputTreeEntry::directory(b"docs/inner"),
        OutputTreeEntry::regular_file(b"docs/inner/a.txt", b"alpha", false),
        OutputTreeEntry::regular_file(b"report.txt", b"report-body", false),
    ])
    .unwrap();
    assert_eq!(selected, expected);
    assert_eq!(
        selected,
        tree.select_files(&[
            (b"docs/inner/a.txt", b"docs/inner/a.txt"),
            (b"report.txt", b"report.txt")
        ])
        .unwrap()
    );
    assert_eq!(
        tree.select_files(&[(b"report.txt", b"report.txt")])
            .unwrap()
            .entry_count(),
        1
    );
    assert_eq!(tree.select_files(&[]).unwrap(), empty());
    assert_eq!(tree.entry_count(), 6);
    for selected_entry in &selected.entries {
        let RetainedStagedOutputEntryKind::File {
            bytes: selected_bytes,
            ..
        } = &selected_entry.kind
        else {
            continue;
        };
        let original_entry = tree
            .entries
            .iter()
            .find(|entry| entry.relative_path == selected_entry.relative_path)
            .unwrap();
        let RetainedStagedOutputEntryKind::File {
            bytes: original_bytes,
            ..
        } = &original_entry.kind
        else {
            panic!("original regular file")
        };
        assert!(platform_custody::source_slab::SlabBytes::ptr_eq(
            selected_bytes,
            original_bytes
        ));
    }
}

#[test]
fn rejects_missing_noncanonical_directory_and_duplicate_requests() {
    let tree = baseline_tree();
    for requested in [
        b"missing".as_slice(),
        b"docs",
        b"docs/inner",
        b"./report.txt",
        b"docs/../report.txt",
        b"",
        b"docs\\inner\\a.txt",
    ] {
        assert!(tree.select_files(&[(requested, requested)]).is_err());
    }
    assert!(
        tree.select_files(&[
            (b"report.txt", b"report.txt"),
            (b"report.txt", b"report.txt")
        ])
        .is_err()
    );
    assert!(
        tree.select_files(&[
            (b"docs/inner/a.txt", b"docs/inner/a.txt"),
            (b"docs", b"docs")
        ])
        .is_err()
    );
}

#[test]
fn public_names_can_share_sealed_bytes_and_have_their_own_directory_tree() {
    let tree = baseline_tree();
    let selection = tree
        .select_files(&[(b"release/one", b"report.txt"), (b"second", b"report.txt")])
        .unwrap();
    let expected = from_entries(&[
        OutputTreeEntry::directory(b"release"),
        OutputTreeEntry::regular_file(b"release/one", b"report-body", false),
        OutputTreeEntry::regular_file(b"second", b"report-body", false),
    ])
    .unwrap();
    assert_eq!(selection, expected);
    assert!(tree.select_files(&[(b"../export", b"report.txt")]).is_err());
    assert!(
        tree.select_files(&[(b"leaf", b"report.txt"), (b"leaf/child", b"report.txt")])
            .is_err()
    );
    assert!(
        tree.select_files(&[(b"leaf/child", b"report.txt"), (b"leaf", b"report.txt")])
            .is_err()
    );
    let shared_ancestors = tree
        .select_files(&[
            (b"a/b/c/z.txt", b"report.txt"),
            (b"a/b/c/a.txt", b"report.txt"),
            (b"a/b/mid.txt", b"report.txt"),
        ])
        .unwrap();
    let expected_shared = from_entries(&[
        OutputTreeEntry::directory(b"a"),
        OutputTreeEntry::directory(b"a/b"),
        OutputTreeEntry::directory(b"a/b/c"),
        OutputTreeEntry::regular_file(b"a/b/c/a.txt", b"report-body", false),
        OutputTreeEntry::regular_file(b"a/b/c/z.txt", b"report-body", false),
        OutputTreeEntry::regular_file(b"a/b/mid.txt", b"report-body", false),
    ])
    .unwrap();
    assert_eq!(shared_ancestors, expected_shared);
}
