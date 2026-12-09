/*
Bounded capture of a materialized package-source tree (`capture_local_source`,
`capture_exact_materialized`, and `capture_local_source_from_open_root`).

Because a retained root directory handle stays pinned to its original inode if
the root path is renamed or replaced mid-capture, `capture_local_source_from_open_root`
compares the canonical path's observation before and after traversal against the
retained handle's opening metadata, and runs `verify_captured_tree` after
selected-member capture so mutations landing in already-closed subtrees reject
before publication. Whole and scoped requests share the same selection, reads,
identity hashing, and no-follow closing checks.
*/

mod selection;
mod traversal;
mod traversal_observations;
pub(crate) use traversal::{canonical_relative_path_bytes, excluded_from_capture};

use std::path::{Path, PathBuf};

use platform_custody::capability::fs::Dir as CapabilityDirectory;

use traversal_observations::SourceEntryKind;
pub(crate) use traversal_observations::{
    CapturedLocalEntry, CapturedLocalEntryKind, CapturedLocalTree, SourceTreePolicy,
};

use super::ResolvedLocalSource;
use super::filesystem::{IoResultAt, open_canonical_source_root};
use super::identity::SourceIdentityHasher;
use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::error::too_many_files;
use crate::source_acquisition::limits::{CANONICAL_DIRECTORY_MODE, LocalSourceLimits};
use crate::source_acquisition::selection::SourceCaptureRequest;
use traversal::{CapturedTreeObservations, verify_captured_tree};

#[cfg(test)]
pub(crate) fn resolve_materialized_source(
    root: &Path,
    limits: LocalSourceLimits,
) -> Result<ResolvedLocalSource, SourceResolveError> {
    Ok(capture_local_source(root, limits, SourceTreePolicy::ExactMaterialized)?.normalized)
}

pub(crate) fn capture_local_source(
    requested_root: &Path,
    limits: LocalSourceLimits,
    policy: SourceTreePolicy,
) -> Result<CapturedLocalTree, SourceResolveError> {
    capture_selected_local_source(
        requested_root,
        limits,
        policy,
        &SourceCaptureRequest::entire_tree(),
    )
}

pub(crate) fn capture_exact_materialized(
    root: &Path,
    root_directory: &CapabilityDirectory,
    limits: LocalSourceLimits,
) -> Result<CapturedLocalTree, SourceResolveError> {
    capture_local_source_from_open_root(
        root.to_path_buf(),
        root_directory.try_clone().at(root)?,
        limits,
        SourceTreePolicy::ExactMaterialized,
    )
}

pub(crate) fn capture_local_source_from_open_root(
    root: PathBuf,
    root_directory: CapabilityDirectory,
    limits: LocalSourceLimits,
    policy: SourceTreePolicy,
) -> Result<CapturedLocalTree, SourceResolveError> {
    capture_selected_source_from_open_root(
        root,
        root_directory,
        limits,
        policy,
        &SourceCaptureRequest::entire_tree(),
    )
}

pub(crate) fn capture_selected_local_source(
    requested_root: &Path,
    limits: LocalSourceLimits,
    policy: SourceTreePolicy,
    selected: &SourceCaptureRequest,
) -> Result<CapturedLocalTree, SourceResolveError> {
    let root = requested_root.canonicalize().at(requested_root)?;
    if !root.is_dir() {
        return Err(SourceResolveError::NotDirectory { path: root });
    }
    let root_directory = open_canonical_source_root(&root)?;
    capture_selected_source_from_open_root(root, root_directory, limits, policy, selected)
}

fn capture_selected_source_from_open_root(
    root: PathBuf,
    root_directory: CapabilityDirectory,
    limits: LocalSourceLimits,
    policy: SourceTreePolicy,
    selected: &SourceCaptureRequest,
) -> Result<CapturedLocalTree, SourceResolveError> {
    let mut source_entries = Vec::new();
    let opening_root = root_directory.dir_metadata().at(&root)?;
    let named_root = open_canonical_source_root(&root)?
        .dir_metadata()
        .at(&root)?;
    policy.verify_entry(&opening_root, &named_root, &root)?;
    let mut tree_observations = CapturedTreeObservations::default();
    selection::capture_members(
        &root_directory,
        &root,
        limits,
        policy,
        selected,
        &mut source_entries,
        &mut tree_observations,
    )?;
    verify_captured_tree(&root_directory, &root, &tree_observations, policy)?;
    let closing_root = open_canonical_source_root(&root)?
        .dir_metadata()
        .at(&root)?;
    policy.verify_entry(&opening_root, &closing_root, &root)?;
    source_entries.sort_by(|left, right| left.relative_bytes.cmp(&right.relative_bytes));

    let mut identity = SourceIdentityHasher::new(source_entries.len());
    let mut file_count = 0;
    let mut entries = Vec::new();
    entries
        .try_reserve_exact(source_entries.len())
        .map_err(|_| too_many_files(limits.max_entries))?;
    for entry in source_entries {
        let kind = match entry.kind {
            SourceEntryKind::Directory => {
                identity.add_directory(&entry.relative_bytes, CANONICAL_DIRECTORY_MODE);
                CapturedLocalEntryKind::Directory
            }
            SourceEntryKind::File { bytes, executable } => {
                identity.add_file(&entry.relative_bytes, executable, &bytes)?;
                file_count += 1;
                CapturedLocalEntryKind::File { bytes, executable }
            }
            SourceEntryKind::Symlink { target_bytes } => {
                identity.add_symlink(&entry.relative_bytes, &target_bytes);
                file_count += 1;
                CapturedLocalEntryKind::Symlink { target_bytes }
            }
        };
        entries.push(CapturedLocalEntry {
            relative_path: entry.relative_path,
            relative_bytes: entry.relative_bytes,
            kind,
        });
    }
    let (byte_count, content_identity) = identity.finish();
    Ok(CapturedLocalTree {
        selected: selected.clone(),
        normalized: ResolvedLocalSource {
            root,
            file_count,
            byte_count,
            content_identity,
        },
        entries,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capture_rejects_a_root_handle_for_a_different_directory() {
        let root = crate::source_acquisition::test_support::temp_root("capture-root-identity");
        let first = root.join("first");
        let second = root.join("second");
        std::fs::create_dir_all(&first).expect("create first root");
        std::fs::create_dir(&second).expect("create second root");
        let retained = open_canonical_source_root(&first).expect("retain first root");
        let result = capture_local_source_from_open_root(
            second,
            retained,
            LocalSourceLimits::default(),
            SourceTreePolicy::ExactMaterialized,
        );
        assert!(matches!(
            result,
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
        std::fs::remove_dir_all(root).expect("remove fixture");
    }

    #[test]
    fn local_capture_compares_only_included_directory_members() {
        let root = crate::source_acquisition::test_support::temp_root("capture-included-members");
        let child = root.join("src");
        std::fs::create_dir_all(&child).unwrap();
        std::fs::write(child.join("main.omg"), b"source").unwrap();
        let directory = open_canonical_source_root(&root).unwrap();
        let output = root.join(crate::source_acquisition::limits::DEFAULT_BUILD_OUTPUT_DIRECTORY);
        let limits = LocalSourceLimits::default();
        let local = SourceTreePolicy::LocalPackage;
        let exact = SourceTreePolicy::ExactMaterialized;
        let capture_identity = || {
            capture_local_source(&root, limits, local)
                .unwrap()
                .normalized
        };
        let initial = capture_identity();
        let observe = |policy| {
            let mut observations = CapturedTreeObservations::default();
            selection::capture_members(
                &directory,
                &root,
                limits,
                policy,
                &SourceCaptureRequest::entire_tree(),
                &mut Vec::new(),
                &mut observations,
            )
            .unwrap();
            observations
        };
        for create in [true, false] {
            let selected = observe(local);
            let materialized = observe(exact);
            if create {
                std::fs::create_dir(&output).unwrap();
            } else {
                std::fs::remove_dir(&output).unwrap();
            }
            verify_captured_tree(&directory, &root, &selected, local).unwrap();
            assert_eq!(capture_identity(), initial);
            assert!(matches!(
                verify_captured_tree(&directory, &root, &materialized, exact),
                Err(SourceResolveError::LocalSourceChanged { .. })
            ));
        }
        let opening = observe(local);
        let new_source = root.join("another.omg");
        std::fs::write(&new_source, b"added").unwrap();
        assert!(matches!(
            verify_captured_tree(&directory, &root, &opening, local),
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
        std::fs::remove_file(new_source).unwrap();
        // Keep the original alive so the replacement cannot reuse its identity.
        std::fs::rename(&child, &output).unwrap();
        std::fs::create_dir(&child).unwrap();
        std::fs::write(child.join("main.omg"), b"source").unwrap();
        assert!(matches!(
            verify_captured_tree(&directory, &root, &opening, local),
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
        drop(directory);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn parallel_capture_is_deterministic_and_closing_sweep_detects_nested_drift() {
        let root =
            crate::source_acquisition::test_support::temp_root("parallel-capture-determinism");
        for dir_index in 0..8 {
            let dir = root.join(format!("pkg_{dir_index}/sub_{}", dir_index % 3));
            std::fs::create_dir_all(&dir).expect("create nested dirs");
            for file_index in 0..8 {
                std::fs::write(
                    dir.join(format!("unit_{file_index}.omg")),
                    format!(
                        "const V_{dir_index}_{file_index}: u64 = {};\n",
                        dir_index * 10 + file_index
                    ),
                )
                .expect("write nested source");
            }
        }
        let limits = LocalSourceLimits::default();
        let first = capture_local_source(&root, limits, SourceTreePolicy::LocalPackage)
            .expect("first parallel capture");
        let second = capture_local_source(&root, limits, SourceTreePolicy::LocalPackage)
            .expect("second parallel capture");
        assert_eq!(first.normalized, second.normalized);
        assert_eq!(first.entries.len(), second.entries.len());
        assert_eq!(first.normalized.file_count, 64);

        // Verify the parallel closing sweep catches a single nested member change.
        let canonical = root.canonicalize().expect("canonicalize root");
        let root_dir = open_canonical_source_root(&canonical).expect("open root");
        let mut entries = Vec::new();
        let mut observations = CapturedTreeObservations::default();
        selection::capture_members(
            &root_dir,
            &canonical,
            limits,
            SourceTreePolicy::LocalPackage,
            &SourceCaptureRequest::entire_tree(),
            &mut entries,
            &mut observations,
        )
        .expect("capture members");
        verify_captured_tree(
            &root_dir,
            &canonical,
            &observations,
            SourceTreePolicy::LocalPackage,
        )
        .expect("clean parallel closing sweep");

        std::fs::write(
            root.join("pkg_5/sub_2/unit_4.omg"),
            "const DRIFT: u64 = 999;\n",
        )
        .expect("mutate nested file");
        assert!(matches!(
            verify_captured_tree(
                &root_dir,
                &canonical,
                &observations,
                SourceTreePolicy::LocalPackage
            ),
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
        drop(root_dir);
        std::fs::remove_dir_all(root).expect("remove fixture");
    }
}
