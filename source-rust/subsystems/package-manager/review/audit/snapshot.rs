// Captures verified source snapshots from in-memory trees or physical custody roots, classifies model-readable text vs binary entries, and renders snapshot metadata.

use super::{
    BoundedOutput, DiffBudget, MAXIMUM_BYTES_PER_SNAPSHOT, MAXIMUM_ENTRIES_PER_SNAPSHOT,
    MAXIMUM_METADATA_BYTES_PER_SNAPSHOT, PackageSourcePatchError, PackageSourcePatchSide,
    myers_diff, render_hunks, source_line_count, split_lines,
};
use crate::resolution::source::PackageSourceCustody;
use build_consent::source_acquisition::local::operations::{
    capture_verified_package_source_snapshot, verify_package_source_snapshot,
};
use build_consent::source_acquisition::local::resolution_observations::{
    VerifiedPackageSourceEntry, VerifiedPackageSourceEntryKind,
};
use build_consent::source_acquisition::{
    GitObjectIdAlgorithm, ImmutableSourceResolution, LocalSourceLimits,
};
use std::borrow::Cow;

#[derive(Debug, PartialEq, Eq)]
pub(super) enum SnapshotEntryKind<'source> {
    Directory,
    File {
        bytes: Cow<'source, [u8]>,
        executable: bool,
    },
    Symlink {
        target_bytes: Cow<'source, [u8]>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum FileContentReviewKind {
    NonFile,
    Unchanged,
    UnavailableBinaryOrNonUtf8,
    CompleteTextPatch,
}

pub(super) type CapturedSnapshotEntries<'source> = Vec<(Vec<u8>, SnapshotEntryKind<'source>)>;

pub(super) fn render_resolution(
    output: &mut BoundedOutput,
    side: &str,
    resolution: Option<&ImmutableSourceResolution>,
) -> Result<(), PackageSourcePatchError> {
    output.push(side)?;
    output.push("_resolution_kind ")?;
    match resolution {
        None => output.push("absent\n")?,
        Some(ImmutableSourceResolution::Git {
            commit,
            tree,
            content,
        }) => {
            output.push("git\n")?;
            output.push(side)?;
            output.push("_git_object_format ")?;
            output.push(match commit.algorithm() {
                GitObjectIdAlgorithm::Sha1 => "sha1\n",
                GitObjectIdAlgorithm::Sha256 => "sha256\n",
            })?;
            let mut hex = [0u8; 64];
            push_hex_row(
                output,
                side,
                "_git_commit ",
                commit.encode_hex_into(&mut hex),
            )?;
            push_hex_row(output, side, "_git_tree ", tree.encode_hex_into(&mut hex))?;
            push_hex32_row(output, side, "_source_content ", content.digest())?;
        }
        Some(ImmutableSourceResolution::Bundled { content }) => {
            output.push("bundled\n")?;
            push_hex32_row(output, side, "_source_content ", content.digest())?;
        }
        Some(ImmutableSourceResolution::Workspace { content }) => {
            output.push("workspace\n")?;
            push_hex32_row(output, side, "_source_content ", content.digest())?;
        }
        Some(ImmutableSourceResolution::ExternalLocal { content }) => {
            output.push("external_local\n")?;
            push_hex32_row(output, side, "_source_content ", content.digest())?;
        }
    }
    Ok(())
}

fn push_hex_row(
    output: &mut BoundedOutput,
    side: &str,
    field: &str,
    value: &str,
) -> Result<(), PackageSourcePatchError> {
    output.push(side)?;
    output.push(field)?;
    output.push(value)?;
    output.push("\n")
}

fn push_hex32_row(
    output: &mut BoundedOutput,
    side: &str,
    field: &str,
    digest: &[u8; 32],
) -> Result<(), PackageSourcePatchError> {
    output.push(side)?;
    output.push(field)?;
    output.push_hex_32(digest)?;
    output.push("\n")
}

pub(super) fn capture_snapshot<'source>(
    custody: &'source PackageSourceCustody,
    side: PackageSourcePatchSide,
) -> Result<CapturedSnapshotEntries<'source>, PackageSourcePatchError> {
    custody
        .selection_evidence()
        .revalidate()
        .map_err(|error| PackageSourcePatchError::SourceSelectionCustody { side, error })?;
    let custody_limits = custody.source_limits();
    let review_limits = LocalSourceLimits {
        max_entries: custody_limits.max_entries.min(MAXIMUM_ENTRIES_PER_SNAPSHOT),
        max_bytes: custody_limits.max_bytes.min(MAXIMUM_BYTES_PER_SNAPSHOT),
        max_depth: custody_limits.max_depth,
    };
    if let Some(tree) = custody.captured_source() {
        return capture_borrowed_entries(tree, review_limits, side);
    }
    let entries = capture_verified_package_source_snapshot(
        custody.snapshot_root(),
        custody.materialization().content(),
        review_limits,
    )
    .map_err(|error| PackageSourcePatchError::SourceCustody { side, error })?;
    let mut metadata_bytes = 0_usize;
    let mut captured: CapturedSnapshotEntries<'source> = Vec::with_capacity(entries.len());
    let mut needs_sort = false;
    for VerifiedPackageSourceEntry {
        relative_path,
        kind,
    } in entries
    {
        let entry_kind = match kind {
            VerifiedPackageSourceEntryKind::Directory => SnapshotEntryKind::Directory,
            VerifiedPackageSourceEntryKind::File { bytes, executable } => SnapshotEntryKind::File {
                bytes: Cow::Owned(bytes),
                executable,
            },
            VerifiedPackageSourceEntryKind::Symlink { target_bytes } => {
                SnapshotEntryKind::Symlink {
                    target_bytes: Cow::Owned(target_bytes),
                }
            }
        };
        push_snapshot_entry(
            &mut captured,
            &mut needs_sort,
            &mut metadata_bytes,
            relative_path,
            entry_kind,
            side,
        )?;
    }
    finalize_snapshot_entries(&mut captured, needs_sort);
    Ok(captured)
}

fn push_snapshot_entry<'source>(
    captured: &mut CapturedSnapshotEntries<'source>,
    needs_sort: &mut bool,
    metadata_bytes: &mut usize,
    relative_path: Vec<u8>,
    kind: SnapshotEntryKind<'source>,
    side: PackageSourcePatchSide,
) -> Result<(), PackageSourcePatchError> {
    *metadata_bytes = metadata_bytes
        .checked_add(relative_path.len())
        .and_then(|total| {
            if let SnapshotEntryKind::Symlink { target_bytes } = &kind {
                total.checked_add(target_bytes.len())
            } else {
                Some(total)
            }
        })
        .ok_or(PackageSourcePatchError::SourceMetadataExceeded {
            side,
            maximum_bytes: MAXIMUM_METADATA_BYTES_PER_SNAPSHOT,
        })?;
    if *metadata_bytes > MAXIMUM_METADATA_BYTES_PER_SNAPSHOT {
        return Err(PackageSourcePatchError::SourceMetadataExceeded {
            side,
            maximum_bytes: MAXIMUM_METADATA_BYTES_PER_SNAPSHOT,
        });
    }
    if !*needs_sort
        && captured
            .last()
            .is_some_and(|(last, _)| last.as_slice() >= relative_path.as_slice())
    {
        *needs_sort = true;
    }
    captured.push((relative_path, kind));
    Ok(())
}

fn finalize_snapshot_entries(captured: &mut CapturedSnapshotEntries<'_>, needs_sort: bool) {
    if !needs_sort || captured.len() <= 1 {
        return;
    }
    // Stable sort preserves insertion order for duplicate paths so the final entry wins.
    captured.sort_by(|(left, _), (right, _)| left.as_slice().cmp(right.as_slice()));
    let mut write_index = 0usize;
    for read_index in 0..captured.len() {
        if write_index > 0 && captured[write_index - 1].0 == captured[read_index].0 {
            let entry =
                std::mem::replace(&mut captured[read_index].1, SnapshotEntryKind::Directory);
            captured[write_index - 1].1 = entry;
        } else {
            if write_index != read_index {
                captured.swap(write_index, read_index);
            }
            write_index += 1;
        }
    }
    captured.truncate(write_index);
}

fn capture_borrowed_entries<'source>(
    tree: &'source build_consent::source_acquisition::capture::CapturedSourceTree,
    limits: LocalSourceLimits,
    side: PackageSourcePatchSide,
) -> Result<CapturedSnapshotEntries<'source>, PackageSourcePatchError> {
    use build_consent::source_acquisition::SourceResolveError;
    use build_consent::source_acquisition::capture::CapturedSourceNode;
    let mut captured: CapturedSnapshotEntries<'source> =
        Vec::with_capacity(tree.entries().size_hint().0.min(limits.max_entries));
    let mut needs_sort = false;
    let mut payload_bytes = 0u64;
    let mut metadata_bytes = 0_usize;
    for (entry_index, (path, node)) in tree.entries().enumerate() {
        if entry_index >= limits.max_entries {
            return Err(PackageSourcePatchError::SourceCustody {
                side,
                error: SourceResolveError::TooManyFiles {
                    limit: limits.max_entries,
                },
            });
        }
        let mut relative_path = Vec::with_capacity(path.as_os_str().len());
        let mut component_count = 0usize;
        for component in path.components() {
            if component_count > 0 {
                relative_path.push(b'/');
            }
            relative_path.extend_from_slice(component.as_os_str().as_encoded_bytes());
            component_count += 1;
        }
        let directory_depth =
            component_count - usize::from(!matches!(node, CapturedSourceNode::Directory));
        if directory_depth > limits.max_depth {
            return Err(PackageSourcePatchError::SourceCustody {
                side,
                error: SourceResolveError::TooDeep {
                    path: path.to_path_buf(),
                    limit: limits.max_depth,
                },
            });
        }
        let size = match node {
            CapturedSourceNode::Directory => 0,
            CapturedSourceNode::File { bytes, .. } => bytes.len(),
            CapturedSourceNode::Symlink { target } => target.as_os_str().as_encoded_bytes().len(),
        };
        payload_bytes = payload_bytes
            .checked_add(size as u64)
            .filter(|total| *total <= limits.max_bytes)
            .ok_or(PackageSourcePatchError::SourceCustody {
                side,
                error: SourceResolveError::TooManyBytes {
                    limit: limits.max_bytes,
                },
            })?;
        let kind = match node {
            CapturedSourceNode::Directory => SnapshotEntryKind::Directory,
            CapturedSourceNode::File { bytes, executable } => SnapshotEntryKind::File {
                bytes: Cow::Borrowed(bytes),
                executable: *executable,
            },
            CapturedSourceNode::Symlink { target } => SnapshotEntryKind::Symlink {
                target_bytes: Cow::Borrowed(target.as_os_str().as_encoded_bytes()),
            },
        };
        push_snapshot_entry(
            &mut captured,
            &mut needs_sort,
            &mut metadata_bytes,
            relative_path,
            kind,
            side,
        )?;
    }
    finalize_snapshot_entries(&mut captured, needs_sort);
    Ok(captured)
}

pub(super) fn revalidate_snapshot(
    custody: &PackageSourceCustody,
    side: PackageSourcePatchSide,
) -> Result<(), PackageSourcePatchError> {
    custody
        .selection_evidence()
        .revalidate()
        .map_err(|error| PackageSourcePatchError::SourceSelectionCustody { side, error })?;
    if custody.captured_source().is_some() {
        return Ok(());
    }
    verify_package_source_snapshot(
        custody.snapshot_root(),
        custody.materialization().content(),
        custody.source_limits(),
    )
    .map_err(|error| PackageSourcePatchError::SourceCustody { side, error })
}

pub(super) fn render_entry(
    output: &mut BoundedOutput,
    budget: &mut DiffBudget,
    path: &[u8],
    baseline: Option<&SnapshotEntryKind<'_>>,
    candidate: Option<&SnapshotEntryKind<'_>>,
    content_review: FileContentReviewKind,
) -> Result<(), PackageSourcePatchError> {
    output.push("entry ")?;
    output.push_escaped(path)?;
    output.push("\nbaseline_kind ")?;
    output.push(entry_kind_token(baseline))?;
    output.push("\ncandidate_kind ")?;
    output.push(entry_kind_token(candidate))?;
    output.push("\n")?;

    if let Some(SnapshotEntryKind::Symlink { target_bytes }) = baseline {
        output.push("baseline_target ")?;
        output.push_escaped(target_bytes)?;
        output.push("\n")?;
    }
    if let Some(SnapshotEntryKind::Symlink { target_bytes }) = candidate {
        output.push("candidate_target ")?;
        output.push_escaped(target_bytes)?;
        output.push("\n")?;
    }

    let baseline_file = file_parts(baseline);
    let candidate_file = file_parts(candidate);
    if baseline_file.is_some() || candidate_file.is_some() {
        output.push("baseline_executable ")?;
        output.push(optional_bool_token(
            baseline_file.map(|(_, executable)| executable),
        ))?;
        output.push("\ncandidate_executable ")?;
        output.push(optional_bool_token(
            candidate_file.map(|(_, executable)| executable),
        ))?;
        output.push("\n")?;
        let baseline_bytes = baseline_file.map_or(&[][..], |(bytes, _)| bytes);
        let candidate_bytes = candidate_file.map_or(&[][..], |(bytes, _)| bytes);
        match content_review {
            FileContentReviewKind::Unchanged => {
                output.push("content_review unchanged\n")?;
            }
            FileContentReviewKind::UnavailableBinaryOrNonUtf8 => {
                output.push("content_review unavailable_binary_or_non_utf8\n")?;
                render_file_summary(output, "baseline", baseline_file.map(|(bytes, _)| bytes))?;
                render_file_summary(output, "candidate", candidate_file.map(|(bytes, _)| bytes))?;
            }
            FileContentReviewKind::CompleteTextPatch => {
                output.push("content_review complete_text_patch\n")?;
                let baseline_line_count = source_line_count(baseline_bytes);
                let candidate_line_count = source_line_count(candidate_bytes);
                budget.add_lines(baseline_line_count, candidate_line_count)?;
                let baseline_lines =
                    split_lines(baseline_bytes, baseline_line_count, budget.maximum_lines)?;
                let candidate_lines =
                    split_lines(candidate_bytes, candidate_line_count, budget.maximum_lines)?;
                let edits = myers_diff(&baseline_lines, &candidate_lines, budget)?;
                render_hunks(output, &baseline_lines, &candidate_lines, &edits)?;
            }
            FileContentReviewKind::NonFile => {
                unreachable!("file entry must have a file content review classification");
            }
        }
    }
    output.push("end_entry\n")
}

pub(super) fn classify_file_content_review(
    baseline: Option<&SnapshotEntryKind<'_>>,
    candidate: Option<&SnapshotEntryKind<'_>>,
) -> FileContentReviewKind {
    let baseline_file = file_parts(baseline);
    let candidate_file = file_parts(candidate);
    if baseline_file.is_none() && candidate_file.is_none() {
        return FileContentReviewKind::NonFile;
    }
    if matches!((baseline_file, candidate_file), (Some((old, _)), Some((new, _))) if old == new) {
        return FileContentReviewKind::Unchanged;
    }
    let baseline_bytes = baseline_file.map_or(&[][..], |(bytes, _)| bytes);
    let candidate_bytes = candidate_file.map_or(&[][..], |(bytes, _)| bytes);
    if !is_model_text(baseline_bytes) || !is_model_text(candidate_bytes) {
        FileContentReviewKind::UnavailableBinaryOrNonUtf8
    } else {
        FileContentReviewKind::CompleteTextPatch
    }
}

// Reject NUL bytes in addition to invalid UTF-8 so binary payloads containing
// only ASCII/valid UTF-8 plus NUL terminators still require standalone audit.
pub(super) fn is_model_text(bytes: &[u8]) -> bool {
    !bytes.contains(&0) && std::str::from_utf8(bytes).is_ok()
}

fn render_file_summary(
    output: &mut BoundedOutput,
    side: &str,
    bytes: Option<&[u8]>,
) -> Result<(), PackageSourcePatchError> {
    output.push(side)?;
    output.push("_bytes ")?;
    match bytes {
        Some(bytes) => output.push_usize(bytes.len())?,
        None => output.push("absent")?,
    }
    output.push("\n")?;
    output.push(side)?;
    output.push("_content_commitment ")?;
    match bytes {
        Some(bytes) => output.push_hex_32(&file_content_commitment(bytes))?,
        None => output.push("absent")?,
    }
    output.push("\n")
}

fn file_content_commitment(bytes: &[u8]) -> [u8; 32] {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(b"omega-package-source-file-v1\0");
    digest.bytes(bytes);
    digest.finish()
}

fn file_parts<'source>(
    kind: Option<&'source SnapshotEntryKind<'source>>,
) -> Option<(&'source [u8], bool)> {
    match kind {
        Some(SnapshotEntryKind::File { bytes, executable }) => Some((bytes.as_ref(), *executable)),
        _ => None,
    }
}

const fn entry_kind_token(kind: Option<&SnapshotEntryKind<'_>>) -> &'static str {
    match kind {
        None => "absent",
        Some(SnapshotEntryKind::Directory) => "directory",
        Some(SnapshotEntryKind::File { .. }) => "file",
        Some(SnapshotEntryKind::Symlink { .. }) => "symlink",
    }
}

const fn optional_bool_token(value: Option<bool>) -> &'static str {
    match value {
        None => "absent",
        Some(false) => "false",
        Some(true) => "true",
    }
}

pub(super) const fn side_token(side: PackageSourcePatchSide) -> &'static str {
    match side {
        PackageSourcePatchSide::Baseline => "baseline",
        PackageSourcePatchSide::Candidate => "candidate",
    }
}
