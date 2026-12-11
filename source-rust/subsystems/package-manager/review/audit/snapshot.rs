// We capture verified package source snapshots from in-memory captures or
// physical custody roots, classify entries as model-readable text or binary
// payloads requiring standalone audit, and render fixed snapshot metadata.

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

pub(super) type CapturedSnapshotEntries = Vec<(Vec<u8>, VerifiedPackageSourceEntryKind)>;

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

pub(super) fn capture_snapshot(
    custody: &PackageSourceCustody,
    side: PackageSourcePatchSide,
) -> Result<CapturedSnapshotEntries, PackageSourcePatchError> {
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
    let entries = match custody.captured_source() {
        Some(tree) => captured_entries(tree, review_limits),
        None => capture_verified_package_source_snapshot(
            custody.snapshot_root(),
            custody.materialization().content(),
            review_limits,
        ),
    }
    .map_err(|error| PackageSourcePatchError::SourceCustody { side, error })?;
    let mut metadata_bytes = 0_usize;
    let mut captured: CapturedSnapshotEntries = Vec::with_capacity(entries.len());
    for VerifiedPackageSourceEntry {
        relative_path,
        kind,
    } in entries
    {
        metadata_bytes = metadata_bytes
            .checked_add(relative_path.len())
            .and_then(|total| match &kind {
                VerifiedPackageSourceEntryKind::Symlink { target_bytes } => {
                    total.checked_add(target_bytes.len())
                }
                _ => Some(total),
            })
            .ok_or(PackageSourcePatchError::SourceMetadataExceeded {
                side,
                maximum_bytes: MAXIMUM_METADATA_BYTES_PER_SNAPSHOT,
            })?;
        if metadata_bytes > MAXIMUM_METADATA_BYTES_PER_SNAPSHOT {
            return Err(PackageSourcePatchError::SourceMetadataExceeded {
                side,
                maximum_bytes: MAXIMUM_METADATA_BYTES_PER_SNAPSHOT,
            });
        }
        if captured
            .last()
            .is_none_or(|(last, _)| last.as_slice() < relative_path.as_slice())
        {
            captured.push((relative_path, kind));
        } else {
            match captured
                .binary_search_by(|(existing, _)| existing.as_slice().cmp(relative_path.as_slice()))
            {
                Ok(position) => captured[position].1 = kind,
                Err(position) => captured.insert(position, (relative_path, kind)),
            }
        }
    }
    Ok(captured)
}

fn captured_entries(
    tree: &build_consent::source_acquisition::capture::CapturedSourceTree,
    limits: LocalSourceLimits,
) -> Result<Vec<VerifiedPackageSourceEntry>, build_consent::source_acquisition::SourceResolveError>
{
    use build_consent::source_acquisition::SourceResolveError;
    use build_consent::source_acquisition::capture::CapturedSourceNode;
    let mut entries = Vec::with_capacity(tree.entries().size_hint().0.min(limits.max_entries));
    let mut payload_bytes = 0u64;
    for (path, node) in tree.entries() {
        if entries.len() >= limits.max_entries {
            return Err(SourceResolveError::TooManyFiles {
                limit: limits.max_entries,
            });
        }
        let directory_depth =
            path.components().count() - usize::from(!matches!(node, CapturedSourceNode::Directory));
        if directory_depth > limits.max_depth {
            return Err(SourceResolveError::TooDeep {
                path: path.to_path_buf(),
                limit: limits.max_depth,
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
            .ok_or(SourceResolveError::TooManyBytes {
                limit: limits.max_bytes,
            })?;
        let kind = match node {
            CapturedSourceNode::Directory => VerifiedPackageSourceEntryKind::Directory,
            CapturedSourceNode::File { bytes, executable } => {
                VerifiedPackageSourceEntryKind::File {
                    bytes: bytes.to_vec(),
                    executable: *executable,
                }
            }
            CapturedSourceNode::Symlink { target } => VerifiedPackageSourceEntryKind::Symlink {
                target_bytes: target.as_os_str().as_encoded_bytes().to_vec(),
            },
        };
        let mut relative_path = Vec::with_capacity(path.as_os_str().len());
        for (idx, component) in path.components().enumerate() {
            if idx > 0 {
                relative_path.push(b'/');
            }
            relative_path.extend_from_slice(component.as_os_str().as_encoded_bytes());
        }
        entries.push(VerifiedPackageSourceEntry {
            relative_path,
            kind,
        });
    }
    Ok(entries)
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
    baseline: Option<&VerifiedPackageSourceEntryKind>,
    candidate: Option<&VerifiedPackageSourceEntryKind>,
) -> Result<(), PackageSourcePatchError> {
    output.push("entry ")?;
    output.push_escaped(path)?;
    output.push("\nbaseline_kind ")?;
    output.push(entry_kind_token(baseline))?;
    output.push("\ncandidate_kind ")?;
    output.push(entry_kind_token(candidate))?;
    output.push("\n")?;

    if let Some(VerifiedPackageSourceEntryKind::Symlink { target_bytes }) = baseline {
        output.push("baseline_target ")?;
        output.push_escaped(target_bytes)?;
        output.push("\n")?;
    }
    if let Some(VerifiedPackageSourceEntryKind::Symlink { target_bytes }) = candidate {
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
        if file_payloads_equal(baseline_file, candidate_file) {
            output.push("content_review unchanged\n")?;
        } else if !is_model_text(baseline_bytes) || !is_model_text(candidate_bytes) {
            output.push("content_review unavailable_binary_or_non_utf8\n")?;
            render_file_summary(output, "baseline", baseline_file.map(|(bytes, _)| bytes))?;
            render_file_summary(output, "candidate", candidate_file.map(|(bytes, _)| bytes))?;
        } else {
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
    }
    output.push("end_entry\n")
}

fn file_payloads_equal(baseline: Option<(&[u8], bool)>, candidate: Option<(&[u8], bool)>) -> bool {
    matches!((baseline, candidate), (Some((old, _)), Some((new, _))) if old == new)
}

pub(super) fn file_content_requires_standalone_audit(
    baseline: Option<&VerifiedPackageSourceEntryKind>,
    candidate: Option<&VerifiedPackageSourceEntryKind>,
) -> bool {
    let baseline = file_parts(baseline).map(|(bytes, _)| bytes);
    let candidate = file_parts(candidate).map(|(bytes, _)| bytes);
    let baseline_bytes = baseline.unwrap_or_default();
    let candidate_bytes = candidate.unwrap_or_default();
    baseline_bytes != candidate_bytes
        && (!is_model_text(baseline_bytes) || !is_model_text(candidate_bytes))
}

fn is_model_text(bytes: &[u8]) -> bool {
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

fn file_parts(kind: Option<&VerifiedPackageSourceEntryKind>) -> Option<(&[u8], bool)> {
    match kind {
        Some(VerifiedPackageSourceEntryKind::File { bytes, executable }) => {
            Some((bytes, *executable))
        }
        _ => None,
    }
}

const fn entry_kind_token(kind: Option<&VerifiedPackageSourceEntryKind>) -> &'static str {
    match kind {
        None => "absent",
        Some(VerifiedPackageSourceEntryKind::Directory) => "directory",
        Some(VerifiedPackageSourceEntryKind::File { .. }) => "file",
        Some(VerifiedPackageSourceEntryKind::Symlink { .. }) => "symlink",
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
