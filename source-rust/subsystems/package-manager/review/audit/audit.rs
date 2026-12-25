// Mechanism (Notes Last Updated: 2026-12-17)
//
// We render bounded, content-verified source patches (`PackageSourcePatch`)
// between an accepted baseline snapshot and a candidate package snapshot (or a
// standalone candidate review when no baseline snapshot is available). Both
// snapshots are verified against their resolver-issued content commitments
// during capture (`snapshot::capture_snapshot`) and revalidated after rendering
// (`snapshot::revalidate_snapshot`) so TOCTOU edits on disk cannot slip past.
//
// The fixed grammar (`OMEGA_PACKAGE_SOURCE_PATCH_V1`) and metadata lines are
// trusted renderer output, whereas source paths, symlink targets, and line
// bytes remain untrusted package data that we lane-prefix and byte-escape
// (`BoundedOutput::push_escaped`). Line splitting, Myers shortest-edit-script
// diffing (`myers_diff` with a flat triangular trace), trace storage, and
// rendered output bytes are strictly bounded by `DiffBudget` and
// `BoundedOutput` ceilings.

// Scope Boundary
//
// This module renders deterministic source-diff audit documents for package
// review. It does not decide review policy, compile Omega source, or read
// arbitrary unverified filesystem paths outside `PackageSourceCustody`. Binary
// and non-UTF-8 files are never diffed inline; they are summarized by byte
// length and content commitment and increment `incomplete_model_content_entries`
// so callers know a standalone audit is required.

mod snapshot;

use crate::resolution::source::{PackageSourceCustody, PackageSourceSelectionEvidenceError};
use crate::review::timings;
use build_consent::source_acquisition::SourceResolveError;
use snapshot::{
    FileContentReviewKind, SnapshotEntryKind, capture_snapshot, classify_file_content_review,
    render_entry, render_resolution, revalidate_snapshot, side_token,
};
use std::fmt;

pub(crate) const MAXIMUM_ENTRIES_PER_SNAPSHOT: usize = 4096;
pub(crate) const MAXIMUM_BYTES_PER_SNAPSHOT: u64 = 16 * 1024 * 1024;
pub(crate) const MAXIMUM_METADATA_BYTES_PER_SNAPSHOT: usize = 1024 * 1024;
pub(crate) const MAXIMUM_LINES: usize = 65_536;
pub(crate) const MAXIMUM_DIFF_WORK: usize = 8_000_000;
pub(crate) const MAXIMUM_TRACE_CELLS: usize = 16_000_000;
pub(crate) const MAXIMUM_OUTPUT_BYTES: usize = 32 * 1024 * 1024;

const PATCH_SCHEMA: &str = "OMEGA_PACKAGE_SOURCE_PATCH_V1\n";
pub(super) const CONTEXT_LINES: usize = 3;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PackageSourcePatchSide {
    Baseline,
    Candidate,
}

#[derive(Debug)]
pub(crate) enum PackageSourcePatchError {
    PackageKeyMismatch,
    SourceCustody {
        side: PackageSourcePatchSide,
        error: SourceResolveError,
    },
    SourceSelectionCustody {
        side: PackageSourcePatchSide,
        error: PackageSourceSelectionEvidenceError,
    },
    SourceMetadataExceeded {
        side: PackageSourcePatchSide,
        maximum_bytes: usize,
    },
    TooManyLines {
        maximum: usize,
    },
    DiffWorkExceeded {
        maximum: usize,
    },
    DiffTraceExceeded {
        maximum_cells: usize,
    },
    OutputExceeded {
        maximum_bytes: usize,
        required_at_least: usize,
    },
}

impl fmt::Display for PackageSourcePatchError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PackageKeyMismatch => {
                write!(formatter, "cannot diff sources with different package keys")
            }
            Self::SourceCustody { side, error } => {
                write!(
                    formatter,
                    "{} source custody failed: {error}",
                    side_token(*side)
                )
            }
            Self::SourceSelectionCustody { side, error } => write!(
                formatter,
                "{} source selection custody failed: {error}",
                side_token(*side)
            ),
            Self::SourceMetadataExceeded {
                side,
                maximum_bytes,
            } => write!(
                formatter,
                "{} source path and symlink metadata exceeds the {maximum_bytes}-byte review ceiling",
                side_token(*side)
            ),
            Self::TooManyLines { maximum } => {
                write!(
                    formatter,
                    "source patch exceeds the {maximum}-line review ceiling"
                )
            }
            Self::DiffWorkExceeded { maximum } => {
                write!(
                    formatter,
                    "source patch exceeds the {maximum}-step diff-work ceiling"
                )
            }
            Self::DiffTraceExceeded { maximum_cells } => write!(
                formatter,
                "source patch exceeds the {maximum_cells}-cell diff-trace ceiling"
            ),
            Self::OutputExceeded {
                maximum_bytes,
                required_at_least,
            } => write!(
                formatter,
                "source patch requires at least {required_at_least} bytes, exceeding the {maximum_bytes}-byte review-output ceiling"
            ),
        }
    }
}

impl std::error::Error for PackageSourcePatchError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackageSourcePatch {
    changed_entries: usize,
    incomplete_model_content_entries: usize, // Count of binary/non-UTF-8 changed files; non-zero requires standalone audit.
    rendered: String, // Complete `OMEGA_PACKAGE_SOURCE_PATCH_V1` text bounded by `MAXIMUM_OUTPUT_BYTES`.
}

impl PackageSourcePatch {
    pub const fn changed_entries(&self) -> usize {
        self.changed_entries
    }

    pub const fn requires_standalone_audit(&self) -> bool {
        self.incomplete_model_content_entries != 0
    }

    pub fn as_str(&self) -> &str {
        &self.rendered
    }
}

pub(crate) fn render_package_source_patch(
    baseline: Option<&PackageSourceCustody>,
    candidate: &PackageSourceCustody,
) -> Result<PackageSourcePatch, PackageSourcePatchError> {
    let _stage = timings::stage("source_patch_rendering");
    if baseline.is_some_and(|baseline| baseline.key() != candidate.key()) {
        return Err(PackageSourcePatchError::PackageKeyMismatch);
    }

    let baseline_entries = baseline
        .map(|baseline| capture_snapshot(baseline, PackageSourcePatchSide::Baseline))
        .transpose()?
        .unwrap_or_default();
    let candidate_entries = capture_snapshot(candidate, PackageSourcePatchSide::Candidate)?;
    let mut changed: Vec<(
        &[u8],
        Option<&SnapshotEntryKind<'_>>,
        Option<&SnapshotEntryKind<'_>>,
        FileContentReviewKind,
    )> = Vec::new();
    let mut incomplete_model_content_entries = 0_usize;
    let mut push_changed = |path, before, after, content_review| {
        if content_review == FileContentReviewKind::UnavailableBinaryOrNonUtf8 {
            incomplete_model_content_entries += 1;
        }
        changed.push((path, before, after, content_review));
    };
    let (mut baseline_index, mut candidate_index) = (0usize, 0usize);
    while baseline_index < baseline_entries.len() && candidate_index < candidate_entries.len() {
        match baseline_entries[baseline_index]
            .0
            .cmp(&candidate_entries[candidate_index].0)
        {
            std::cmp::Ordering::Less => {
                let before = Some(&baseline_entries[baseline_index].1);
                let review = classify_file_content_review(before, None);
                push_changed(
                    baseline_entries[baseline_index].0.as_slice(),
                    before,
                    None,
                    review,
                );
                baseline_index += 1;
            }
            std::cmp::Ordering::Greater => {
                let after = Some(&candidate_entries[candidate_index].1);
                let review = classify_file_content_review(None, after);
                push_changed(
                    candidate_entries[candidate_index].0.as_slice(),
                    None,
                    after,
                    review,
                );
                candidate_index += 1;
            }
            std::cmp::Ordering::Equal => {
                let before_kind = &baseline_entries[baseline_index].1;
                let after_kind = &candidate_entries[candidate_index].1;
                match (before_kind, after_kind) {
                    (
                        SnapshotEntryKind::File {
                            bytes: before_bytes,
                            executable: before_executable,
                        },
                        SnapshotEntryKind::File {
                            bytes: after_bytes,
                            executable: after_executable,
                        },
                    ) => {
                        if before_bytes.as_ref() == after_bytes.as_ref() {
                            if before_executable != after_executable {
                                push_changed(
                                    baseline_entries[baseline_index].0.as_slice(),
                                    Some(before_kind),
                                    Some(after_kind),
                                    FileContentReviewKind::Unchanged,
                                );
                            }
                        } else {
                            let review = if snapshot::is_model_text(before_bytes)
                                && snapshot::is_model_text(after_bytes)
                            {
                                FileContentReviewKind::CompleteTextPatch
                            } else {
                                FileContentReviewKind::UnavailableBinaryOrNonUtf8
                            };
                            push_changed(
                                baseline_entries[baseline_index].0.as_slice(),
                                Some(before_kind),
                                Some(after_kind),
                                review,
                            );
                        }
                    }
                    _ => {
                        if before_kind != after_kind {
                            let review =
                                classify_file_content_review(Some(before_kind), Some(after_kind));
                            push_changed(
                                baseline_entries[baseline_index].0.as_slice(),
                                Some(before_kind),
                                Some(after_kind),
                                review,
                            );
                        }
                    }
                }
                baseline_index += 1;
                candidate_index += 1;
            }
        }
    }
    while baseline_index < baseline_entries.len() {
        let before = Some(&baseline_entries[baseline_index].1);
        let review = classify_file_content_review(before, None);
        push_changed(
            baseline_entries[baseline_index].0.as_slice(),
            before,
            None,
            review,
        );
        baseline_index += 1;
    }
    while candidate_index < candidate_entries.len() {
        let after = Some(&candidate_entries[candidate_index].1);
        let review = classify_file_content_review(None, after);
        push_changed(
            candidate_entries[candidate_index].0.as_slice(),
            None,
            after,
            review,
        );
        candidate_index += 1;
    }

    let changed_entries = changed.len();
    let candidate_key_digest = candidate.key().identity().digest();
    let mut output = BoundedOutput::new(MAXIMUM_OUTPUT_BYTES);
    output.push(PATCH_SCHEMA)?;
    output.push("mode ")?;
    output.push(if baseline.is_some() {
        "update\n"
    } else {
        "standalone_candidate\n"
    })?;
    output.push("package ")?;
    output.push(candidate.key().name().as_str())?;
    output.push("\n")?;
    output.push("baseline_key ")?;
    match baseline {
        Some(_) => output.push_hex_32(&candidate_key_digest)?,
        None => output.push("none")?,
    }
    output.push("\n")?;
    output.push("candidate_key ")?;
    output.push_hex_32(&candidate_key_digest)?;
    output.push("\n")?;
    render_resolution(
        &mut output,
        "baseline",
        baseline.map(PackageSourceCustody::resolution),
    )?;
    render_resolution(&mut output, "candidate", Some(candidate.resolution()))?;
    output.push("changed_entries ")?;
    output.push_usize(changed_entries)?;
    output.push("\nincomplete_model_content_entries ")?;
    output.push_usize(incomplete_model_content_entries)?;
    output.push("\n")?;

    let mut budget = DiffBudget::new();
    for (path, before, after, content_review) in changed {
        render_entry(
            &mut output,
            &mut budget,
            path,
            before,
            after,
            content_review,
        )?;
    }
    output.push("end_source_patch\n")?;

    if let Some(baseline) = baseline {
        revalidate_snapshot(baseline, PackageSourcePatchSide::Baseline)?;
    }
    revalidate_snapshot(candidate, PackageSourcePatchSide::Candidate)?;

    Ok(PackageSourcePatch {
        changed_entries,
        incomplete_model_content_entries,
        rendered: output.finish(),
    })
}

pub(super) fn render_source_line(
    output: &mut BoundedOutput,
    lane: &str,
    line: SourceLine<'_>,
) -> Result<(), PackageSourcePatchError> {
    output.push(lane)?;
    output.push(if line.has_lf { " lf " } else { " none " })?;
    output.push_escaped(line.bytes)?;
    output.push("\n")
}

pub(super) struct BoundedOutput {
    maximum_bytes: usize,
    rendered: String,
}

impl BoundedOutput {
    pub(super) fn new(maximum_bytes: usize) -> Self {
        Self {
            maximum_bytes,
            rendered: String::new(),
        }
    }

    pub(super) fn push(&mut self, value: &str) -> Result<(), PackageSourcePatchError> {
        let required_at_least = self.rendered.len().saturating_add(value.len());
        if required_at_least > self.maximum_bytes {
            return Err(PackageSourcePatchError::OutputExceeded {
                maximum_bytes: self.maximum_bytes,
                required_at_least,
            });
        }
        self.rendered.push_str(value);
        Ok(())
    }

    pub(super) fn push_usize(&mut self, mut value: usize) -> Result<(), PackageSourcePatchError> {
        let mut buffer = [0u8; 20];
        let mut start = buffer.len();
        loop {
            start -= 1;
            buffer[start] = b'0' + (value % 10) as u8;
            value /= 10;
            if value == 0 {
                break;
            }
        }
        self.push(std::str::from_utf8(&buffer[start..]).expect("decimal digits are ASCII"))
    }

    pub(super) fn push_hex_32(&mut self, digest: &[u8; 32]) -> Result<(), PackageSourcePatchError> {
        const DIGITS: &[u8; 16] = b"0123456789abcdef";
        let mut buffer = [0u8; 64];
        for (byte_index, &byte) in digest.iter().enumerate() {
            buffer[byte_index * 2] = DIGITS[usize::from(byte >> 4)];
            buffer[byte_index * 2 + 1] = DIGITS[usize::from(byte & 0x0f)];
        }
        self.push(std::str::from_utf8(&buffer).expect("hex digits are ASCII"))
    }

    pub(super) fn push_escaped(&mut self, bytes: &[u8]) -> Result<(), PackageSourcePatchError> {
        const DIGITS: &[u8; 16] = b"0123456789abcdef";
        let mut run_start = 0usize;
        for (index, &byte) in bytes.iter().enumerate() {
            if (0x20..=0x7e).contains(&byte) && byte != b'\\' {
                continue;
            }
            if run_start < index {
                self.push(
                    std::str::from_utf8(&bytes[run_start..index])
                        .expect("printable ASCII is UTF-8"),
                )?;
            }
            if byte == b'\\' {
                self.push("\\\\")?;
            } else {
                let escaped = [
                    b'\\',
                    b'x',
                    DIGITS[usize::from(byte >> 4)],
                    DIGITS[usize::from(byte & 0x0f)],
                ];
                self.push(std::str::from_utf8(&escaped).expect("hex escape is ASCII"))?;
            }
            run_start = index + 1;
        }
        if run_start < bytes.len() {
            self.push(std::str::from_utf8(&bytes[run_start..]).expect("printable ASCII is UTF-8"))?;
        }
        Ok(())
    }

    pub(super) fn finish(self) -> String {
        self.rendered
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct SourceLine<'source> {
    pub(super) bytes: &'source [u8],
    pub(super) has_lf: bool,
}

pub(super) fn source_line_count(bytes: &[u8]) -> usize {
    bytes.iter().filter(|byte| **byte == b'\n').count()
        + usize::from(!bytes.is_empty() && !bytes.ends_with(b"\n"))
}

pub(super) fn split_lines(
    bytes: &[u8],
    line_count: usize,
    maximum_lines: usize,
) -> Result<Vec<SourceLine<'_>>, PackageSourcePatchError> {
    let mut lines = Vec::new();
    lines
        .try_reserve_exact(line_count)
        .map_err(|_| PackageSourcePatchError::TooManyLines {
            maximum: maximum_lines,
        })?;
    let mut start = 0;
    for (index, byte) in bytes.iter().enumerate() {
        if *byte == b'\n' {
            lines.push(SourceLine {
                bytes: &bytes[start..index],
                has_lf: true,
            });
            start = index + 1;
        }
    }
    if start < bytes.len() {
        lines.push(SourceLine {
            bytes: &bytes[start..],
            has_lf: false,
        });
    }
    debug_assert_eq!(lines.len(), line_count);
    Ok(lines)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Edit {
    Equal { baseline: usize, candidate: usize },
    Remove { baseline: usize },
    Add { candidate: usize },
}

impl Edit {
    const fn is_change(self) -> bool {
        !matches!(self, Self::Equal { .. })
    }
}

pub(super) struct DiffBudget {
    // Hard ceilings.
    pub(super) maximum_lines: usize,
    maximum_work: usize,
    maximum_trace_cells: usize,

    // Running totals accumulated across every changed file in one patch.
    lines: usize,
    work: usize,
    trace_cells: usize,
}

impl DiffBudget {
    pub(super) const fn new() -> Self {
        Self {
            maximum_lines: MAXIMUM_LINES,
            maximum_work: MAXIMUM_DIFF_WORK,
            maximum_trace_cells: MAXIMUM_TRACE_CELLS,
            lines: 0,
            work: 0,
            trace_cells: 0,
        }
    }

    pub(super) fn add_lines(
        &mut self,
        baseline: usize,
        candidate: usize,
    ) -> Result<(), PackageSourcePatchError> {
        self.lines = self
            .lines
            .checked_add(baseline)
            .and_then(|lines| lines.checked_add(candidate))
            .ok_or(PackageSourcePatchError::TooManyLines {
                maximum: self.maximum_lines,
            })?;
        if self.lines > self.maximum_lines {
            return Err(PackageSourcePatchError::TooManyLines {
                maximum: self.maximum_lines,
            });
        }
        Ok(())
    }

    pub(super) fn work(&mut self) -> Result<(), PackageSourcePatchError> {
        self.work = self
            .work
            .checked_add(1)
            .ok_or(PackageSourcePatchError::DiffWorkExceeded {
                maximum: self.maximum_work,
            })?;
        if self.work > self.maximum_work {
            return Err(PackageSourcePatchError::DiffWorkExceeded {
                maximum: self.maximum_work,
            });
        }
        Ok(())
    }

    pub(super) fn trace(&mut self, cells: usize) -> Result<(), PackageSourcePatchError> {
        self.trace_cells = self.trace_cells.checked_add(cells).ok_or(
            PackageSourcePatchError::DiffTraceExceeded {
                maximum_cells: self.maximum_trace_cells,
            },
        )?;
        if self.trace_cells > self.maximum_trace_cells {
            return Err(PackageSourcePatchError::DiffTraceExceeded {
                maximum_cells: self.maximum_trace_cells,
            });
        }
        Ok(())
    }
}

pub(super) fn myers_diff(
    baseline: &[SourceLine<'_>],
    candidate: &[SourceLine<'_>],
    budget: &mut DiffBudget,
) -> Result<Vec<Edit>, PackageSourcePatchError> {
    let maximum = baseline.len().checked_add(candidate.len()).ok_or(
        PackageSourcePatchError::TooManyLines {
            maximum: budget.maximum_lines,
        },
    )?;
    if maximum == 0 {
        return Ok(Vec::new());
    }
    let width = maximum
        .checked_mul(2)
        .and_then(|width| width.checked_add(1))
        .ok_or(PackageSourcePatchError::DiffTraceExceeded {
            maximum_cells: budget.maximum_trace_cells,
        })?;
    let offset = isize::try_from(maximum).map_err(|_| PackageSourcePatchError::TooManyLines {
        maximum: budget.maximum_lines,
    })?;
    budget.trace(width)?;
    let mut frontier = Vec::new();
    frontier
        .try_reserve_exact(width)
        .map_err(|_| PackageSourcePatchError::DiffTraceExceeded {
            maximum_cells: budget.maximum_trace_cells,
        })?;
    frontier.resize(width, -1_isize);
    frontier[(offset + 1) as usize] = 0;
    // Flat triangular trace: non-final distance `d` stores only active diagonals
    // `-d..=+d` (`2 * d + 1` cells) at `trace[d * d .. (d + 1) * (d + 1)]`.
    let mut trace: Vec<isize> = Vec::new();

    for distance_usize in 0..=maximum {
        let distance = isize::try_from(distance_usize).expect("diff distance fits isize");
        let mut diagonal = -distance;
        while diagonal <= distance {
            budget.work()?;
            let index = usize::try_from(offset + diagonal).expect("frontier index is nonnegative");
            let mut baseline_index = if diagonal == -distance
                || (diagonal != distance && frontier[index - 1] < frontier[index + 1])
            {
                frontier[index + 1]
            } else {
                frontier[index - 1] + 1
            };
            let mut candidate_index = baseline_index - diagonal;
            while baseline_index < baseline.len() as isize
                && candidate_index < candidate.len() as isize
                && baseline[baseline_index as usize] == candidate[candidate_index as usize]
            {
                budget.work()?;
                baseline_index += 1;
                candidate_index += 1;
            }
            frontier[index] = baseline_index;
            if baseline_index == baseline.len() as isize
                && candidate_index == candidate.len() as isize
            {
                return reconstruct_edits(
                    baseline.len(),
                    candidate.len(),
                    &trace,
                    distance_usize,
                    budget.maximum_trace_cells,
                );
            }
            diagonal += 2;
        }
        let active_row_len = distance_usize
            .checked_mul(2)
            .and_then(|doubled| doubled.checked_add(1))
            .ok_or(PackageSourcePatchError::DiffTraceExceeded {
                maximum_cells: budget.maximum_trace_cells,
            })?;
        budget.trace(active_row_len)?;
        trace.try_reserve(active_row_len).map_err(|_| {
            PackageSourcePatchError::DiffTraceExceeded {
                maximum_cells: budget.maximum_trace_cells,
            }
        })?;
        let frontier_start =
            usize::try_from(offset - distance).expect("active frontier start is nonnegative");
        trace.extend_from_slice(&frontier[frontier_start..frontier_start + active_row_len]);
    }
    unreachable!("Myers traversal always reaches the final coordinate")
}

fn reconstruct_edits(
    baseline_len: usize,
    candidate_len: usize,
    trace: &[isize],
    final_distance: usize,
    maximum_trace_cells: usize,
) -> Result<Vec<Edit>, PackageSourcePatchError> {
    let mut baseline_index = baseline_len as isize;
    let mut candidate_index = candidate_len as isize;
    let capacity = baseline_len.saturating_add(candidate_len);
    let mut edits = Vec::new();
    edits
        .try_reserve_exact(capacity)
        .map_err(|_| PackageSourcePatchError::DiffTraceExceeded {
            maximum_cells: maximum_trace_cells,
        })?;
    for distance_usize in (1..=final_distance).rev() {
        let prior_distance = distance_usize - 1;
        let prior_row = &trace[prior_distance * prior_distance..distance_usize * distance_usize];
        let distance = distance_usize as isize;
        let prior_offset = prior_distance as isize;
        let diagonal = baseline_index - candidate_index;
        let prior_diagonal = if diagonal == -distance
            || (diagonal != distance
                && prior_row[(prior_offset + diagonal - 1) as usize]
                    < prior_row[(prior_offset + diagonal + 1) as usize])
        {
            diagonal + 1
        } else {
            diagonal - 1
        };
        let prior_baseline = prior_row[(prior_offset + prior_diagonal) as usize];
        let prior_candidate = prior_baseline - prior_diagonal;
        while baseline_index > prior_baseline && candidate_index > prior_candidate {
            baseline_index -= 1;
            candidate_index -= 1;
            edits.push(Edit::Equal {
                baseline: baseline_index as usize,
                candidate: candidate_index as usize,
            });
        }
        if baseline_index == prior_baseline {
            candidate_index -= 1;
            edits.push(Edit::Add {
                candidate: candidate_index as usize,
            });
        } else {
            baseline_index -= 1;
            edits.push(Edit::Remove {
                baseline: baseline_index as usize,
            });
        }
    }
    while baseline_index > 0 && candidate_index > 0 {
        baseline_index -= 1;
        candidate_index -= 1;
        edits.push(Edit::Equal {
            baseline: baseline_index as usize,
            candidate: candidate_index as usize,
        });
    }
    while baseline_index > 0 {
        baseline_index -= 1;
        edits.push(Edit::Remove {
            baseline: baseline_index as usize,
        });
    }
    while candidate_index > 0 {
        candidate_index -= 1;
        edits.push(Edit::Add {
            candidate: candidate_index as usize,
        });
    }
    edits.reverse();
    Ok(edits)
}

pub(super) fn render_hunks(
    output: &mut BoundedOutput,
    baseline: &[SourceLine<'_>],
    candidate: &[SourceLine<'_>],
    edits: &[Edit],
) -> Result<(), PackageSourcePatchError> {
    let mut old_line = 1_usize;
    let mut new_line = 1_usize;
    let mut cursor = 0_usize;
    let mut search_index = 0_usize;

    while let Some(first_change_offset) = edits[search_index..]
        .iter()
        .position(|edit| edit.is_change())
    {
        let first_change = search_index + first_change_offset;
        let hunk_start = first_change.saturating_sub(CONTEXT_LINES);
        let mut hunk_end = edits
            .len()
            .min(first_change.saturating_add(CONTEXT_LINES + 1));
        let mut scan_index = first_change + 1;
        while scan_index < edits.len() {
            if edits[scan_index].is_change() {
                let next_start = scan_index.saturating_sub(CONTEXT_LINES);
                if next_start <= hunk_end {
                    hunk_end = edits
                        .len()
                        .min(scan_index.saturating_add(CONTEXT_LINES + 1));
                    scan_index += 1;
                    continue;
                }
                break;
            }
            if scan_index.saturating_sub(CONTEXT_LINES) > hunk_end {
                break;
            }
            scan_index += 1;
        }
        search_index = scan_index;

        while cursor < hunk_start {
            advance_line_numbers(edits[cursor], &mut old_line, &mut new_line);
            cursor += 1;
        }
        let mut old_count = 0_usize;
        let mut new_count = 0_usize;
        for &edit in &edits[hunk_start..hunk_end] {
            if !matches!(edit, Edit::Add { .. }) {
                old_count += 1;
            }
            if !matches!(edit, Edit::Remove { .. }) {
                new_count += 1;
            }
        }
        output.push("hunk ")?;
        output.push_usize(old_line)?;
        output.push(" ")?;
        output.push_usize(old_count)?;
        output.push(" ")?;
        output.push_usize(new_line)?;
        output.push(" ")?;
        output.push_usize(new_count)?;
        output.push("\n")?;
        while cursor < hunk_end {
            match edits[cursor] {
                Edit::Equal {
                    baseline: index, ..
                } => render_source_line(output, "context", baseline[index])?,
                Edit::Remove { baseline: index } => {
                    render_source_line(output, "removed", baseline[index])?
                }
                Edit::Add { candidate: index } => {
                    render_source_line(output, "added", candidate[index])?
                }
            }
            advance_line_numbers(edits[cursor], &mut old_line, &mut new_line);
            cursor += 1;
        }
        output.push("end_hunk\n")?;
    }
    Ok(())
}

fn advance_line_numbers(edit: Edit, baseline: &mut usize, candidate: &mut usize) {
    match edit {
        Edit::Equal { .. } => {
            *baseline += 1;
            *candidate += 1;
        }
        Edit::Remove { .. } => *baseline += 1,
        Edit::Add { .. } => *candidate += 1,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn triangular_myers_diff_matches_expected_hunks_and_trace_cell_budget() {
        let baseline_bytes = b"a\n1\n2\n3\n4\n5\n6\n7\nb\n";
        let candidate_bytes = b"A\n1\n2\n3\n4\n5\n6\n7\nB\n";
        let baseline_lines = split_lines(
            baseline_bytes,
            source_line_count(baseline_bytes),
            MAXIMUM_LINES,
        )
        .unwrap();
        let candidate_lines = split_lines(
            candidate_bytes,
            source_line_count(candidate_bytes),
            MAXIMUM_LINES,
        )
        .unwrap();

        let mut budget = DiffBudget::new();
        let edits = myers_diff(&baseline_lines, &candidate_lines, &mut budget).unwrap();
        assert_eq!(edits.len(), 11);
        // Frontier (37) + triangular rows 0..4 (1 + 3 + 5 + 7 = 16) = 53 cells.
        assert_eq!(budget.trace_cells, 53);

        let mut output = BoundedOutput::new(4096);
        render_hunks(&mut output, &baseline_lines, &candidate_lines, &edits).unwrap();
        assert_eq!(
            output.finish(),
            "hunk 1 4 1 4\nremoved lf a\nadded lf A\ncontext lf 1\ncontext lf 2\ncontext lf 3\nend_hunk\nhunk 6 4 6 4\ncontext lf 5\ncontext lf 6\ncontext lf 7\nremoved lf b\nadded lf B\nend_hunk\n"
        );

        let mut identical_budget = DiffBudget::new();
        let identical_edits =
            myers_diff(&baseline_lines, &baseline_lines, &mut identical_budget).unwrap();
        assert_eq!(identical_edits.len(), 9);
        assert!(
            identical_edits
                .iter()
                .all(|edit| matches!(edit, Edit::Equal { .. }))
        );
        assert_eq!(identical_budget.trace_cells, 37);
    }

    #[test]
    fn streaming_hunks_merges_adjacent_windows_and_classifies_content_once() {
        // 6 unchanged lines between two changes: first window ends at index 5 (`change 1 + 4`),
        // second window starts at index 5 (`change 8 - 3`), so they merge into one hunk.
        let baseline_bytes = b"a\n1\n2\n3\n4\n5\n6\nb\n";
        let candidate_bytes = b"A\n1\n2\n3\n4\n5\n6\nB\n";
        let baseline_lines = split_lines(
            baseline_bytes,
            source_line_count(baseline_bytes),
            MAXIMUM_LINES,
        )
        .unwrap();
        let candidate_lines = split_lines(
            candidate_bytes,
            source_line_count(candidate_bytes),
            MAXIMUM_LINES,
        )
        .unwrap();
        let mut budget = DiffBudget::new();
        let edits = myers_diff(&baseline_lines, &candidate_lines, &mut budget).unwrap();
        let mut output = BoundedOutput::new(4096);
        render_hunks(&mut output, &baseline_lines, &candidate_lines, &edits).unwrap();
        assert_eq!(
            output.finish(),
            "hunk 1 8 1 8\nremoved lf a\nadded lf A\ncontext lf 1\ncontext lf 2\ncontext lf 3\ncontext lf 4\ncontext lf 5\ncontext lf 6\nremoved lf b\nadded lf B\nend_hunk\n"
        );

        let text_a = SnapshotEntryKind::File {
            bytes: std::borrow::Cow::Borrowed(b"hello\n"),
            executable: false,
        };
        let text_a_exec = SnapshotEntryKind::File {
            bytes: std::borrow::Cow::Borrowed(b"hello\n"),
            executable: true,
        };
        let binary = SnapshotEntryKind::File {
            bytes: std::borrow::Cow::Borrowed(&[0u8, 1u8]),
            executable: false,
        };
        assert_eq!(
            classify_file_content_review(
                Some(&SnapshotEntryKind::Directory),
                Some(&SnapshotEntryKind::Directory)
            ),
            FileContentReviewKind::NonFile
        );
        assert_eq!(
            classify_file_content_review(Some(&text_a), Some(&text_a_exec)),
            FileContentReviewKind::Unchanged
        );
        assert_eq!(
            classify_file_content_review(Some(&text_a), Some(&binary)),
            FileContentReviewKind::UnavailableBinaryOrNonUtf8
        );
        assert_eq!(
            classify_file_content_review(None, Some(&text_a)),
            FileContentReviewKind::CompleteTextPatch
        );
    }
}
