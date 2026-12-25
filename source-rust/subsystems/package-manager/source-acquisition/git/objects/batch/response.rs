// Exact `git cat-file --batch` stdout byte-ceiling calculation and zero-copy
// response parsing into shared `GitBlobBytes` slices.

use crate::source_acquisition::error::{SourceResolveError, git_tree_invalid, too_many_bytes};
use crate::source_acquisition::git::objects::tree::validate_git_symlink_target;
use crate::source_acquisition::git::objects::{GitBlobBytes, GitTreeEntry, GitTreeEntryKind};
use crate::source_acquisition::limits::LocalSourceLimits;
use std::sync::Arc;

// Sum the exact `<oid> blob <decimal-size>\n<payload>\n` framing bytes for
// every blob entry so `cat-file --batch` stdout is capped at the exact byte
// count expected from the authenticated tree listing.
pub(crate) fn git_batch_output_limit(
    entries: &[GitTreeEntry],
    limits: LocalSourceLimits,
) -> Result<usize, SourceResolveError> {
    for entry in entries {
        entry.validate_blob_entry()?;
    }
    let mut payload_bytes = 0_u64;
    let mut output_bytes = 0_usize;
    for entry in entries.iter().filter(|entry| entry.kind.carries_blob()) {
        payload_bytes = payload_bytes
            .checked_add(entry.size)
            .ok_or(too_many_bytes(limits.max_bytes))?;
        if payload_bytes > limits.max_bytes {
            return Err(too_many_bytes(limits.max_bytes));
        }
        let size = usize::try_from(entry.size).map_err(|_| {
            git_tree_invalid(entry.oid.as_bytes(), "blob cannot fit in host memory")
        })?;
        output_bytes = output_bytes
            .checked_add(entry.oid.len())
            .and_then(|value| value.checked_add(b" blob ".len()))
            .and_then(|value| value.checked_add(decimal_digit_count(entry.size)))
            .and_then(|value| value.checked_add(1))
            .and_then(|value| value.checked_add(size))
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| {
                git_tree_invalid(
                    entry.oid.as_bytes(),
                    "batch output cannot fit in host memory",
                )
            })?;
    }
    Ok(output_bytes)
}

fn decimal_digit_count(mut value: u64) -> usize {
    let mut digits = 1;
    while value >= 10 {
        value /= 10;
        digits += 1;
    }
    digits
}

fn matches_blob_header(header: &[u8], oid: &[u8], size: u64) -> bool {
    let Some(rest) = header
        .strip_prefix(oid)
        .and_then(|rest| rest.strip_prefix(b" blob "))
        .and_then(|rest| rest.strip_suffix(b"\n"))
    else {
        return false;
    };
    let mut digits = [0u8; 20];
    rest == format_decimal_u64(size, &mut digits)
}

fn format_decimal_u64(mut value: u64, buffer: &mut [u8; 20]) -> &[u8] {
    let mut cursor = buffer.len();
    loop {
        cursor -= 1;
        buffer[cursor] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            return &buffer[cursor..];
        }
    }
}

pub(crate) fn assign_git_batch_output(
    entries: &mut [GitTreeEntry],
    output: Vec<u8>,
) -> Result<(), SourceResolveError> {
    let mut blob_entries = 0_usize;
    for entry in entries.iter() {
        entry.validate_blob_entry()?;
        if entry.kind.carries_blob() {
            blob_entries += 1;
        }
    }
    if blob_entries == 0 {
        if !output.is_empty() {
            return Err(git_tree_invalid(
                Vec::new(),
                "cat-file batch returned an unexpected trailing response",
            ));
        }
        return Ok(());
    }
    let mut remaining = output.as_slice();
    let mut offset = 0_usize;
    let mut ranges = Vec::with_capacity(blob_entries);
    for entry in entries.iter().filter(|entry| entry.kind.carries_blob()) {
        let Some(header_end) = remaining.iter().position(|byte| *byte == b'\n') else {
            return Err(git_tree_invalid(
                entry.oid.as_bytes(),
                "truncated cat-file batch header",
            ));
        };
        let header = &remaining[..=header_end];
        if !matches_blob_header(header, entry.oid.as_bytes(), entry.size) {
            return Err(git_tree_invalid(
                entry.oid.as_bytes(),
                "cat-file batch header did not match the exact requested blob",
            ));
        }
        remaining = &remaining[header_end + 1..];
        offset = offset
            .checked_add(header_end + 1)
            .ok_or_else(|| git_tree_invalid(entry.oid.as_bytes(), "batch offset overflow"))?;
        let size = usize::try_from(entry.size).map_err(|_| {
            git_tree_invalid(entry.oid.as_bytes(), "blob cannot fit in host memory")
        })?;
        let Some(bytes) = remaining.get(..size) else {
            return Err(git_tree_invalid(
                entry.oid.as_bytes(),
                "truncated cat-file batch blob",
            ));
        };
        if remaining.get(size) != Some(&b'\n') {
            return Err(git_tree_invalid(
                entry.oid.as_bytes(),
                "cat-file batch blob lacks its separator",
            ));
        }
        if matches!(&entry.kind, GitTreeEntryKind::Symlink { .. }) {
            validate_git_symlink_target(&entry.relative_bytes, bytes)?;
        }
        let end = offset
            .checked_add(size)
            .ok_or_else(|| git_tree_invalid(entry.oid.as_bytes(), "batch offset overflow"))?;
        ranges.push(offset..end);
        remaining = &remaining[size + 1..];
        offset = end
            .checked_add(1)
            .ok_or_else(|| git_tree_invalid(entry.oid.as_bytes(), "batch offset overflow"))?;
    }
    if !remaining.is_empty() {
        return Err(git_tree_invalid(
            Vec::new(),
            "cat-file batch returned an unexpected trailing response",
        ));
    }
    // Wrap the entire `cat-file --batch` stdout buffer in one `Arc` so every
    // blob entry stores a zero-copy `[start..end]` slice without extra copies.
    let batch = Arc::new(output);
    for (entry, range) in entries
        .iter_mut()
        .filter(|entry| entry.kind.carries_blob())
        .zip(ranges)
    {
        match &mut entry.kind {
            GitTreeEntryKind::Tree | GitTreeEntryKind::Gitlink => {
                unreachable!("only blobs can receive payload bytes")
            }
            GitTreeEntryKind::File { bytes, .. } => {
                *bytes = GitBlobBytes {
                    batch: Arc::clone(&batch),
                    start: range.start,
                    end: range.end,
                };
            }
            GitTreeEntryKind::Symlink { target_bytes } => {
                *target_bytes = GitBlobBytes {
                    batch: Arc::clone(&batch),
                    start: range.start,
                    end: range.end,
                };
            }
        }
    }
    Ok(())
}
