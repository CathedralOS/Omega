// Parses NUL-delimited `git ls-tree` listings into validated `GitTreeEntry`
// rows and enforces portable relative paths for `git::objects`.

use std::path::{Path, PathBuf};

use crate::source_acquisition::error::{
    GitSubmoduleEdge, SourceResolveError, git_tree_invalid, too_many_bytes, too_many_files,
};
use crate::source_acquisition::limits::{
    GIT_TREE_GRAPH_ENTRY_LIMIT, LocalSourceLimits, SOURCE_DEPTH_ABSOLUTE_LIMIT,
};

use super::identity::is_object_id;
use super::{GitBlobBytes, GitTreeEntry, GitTreeEntryKind};

macro_rules! bad {
    ($a:expr => $b:expr) => {
        git_tree_invalid($a, $b)
    };
}

pub(crate) fn parse_git_tree_entries(
    listing: &[u8],
    repository: &Path,
    limits: LocalSourceLimits,
) -> Result<Vec<GitTreeEntry>, SourceResolveError> {
    parse_git_tree_entries_with_policy(
        listing,
        repository,
        limits,
        GitTreeInspectionScope::WholeTree,
    )
}

pub(super) fn parse_git_tree_graph_entries(
    listing: &[u8],
    repository: &Path,
) -> Result<Vec<GitTreeEntry>, SourceResolveError> {
    parse_git_tree_entries_with_policy(
        listing,
        repository,
        LocalSourceLimits {
            max_entries: GIT_TREE_GRAPH_ENTRY_LIMIT,
            max_bytes: u64::MAX,
            max_depth: SOURCE_DEPTH_ABSOLUTE_LIMIT,
        },
        GitTreeInspectionScope::SelectedOnly,
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GitTreeInspectionScope {
    WholeTree,    // Enforces package entry/byte budgets and rejects gitlinks and `.gitmodules`.
    SelectedOnly, // Parses the full graph without charging unopened blobs or unselected gitlinks.
}

// We check both endpoints before binary-searching the interior because `git ls-tree`
// output is usually sorted, so appending and parent checks hit the tail or head directly.
fn lookup_git_tree_entry(entries: &[GitTreeEntry], target: &[u8]) -> Result<usize, usize> {
    let Some(last) = entries.last() else {
        return Err(0);
    };
    let last_index = entries.len() - 1;
    match last.relative_bytes.as_slice().cmp(target) {
        std::cmp::Ordering::Less => return Err(entries.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match entries[0].relative_bytes.as_slice().cmp(target) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        return Err(1);
    }
    match entries[1..last_index]
        .binary_search_by(|candidate| candidate.relative_bytes.as_slice().cmp(target))
    {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

const UNIQUE_BYTES_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

// FNV-1a mixed with a SplitMix64 finalizer so short shared-prefix paths spread
// evenly across the open-addressed slot mask before byte-slice equality runs.
#[inline]
fn hash_byte_slice(bytes: &[u8]) -> u64 {
    let mut state = 0xcbf2_9ce4_8422_2325u64 ^ (bytes.len() as u64);
    for &byte in bytes {
        state = (state ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
    }
    state = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    state = (state ^ (state >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    state ^ (state >> 31)
}

/// Hash-prefiltered inline-16-to-open-addressed uniqueness set for borrowed byte slices.
#[derive(Default)]
pub(crate) struct UniqueByteSliceSet<'a> {
    entries: Vec<(u64, &'a [u8])>, // Insertion-ordered `(hash, slice)` pairs; scanned linearly until promoted.
    slots: Option<Box<[u32]>>, // Power-of-two open-addressed index table once `entries.len() > UNIQUE_BYTES_INLINE_LIMIT`; `EMPTY_SLOT` marks free slots.
}

impl<'a> UniqueByteSliceSet<'a> {
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            slots: None,
        }
    }

    fn contains_with_hash(&self, key_hash: u64, slice: &[u8]) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .any(|&(entry_hash, existing)| entry_hash == key_hash && existing == slice);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return false;
            }
            let (entry_hash, existing) = self.entries[entry_slot as usize];
            if entry_hash == key_hash && existing == slice {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    pub(crate) fn insert_bytes(&mut self, slice: &'a [u8]) -> bool {
        let key_hash = hash_byte_slice(slice);
        if self.contains_with_hash(key_hash, slice) {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push((key_hash, slice));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > UNIQUE_BYTES_INLINE_LIMIT {
            self.rehash();
        }
        true
    }

    pub(crate) fn insert_str(&mut self, text: &'a str) -> bool {
        self.insert_bytes(text.as_bytes())
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &(entry_hash, _)) in self.entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("unique byte slice set exceeded u32 index limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "unique byte slice set exceeded u32 index limit"
            );
            let mut slot_position = (entry_hash as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let entry_slot =
            u32::try_from(entry_index).expect("unique byte slice set exceeded u32 index limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "unique byte slice set exceeded u32 index limit"
        );
        let key_hash = self.entries[entry_index].0;
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = entry_slot;
    }
}

fn parse_git_tree_entries_with_policy(
    listing: &[u8],
    repository: &Path,
    limits: LocalSourceLimits,
    inspection_scope: GitTreeInspectionScope,
) -> Result<Vec<GitTreeEntry>, SourceResolveError> {
    let mut entries: Vec<GitTreeEntry> = Vec::new();
    let mut seen_paths: Option<UniqueByteSliceSet<'_>> = None;
    let mut entries_sorted = true;
    let mut blob_bytes = 0_u64;
    let mut submodule_edges: Vec<GitSubmoduleEdge> = Vec::new();

    let mut cursor = 0usize;
    while cursor <= listing.len() {
        let next_nul = listing[cursor..]
            .iter()
            .position(|byte| *byte == 0)
            .map_or(listing.len(), |offset| cursor + offset);
        let record_start = cursor;
        let record = &listing[cursor..next_nul];
        cursor = next_nul.saturating_add(1);
        if record.is_empty() {
            continue;
        }
        let Some(tab) = record.iter().position(|byte| *byte == b'\t') else {
            return Err(git_tree_invalid(Vec::new(), "malformed ls-tree record"));
        };
        let header = &record[..tab];
        let path = &record[tab + 1..];
        let mut fields = header
            .split(|byte| byte.is_ascii_whitespace())
            .filter(|field| !field.is_empty());
        let (Some(mode), Some(object_type), Some(oid_bytes), Some(size_field), None) = (
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
        ) else {
            return Err(git_tree_invalid(path, "malformed ls-tree header"));
        };
        let oid = std::str::from_utf8(oid_bytes)
            .map_err(|_| git_tree_invalid(path, "object ID is not ASCII"))?;
        if !is_object_id(oid) {
            return Err(git_tree_invalid(path, "object ID has an invalid spelling"));
        }
        if inspection_scope == GitTreeInspectionScope::WholeTree
            && (mode == b"160000" || object_type == b"commit")
        {
            submodule_edges.push(GitSubmoduleEdge {
                path: git_path_from_bytes(path).unwrap_or_else(|_| repository.to_path_buf()),
                commit: Some(oid.to_owned()),
            });
        }
        let relative_path = validate_git_path(path, limits)?;
        if inspection_scope == GitTreeInspectionScope::WholeTree
            && path
                .split(|byte| *byte == b'/')
                .any(|component| component.eq_ignore_ascii_case(b".gitmodules"))
        {
            submodule_edges.push(GitSubmoduleEdge {
                path: relative_path.clone(),
                commit: None,
            });
        }
        let (size, kind) = match (mode, object_type, size_field) {
            (b"160000", b"commit", b"-") => (0, GitTreeEntryKind::Gitlink),
            (b"040000", b"tree", b"-") => (0, GitTreeEntryKind::Tree),
            (b"100644", b"blob", size) => (
                parse_git_blob_size(path, size)?,
                GitTreeEntryKind::File {
                    executable: false,
                    bytes: GitBlobBytes::empty(),
                },
            ),
            (b"100755", b"blob", size) => (
                parse_git_blob_size(path, size)?,
                GitTreeEntryKind::File {
                    executable: true,
                    bytes: GitBlobBytes::empty(),
                },
            ),
            (b"120000", b"blob", size) => (
                parse_git_blob_size(path, size)?,
                GitTreeEntryKind::Symlink {
                    target_bytes: GitBlobBytes::empty(),
                },
            ),
            _ => return Err(git_tree_invalid(path, "unsupported Git tree entry")),
        };
        // Most `ls-tree` outputs arrive strictly sorted, so we only allocate a hash
        // set when an out-of-order path forces non-monotonic duplicate tracking.
        if let Some(seen) = &mut seen_paths {
            if !seen.insert_bytes(path) {
                return Err(git_tree_invalid(path, "duplicate path"));
            }
        } else if entries
            .last()
            .is_some_and(|last| last.relative_bytes.as_slice() >= path)
        {
            if lookup_git_tree_entry(&entries, path).is_ok() {
                return Err(git_tree_invalid(path, "duplicate path"));
            }
            entries_sorted = false;
            let mut seen = UniqueByteSliceSet::with_capacity(entries.len().saturating_add(16));
            for prior in listing[..record_start].split(|byte| *byte == 0) {
                if let Some(prior_tab) = prior.iter().position(|byte| *byte == b'\t') {
                    seen.insert_bytes(&prior[prior_tab + 1..]);
                }
            }
            seen.insert_bytes(path);
            seen_paths = Some(seen);
        }
        let identity_entry_count = entries
            .len()
            .checked_add(1)
            .ok_or(too_many_files(limits.max_entries))?;
        if identity_entry_count > limits.max_entries {
            return Err(too_many_files(limits.max_entries));
        }
        if inspection_scope == GitTreeInspectionScope::WholeTree
            && !matches!(&kind, GitTreeEntryKind::Tree)
        {
            blob_bytes = blob_bytes
                .checked_add(size)
                .ok_or(too_many_bytes(limits.max_bytes))?;
            if blob_bytes > limits.max_bytes {
                return Err(too_many_bytes(limits.max_bytes));
            }
        }
        entries.push(GitTreeEntry {
            relative_bytes: path.to_vec(),
            relative_path,
            oid: oid.to_owned(),
            size,
            kind,
        });
    }

    if !submodule_edges.is_empty() {
        return Err(SourceResolveError::GitSubmodulesUnsupported {
            edges: submodule_edges,
        });
    }
    if !entries_sorted && entries.len() > 1 {
        entries.sort_unstable_by(|left, right| left.relative_bytes.cmp(&right.relative_bytes));
    }
    // Verify every nested entry has explicit ancestor `Tree` rows; caching the
    // last verified parent skips repeated binary searches across sibling files.
    let mut last_verified_parent: &[u8] = &[];
    for entry in &entries {
        let Some(last_slash) = entry.relative_bytes.iter().rposition(|byte| *byte == b'/') else {
            if matches!(&entry.kind, GitTreeEntryKind::Tree) {
                last_verified_parent = &entry.relative_bytes;
            }
            continue;
        };
        let immediate_parent = &entry.relative_bytes[..last_slash];
        if immediate_parent != last_verified_parent {
            for separator in entry.relative_bytes[..=last_slash]
                .iter()
                .enumerate()
                .filter_map(|(index, byte)| (*byte == b'/').then_some(index))
            {
                let parent = &entry.relative_bytes[..separator];
                if is_verified_tree_prefix(last_verified_parent, parent) {
                    continue;
                }
                match lookup_git_tree_entry(&entries, parent) {
                    Ok(position) => {
                        if !matches!(&entries[position].kind, GitTreeEntryKind::Tree) {
                            return Err(bad!(&entry.relative_bytes => "Git path traverses a blob"));
                        }
                    }
                    Err(_) => {
                        return Err(git_tree_invalid(
                            &entry.relative_bytes,
                            "Git listing omitted a parent-tree edge",
                        ));
                    }
                }
            }
        }
        last_verified_parent = if matches!(&entry.kind, GitTreeEntryKind::Tree) {
            &entry.relative_bytes
        } else {
            immediate_parent
        };
    }
    Ok(entries)
}

#[inline]
fn is_verified_tree_prefix(verified_tree: &[u8], candidate: &[u8]) -> bool {
    verified_tree.starts_with(candidate)
        && (verified_tree.len() == candidate.len()
            || verified_tree.get(candidate.len()) == Some(&b'/'))
}

fn parse_git_blob_size(path: &[u8], size: &[u8]) -> Result<u64, SourceResolveError> {
    std::str::from_utf8(size)
        .ok()
        .and_then(|size| size.parse::<u64>().ok())
        .ok_or_else(|| git_tree_invalid(path, "blob size is missing or invalid"))
}

pub(super) fn validate_git_path(
    path: &[u8],
    limits: LocalSourceLimits,
) -> Result<PathBuf, SourceResolveError> {
    if path.is_empty() || path.starts_with(b"/") || path.ends_with(b"/") {
        return Err(bad!(path => "path must be a non-empty relative path"));
    }
    if path.contains(&b'\\') {
        return Err(bad!(path => "backslashes are forbidden in portable package paths"));
    }
    let mut component_count = 0usize;
    for component in path.split(|byte| *byte == b'/') {
        component_count += 1;
        if component.is_empty() || component == b"." || component == b".." {
            return Err(bad!(path => "path contains a traversal component"));
        }
        if component.eq_ignore_ascii_case(b".git") {
            return Err(git_tree_invalid(path, "path enters excluded Git metadata"));
        }
        validate_portable_git_component(path, component)?;
    }
    let depth = component_count.saturating_sub(1);
    if depth > limits.max_depth {
        return Err(SourceResolveError::TooDeep {
            path: git_path_from_bytes(path)?,
            limit: limits.max_depth,
        });
    }
    git_path_from_bytes(path)
}

// Enforce Windows-safe filename rules on every host so snapshots materialized
// on Unix remain portable and unambiguous if replicated or checked on Windows.
fn validate_portable_git_component(
    path: &[u8],
    component: &[u8],
) -> Result<(), SourceResolveError> {
    if component
        .iter()
        .any(|byte| *byte < 32 || matches!(*byte, b'<' | b'>' | b':' | b'"' | b'|' | b'?' | b'*'))
    {
        return Err(git_tree_invalid(
            path,
            "path contains a character forbidden by the portable Windows policy",
        ));
    }
    if component
        .last()
        .is_some_and(|byte| matches!(byte, b'.' | b' '))
    {
        return Err(bad!(path => "path component has a Windows-ambiguous trailing dot or space"));
    }
    // Windows strips trailing ASCII spaces before the first dot when matching
    // reserved DOS device names (e.g. `CON .txt`, `NUL   .omg`).
    let mut stem = component
        .split(|byte| *byte == b'.')
        .next()
        .unwrap_or(component);
    while let Some(b' ') = stem.last() {
        stem = &stem[..stem.len() - 1];
    }
    let reserved_device = match stem.len() {
        3 => {
            stem.eq_ignore_ascii_case(b"CON")
                || stem.eq_ignore_ascii_case(b"PRN")
                || stem.eq_ignore_ascii_case(b"AUX")
                || stem.eq_ignore_ascii_case(b"NUL")
        }
        4 => {
            (stem[..3].eq_ignore_ascii_case(b"COM") || stem[..3].eq_ignore_ascii_case(b"LPT"))
                && matches!(stem[3], b'1'..=b'9')
        }
        6 => stem.eq_ignore_ascii_case(b"CONIN$"),
        7 => stem.eq_ignore_ascii_case(b"CONOUT$"),
        _ => false,
    };
    if reserved_device {
        return Err(bad!(path => "path component uses a reserved Windows device name"));
    }
    Ok(())
}

#[cfg(unix)]
pub(crate) fn git_path_from_bytes(path: &[u8]) -> Result<PathBuf, SourceResolveError> {
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;

    Ok(PathBuf::from(OsString::from_vec(path.to_vec())))
}

#[cfg(not(unix))]
pub(crate) fn git_path_from_bytes(path: &[u8]) -> Result<PathBuf, SourceResolveError> {
    let text = std::str::from_utf8(path)
        .map_err(|_| git_tree_invalid(path, "path cannot be represented on this host"))?;
    Ok(PathBuf::from(
        text.replace('/', std::path::MAIN_SEPARATOR_STR),
    ))
}

pub(crate) fn validate_git_symlink_target(
    link: &[u8],
    target: &[u8],
) -> Result<(), SourceResolveError> {
    if target.is_empty() || target.starts_with(b"/") || target.contains(&0) {
        return Err(bad!(link => "symlink target must be a non-empty relative path"));
    }
    if target.contains(&b'\\') {
        return Err(bad!(link => "symlink target contains a non-portable path separator"));
    }
    let mut depth = link.iter().filter(|byte| **byte == b'/').count();
    for component in target.split(|byte| *byte == b'/') {
        match component {
            b"" | b"." => {}
            b".." => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| git_tree_invalid(link, "symlink target escapes the snapshot"))?;
            }
            component if component.eq_ignore_ascii_case(b".git") => {
                return Err(bad!(link => "symlink target enters excluded Git metadata"));
            }
            component => {
                validate_portable_git_component(link, component)?;
                depth += 1;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod unit_tests {
    use super::*;

    const OID_A: &str = "1111111111111111111111111111111111111111";
    const OID_B: &str = "2222222222222222222222222222222222222222";

    fn tree_row(path: &str) -> Vec<u8> {
        format!("040000 tree {OID_A}       -\t{path}\0").into_bytes()
    }

    fn blob_row(path: &str, size: u64) -> Vec<u8> {
        format!("100644 blob {OID_B} {size:>7}\t{path}\0").into_bytes()
    }

    fn default_limits() -> LocalSourceLimits {
        LocalSourceLimits {
            max_entries: 64,
            max_bytes: 1024 * 1024,
            max_depth: 16,
        }
    }

    #[test]
    fn unsorted_listing_with_interleaved_siblings_and_shared_prefixes_parses_cleanly() {
        let mut listing = Vec::new();
        listing.extend_from_slice(&blob_row("a/b/d/file3.omg", 3));
        listing.extend_from_slice(&tree_row("a"));
        listing.extend_from_slice(&blob_row("a-ext", 5));
        listing.extend_from_slice(&tree_row("a/b"));
        listing.extend_from_slice(&tree_row("a/b/c"));
        listing.extend_from_slice(&blob_row("a/b/c/file2.omg", 2));
        listing.extend_from_slice(&blob_row("a/b/c/file1.omg", 1));
        listing.extend_from_slice(&tree_row("a/b/d"));

        let entries = parse_git_tree_entries(&listing, Path::new("repo"), default_limits())
            .expect("valid unsorted listing");
        let paths: Vec<&[u8]> = entries
            .iter()
            .map(|e| e.relative_bytes.as_slice())
            .collect();
        assert_eq!(
            paths,
            vec![
                b"a".as_slice(),
                b"a-ext",
                b"a/b",
                b"a/b/c",
                b"a/b/c/file1.omg",
                b"a/b/c/file2.omg",
                b"a/b/d",
                b"a/b/d/file3.omg",
            ]
        );
    }

    #[test]
    fn duplicate_paths_rejected_in_both_sorted_and_unsorted_modes() {
        let mut sorted_dup = Vec::new();
        sorted_dup.extend_from_slice(&tree_row("a"));
        sorted_dup.extend_from_slice(&blob_row("a/x", 1));
        sorted_dup.extend_from_slice(&blob_row("a/x", 1));
        let err = parse_git_tree_entries(&sorted_dup, Path::new("repo"), default_limits())
            .expect_err("duplicate must fail");
        assert!(format!("{err:?}").contains("duplicate path"));

        let mut unsorted_dup = Vec::new();
        unsorted_dup.extend_from_slice(&blob_row("z", 1));
        unsorted_dup.extend_from_slice(&tree_row("a"));
        unsorted_dup.extend_from_slice(&blob_row("a/x", 1));
        unsorted_dup.extend_from_slice(&blob_row("z", 1));
        let err = parse_git_tree_entries(&unsorted_dup, Path::new("repo"), default_limits())
            .expect_err("unsorted duplicate must fail");
        assert!(format!("{err:?}").contains("duplicate path"));
    }

    #[test]
    fn parent_prefix_cache_preserves_blob_traversal_and_missing_parent_errors() {
        let mut blob_parent = Vec::new();
        blob_parent.extend_from_slice(&tree_row("a"));
        blob_parent.extend_from_slice(&blob_row("a/b", 4));
        blob_parent.extend_from_slice(&blob_row("a/b/c", 1));
        let err = parse_git_tree_entries(&blob_parent, Path::new("repo"), default_limits())
            .expect_err("blob traversal must fail");
        assert!(format!("{err:?}").contains("traverses a blob"));

        let mut missing_parent = Vec::new();
        missing_parent.extend_from_slice(&tree_row("a"));
        missing_parent.extend_from_slice(&blob_row("a/file", 1));
        missing_parent.extend_from_slice(&blob_row("a/missing/child", 1));
        let err = parse_git_tree_entries(&missing_parent, Path::new("repo"), default_limits())
            .expect_err("missing parent must fail");
        assert!(format!("{err:?}").contains("omitted a parent-tree edge"));
    }

    #[test]
    fn unique_byte_slice_set_rehashes_and_rejects_duplicates() {
        let owned: Vec<String> = (1..=36)
            .rev()
            .map(|step| format!("dir/file_{step}.omg"))
            .collect();
        let mut seen = UniqueByteSliceSet::with_capacity(owned.len());
        for text in &owned {
            assert!(seen.insert_str(text));
            assert!(!seen.insert_str(text));
        }
        assert!(seen.slots.is_some());
        assert_eq!(seen.entries.len(), 36);
        for text in &owned {
            assert!(!seen.insert_bytes(text.as_bytes()));
        }
        assert!(seen.insert_str("dir/fresh.omg"));
    }

    #[test]
    fn rejects_space_padded_reserved_windows_device_stems() {
        for bad in [
            b"CON .txt".as_slice(),
            b"dir/nul   .omg",
            b"COM1 .bin",
            b"lpt9  .dat",
            b"CONIN$ .log",
            b"CONOUT$  .log",
        ] {
            let err = validate_git_path(bad, default_limits())
                .expect_err("space-padded reserved Windows device stem must fail");
            assert!(format!("{err:?}").contains("reserved Windows device name"));
        }
        assert!(validate_git_path(b"COM0 .omg", default_limits()).is_ok());
    }
}
