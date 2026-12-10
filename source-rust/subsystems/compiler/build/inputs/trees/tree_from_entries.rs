// Test-only constructor that builds a validated `BuildStagedOutputTree` from
// explicit in-memory entries without touching the host filesystem.
//
// Entries must use canonical root-relative paths and list every parent
// directory before its children; sibling order is normalized by sorting into
// canonical byte order before computing the tree commitment.

use super::BuildStagedOutputTree;
use crate::build_output::materialization::{retained_native_path, validate_retained_tree};
use crate::build_output::portable_paths::{canonical_symlink_target, reserve_path_bytes};
use crate::build_output::staged_output_tree::{
    MAX_STAGED_OUTPUT_ENTRIES, MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES, RetainedStagedOutputEntry,
    RetainedStagedOutputEntryKind, commitment_for_retained_entries, diagnostics,
};
use diagnostics::Diagnostic;
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OutputTreeEntry<'entry> {
    Directory {
        relative_path: &'entry [u8],
    },
    RegularFile {
        relative_path: &'entry [u8],
        bytes: &'entry [u8],
        executable: bool,
    },
    SymbolicLink {
        relative_path: &'entry [u8],
        target: &'entry [u8],
    },
}

impl<'entry> OutputTreeEntry<'entry> {
    pub const fn directory(relative_path: &'entry [u8]) -> Self {
        Self::Directory { relative_path }
    }

    pub const fn regular_file(
        relative_path: &'entry [u8],
        bytes: &'entry [u8],
        executable: bool,
    ) -> Self {
        Self::RegularFile {
            relative_path,
            bytes,
            executable,
        }
    }

    pub const fn symbolic_link(relative_path: &'entry [u8], target: &'entry [u8]) -> Self {
        Self::SymbolicLink {
            relative_path,
            target,
        }
    }

    const fn relative_path(self) -> &'entry [u8] {
        match self {
            Self::Directory { relative_path }
            | Self::RegularFile { relative_path, .. }
            | Self::SymbolicLink { relative_path, .. } => relative_path,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum NamespaceEntryKind {
    Directory,
    RegularFile,
    SymbolicLink,
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

struct NamespaceTable<'a> {
    rows: Vec<(&'a [u8], NamespaceEntryKind)>,
    slots: Vec<u32>,
}

impl<'a> NamespaceTable<'a> {
    fn with_capacity(expected: usize) -> Self {
        let cap = (expected.saturating_mul(2)).next_power_of_two().max(8);
        Self {
            rows: Vec::with_capacity(expected),
            slots: vec![u32::MAX; cap],
        }
    }

    fn get(&self, path: &[u8]) -> Option<NamespaceEntryKind> {
        let mask = self.slots.len() - 1;
        let mut index = (fnv1a_64(path) as usize) & mask;
        loop {
            let slot = self.slots[index];
            if slot == u32::MAX {
                return None;
            }
            let (existing, kind) = self.rows[slot as usize];
            if existing == path {
                return Some(kind);
            }
            index = (index + 1) & mask;
        }
    }

    fn insert(&mut self, path: &'a [u8], kind: NamespaceEntryKind) {
        if (self.rows.len() + 1) * 2 > self.slots.len() {
            let new_cap = (self.slots.len() * 2).max(8);
            self.slots.clear();
            self.slots.resize(new_cap, u32::MAX);
            let mask = new_cap - 1;
            for (row_index, &(existing, _)) in self.rows.iter().enumerate() {
                let mut slot_index = (fnv1a_64(existing) as usize) & mask;
                while self.slots[slot_index] != u32::MAX {
                    slot_index = (slot_index + 1) & mask;
                }
                self.slots[slot_index] = row_index as u32;
            }
        }
        let mask = self.slots.len() - 1;
        let mut index = (fnv1a_64(path) as usize) & mask;
        while self.slots[index] != u32::MAX {
            index = (index + 1) & mask;
        }
        self.slots[index] = self.rows.len() as u32;
        self.rows.push((path, kind));
    }
}

struct DistinctContentTable {
    rows: Vec<([u8; 32], u64)>,
    slots: Vec<u32>,
}

impl DistinctContentTable {
    fn new() -> Self {
        Self {
            rows: Vec::new(),
            slots: vec![u32::MAX; 8],
        }
    }

    fn bucket(digest: &[u8; 32], mask: usize) -> usize {
        let prefix = u64::from_le_bytes([
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
        ]);
        (prefix as usize) & mask
    }

    fn insert(&mut self, key: ([u8; 32], u64)) -> bool {
        if (self.rows.len() + 1) * 2 > self.slots.len() {
            let new_cap = (self.slots.len() * 2).max(8);
            self.slots.clear();
            self.slots.resize(new_cap, u32::MAX);
            let mask = new_cap - 1;
            for (row_index, (digest, _)) in self.rows.iter().enumerate() {
                let mut slot_index = Self::bucket(digest, mask);
                while self.slots[slot_index] != u32::MAX {
                    slot_index = (slot_index + 1) & mask;
                }
                self.slots[slot_index] = row_index as u32;
            }
        }
        let mask = self.slots.len() - 1;
        let mut index = Self::bucket(&key.0, mask);
        loop {
            let slot = self.slots[index];
            if slot == u32::MAX {
                self.slots[index] = self.rows.len() as u32;
                self.rows.push(key);
                return true;
            }
            if self.rows[slot as usize] == key {
                return false;
            }
            index = (index + 1) & mask;
        }
    }
}

pub(crate) fn from_entries(
    entries: &[OutputTreeEntry<'_>],
) -> Result<BuildStagedOutputTree, Vec<Diagnostic>> {
    if entries.len() > MAX_STAGED_OUTPUT_ENTRIES {
        return Err(diagnostics(format!(
            "build output exceeds its {MAX_STAGED_OUTPUT_ENTRIES}-entry ceiling"
        )));
    }

    let mut retained = Vec::new();
    retained
        .try_reserve_exact(entries.len())
        .map_err(|_| diagnostics("build output entry allocation failed on this compiler host"))?;
    let mut namespace = NamespaceTable::with_capacity(entries.len());
    let mut distinct_content = DistinctContentTable::new();
    let mut unique_file_bytes = 0u64;
    let mut total_path_bytes = 0usize;

    for entry in entries.iter().copied() {
        let relative_path = entry.relative_path();
        let relative_native = retained_native_path(relative_path)
            .map_err(|error| diagnostics(format!("build output path is not canonical: {error}")))?;
        total_path_bytes = reserve_path_bytes(total_path_bytes, relative_path.len())?;
        if namespace.get(relative_path).is_some() {
            return Err(diagnostics(format!(
                "build output namespace contains more than one entry at `{}`",
                String::from_utf8_lossy(relative_path),
            )));
        }
        if let Some(separator) = relative_path.iter().rposition(|byte| *byte == b'/') {
            let parent = &relative_path[..separator];
            match namespace.get(parent) {
                Some(NamespaceEntryKind::Directory) => {}
                Some(NamespaceEntryKind::RegularFile | NamespaceEntryKind::SymbolicLink) => {
                    return Err(diagnostics(format!(
                        "build output entry `{}` has a non-directory parent",
                        String::from_utf8_lossy(relative_path),
                    )));
                }
                None => {
                    return Err(diagnostics(format!(
                        "nested build output entry `{}` must follow its exact parent directory",
                        String::from_utf8_lossy(relative_path),
                    )));
                }
            }
        }

        let (namespace_kind, retained_kind) = match entry {
            OutputTreeEntry::Directory { .. } => (
                NamespaceEntryKind::Directory,
                RetainedStagedOutputEntryKind::Directory,
            ),
            OutputTreeEntry::RegularFile {
                bytes, executable, ..
            } => {
                let length = u64::try_from(bytes.len()).map_err(|_| {
                    diagnostics("build output length cannot be represented canonically")
                })?;
                if length > MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES {
                    return Err(diagnostics(format!(
                        "build output exceeds its {MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES}-byte object ceiling"
                    )));
                }
                let digest: [u8; 32] = crate::build_output::digest_encoder::content_identity(bytes);
                if distinct_content.insert((digest, length)) {
                    unique_file_bytes = unique_file_bytes
                        .checked_add(length)
                        .filter(|total| *total <= MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES)
                        .ok_or_else(|| {
                            diagnostics(format!(
                                "build output exceeds its {MAX_STAGED_OUTPUT_UNIQUE_FILE_BYTES}-byte unique-content ceiling"
                            ))
                        })?;
                }
                (
                    NamespaceEntryKind::RegularFile,
                    RetainedStagedOutputEntryKind::File {
                        bytes: Arc::from(bytes),
                        executable,
                    },
                )
            }
            OutputTreeEntry::SymbolicLink { target, .. } => {
                let target_spelling = std::str::from_utf8(target).map_err(|_| {
                    diagnostics(format!(
                        "build output symlink `{}` has a non-UTF-8 target",
                        String::from_utf8_lossy(relative_path),
                    ))
                })?;
                let canonical_target = canonical_symlink_target(
                    std::path::Path::new(target_spelling),
                    relative_path,
                    &relative_native,
                )?;
                total_path_bytes = reserve_path_bytes(total_path_bytes, canonical_target.len())?;
                (
                    NamespaceEntryKind::SymbolicLink,
                    RetainedStagedOutputEntryKind::Symlink {
                        target: canonical_target,
                    },
                )
            }
        };
        namespace.insert(relative_path, namespace_kind);
        retained.push(RetainedStagedOutputEntry {
            relative_path: relative_path.to_vec(),
            kind: retained_kind,
        });
    }

    if !retained.is_sorted_by(|left, right| left.relative_path <= right.relative_path) {
        retained.sort_by(|left, right| left.relative_path.cmp(&right.relative_path));
    }
    let commitment = commitment_for_retained_entries(&retained).ok_or_else(|| {
        diagnostics("build output exceeds the staged-output unique-content ceiling")
    })?;
    debug_assert_eq!(commitment.file_bytes(), unique_file_bytes);
    let tree = BuildStagedOutputTree {
        commitment,
        entries: retained,
    };
    validate_retained_tree(&tree).map_err(|error| {
        diagnostics(format!(
            "build output failed canonical tree validation: {error}"
        ))
    })?;
    Ok(tree)
}

#[cfg(test)]
mod tests {
    use super::{OutputTreeEntry, from_entries};
    use crate::build_output::empty;
    use crate::build_output::staged_output_tree::MAX_STAGED_OUTPUT_ENTRIES;

    #[test]
    fn reconstructs_mixed_parent_before_child_output_trees_canonically() {
        let mixed = from_entries(&[
            OutputTreeEntry::directory(b"generated"),
            OutputTreeEntry::regular_file(b"generated/data.bin", b"data", false),
            OutputTreeEntry::regular_file(b"tool", b"ordinary", false),
        ])
        .expect("mixed tree");
        let reordered_siblings = from_entries(&[
            OutputTreeEntry::regular_file(b"tool", b"ordinary", false),
            OutputTreeEntry::directory(b"generated"),
            OutputTreeEntry::regular_file(b"generated/data.bin", b"data", false),
        ])
        .expect("sibling order does not become tree identity");

        assert_eq!(mixed, reordered_siblings);
        assert_eq!(mixed.entry_count(), 3);
        assert_eq!(mixed.file_bytes(), 12);
    }

    #[cfg(not(unix))]
    #[test]
    fn rejects_tree_kinds_the_host_cannot_faithfully_materialize() {
        assert!(
            from_entries(&[OutputTreeEntry::regular_file(b"tool", b"executable", true,)]).is_err()
        );
        assert!(from_entries(&[OutputTreeEntry::symbolic_link(b"current", b"artifact",)]).is_err());
    }

    #[test]
    fn rejects_noncanonical_or_output_escaping_symbolic_link_targets() {
        for target in [
            b"".as_slice(),
            b"/absolute",
            b"./artifact",
            b"generated//artifact",
            b"generated\\artifact",
            b"artifact\0suffix",
            b"\xffartifact",
            b"../outside",
        ] {
            assert!(
                from_entries(&[OutputTreeEntry::symbolic_link(b"link", target,)]).is_err(),
                "accepted invalid symbolic-link target {:?}",
                String::from_utf8_lossy(target),
            );
        }

        assert!(
            from_entries(&[
                OutputTreeEntry::directory(b"generated"),
                OutputTreeEntry::symbolic_link(b"generated/link", b"../../outside",),
            ])
            .is_err()
        );
    }

    #[test]
    fn charges_symbolic_link_targets_to_the_shared_path_byte_ceiling() {
        let target =
            vec![b'a'; crate::build_output::staged_output_tree::MAX_STAGED_OUTPUT_PATH_BYTES];
        assert!(from_entries(&[OutputTreeEntry::symbolic_link(b"link", &target)]).is_err());
    }

    #[test]
    fn rejects_namespace_collisions_missing_parents_and_file_parents() {
        assert!(
            from_entries(&[
                OutputTreeEntry::directory(b"generated"),
                OutputTreeEntry::regular_file(b"generated", b"data", false),
            ])
            .is_err()
        );
        assert!(
            from_entries(&[OutputTreeEntry::regular_file(
                b"generated/data.bin",
                b"data",
                false,
            )])
            .is_err()
        );
        assert!(
            from_entries(&[
                OutputTreeEntry::regular_file(b"generated", b"data", false),
                OutputTreeEntry::regular_file(b"generated/nested.bin", b"nested", false,),
            ])
            .is_err()
        );
        assert!(
            from_entries(&[
                OutputTreeEntry::regular_file(b"generated/data.bin", b"data", false,),
                OutputTreeEntry::directory(b"generated"),
            ])
            .is_err()
        );
    }

    #[test]
    fn enforces_entry_ceiling_and_accepts_empty_trees() {
        let repeated = vec![OutputTreeEntry::directory(b"entry"); MAX_STAGED_OUTPUT_ENTRIES + 1];
        assert!(from_entries(&repeated).is_err());
        assert_eq!(from_entries(&[]).unwrap(), empty());
    }
}
