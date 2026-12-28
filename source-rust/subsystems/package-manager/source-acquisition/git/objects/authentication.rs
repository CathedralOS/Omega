// Cryptographic commit, tree-graph, and blob-payload authentication against
// declared Git object IDs.

use std::cmp::Ordering;
use std::ffi::OsStr;

use crate::source_acquisition::error::{SourceResolveError, git_tree_invalid};
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::identity::GitObjectIdAlgorithm;

use super::identity::{
    decode_git_object_id_into, git_object_algorithm, git_object_invalid, is_object_id,
    verify_git_object_identity, verify_git_object_identity_with_message,
};
use super::{GitTreeEntry, GitTreeEntryKind};

#[derive(Debug)]
enum AuthenticatedGitTreeNode<'a> {
    Leaf {
        mode: &'static [u8],
        oid: &'a str,
    },
    Tree {
        expected_oid: &'a str,
        directory: AuthenticatedGitDirectory<'a>,
    },
}

const GIT_DIRECTORY_INDEX_THRESHOLD: usize = 8;

#[derive(Debug, Default)]
struct AuthenticatedGitDirectory<'a> {
    entries: Vec<(&'a [u8], AuthenticatedGitTreeNode<'a>)>, // Insertion-ordered until sorted for hashing.
    // Lazily built once `entries.len() > GIT_DIRECTORY_INDEX_THRESHOLD` so small
    // directories stay allocation-free while large ones avoid quadratic lookups.
    entry_indices_by_name: Option<Vec<(&'a [u8], usize)>>,
}

fn find_sorted_entry_index(indices: &[(&[u8], usize)], name: &[u8]) -> Result<usize, usize> {
    let Some(&(first_name, _)) = indices.first() else {
        return Err(0);
    };
    match first_name.cmp(name) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = indices.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match indices[last_index].0.cmp(name) {
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Less => return Err(indices.len()),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match indices[1..last_index].binary_search_by(|(entry_name, _)| entry_name.cmp(&name)) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

impl<'a> AuthenticatedGitDirectory<'a> {
    fn lookup_entry_index(&self, name: &[u8]) -> Option<usize> {
        if self.entries.last().is_some_and(|(last, _)| *last == name) {
            return Some(self.entries.len() - 1);
        }
        if let Some(indices) = &self.entry_indices_by_name {
            return find_sorted_entry_index(indices, name)
                .ok()
                .map(|slot| indices[slot].1);
        }
        self.entries
            .iter()
            .position(|(existing, _)| *existing == name)
    }

    fn push_unique_entry(&mut self, name: &'a [u8], node: AuthenticatedGitTreeNode<'a>) -> bool {
        if let Some(indices) = &mut self.entry_indices_by_name {
            let next_index = self.entries.len();
            match indices.last() {
                None => indices.push((name, next_index)),
                Some(&(last_name, _)) => match last_name.cmp(name) {
                    std::cmp::Ordering::Less => indices.push((name, next_index)),
                    std::cmp::Ordering::Equal => return false,
                    std::cmp::Ordering::Greater => match find_sorted_entry_index(indices, name) {
                        Ok(_) => return false,
                        Err(insert_index) => indices.insert(insert_index, (name, next_index)),
                    },
                },
            }
            self.entries.push((name, node));
            return true;
        }
        if self.entries.iter().any(|(existing, _)| *existing == name) {
            return false;
        }
        self.entries.push((name, node));
        if self.entries.len() > GIT_DIRECTORY_INDEX_THRESHOLD {
            let mut indices = Vec::with_capacity(self.entries.len() * 2);
            let mut is_sorted = true;
            for (entry_index, (entry_name, _)) in self.entries.iter().enumerate() {
                if let Some((last_name, _)) = indices.last()
                    && *last_name > *entry_name
                {
                    is_sorted = false;
                }
                indices.push((*entry_name, entry_index));
            }
            if !is_sorted {
                indices.sort_unstable_by(|left, right| left.0.cmp(right.0));
            }
            self.entry_indices_by_name = Some(indices);
        }
        true
    }
}

pub(crate) fn verify_exact_git_revision(
    requested_rev: &str,
    selected_commit: &str,
) -> Result<(), SourceResolveError> {
    if is_object_id(requested_rev) && !requested_rev.eq_ignore_ascii_case(selected_commit) {
        return Err(git_object_invalid(
            selected_commit,
            "selected commit does not match the exact requested revision",
        ));
    }
    Ok(())
}

pub(crate) fn authenticate_git_commit(
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    commit: &str,
    tree: Option<&str>,
) -> Result<String, SourceResolveError> {
    let payload = repository.run_git_bytes_stdout(
        executor,
        [
            OsStr::new("cat-file"),
            OsStr::new("commit"),
            OsStr::new(commit),
        ],
    )?;
    authenticate_git_commit_payload(commit, tree, &payload)
}

pub(crate) fn authenticate_git_commit_payload(
    commit: &str,
    reported_tree: Option<&str>,
    payload: &[u8],
) -> Result<String, SourceResolveError> {
    let algorithm = git_object_algorithm(commit)?;
    if let Some(tree) = reported_tree
        && git_object_algorithm(tree)? != algorithm
    {
        return Err(git_object_invalid(
            commit,
            "commit and root tree use different object formats",
        ));
    }
    verify_git_object_identity(commit, b"commit", payload, algorithm)?;

    let first_line = match payload.iter().position(|byte| *byte == b'\n') {
        Some(index) => &payload[..index],
        None => payload,
    };
    let Some(commit_tree) = first_line.strip_prefix(b"tree ") else {
        return Err(git_object_invalid(
            commit,
            "commit payload does not begin with one root tree edge",
        ));
    };
    let commit_tree = std::str::from_utf8(commit_tree)
        .map_err(|_| git_object_invalid(commit, "commit tree ID is not ASCII"))?;
    if git_object_algorithm(commit_tree)? != algorithm
        || reported_tree.is_some_and(|tree| commit_tree != tree)
    {
        return Err(git_object_invalid(
            commit,
            "commit root tree edge does not match the selected tree",
        ));
    }
    Ok(commit_tree.to_owned())
}

pub(crate) fn authenticate_git_tree(
    expected_tree: &str,
    entries: &[GitTreeEntry],
) -> Result<(), SourceResolveError> {
    authenticate_git_tree_graph(expected_tree, entries)?;
    authenticate_git_tree_payloads(expected_tree, entries)
}

pub(crate) fn authenticate_git_tree_graph(
    expected_tree: &str,
    entries: &[GitTreeEntry],
) -> Result<(), SourceResolveError> {
    authenticate_git_tree_graph_iter(expected_tree, entries)
}

pub(super) fn authenticate_git_tree_graph_iter<'a>(
    expected_tree: &str,
    entries: impl IntoIterator<Item = &'a GitTreeEntry>,
) -> Result<(), SourceResolveError> {
    let algorithm = git_object_algorithm(expected_tree)?;
    let mut root = AuthenticatedGitDirectory::default();
    for entry in entries {
        insert_authenticated_git_entry(&mut root, entry)?;
    }
    let mut payload_scratch = Vec::new();
    authenticate_git_directory(
        expected_tree,
        &mut root,
        algorithm,
        &mut payload_scratch,
        "authenticated tree graph does not reconstruct the selected root tree",
    )
}

pub(crate) fn authenticate_git_tree_payloads(
    expected_tree: &str,
    entries: &[GitTreeEntry],
) -> Result<(), SourceResolveError> {
    let algorithm = git_object_algorithm(expected_tree)?;
    for entry in entries {
        match &entry.kind {
            GitTreeEntryKind::Tree | GitTreeEntryKind::Gitlink => {}
            GitTreeEntryKind::File { bytes, .. } => {
                verify_git_object_identity(&entry.oid, b"blob", bytes.as_slice(), algorithm)?;
            }
            GitTreeEntryKind::Symlink { target_bytes } => {
                verify_git_object_identity(
                    &entry.oid,
                    b"blob",
                    target_bytes.as_slice(),
                    algorithm,
                )?;
            }
        }
    }
    Ok(())
}

fn insert_authenticated_git_entry<'a>(
    mut directory: &mut AuthenticatedGitDirectory<'a>,
    entry: &'a GitTreeEntry,
) -> Result<(), SourceResolveError> {
    let mut components = entry.relative_bytes.split(|byte| *byte == b'/').peekable();
    while let Some(name) = components.next() {
        if components.peek().is_none() {
            let node = match entry.kind {
                GitTreeEntryKind::Gitlink => AuthenticatedGitTreeNode::Leaf {
                    mode: b"160000".as_slice(),
                    oid: entry.oid.as_str(),
                },
                GitTreeEntryKind::Tree => AuthenticatedGitTreeNode::Tree {
                    expected_oid: entry.oid.as_str(),
                    directory: AuthenticatedGitDirectory::default(),
                },
                GitTreeEntryKind::File {
                    executable: false, ..
                } => AuthenticatedGitTreeNode::Leaf {
                    mode: b"100644".as_slice(),
                    oid: entry.oid.as_str(),
                },
                GitTreeEntryKind::File {
                    executable: true, ..
                } => AuthenticatedGitTreeNode::Leaf {
                    mode: b"100755".as_slice(),
                    oid: entry.oid.as_str(),
                },
                GitTreeEntryKind::Symlink { .. } => AuthenticatedGitTreeNode::Leaf {
                    mode: b"120000".as_slice(),
                    oid: entry.oid.as_str(),
                },
            };
            if !directory.push_unique_entry(name, node) {
                return Err(git_tree_invalid(
                    &entry.relative_bytes,
                    "authenticated tree contains a duplicate path",
                ));
            }
            return Ok(());
        }

        let Some(position) = directory.lookup_entry_index(name) else {
            return Err(git_tree_invalid(
                &entry.relative_bytes,
                "authenticated tree path has no declared parent-tree edge",
            ));
        };
        let AuthenticatedGitTreeNode::Tree {
            directory: child, ..
        } = &mut directory.entries[position].1
        else {
            return Err(git_tree_invalid(
                &entry.relative_bytes,
                "authenticated tree path traverses a blob",
            ));
        };
        directory = child;
    }
    Err(git_tree_invalid(
        &entry.relative_bytes,
        "authenticated tree entry has no path component",
    ))
}

fn authenticate_git_directory(
    expected_oid: &str,
    directory: &mut AuthenticatedGitDirectory<'_>,
    algorithm: GitObjectIdAlgorithm,
    payload_scratch: &mut Vec<u8>,
    mismatch_message: &'static str,
) -> Result<(), SourceResolveError> {
    // Drop the name-lookup index before sorting `entries` into Git tree order,
    // which would invalidate its stored indices anyway.
    directory.entry_indices_by_name = None;
    if !directory
        .entries
        .is_sorted_by(|left, right| git_tree_entry_order(left, right) != Ordering::Greater)
    {
        directory.entries.sort_unstable_by(git_tree_entry_order);
    }
    for (_, node) in &mut directory.entries {
        if let AuthenticatedGitTreeNode::Tree {
            expected_oid: child_expected_oid,
            directory: child_directory,
        } = node
        {
            if git_object_algorithm(child_expected_oid)? != algorithm {
                return Err(git_object_invalid(
                    *child_expected_oid,
                    "child tree uses a different hash algorithm than its graph",
                ));
            }
            authenticate_git_directory(
                child_expected_oid,
                child_directory,
                algorithm,
                payload_scratch,
                "child tree bytes do not match the declared tree edge",
            )?;
        }
    }

    payload_scratch.clear();
    let estimated = directory.entries.len().saturating_mul(48);
    if payload_scratch.capacity() < estimated {
        payload_scratch.reserve(estimated);
    }
    for (name, node) in &directory.entries {
        let (mode, oid): (&'static [u8], &str) = match node {
            AuthenticatedGitTreeNode::Leaf { mode, oid } => (*mode, *oid),
            AuthenticatedGitTreeNode::Tree { expected_oid, .. } => {
                (b"40000".as_slice(), *expected_oid)
            }
        };
        payload_scratch.extend_from_slice(mode);
        payload_scratch.push(b' ');
        payload_scratch.extend_from_slice(name);
        payload_scratch.push(0);
        decode_git_object_id_into(oid, algorithm, payload_scratch)?;
    }
    verify_git_object_identity_with_message(
        expected_oid,
        b"tree",
        payload_scratch,
        algorithm,
        mismatch_message,
    )
}

// Git's canonical tree sort compares directory names as if followed by `/` and
// non-directories as if followed by NUL; matching this exact byte order is
// required to reproduce Git's tree object hash.
fn git_tree_entry_order(
    left: &(&[u8], AuthenticatedGitTreeNode<'_>),
    right: &(&[u8], AuthenticatedGitTreeNode<'_>),
) -> Ordering {
    let common = left.0.len().min(right.0.len());
    let prefix = left.0[..common].cmp(&right.0[..common]);
    if prefix != Ordering::Equal {
        return prefix;
    }
    let left_next = left.0.get(common).copied().unwrap_or({
        if matches!(left.1, AuthenticatedGitTreeNode::Tree { .. }) {
            b'/'
        } else {
            0
        }
    });
    let right_next = right.0.get(common).copied().unwrap_or({
        if matches!(right.1, AuthenticatedGitTreeNode::Tree { .. }) {
            b'/'
        } else {
            0
        }
    });
    left_next.cmp(&right_next)
}

#[cfg(test)]
mod tests {
    use super::{AuthenticatedGitDirectory, AuthenticatedGitTreeNode};

    fn leaf(oid: &'static str) -> AuthenticatedGitTreeNode<'static> {
        AuthenticatedGitTreeNode::Leaf {
            mode: b"100644".as_slice(),
            oid,
        }
    }

    #[test]
    fn authenticated_git_directory_sorted_index_handles_unsorted_inserts_and_duplicates() {
        let mut dir = AuthenticatedGitDirectory::default();
        let names: [&[u8]; 12] = [
            b"m", b"c", b"z", b"a", b"f", b"b", b"j", b"d", b"k", b"g", b"e", b"x",
        ];
        for (idx, name) in names.iter().enumerate() {
            assert!(
                dir.push_unique_entry(name, leaf("0000")),
                "unique entry {idx} should insert"
            );
        }
        assert!(dir.entry_indices_by_name.is_some());
        assert!(!dir.push_unique_entry(b"c", leaf("0000")));
        assert!(!dir.push_unique_entry(b"x", leaf("0000")));
        assert!(dir.push_unique_entry(b"zz", leaf("0000")));

        for (expected_index, name) in names.iter().enumerate() {
            assert_eq!(dir.lookup_entry_index(name), Some(expected_index));
        }
        assert_eq!(dir.lookup_entry_index(b"zz"), Some(names.len()));
        assert_eq!(dir.lookup_entry_index(b"missing"), None);
    }
}
