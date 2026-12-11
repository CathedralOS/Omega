// Cryptographic commit, tree-graph, and blob-payload authentication against
// declared Git object IDs.
//
// `authenticate_git_commit` verifies the commit object's hash and checks that
// its `tree <oid>` header matches the selected root tree.
// `authenticate_git_tree_graph` reconstructs the canonical Git tree object
// hierarchy bottom-up (sorting entries by Git's tree-entry ordering where
// subdirectories sort as if suffixed with `/`) and verifies every child and
// root tree hash without needing to open every blob first. Any blob that is
// later consumed or materialized must then pass `authenticate_git_tree_payloads`.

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

#[derive(Debug, Default)]
struct AuthenticatedGitDirectory<'a> {
    entries: Vec<(&'a [u8], AuthenticatedGitTreeNode<'a>)>,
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
            if directory
                .entries
                .last()
                .is_none_or(|(last, _)| *last < name)
            {
                directory.entries.push((name, node));
            } else {
                match directory
                    .entries
                    .binary_search_by(|(existing, _)| existing.cmp(&name))
                {
                    Ok(_) => {
                        return Err(git_tree_invalid(
                            &entry.relative_bytes,
                            "authenticated tree contains a duplicate path",
                        ));
                    }
                    Err(position) => directory.entries.insert(position, (name, node)),
                }
            }
            return Ok(());
        }

        let position = if directory
            .entries
            .last()
            .is_some_and(|(last, _)| *last == name)
        {
            directory.entries.len() - 1
        } else {
            let Ok(position) = directory
                .entries
                .binary_search_by(|(existing, _)| existing.cmp(&name))
            else {
                return Err(git_tree_invalid(
                    &entry.relative_bytes,
                    "authenticated tree path has no declared parent-tree edge",
                ));
            };
            position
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
    directory.entries.sort_unstable_by(git_tree_entry_order);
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
