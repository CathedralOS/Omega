// Parsing and portable path validation for NUL-delimited `git ls-tree`
// listings.
//
// `parse_git_tree_entries` validates whole-tree listings against package entry,
// byte, and depth budgets while rejecting submodule gitlinks (`160000 commit`)
// and `.gitmodules` manifests. `parse_git_tree_graph_entries` parses the
// complete recursive graph under `GIT_TREE_GRAPH_ENTRY_LIMIT` without charging
// unopened blob sizes or unselected gitlink edges until a member projection is
// chosen. `validate_git_path` enforces portable relative paths (rejecting
// backslashes, `.git`, control characters, Windows-forbidden characters,
// trailing dots/spaces, and reserved Windows device names) before converting
// slash-separated Git identity bytes into host-separator `PathBuf`s.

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
    WholeTree,
    SelectedOnly,
}

fn parse_git_tree_entries_with_policy(
    listing: &[u8],
    repository: &Path,
    limits: LocalSourceLimits,
    inspection_scope: GitTreeInspectionScope,
) -> Result<Vec<GitTreeEntry>, SourceResolveError> {
    let mut entries = Vec::new();
    let mut seen_paths: Vec<&[u8]> = Vec::new();
    let mut entries_sorted = true;
    let mut blob_bytes = 0_u64;
    let mut submodule_edges: Vec<GitSubmoduleEdge> = Vec::new();

    for record in listing.split(|byte| *byte == 0) {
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
        if seen_paths.last().is_none_or(|last| *last < path) {
            seen_paths.push(path);
        } else {
            entries_sorted = false;
            match seen_paths.binary_search(&path) {
                Ok(_) => return Err(git_tree_invalid(path, "duplicate path")),
                Err(position) => seen_paths.insert(position, path),
            }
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
    for entry in &entries {
        for separator in entry
            .relative_bytes
            .iter()
            .enumerate()
            .filter_map(|(index, byte)| (*byte == b'/').then_some(index))
        {
            let parent = &entry.relative_bytes[..separator];
            match entries
                .binary_search_by(|candidate| candidate.relative_bytes.as_slice().cmp(parent))
            {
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
    Ok(entries)
}

fn parse_git_blob_size(path: &[u8], size: &[u8]) -> Result<u64, SourceResolveError> {
    std::str::from_utf8(size)
        .ok()
        .and_then(|size| size.parse::<u64>().ok())
        .ok_or_else(|| git_tree_invalid(path, "blob size is missing or invalid"))
}

pub(crate) fn git_directory_paths(entries: &[GitTreeEntry]) -> Vec<Vec<u8>> {
    let mut dirs: Vec<Vec<u8>> = entries
        .iter()
        .filter(|entry| matches!(&entry.kind, GitTreeEntryKind::Tree))
        .map(|entry| entry.relative_bytes.clone())
        .collect();
    if dirs.len() > 1 {
        if !dirs.is_sorted() {
            dirs.sort_unstable();
        }
        dirs.dedup();
    }
    dirs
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
    let stem = component
        .split(|byte| *byte == b'.')
        .next()
        .unwrap_or(component);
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
    let mut depth = link.split(|byte| *byte == b'/').count().saturating_sub(1);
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
