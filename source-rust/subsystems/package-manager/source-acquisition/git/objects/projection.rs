// Exact declaration selection and independently authenticated workspace-member
// subtree projection over an `AuthenticatedGitTreeGraph`.

use crate::source_acquisition::error::{
    SourceResolveError, git_tree_invalid, too_many_bytes, too_many_files,
};
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::limits::{LocalSourceLimits, SOURCE_DEPTH_ABSOLUTE_LIMIT};

use super::AuthenticatedGitTreeGraph;
use super::authentication::{authenticate_git_tree, authenticate_git_tree_graph_iter};
use super::batch::read_git_blobs_batch;
use super::tree::{git_path_from_bytes, validate_git_path, validate_git_symlink_target};
use super::{GitTreeEntry, GitTreeEntryKind};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct FlatBytePaths {
    bytes: Vec<u8>, // Packed declaration paths stored contiguously to avoid per-path `Vec` allocations.
    ends: Vec<u32>, // Exclusive end offsets into `bytes`, one per path.
}

impl FlatBytePaths {
    fn from_iter_owned(paths: impl IntoIterator<Item = Vec<u8>>) -> Self {
        let iter = paths.into_iter();
        let (lower, _) = iter.size_hint();
        let mut bytes = Vec::new();
        let mut ends = Vec::with_capacity(lower);
        for path in iter {
            bytes.extend_from_slice(&path);
            ends.push(u32::try_from(bytes.len()).expect("git declaration path pool exceeds u32"));
        }
        Self { bytes, ends }
    }

    fn len(&self) -> usize {
        self.ends.len()
    }

    fn get(&self, index: usize) -> &[u8] {
        let start = if index == 0 {
            0usize
        } else {
            self.ends[index - 1] as usize
        };
        let end = self.ends[index] as usize;
        &self.bytes[start..end]
    }

    fn iter(&self) -> impl ExactSizeIterator<Item = &[u8]> {
        (0..self.ends.len()).map(|index| self.get(index))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct GitTreeProjectionRequest {
    declaration_paths: FlatBytePaths,
    member_tree_path: Vec<u8>,
}

impl GitTreeProjectionRequest {
    pub(crate) fn new(
        declaration_paths: impl IntoIterator<Item = Vec<u8>>,
        member_tree_path: Vec<u8>,
    ) -> Self {
        Self {
            declaration_paths: FlatBytePaths::from_iter_owned(declaration_paths),
            member_tree_path,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AuthenticatedGitTreeProjection {
    repository_tree_oid: String,
    declarations: Vec<GitTreeEntry>,
    member: AuthenticatedGitMemberTree,
}

impl AuthenticatedGitTreeProjection {
    #[cfg(test)]
    pub(crate) fn repository_tree_oid(&self) -> &str {
        &self.repository_tree_oid
    }

    #[cfg(test)]
    pub(crate) fn declarations(&self) -> &[GitTreeEntry] {
        &self.declarations
    }

    #[cfg(test)]
    pub(crate) fn member(&self) -> &AuthenticatedGitMemberTree {
        &self.member
    }

    pub(crate) fn into_member(self) -> AuthenticatedGitMemberTree {
        self.member
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AuthenticatedGitMemberTree {
    source_path: Vec<u8>,
    tree_oid: String,
    entries: Vec<GitTreeEntry>,
}

impl AuthenticatedGitMemberTree {
    #[cfg(test)]
    pub(crate) fn source_path(&self) -> &[u8] {
        &self.source_path
    }

    pub(crate) fn tree_oid(&self) -> &str {
        &self.tree_oid
    }

    #[cfg(test)]
    pub(crate) fn entries(&self) -> &[GitTreeEntry] {
        &self.entries
    }

    pub(crate) fn into_entries(self) -> Vec<GitTreeEntry> {
        self.entries
    }
}

#[derive(Debug)]
pub(super) struct GitTreeProjectionPlan {
    repository_tree_oid: String,
    declaration_paths: FlatBytePaths,
    member_source_path: Vec<u8>,
    member_tree_oid: String,
    member_rows: Vec<ProjectedGitTreeEntry>,
    selected_payload_rows: Vec<GitTreeEntry>,
}

#[derive(Debug)]
struct ProjectedGitTreeEntry {
    source_path: Vec<u8>,
    projected: GitTreeEntry,
}

impl GitTreeProjectionPlan {
    pub(super) fn from_graph(
        graph: &AuthenticatedGitTreeGraph,
        request: &GitTreeProjectionRequest,
        limits: LocalSourceLimits,
    ) -> Result<Self, SourceResolveError> {
        validate_request_paths(request)?;
        let mut declaration_entries = select_declarations(graph, request)?;
        let (member_tree_oid, member_rows, member_blob_entries) =
            project_member(graph, request, limits)?;

        if declaration_entries.len() > 1
            && !declaration_entries
                .is_sorted_by(|left, right| left.relative_bytes <= right.relative_bytes)
        {
            declaration_entries
                .sort_unstable_by(|left, right| left.relative_bytes.cmp(&right.relative_bytes));
        }
        let mut selected_payload_rows =
            Vec::with_capacity(declaration_entries.len() + member_blob_entries.len());
        let mut declaration_index = 0usize;
        let mut member_index = 0usize;
        while declaration_index < declaration_entries.len()
            && member_index < member_blob_entries.len()
        {
            let declaration_entry = declaration_entries[declaration_index];
            let member_entry = member_blob_entries[member_index];
            match declaration_entry
                .relative_bytes
                .cmp(&member_entry.relative_bytes)
            {
                std::cmp::Ordering::Less => {
                    selected_payload_rows.push(declaration_entry.clone());
                    declaration_index += 1;
                }
                std::cmp::Ordering::Greater => {
                    selected_payload_rows.push(member_entry.clone());
                    member_index += 1;
                }
                std::cmp::Ordering::Equal => {
                    selected_payload_rows.push(declaration_entry.clone());
                    declaration_index += 1;
                    member_index += 1;
                }
            }
        }
        for entry in &declaration_entries[declaration_index..] {
            selected_payload_rows.push((*entry).clone());
        }
        for entry in &member_blob_entries[member_index..] {
            selected_payload_rows.push((*entry).clone());
        }
        if selected_payload_rows.len() > limits.max_entries {
            return Err(too_many_files(limits.max_entries));
        }

        Ok(Self {
            repository_tree_oid: graph.root_tree_oid().to_owned(),
            declaration_paths: request.declaration_paths.clone(),
            member_source_path: request.member_tree_path.clone(),
            member_tree_oid,
            member_rows,
            selected_payload_rows,
        })
    }

    pub(super) fn open_and_authenticate(
        mut self,
        executor: &GitExecutor,
        repository: &VerifiedGitRepository,
        limits: LocalSourceLimits,
    ) -> Result<AuthenticatedGitTreeProjection, SourceResolveError> {
        read_git_blobs_batch(
            executor,
            repository,
            &mut self.selected_payload_rows,
            limits,
        )?;
        super::authentication::authenticate_git_tree_payloads(
            &self.repository_tree_oid,
            &self.selected_payload_rows,
        )?;

        let mut opened = self.selected_payload_rows;
        if opened.len() > 1
            && !opened.is_sorted_by(|left, right| left.relative_bytes <= right.relative_bytes)
        {
            opened.sort_unstable_by(|left, right| left.relative_bytes.cmp(&right.relative_bytes));
        }
        let declarations = self
            .declaration_paths
            .iter()
            .map(|path| {
                let position = find_opened_entry(&opened, path)
                    .expect("every declaration was selected for opening");
                opened[position].clone()
            })
            .collect::<Vec<_>>();
        let mut member_entries = Vec::with_capacity(self.member_rows.len());
        let mut opened_index = 0usize;
        for row in self.member_rows {
            member_entries.push(hydrate_projected_entry(row, &opened, &mut opened_index)?);
        }
        authenticate_git_tree(&self.member_tree_oid, &member_entries)?;

        Ok(AuthenticatedGitTreeProjection {
            repository_tree_oid: self.repository_tree_oid,
            declarations,
            member: AuthenticatedGitMemberTree {
                source_path: self.member_source_path,
                tree_oid: self.member_tree_oid,
                entries: member_entries,
            },
        })
    }
}

pub(super) fn select_regular_files<P: AsRef<[u8]>>(
    graph: &AuthenticatedGitTreeGraph,
    exact_paths: &[P],
    limits: LocalSourceLimits,
) -> Result<Vec<GitTreeEntry>, SourceResolveError> {
    validate_declaration_paths(exact_paths)?;
    // Even when `exact_paths` exceeds `max_entries`, validate each path first
    // so missing, non-file, or submodule paths report their specific error
    // instead of a generic file-count limit.
    if exact_paths.len() > limits.max_entries {
        for raw_path in exact_paths {
            let path = raw_path.as_ref();
            let entry = graph.entry(path).ok_or_else(|| {
                git_tree_invalid(
                    path,
                    "requested declaration path is absent from the Git tree",
                )
            })?;
            entry.validate_source_entry()?;
            if !matches!(&entry.kind, GitTreeEntryKind::File { .. }) {
                return Err(git_tree_invalid(
                    path,
                    "requested declaration path is not a regular file",
                ));
            }
        }
        return Err(too_many_files(limits.max_entries));
    }
    let mut selected = Vec::with_capacity(exact_paths.len());
    let mut total_bytes = 0_u64;
    for raw_path in exact_paths {
        let path = raw_path.as_ref();
        let entry = graph.entry(path).ok_or_else(|| {
            git_tree_invalid(
                path,
                "requested declaration path is absent from the Git tree",
            )
        })?;
        entry.validate_source_entry()?;
        if !matches!(&entry.kind, GitTreeEntryKind::File { .. }) {
            return Err(git_tree_invalid(
                path,
                "requested declaration path is not a regular file",
            ));
        }
        total_bytes = total_bytes
            .checked_add(entry.size)
            .ok_or(too_many_bytes(limits.max_bytes))?;
        if total_bytes > limits.max_bytes {
            return Err(too_many_bytes(limits.max_bytes));
        }
        selected.push(entry.clone());
    }
    Ok(selected)
}

fn find_opened_entry(opened: &[GitTreeEntry], path: &[u8]) -> Option<usize> {
    let first = opened.first()?;
    match first.relative_bytes.as_slice().cmp(path) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = opened.len() - 1;
    if last_index == 0 {
        return None;
    }
    match opened[last_index].relative_bytes.as_slice().cmp(path) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    opened[1..last_index]
        .binary_search_by(|entry| entry.relative_bytes.as_slice().cmp(path))
        .ok()
        .map(|offset| offset + 1)
}

// Fast-path strictly increasing inputs with a single `previous` comparison and
// only allocate `UniqueByteSliceSet` if an out-of-order path appears.
fn validate_declaration_path_slices<'a>(
    count: usize,
    path_at: impl Fn(usize) -> &'a [u8],
) -> Result<(), SourceResolveError> {
    let validation_limits = LocalSourceLimits {
        max_depth: SOURCE_DEPTH_ABSOLUTE_LIMIT,
        ..LocalSourceLimits::default()
    };
    let mut seen_unsorted: Option<super::tree::UniqueByteSliceSet<'a>> = None;
    let mut previous: Option<&'a [u8]> = None;
    for path_index in 0..count {
        let slice = path_at(path_index);
        validate_git_path(slice, validation_limits)?;
        if let Some(seen) = &mut seen_unsorted {
            if !seen.insert_bytes(slice) {
                return Err(git_tree_invalid(
                    slice,
                    "declaration path was requested more than once",
                ));
            }
        } else if let Some(prev) = previous {
            match prev.cmp(slice) {
                std::cmp::Ordering::Less => previous = Some(slice),
                std::cmp::Ordering::Equal => {
                    return Err(git_tree_invalid(
                        slice,
                        "declaration path was requested more than once",
                    ));
                }
                std::cmp::Ordering::Greater => {
                    let mut seen = super::tree::UniqueByteSliceSet::with_capacity(count);
                    for prior_index in 0..path_index {
                        seen.insert_bytes(path_at(prior_index));
                    }
                    if !seen.insert_bytes(slice) {
                        return Err(git_tree_invalid(
                            slice,
                            "declaration path was requested more than once",
                        ));
                    }
                    seen_unsorted = Some(seen);
                }
            }
        } else {
            previous = Some(slice);
        }
    }
    Ok(())
}

fn validate_declaration_paths<P: AsRef<[u8]>>(
    declaration_paths: &[P],
) -> Result<(), SourceResolveError> {
    validate_declaration_path_slices(declaration_paths.len(), |index| {
        declaration_paths[index].as_ref()
    })
}

fn validate_request_paths(request: &GitTreeProjectionRequest) -> Result<(), SourceResolveError> {
    validate_declaration_path_slices(request.declaration_paths.len(), |index| {
        request.declaration_paths.get(index)
    })?;
    if !request.member_tree_path.is_empty() {
        let validation_limits = LocalSourceLimits {
            max_depth: SOURCE_DEPTH_ABSOLUTE_LIMIT,
            ..LocalSourceLimits::default()
        };
        validate_git_path(&request.member_tree_path, validation_limits)?;
    }
    Ok(())
}

fn select_declarations<'graph>(
    graph: &'graph AuthenticatedGitTreeGraph,
    request: &GitTreeProjectionRequest,
) -> Result<Vec<&'graph GitTreeEntry>, SourceResolveError> {
    request
        .declaration_paths
        .iter()
        .map(|path| {
            let entry = graph.entry(path).ok_or_else(|| {
                git_tree_invalid(
                    path,
                    "requested declaration path is absent from the Git tree",
                )
            })?;
            entry.validate_source_entry()?;
            if !matches!(&entry.kind, GitTreeEntryKind::File { .. }) {
                return Err(git_tree_invalid(
                    path,
                    "requested declaration path is not a regular file",
                ));
            }
            Ok(entry)
        })
        .collect()
}

type ProjectedMemberPlan<'graph> = (
    String,
    Vec<ProjectedGitTreeEntry>,
    Vec<&'graph GitTreeEntry>,
);

fn project_member<'graph>(
    graph: &'graph AuthenticatedGitTreeGraph,
    request: &GitTreeProjectionRequest,
    limits: LocalSourceLimits,
) -> Result<ProjectedMemberPlan<'graph>, SourceResolveError> {
    let (tree_oid, source_prefix) = if request.member_tree_path.is_empty() {
        (graph.root_tree_oid().to_owned(), Vec::new())
    } else {
        let root = graph.entry(&request.member_tree_path).ok_or_else(|| {
            git_tree_invalid(
                &request.member_tree_path,
                "requested member tree is absent from the Git tree",
            )
        })?;
        root.validate_source_entry()?;
        if !matches!(&root.kind, GitTreeEntryKind::Tree) {
            return Err(git_tree_invalid(
                &request.member_tree_path,
                "requested member root is not a tree",
            ));
        }
        let mut prefix = Vec::with_capacity(request.member_tree_path.len() + 1);
        prefix.extend_from_slice(&request.member_tree_path);
        prefix.push(b'/');
        (root.oid.clone(), prefix)
    };

    let mut rows = Vec::new();
    let mut member_blob_entries = Vec::new();
    let entries = graph.entries();
    let slice = if source_prefix.is_empty() {
        entries
    } else if let Some(first) = entries.first() {
        let prefix = source_prefix.as_slice();
        if first.relative_bytes.as_slice() >= prefix {
            entries
        } else {
            let last_index = entries.len() - 1;
            if entries[last_index].relative_bytes.as_slice() < prefix {
                &[]
            } else if last_index <= 1 {
                &entries[1..]
            } else {
                let start = 1 + entries[1..last_index]
                    .partition_point(|entry| entry.relative_bytes.as_slice() < prefix);
                &entries[start..]
            }
        }
    } else {
        &[]
    };
    for entry in slice {
        let projected_path = if source_prefix.is_empty() {
            entry.relative_bytes.as_slice()
        } else if let Some(path) = entry.relative_bytes.strip_prefix(source_prefix.as_slice()) {
            path
        } else {
            break;
        };
        // Validate the original repository path before stripping `source_prefix`
        // so a forbidden component (such as `.gitmodules`) in the prefix itself
        // is still rejected.
        entry.validate_source_entry()?;
        let projected_depth = projected_path.iter().filter(|&&byte| byte == b'/').count();
        if projected_depth > limits.max_depth {
            return Err(SourceResolveError::TooDeep {
                path: git_path_from_bytes(projected_path)?,
                limit: limits.max_depth,
            });
        }
        let projected_count = rows
            .len()
            .checked_add(1)
            .ok_or(too_many_files(limits.max_entries))?;
        if projected_count > limits.max_entries {
            return Err(too_many_files(limits.max_entries));
        }
        let projected = GitTreeEntry {
            relative_bytes: projected_path.to_vec(),
            relative_path: git_path_from_bytes(projected_path)?,
            oid: entry.oid.clone(),
            size: entry.size,
            kind: entry.kind.clone(),
        };
        if !matches!(&entry.kind, GitTreeEntryKind::Tree) {
            member_blob_entries.push(entry);
        }
        rows.push(ProjectedGitTreeEntry {
            source_path: entry.relative_bytes.clone(),
            projected,
        });
    }

    authenticate_git_tree_graph_iter(&tree_oid, rows.iter().map(|row| &row.projected))?;
    Ok((tree_oid, rows, member_blob_entries))
}

fn hydrate_projected_entry(
    mut row: ProjectedGitTreeEntry,
    opened: &[GitTreeEntry],
    opened_index: &mut usize,
) -> Result<GitTreeEntry, SourceResolveError> {
    if matches!(&row.projected.kind, GitTreeEntryKind::Tree) {
        return Ok(row.projected);
    }
    while *opened_index < opened.len()
        && opened[*opened_index].relative_bytes.as_slice() < row.source_path.as_slice()
    {
        *opened_index += 1;
    }
    let Some(opened_entry) = opened
        .get(*opened_index)
        .filter(|entry| entry.relative_bytes.as_slice() == row.source_path.as_slice())
    else {
        return Err(git_tree_invalid(
            &row.source_path,
            "projected blob was not selected for authenticated opening",
        ));
    };
    *opened_index += 1;
    if let GitTreeEntryKind::Symlink { target_bytes } = &opened_entry.kind {
        validate_git_symlink_target(&row.projected.relative_bytes, target_bytes.as_slice())?;
    }
    row.projected.kind = opened_entry.kind.clone();
    Ok(row.projected)
}

#[cfg(test)]
mod flat_byte_paths_tests {
    use super::*;

    #[test]
    fn flat_byte_paths_preserves_order_and_validates_duplicates() {
        let req = GitTreeProjectionRequest::new(
            vec![
                b"pkg_b/build.omg".to_vec(),
                b"pkg_a/build.omg".to_vec(),
                b"pkg_c/build.omg".to_vec(),
            ],
            b"pkg_a".to_vec(),
        );
        assert_eq!(req.declaration_paths.len(), 3);
        assert_eq!(req.declaration_paths.get(0), b"pkg_b/build.omg");
        assert_eq!(req.declaration_paths.get(1), b"pkg_a/build.omg");
        assert_eq!(req.declaration_paths.get(2), b"pkg_c/build.omg");
        let collected: Vec<&[u8]> = req.declaration_paths.iter().collect();
        assert_eq!(
            collected,
            vec![
                b"pkg_b/build.omg".as_slice(),
                b"pkg_a/build.omg".as_slice(),
                b"pkg_c/build.omg".as_slice(),
            ]
        );
        validate_request_paths(&req).unwrap();

        // Duplicate non-adjacent declaration path must be rejected.
        let dup_req = GitTreeProjectionRequest::new(
            vec![
                b"pkg_b/build.omg".to_vec(),
                b"pkg_a/build.omg".to_vec(),
                b"pkg_b/build.omg".to_vec(),
            ],
            Vec::new(),
        );
        assert!(validate_request_paths(&dup_req).is_err());
    }
}
