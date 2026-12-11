// In-memory catalog inventory capture (`GitWorkspaceSession::capture_inventory`)
// for root `Build` evaluation.
//
// Captures the complete authenticated repository inventory into an in-memory
// `CapturedLocalSource` under `GIT_TREE_GRAPH_ENTRY_LIMIT` and
// `SOURCE_BYTE_ABSOLUTE_LIMIT` (applying `SourceTreePolicy::LocalPackage`
// control/output exclusions after graph and blob authentication) without
// writing a disk snapshot or widening a selected member package's source
// budget. The retained `catalog-<namespace>/<commit>` directory serves only as
// a routing identity for the in-memory tree.

use super::GitWorkspaceSession;
use crate::source_acquisition::git::cache::identity::git_cache_identity;
use crate::source_acquisition::git::executable::selection::resolver_package_controlled_roots;
use crate::source_acquisition::git::objects::GitTreeEntryKind;
use crate::source_acquisition::git::objects::tree::git_path_from_bytes;
use crate::source_acquisition::git::resolution::acquisition::with_git_repository_from_retained_cache;
use crate::source_acquisition::git::resolution::selection::GitRevisionSelection;
use crate::source_acquisition::limits::{
    CANONICAL_DIRECTORY_MODE, DEFAULT_BUILD_OUTPUT_DIRECTORY, GIT_TREE_GRAPH_ENTRY_LIMIT,
    SOURCE_BYTE_ABSOLUTE_LIMIT, SOURCE_DEPTH_ABSOLUTE_LIMIT,
};
use crate::source_acquisition::local::resolution_observations::CapturedLocalSource;
use crate::source_acquisition::tree::ResolvedLocalSource;
use crate::source_acquisition::tree::identity::SourceIdentityHasher;
use crate::source_acquisition::{LocalSourceLimits, SourceResolveError, SourceResolver};
use std::sync::Arc;

impl GitWorkspaceSession {
    pub fn capture_inventory(
        &self,
        storage: &SourceResolver,
    ) -> Result<CapturedLocalSource, SourceResolveError> {
        storage.verify_path_identity()?;
        let lane = storage.git_sources();
        let controlled_roots = resolver_package_controlled_roots(&[lane.path()])?;
        let revision = self.recorded_revision()?;
        let catalog_limits = LocalSourceLimits {
            max_entries: GIT_TREE_GRAPH_ENTRY_LIMIT,
            max_bytes: SOURCE_BYTE_ABSOLUTE_LIMIT,
            max_depth: SOURCE_DEPTH_ABSOLUTE_LIMIT,
        };
        let namespace = git_cache_identity(
            self.request.locator_identity(),
            self.request.requested_revision(),
            self.request.execution_transport(),
        );
        let route = storage
            .workspace_members()
            .retain_child(&format!("catalog-{namespace}"))?
            .retain_child(&self.commit)?;
        let root = route.path().to_path_buf();
        let result = with_git_repository_from_retained_cache(
            storage.primary_git()?,
            &controlled_roots,
            &self.request,
            lane.path(),
            lane.directory(),
            catalog_limits,
            GitRevisionSelection::Exact(&revision),
            |executor, repository, _, _, _| {
                let mut entries =
                    self.inspection
                        .open_catalog_inventory(executor, repository, catalog_limits)?;
                entries.retain(|entry| !catalog_entry_excluded_bytes(&entry.relative_bytes));
                let mut identity = SourceIdentityHasher::new(entries.len());
                let mut file_count = 0;
                let mut has_symlink = false;
                let mut rows = Vec::with_capacity(entries.len());
                for entry in entries {
                    let node = match entry.kind {
                        GitTreeEntryKind::Tree => {
                            identity.add_directory(&entry.relative_bytes, CANONICAL_DIRECTORY_MODE);
                            crate::source_acquisition::capture::CapturedSourceNode::Directory
                        }
                        GitTreeEntryKind::File { executable, bytes } => {
                            let payload = bytes.as_slice();
                            identity.add_file(&entry.relative_bytes, executable, payload)?;
                            file_count += 1;
                            crate::source_acquisition::capture::CapturedSourceNode::File {
                                bytes: Arc::from(payload),
                                executable,
                            }
                        }
                        GitTreeEntryKind::Symlink { target_bytes } => {
                            let target = target_bytes.as_slice();
                            identity.add_symlink(&entry.relative_bytes, target);
                            file_count += 1;
                            has_symlink = true;
                            crate::source_acquisition::capture::CapturedSourceNode::Symlink {
                                target: git_path_from_bytes(target)?,
                            }
                        }
                        GitTreeEntryKind::Gitlink => {
                            unreachable!("authenticated source projection rejects gitlinks")
                        }
                    };
                    rows.push((entry.relative_path, node));
                }
                let tree = crate::source_acquisition::capture::CapturedSourceTree::new(rows)
                    .map_err(|error| {
                        crate::source_acquisition::tree::filesystem::io_error(&root, error)
                    })?;
                if has_symlink {
                    for (path, node) in tree.entries() {
                        if matches!(
                            node,
                            crate::source_acquisition::capture::CapturedSourceNode::Symlink { .. }
                        ) {
                            tree.canonicalize(path).map_err(|error| {
                                crate::source_acquisition::tree::filesystem::io_error(
                                    &root.join(path),
                                    error,
                                )
                            })?;
                        }
                    }
                }
                let (byte_count, content_identity) = identity.finish();
                Ok(CapturedLocalSource {
                    selection_identity: crate::source_acquisition::local::selection_identity(
                        &crate::source_acquisition::selection::SourceCaptureRequest::entire_tree(),
                    ),
                    requested_root: root.clone(),
                    normalized: ResolvedLocalSource {
                        root,
                        file_count,
                        byte_count,
                        content_identity,
                    },
                    tree: Arc::new(tree),
                })
            },
            |capture, _, _| Ok(capture),
        );
        route.verify_path_identity()?;
        storage.verify_path_identity()?;
        result
    }
}

fn catalog_entry_excluded_bytes(relative_bytes: &[u8]) -> bool {
    let mut segments = relative_bytes.split(|&byte| byte == b'/');
    let Some(first) = segments.next() else {
        return false;
    };
    if first == b".git"
        || first == DEFAULT_BUILD_OUTPUT_DIRECTORY.as_bytes()
        || first.eq_ignore_ascii_case(b"omega.lock")
    {
        return true;
    }
    segments.any(|segment| segment == b".git")
}
