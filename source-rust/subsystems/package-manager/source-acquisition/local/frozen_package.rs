// Projects workspace members and constructs `CapturedLocalSource` values from
// already-frozen in-memory source trees for the `local` module.
use super::resolution_observations::CapturedLocalSource;
use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::capture::{CapturedSourceNode, CapturedSourceTree};
use crate::source_acquisition::limits::CANONICAL_DIRECTORY_MODE;
use crate::source_acquisition::tree::ResolvedLocalSource;
use crate::source_acquisition::tree::capture::{
    SourceTreePolicy, canonical_relative_path_bytes, canonical_relative_path_cow,
    excluded_from_capture,
};
use crate::source_acquisition::tree::filesystem::io_error;
use crate::source_acquisition::tree::identity::SourceIdentityHasher;
use std::path::Path;
use std::sync::Arc;

impl CapturedLocalSource {
    /// The member uses its ordinary package identity and local package metadata exclusions.
    /// All source bytes, executable bits and link targets come from this frozen tree.
    pub fn workspace_member(
        &self,
        member: &Path,
        selection: &crate::source_acquisition::selection::SourceCaptureRequest,
    ) -> Result<Self, SourceResolveError> {
        let root = self.canonical_live_root().join(member);
        let covers_member = selection
            .entries()
            .any(|(path, _)| std::str::from_utf8(path).is_ok_and(|path| member.starts_with(path)));
        if !covers_member || super::selection_identity(selection) != self.selection_identity {
            return Err(SourceResolveError::Io {
                path: root,
                message: "checking a workspace member requires its complete directory in the catalog's captured inventory".into(),
            });
        }
        if member.as_os_str().is_empty()
            || !self.tree.is_dir(member)
            || self
                .tree
                .canonicalize(member)
                .map_err(|error| io_error(&root, error))?
                != member
        {
            return Err(SourceResolveError::NotDirectory { path: root });
        }
        let mut observed = self.tree.observed_entries_under(member, |relative| {
            relative.components().next().is_some_and(|name| {
                !excluded_from_capture(
                    SourceTreePolicy::LocalPackage,
                    Path::new(""),
                    name.as_os_str(),
                )
            })
        });
        let mut already_sorted = true;
        for pair in observed.windows(2) {
            if canonical_relative_path_cow(&pair[0].0).as_ref()
                > canonical_relative_path_cow(&pair[1].0).as_ref()
            {
                already_sorted = false;
                break;
            }
        }
        let mut identity = SourceIdentityHasher::new(observed.len());
        let mut file_count = 0;
        let mut has_symlink = false;
        if already_sorted {
            for (path, node, _, _) in &observed {
                let relative_bytes = canonical_relative_path_cow(path);
                match node {
                    CapturedSourceNode::Directory => {
                        identity.add_directory(&relative_bytes, CANONICAL_DIRECTORY_MODE);
                    }
                    CapturedSourceNode::File { bytes, executable } => {
                        identity.add_file(&relative_bytes, *executable, bytes)?;
                        file_count += 1;
                    }
                    CapturedSourceNode::Symlink { target } => {
                        identity
                            .add_symlink(&relative_bytes, target.as_os_str().as_encoded_bytes());
                        file_count += 1;
                        has_symlink = true;
                    }
                }
            }
        } else {
            let mut indexed: Vec<(std::borrow::Cow<'_, [u8]>, usize)> = observed
                .iter()
                .enumerate()
                .map(|(slot, (path, _, _, _))| (canonical_relative_path_cow(path), slot))
                .collect();
            indexed.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            for (relative_bytes, slot) in &indexed {
                match &observed[*slot].1 {
                    CapturedSourceNode::Directory => {
                        identity.add_directory(relative_bytes, CANONICAL_DIRECTORY_MODE);
                    }
                    CapturedSourceNode::File { bytes, executable } => {
                        identity.add_file(relative_bytes, *executable, bytes)?;
                        file_count += 1;
                    }
                    CapturedSourceNode::Symlink { target } => {
                        identity.add_symlink(relative_bytes, target.as_os_str().as_encoded_bytes());
                        file_count += 1;
                        has_symlink = true;
                    }
                }
            }
            let order: Vec<usize> = indexed.into_iter().map(|(_, slot)| slot).collect();
            let mut slots: Vec<Option<_>> = observed.drain(..).map(Some).collect();
            let mut reordered = Vec::with_capacity(order.len());
            for slot in order {
                if let Some(item) = slots[slot].take() {
                    reordered.push(item);
                }
            }
            observed = reordered;
        }
        let (byte_count, tree_digest, content_identity) = identity.finish_with_digest();
        let tree =
            CapturedSourceTree::from_observed_entries_with_digest(observed, Some(tree_digest))
                .map_err(|error| io_error(&root, error))?;
        if has_symlink {
            for (path, node) in tree.entries() {
                if matches!(node, CapturedSourceNode::Symlink { .. }) {
                    tree.canonicalize(path)
                        .map_err(|error| io_error(&root.join(path), error))?;
                }
            }
        }
        Ok(Self {
            requested_root: root.clone(),
            normalized: ResolvedLocalSource {
                root,
                file_count,
                byte_count,
                content_identity,
            },
            tree: Arc::new(tree),
            selection_identity: super::entire_tree_selection_identity(),
        })
    }

    /// Acquire exactly the supplied nodes. The root is a logical source coordinate.
    pub fn from_frozen_entries(
        root: std::path::PathBuf,
        nodes: impl IntoIterator<Item = (std::path::PathBuf, CapturedSourceNode)>,
    ) -> Result<Self, SourceResolveError> {
        let mut entries: Vec<_> = nodes
            .into_iter()
            .map(|(path, node)| (canonical_relative_path_bytes(&path), path, node))
            .collect();
        if !entries.is_sorted_by(|left, right| left.0 <= right.0) {
            entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        }
        let mut identity = SourceIdentityHasher::new(entries.len());
        let mut file_count = 0;
        let mut has_symlink = false;
        for (path, _, node) in &entries {
            match node {
                CapturedSourceNode::Directory => {
                    identity.add_directory(path, CANONICAL_DIRECTORY_MODE)
                }
                CapturedSourceNode::File { bytes, executable } => {
                    identity.add_file(path, *executable, bytes)?;
                    file_count += 1;
                }
                CapturedSourceNode::Symlink { target } => {
                    identity.add_symlink(path, target.as_os_str().as_encoded_bytes());
                    file_count += 1;
                    has_symlink = true;
                }
            }
        }
        let (byte_count, tree_digest, content_identity) = identity.finish_with_digest();
        let observed = entries
            .into_iter()
            .map(|(_, path, node)| (path, node, None, None))
            .collect();
        let tree =
            CapturedSourceTree::from_observed_entries_with_digest(observed, Some(tree_digest))
                .map_err(|error| io_error(&root, error))?;
        // Re-canonicalize every symlink inside the projected tree so links
        // that were valid within a larger workspace catalog cannot escape the
        // narrower member root.
        if has_symlink {
            for (path, node) in tree.entries() {
                if matches!(node, CapturedSourceNode::Symlink { .. }) {
                    tree.canonicalize(path)
                        .map_err(|error| io_error(&root.join(path), error))?;
                }
            }
        }
        Ok(Self {
            requested_root: root.clone(),
            normalized: ResolvedLocalSource {
                root,
                file_count,
                byte_count,
                content_identity,
            },
            tree: Arc::new(tree),
            selection_identity: super::entire_tree_selection_identity(),
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::source_acquisition::LocalSourceLimits;
    use crate::source_acquisition::local::capture_local_source_input;
    use std::fs;
    use std::path::Path;

    #[cfg(unix)]
    #[test]
    fn a_link_between_members_cannot_escape_the_projected_package() {
        let root =
            crate::source_acquisition::test_support::temp_root("workspace-link-between-members");
        fs::create_dir_all(root.join("first")).unwrap();
        fs::create_dir_all(root.join("second")).unwrap();
        fs::write(root.join("second/source.omg"), "private sibling").unwrap();
        std::os::unix::fs::symlink("../second/source.omg", root.join("first/escaped.omg")).unwrap();
        let catalog = capture_local_source_input(&root, LocalSourceLimits::default()).unwrap();
        let result = catalog.workspace_member(
            Path::new("first"),
            &crate::source_acquisition::selection::SourceCaptureRequest::entire_tree(),
        );
        fs::remove_dir_all(&root).unwrap();
        assert!(
            result
                .unwrap_err()
                .to_string()
                .contains("escapes captured root")
        );
    }

    #[test]
    fn frozen_member_retains_ordinary_identity_and_its_original_bytes() {
        let root = crate::source_acquisition::test_support::temp_root("frozen-workspace-member");
        let member = root.join("nested/alpha");
        fs::create_dir_all(member.join("units")).unwrap();
        fs::write(member.join("units/x.omg"), "original bytes").unwrap();
        fs::write(member.join("omega.lock"), "local control").unwrap();
        fs::write(member.join("font.bin"), [0_u8, 127, 255]).unwrap();
        let catalog = capture_local_source_input(&root, LocalSourceLimits::default()).unwrap();
        // A frozen member names itself under the catalog's canonical root, so
        // the standalone capture must be requested at the canonical member too;
        // Windows `temp_root` is not canonical (no `\\?\` prefix).
        let standalone = capture_local_source_input(
            member.canonicalize().unwrap(),
            LocalSourceLimits::default(),
        )
        .unwrap();
        fs::remove_dir_all(&root).unwrap();
        let frozen = catalog
            .workspace_member(
                Path::new("nested/alpha"),
                &crate::source_acquisition::selection::SourceCaptureRequest::entire_tree(),
            )
            .unwrap();
        assert_eq!(frozen, standalone);
        assert!(frozen.tree().entries().any(|(path, node)| {
            path == Path::new("font.bin") && matches!(node, crate::source_acquisition::capture::CapturedSourceNode::File{bytes,..} if bytes.as_ref() == [0, 127, 255])
        }));
        assert_eq!(
            &*frozen
                .tree()
                .read_to_string(Path::new("units/x.omg"))
                .unwrap(),
            "original bytes"
        );
    }
}
