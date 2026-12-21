//! Direct file names in this project walk's immutable core mount. The index
//! contains no source coordinates, import bindings, scopes or Build results.

use build_consent::source_acquisition::capture::{
    CapturedSourceNode, CapturedSourceTree, SourceFileSystem,
};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

pub(crate) type SharedCoreFiles = OnceLock<Arc<CoreFiles>>;

pub(crate) struct CoreFiles {
    root: PathBuf,
    tree: Arc<CapturedSourceTree>,
    files: Vec<(String, PathBuf)>, // Exact logical spelling and canonical mounted path.
    by_path: Vec<usize>,           // Indices ordered by the exact OS spelling.
}

impl CoreFiles {
    pub(crate) fn shared(
        index: &SharedCoreFiles,
        capture: &crate::CapturedLocalSource,
    ) -> Arc<Self> {
        Arc::clone(
            index
                .get_or_init(|| Arc::new(Self::new(capture.canonical_live_root(), capture.tree()))),
        )
    }

    // Recheck the receiving filesystem after joins. A substituted tree or
    // even one nested mount requires normal routing through the full view.
    pub(crate) fn owns_mount(&self, filesystem: &SourceFileSystem) -> bool {
        matches!(filesystem.exclusive_captured_mount(&self.root), Ok(Some((root, tree)))
            if root.as_os_str() == self.root.as_os_str() && Arc::ptr_eq(&tree, &self.tree))
    }

    fn new(root: &Path, tree: &Arc<CapturedSourceTree>) -> Self {
        // CapturedSourceTree requires every direct entry's parents to be
        // explicit directories. Links and alternate spellings still go
        // through captured_file, including all its escape checks.
        let mut files = Vec::new();
        for (relative, node) in tree.entries() {
            if !matches!(node, CapturedSourceNode::File { .. })
                || relative
                    .extension()
                    .is_none_or(|extension| extension != "omg")
            {
                continue;
            }
            let Some(name) = relative.to_str() else {
                continue;
            };
            let name = name.replace(std::path::MAIN_SEPARATOR, "/");
            let path = root.join(&name);
            if path.strip_prefix(root).ok() == Some(relative) {
                files.push((name, path));
            }
        }
        files.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        let mut by_path: Vec<_> = (0..files.len()).collect();
        by_path.sort_unstable_by_key(|&index| files[index].1.as_os_str());
        Self {
            root: root.into(),
            tree: Arc::clone(tree),
            files,
            by_path,
        }
    }

    pub(super) fn resolve(&self, root: &Path, name: &str) -> Option<PathBuf> {
        if root.as_os_str() != self.root.as_os_str() {
            return None;
        }
        let index = self
            .files
            .binary_search_by(|(key, _)| key.as_str().cmp(name))
            .ok()?;
        Some(self.files[index].1.clone())
    }

    pub(crate) fn is_direct_file(&self, path: &Path) -> bool {
        self.by_path
            .binary_search_by(|&index| self.files[index].1.as_os_str().cmp(path.as_os_str()))
            .is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_core_paths_agree_with_captured_resolution_only_on_the_original_mount() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .canonicalize()
            .unwrap()
            .join("core");
        let tree = Arc::new(
            CapturedSourceTree::new([
                (PathBuf::from("library"), CapturedSourceNode::Directory),
                (
                    PathBuf::from("library/direct.omg"),
                    CapturedSourceNode::File {
                        bytes: Arc::from(&b"machine helper() {}"[..]),
                        executable: false,
                    },
                ),
                (
                    PathBuf::from("alias.omg"),
                    CapturedSourceNode::Symlink {
                        target: PathBuf::from("library/direct.omg"),
                    },
                ),
            ])
            .unwrap(),
        );
        let files = CoreFiles::new(&root, &tree);
        let mut filesystem = SourceFileSystem::new();
        filesystem.add_capture(root.clone(), tree.clone()).unwrap();
        assert!(files.owns_mount(&filesystem));
        let name = "library/direct.omg";
        let direct = files.resolve(&root, name).unwrap();
        let ordinary = super::super::captured_file(&root, Path::new(name), &filesystem)
            .unwrap()
            .unwrap();
        assert_eq!(direct.as_os_str(), ordinary.as_os_str());
        assert!(files.is_direct_file(&direct));
        assert!(!files.is_direct_file(&root.join("alias.omg")));
        for alias in [
            "alias.omg",
            "unknown.omg",
            "library/../alias.omg",
            "library//direct.omg",
        ] {
            assert!(files.resolve(&root, alias).is_none());
        }
        assert!(files.resolve(&root.join("other"), name).is_none());
        let mut alternative = SourceFileSystem::new();
        alternative
            .add_capture(root.clone(), Arc::new(CapturedSourceTree::default()))
            .unwrap();
        assert!(!files.owns_mount(&alternative));
        filesystem.add_capture(root.join("library"), tree).unwrap();
        assert!(!files.owns_mount(&filesystem));
    }
}
