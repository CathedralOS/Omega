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
    files: Vec<CoreFile>,
    by_path: Vec<usize>, // Indices ordered by the exact OS spelling.
}

struct CoreFile {
    name: String,
    path: PathBuf,
    text: OnceLock<Arc<str>>,
    parsed: OnceLock<(
        source_admission::SourceOrigin,
        Arc<source_compiler::RetainedSourceParse>,
    )>,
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
                files.push(CoreFile {
                    name,
                    path,
                    text: OnceLock::new(),
                    parsed: OnceLock::new(),
                });
            }
        }
        files.sort_unstable_by(|left, right| left.name.cmp(&right.name));
        let mut by_path: Vec<_> = (0..files.len()).collect();
        by_path.sort_unstable_by_key(|&index| files[index].path.as_os_str());
        Self {
            root: root.into(),
            tree: Arc::clone(tree),
            files,
            by_path,
        }
    }

    pub(super) fn resolve(&self, root: &Path, name: &str) -> Option<PathBuf> {
        self.direct_path(root, name).map(Path::to_path_buf)
    }

    pub(super) fn direct_path(&self, root: &Path, name: &str) -> Option<&Path> {
        if root.as_os_str() != self.root.as_os_str() {
            return None;
        }
        let index = self
            .files
            .binary_search_by(|file| file.name.as_str().cmp(name))
            .ok()?;
        Some(&self.files[index].path)
    }

    fn direct_file(&self, path: &Path) -> Option<&CoreFile> {
        let slot = self
            .by_path
            .binary_search_by(|&index| self.files[index].path.as_os_str().cmp(path.as_os_str()))
            .ok()?;
        Some(&self.files[self.by_path[slot]])
    }

    pub(crate) fn is_direct_file(&self, path: &Path) -> bool {
        self.direct_file(path).is_some()
    }

    // The catalogue assigns coordinates and scope at adoption. Only the parser's
    // origin and the exact mounted text participate in reuse at this path.
    pub(crate) fn parsed(
        &self,
        source: &source_admission::LoadedSource,
    ) -> Option<Arc<source_compiler::RetainedSourceParse>> {
        let file = self.direct_file(&source.path)?;
        let (origin, unit) = file.parsed.get()?;
        (source.origin == Some(*origin) && Arc::ptr_eq(&source.source, file.text.get()?))
            .then(|| Arc::clone(unit))
    }

    pub(crate) fn retain_parse(
        &self,
        source: &source_admission::LoadedSource,
        unit: &Arc<source_compiler::RetainedSourceParse>,
    ) {
        if let Some(origin) = source.origin
            && origin.is_toolchain()
            && let Some(file) = self.direct_file(&source.path)
            && file
                .text
                .get()
                .is_some_and(|text| Arc::ptr_eq(text, &source.source))
        {
            file.parsed.get_or_init(|| (origin, Arc::clone(unit)));
        }
    }

    // The first read still goes through the mounted filesystem. Only successful
    // reads of direct files in this immutable, exclusive mount can be shared.
    pub(crate) fn read(
        &self,
        path: &Path,
        filesystem: &SourceFileSystem,
    ) -> std::io::Result<Arc<str>> {
        let Some(file) = self.direct_file(path) else {
            return filesystem.read_to_string(path);
        };
        if let Some(text) = file.text.get() {
            return Ok(Arc::clone(text));
        }
        let text = filesystem.read_to_string(path)?;
        Ok(Arc::clone(file.text.get_or_init(|| text)))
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
        let text = files.read(&direct, &filesystem).unwrap();
        assert_eq!(text, filesystem.read_to_string(&ordinary).unwrap());
        assert!(Arc::ptr_eq(
            &text,
            &files.read(&direct, &filesystem).unwrap()
        ));
        assert_eq!(
            files.read(&root.join("alias.omg"), &filesystem).unwrap(),
            text
        );
        let mut source = source_admission::LoadedSource {
            path: direct,
            source: text,
            scope: source_provenance::DependencyScope::Build,
            source_id: source_text::SourceId(5),
            origin: Some(source_admission::SourceOrigin::Toolchain),
        };
        let mut catalogue = source_compiler::CompilationSources::default();
        let parsed = catalogue
            .toolchain_parsed_units(
                std::slice::from_ref(&source),
                &mut source_compiler::CompileTimings::default(),
            )
            .unwrap()
            .pop()
            .unwrap()
            .unwrap();
        files.retain_parse(&source, &parsed);
        source.scope = source_provenance::DependencyScope::Product;
        source.source_id = source_text::SourceId(9);
        assert!(Arc::ptr_eq(&parsed, &files.parsed(&source).unwrap()));
        source.origin = Some(source_admission::SourceOrigin::User);
        assert!(files.parsed(&source).is_none());
        source.origin = Some(source_admission::SourceOrigin::Toolchain);
        source.source = Arc::from("machine change() {}");
        assert!(files.parsed(&source).is_none());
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
