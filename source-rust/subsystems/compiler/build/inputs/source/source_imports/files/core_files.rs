//! Direct file names in this project walk's immutable core mount. The index
//! contains no source coordinates, import bindings, scopes or Build results.

use build_consent::source_acquisition::capture::{
    CapturedSourceNode, CapturedSourceTree, SourceFileSystem,
};
use source_admission::SlabStr;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

pub(crate) type SharedCoreFiles = OnceLock<Arc<CoreFiles>>;

#[derive(Clone)]
pub(crate) struct CoreDirectImport {
    pub(crate) target: usize,
    pub(crate) ordinal: usize,
    pub(crate) span: source_text::Span,
    pub(crate) authored_path: Box<str>,
    pub(crate) alias: Box<str>,
    used_in_build: bool,
    used_in_product: bool,
    used_in_product_query: bool,
}

impl CoreDirectImport {
    pub(crate) fn active_for(
        &self,
        scope: source_provenance::DependencyScope,
        declaration_query: bool,
    ) -> bool {
        match scope {
            source_provenance::DependencyScope::Build => self.used_in_build,
            source_provenance::DependencyScope::Product if declaration_query => {
                self.used_in_product && self.used_in_product_query
            }
            source_provenance::DependencyScope::Product => self.used_in_product,
        }
    }
}

pub(crate) struct RetainedBuildPrelude {
    source_ptr: usize,
    pub(crate) units: Arc<[Arc<source_compiler::RetainedSourceParse>]>,
    pub(crate) imports: Arc<[(usize, Arc<[CoreDirectImport]>)]>,
}

pub(crate) struct CoreFiles {
    root: Box<Path>,
    tree: Arc<CapturedSourceTree>,
    files: Vec<CoreFile>,
    by_path: Vec<usize>, // Indices ordered by the exact OS spelling.
    build_prelude: OnceLock<Option<RetainedBuildPrelude>>,
}

struct CoreFile {
    name: Box<str>,
    path: Box<Path>,
    origin: source_admission::SourceOrigin,
    text: OnceLock<SlabStr>,
    parsed: OnceLock<(
        source_admission::SourceOrigin,
        Arc<source_compiler::RetainedSourceParse>,
    )>,
    verified_imports: OnceLock<Option<Arc<[CoreDirectImport]>>>,
}

impl CoreFiles {
    pub(crate) fn shared(
        index: &SharedCoreFiles,
        capture: &crate::CapturedLocalSource,
    ) -> Arc<Self> {
        Arc::clone(index.get_or_init(|| {
            Arc::new(Self::new_with_origin(
                capture.canonical_live_root(),
                capture.tree(),
                None,
            ))
        }))
    }

    pub(crate) fn shared_with_origin(
        index: &SharedCoreFiles,
        root: &Path,
        tree: &Arc<CapturedSourceTree>,
        origin: source_admission::SourceOrigin,
    ) -> Option<Arc<Self>> {
        let files = index.get_or_init(|| Arc::new(Self::new_with_origin(root, tree, Some(origin))));
        (files.root.as_os_str() == root.as_os_str() && Arc::ptr_eq(&files.tree, tree))
            .then(|| Arc::clone(files))
    }

    // Recheck the receiving filesystem after joins. A substituted tree or
    // even one nested mount requires normal routing through the full view.
    pub(crate) fn owns_mount(&self, filesystem: &SourceFileSystem) -> bool {
        matches!(filesystem.exclusive_captured_mount(&self.root), Ok(Some((root, tree)))
            if root.as_os_str() == self.root.as_os_str() && Arc::ptr_eq(&tree, &self.tree))
    }

    #[cfg(test)]
    fn new(root: &Path, tree: &Arc<CapturedSourceTree>) -> Self {
        Self::new_with_origin(root, tree, None)
    }

    fn new_with_origin(
        root: &Path,
        tree: &Arc<CapturedSourceTree>,
        fixed_origin: Option<source_admission::SourceOrigin>,
    ) -> Self {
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
                let origin = fixed_origin
                    .unwrap_or_else(|| super::super::frontier::core_source_origin(root, &path));
                files.push(CoreFile {
                    name: name.into_boxed_str(),
                    path: path.into_boxed_path(),
                    origin,
                    text: OnceLock::new(),
                    parsed: OnceLock::new(),
                    verified_imports: OnceLock::new(),
                });
            }
        }
        files.sort_unstable_by(|left, right| left.name.cmp(&right.name));
        let mut by_path: Vec<_> = (0..files.len()).collect();
        by_path.sort_unstable_by_key(|&index| files[index].path.as_os_str());
        Self {
            root: Box::from(root),
            tree: Arc::clone(tree),
            files,
            by_path,
            build_prelude: OnceLock::new(),
        }
    }

    pub(super) fn resolve(&self, root: &Path, name: &str) -> Option<PathBuf> {
        self.direct_path(root, name).map(Path::to_path_buf)
    }

    pub(crate) fn root(&self) -> &Path {
        &self.root
    }

    pub(crate) fn len(&self) -> usize {
        self.files.len()
    }

    pub(crate) fn file_path(&self, index: usize) -> &Path {
        &self.files[index].path
    }

    pub(crate) fn file_origin(&self, index: usize) -> source_admission::SourceOrigin {
        self.files[index].origin
    }

    fn direct_index_by_name(&self, name: &str) -> Option<usize> {
        self.files
            .binary_search_by(|file| file.name.as_ref().cmp(name))
            .ok()
    }

    pub(super) fn direct_path(&self, root: &Path, name: &str) -> Option<&Path> {
        if root.as_os_str() != self.root.as_os_str() {
            return None;
        }
        Some(&self.files[self.direct_index_by_name(name)?].path)
    }

    pub(crate) fn direct_index(&self, path: &Path) -> Option<usize> {
        let slot = self
            .by_path
            .binary_search_by(|&index| self.files[index].path.as_os_str().cmp(path.as_os_str()))
            .ok()?;
        Some(self.by_path[slot])
    }

    fn direct_file(&self, path: &Path) -> Option<&CoreFile> {
        Some(&self.files[self.direct_index(path)?])
    }

    pub(crate) fn is_direct_file(&self, path: &Path) -> bool {
        self.direct_index(path).is_some()
    }

    pub(crate) fn resolved_unit(
        &self,
        index: usize,
    ) -> Option<(
        &SlabStr,
        &Arc<source_compiler::RetainedSourceParse>,
        &[CoreDirectImport],
    )> {
        let file = self.files.get(index)?;
        let text = file.text.get()?;
        let (origin, parsed) = file.parsed.get()?;
        if *origin != file.origin {
            return None;
        }
        let verified = file.verified_imports.get()?.as_deref()?;
        Some((text, parsed, verified))
    }

    fn resolve_direct_imports(
        &self,
        imports: &[source_compiler::SourceImport],
    ) -> Option<Arc<[CoreDirectImport]>> {
        let mut resolved = Vec::with_capacity(imports.len());
        for import in imports {
            let used_in_build = import.used_in(source_provenance::DependencyScope::Build);
            let used_in_product = import.used_in(source_provenance::DependencyScope::Product);
            if !used_in_build && !used_in_product {
                continue;
            }
            let (relative, authored_path) = match import.target.root.as_deref() {
                None => (import.target.path.as_ref(), import.target.path.clone()),
                Some("omega") => {
                    if super::is_build_file(Some("omega"), &import.target.path)
                        || super::is_compiler_file(Some("omega"), &import.target.path)
                    {
                        return None;
                    }
                    let relative = super::core_relative_path(&import.target.path).ok()?;
                    (
                        relative,
                        format!("{{omega}}/{}", import.target.path).into_boxed_str(),
                    )
                }
                Some(_) => return None,
            };
            let target = self.direct_index_by_name(relative)?;
            resolved.push(CoreDirectImport {
                target,
                ordinal: import.ordinal,
                span: import.span,
                authored_path,
                alias: import.target.alias.clone(),
                used_in_build,
                used_in_product,
                used_in_product_query: import
                    .used_in_declaration_query(source_provenance::DependencyScope::Product),
            });
        }
        Some(Arc::from(resolved))
    }

    fn resolve_build_prelude_imports(
        &self,
        imports: &[source_compiler::SourceImport],
    ) -> Option<Arc<[CoreDirectImport]>> {
        let mut resolved = Vec::with_capacity(imports.len());
        for import in imports {
            if !import.used_in(source_provenance::DependencyScope::Build) {
                continue;
            }
            if import.target.root.as_deref() != Some("omega")
                || super::is_build_file(Some("omega"), &import.target.path)
                || super::is_compiler_file(Some("omega"), &import.target.path)
            {
                return None;
            }
            let relative = super::core_relative_path(&import.target.path).ok()?;
            let target = self.direct_index_by_name(relative)?;
            resolved.push(CoreDirectImport {
                target,
                ordinal: import.ordinal,
                span: import.span,
                authored_path: format!("{{omega}}/{}", import.target.path).into_boxed_str(),
                alias: import.target.alias.clone(),
                used_in_build: true,
                used_in_product: false,
                used_in_product_query: false,
            });
        }
        Some(Arc::from(resolved))
    }

    pub(crate) fn retain_verified_imports(&self, source: &source_compiler::ParsedSourceSummary) {
        let Some(index) = self.direct_index(&source.path) else {
            return;
        };
        let file = &self.files[index];
        if file.verified_imports.get().is_some() {
            return;
        }
        if source.origin != Some(file.origin)
            || !file
                .text
                .get()
                .is_some_and(|text| SlabStr::ptr_eq(text, &source.source))
        {
            return;
        }
        let resolved = self.resolve_direct_imports(&source.imports);
        let _ = file.verified_imports.set(resolved);
    }

    pub(crate) fn build_prelude(
        &self,
        prelude: &'static crate::build_declarations::SharedBuildPrelude,
    ) -> Option<&RetainedBuildPrelude> {
        let retained = self.build_prelude.get()?.as_ref()?;
        (retained.source_ptr == std::ptr::from_ref(prelude) as usize
            && retained.units.len() == 1 + prelude.modules.len())
        .then_some(retained)
    }

    pub(crate) fn retain_build_prelude(
        &self,
        prelude: &'static crate::build_declarations::SharedBuildPrelude,
        summaries: &[source_compiler::ParsedSourceSummary],
        units: &[Option<Arc<source_compiler::RetainedSourceParse>>],
    ) {
        if self.build_prelude.get().is_some() {
            return;
        }
        let expected_count = 1 + prelude.modules.len();
        if summaries.len() != expected_count || units.len() != expected_count {
            return;
        }
        let mut retained_units = Vec::with_capacity(expected_count);
        let mut retained_imports = Vec::new();
        for (position, (summary, unit)) in summaries.iter().zip(units).enumerate() {
            let expected_source = if position == 0 {
                &prelude.declarations
            } else {
                &prelude.modules[position - 1].1
            };
            let Some(arc) = unit else {
                let _ = self.build_prelude.set(None);
                return;
            };
            if !SlabStr::ptr_eq(&summary.source, expected_source) {
                let _ = self.build_prelude.set(None);
                return;
            }
            let Some(direct_imports) = self.resolve_build_prelude_imports(&summary.imports) else {
                let _ = self.build_prelude.set(None);
                return;
            };
            if !direct_imports.is_empty() {
                retained_imports.push((position, direct_imports));
            }
            retained_units.push(Arc::clone(arc));
        }
        let _ = self.build_prelude.set(Some(RetainedBuildPrelude {
            source_ptr: std::ptr::from_ref(prelude) as usize,
            units: Arc::from(retained_units),
            imports: Arc::from(retained_imports),
        }));
    }

    // The catalogue assigns coordinates and scope at adoption. Only the parser's
    // origin and the exact mounted text participate in reuse at this path.
    pub(crate) fn parsed(
        &self,
        source: &source_admission::LoadedSource,
    ) -> Option<Arc<source_compiler::RetainedSourceParse>> {
        let file = self.direct_file(&source.path)?;
        let (origin, unit) = file.parsed.get()?;
        (source.origin == Some(*origin) && SlabStr::ptr_eq(&source.source, file.text.get()?))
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
                .is_some_and(|text| SlabStr::ptr_eq(text, &source.source))
        {
            file.parsed.get_or_init(|| (origin, Arc::clone(unit)));
        }
    }

    // The first read still goes through the mounted filesystem. Only successful
    // reads of direct files in this immutable, exclusive mount can be shared.
    pub(crate) fn read_direct(
        &self,
        path: &Path,
        filesystem: &SourceFileSystem,
    ) -> Option<std::io::Result<SlabStr>> {
        let file = self.direct_file(path)?;
        if let Some(text) = file.text.get() {
            return Some(Ok(text.clone()));
        }
        match filesystem.read_to_string(path) {
            Ok(text) => Some(Ok(file.text.get_or_init(|| text).clone())),
            Err(error) => Some(Err(error)),
        }
    }

    #[cfg(test)]
    pub(crate) fn read(
        &self,
        path: &Path,
        filesystem: &SourceFileSystem,
    ) -> std::io::Result<SlabStr> {
        match self.read_direct(path, filesystem) {
            Some(result) => result,
            None => filesystem.read_to_string(path),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_admission::SlabBytes;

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
                        bytes: SlabBytes::from(&b"machine helper() {}"[..]),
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
        assert!(SlabStr::ptr_eq(
            &text,
            &files.read(&direct, &filesystem).unwrap()
        ));
        assert_eq!(
            files.read(&root.join("alias.omg"), &filesystem).unwrap(),
            text
        );
        let mut source = source_admission::LoadedSource {
            path: direct.into_boxed_path(),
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
        source.source = SlabStr::from("machine change() {}");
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

    #[test]
    fn verified_core_imports_accept_direct_files_and_refuse_symlinks_or_build_files() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .canonicalize()
            .unwrap()
            .join("core-verified-imports");
        let direct_body = "use library/target.omg as peer;
public machine entry() { |peer|::ping(); }
";
        let symlink_body = "use alias.omg as link;
public machine entry() { |link|::ping(); }
";
        let build_body = "use {omega}/build/api.omg as api;
public machine entry() { |api|::ping(); }
";
        let target_body = "public machine ping() {}
";
        let tree = Arc::new(
            CapturedSourceTree::new([
                (PathBuf::from("library"), CapturedSourceNode::Directory),
                (
                    PathBuf::from("library/direct.omg"),
                    CapturedSourceNode::File {
                        bytes: SlabBytes::from(direct_body.as_bytes()),
                        executable: false,
                    },
                ),
                (
                    PathBuf::from("library/via_symlink.omg"),
                    CapturedSourceNode::File {
                        bytes: SlabBytes::from(symlink_body.as_bytes()),
                        executable: false,
                    },
                ),
                (
                    PathBuf::from("library/via_build.omg"),
                    CapturedSourceNode::File {
                        bytes: SlabBytes::from(build_body.as_bytes()),
                        executable: false,
                    },
                ),
                (
                    PathBuf::from("library/target.omg"),
                    CapturedSourceNode::File {
                        bytes: SlabBytes::from(target_body.as_bytes()),
                        executable: false,
                    },
                ),
                (
                    PathBuf::from("alias.omg"),
                    CapturedSourceNode::Symlink {
                        target: PathBuf::from("library/target.omg"),
                    },
                ),
            ])
            .unwrap(),
        );
        let files = CoreFiles::new(&root, &tree);
        let mut filesystem = SourceFileSystem::new();
        filesystem.add_capture(root.clone(), tree).unwrap();
        let mut catalogue = source_compiler::CompilationSources::default();
        let mut syntax = source_compiler::SourceSyntax::default();
        for (id, name) in [
            (0, "library/direct.omg"),
            (1, "library/via_symlink.omg"),
            (2, "library/via_build.omg"),
            (3, "library/target.omg"),
        ] {
            let path = files.resolve(&root, name).unwrap();
            let text = files.read(&path, &filesystem).unwrap();
            let loaded = source_admission::LoadedSource {
                path: path.into_boxed_path(),
                source: text,
                scope: source_provenance::DependencyScope::Build,
                source_id: source_text::SourceId(id),
                origin: Some(source_admission::SourceOrigin::Toolchain),
            };
            let unit = catalogue
                .toolchain_parsed_units(
                    std::slice::from_ref(&loaded),
                    &mut source_compiler::CompileTimings::default(),
                )
                .unwrap()
                .pop()
                .unwrap()
                .unwrap();
            files.retain_parse(&loaded, &unit);
            let batch = source_compiler::SourceInput([loaded].into_iter().collect())
                .append_reusing_arcs(
                    &mut syntax,
                    &mut source_compiler::CompileTimings::default(),
                    vec![Some(unit)],
                )
                .unwrap();
            for summary in batch.sources.span_or_empty(batch.batch) {
                files.retain_verified_imports(summary);
            }
        }
        let direct_index = files
            .direct_index(&files.resolve(&root, "library/direct.omg").unwrap())
            .unwrap();
        let target_index = files
            .direct_index(&files.resolve(&root, "library/target.omg").unwrap())
            .unwrap();
        let (_, _, direct_imports) = files
            .resolved_unit(direct_index)
            .expect("direct core import verified");
        assert_eq!(direct_imports.len(), 1);
        assert_eq!(direct_imports[0].target, target_index);
        assert!(direct_imports[0].active_for(source_provenance::DependencyScope::Build, false));
        assert!(direct_imports[0].active_for(source_provenance::DependencyScope::Product, false));

        let symlink_index = files
            .direct_index(&files.resolve(&root, "library/via_symlink.omg").unwrap())
            .unwrap();
        assert!(files.resolved_unit(symlink_index).is_none());
        let build_index = files
            .direct_index(&files.resolve(&root, "library/via_build.omg").unwrap())
            .unwrap();
        assert!(files.resolved_unit(build_index).is_none());
    }
}
