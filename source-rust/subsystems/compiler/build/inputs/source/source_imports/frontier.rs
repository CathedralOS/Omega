// Frontier storage (`SourceStorage`, `InstalledSourceRoots`, `SourceRoots`) and
// `SourceCatalogue` cohort selection for `source_imports`: assigns exact package
// and toolchain ownership to every captured file before the parser stamps
// `SourceSpan` coordinates, and transitions unbound Build captures to sealed
// Product owners or fresh consumer cohorts.

use super::LogicalSourceDiscovery as _;
use arena::Arena;
use diagnostics::Diagnostic;
use semantic_vocabulary::PackageKeyIdentity;
use source_admission::SourceOrigin;
use source_compiler::ParsedSourceBatch;
use source_compiler::SourceSyntax;
use source_compiler::representations::source_inputs::SourceMap;
use std::path::{Path, PathBuf};

// Byte-level prefix checks below avoid `Path::components()` iteration when both
// paths are already clean absolute POSIX paths (no `.`, `..`, trailing `/`, or `\`).
#[cfg(unix)]
#[inline]
fn is_clean_posix_path(bytes: &[u8]) -> bool {
    if bytes.first() != Some(&b'/') {
        return false;
    }
    if bytes.len() == 1 {
        return true;
    }
    if bytes[bytes.len() - 1] == b'/' {
        return false;
    }
    let mut seg_start = 1usize;
    let mut i = 1usize;
    while i <= bytes.len() {
        let is_end = i == bytes.len() || bytes[i] == b'/';
        if is_end {
            let seg_len = i - seg_start;
            if seg_len == 0
                || (seg_len == 1 && bytes[seg_start] == b'.')
                || (seg_len == 2 && bytes[seg_start] == b'.' && bytes[seg_start + 1] == b'.')
            {
                return false;
            }
            seg_start = i + 1;
        } else if bytes[i] == b'\\' {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(unix))]
#[inline]
fn is_clean_posix_path(_bytes: &[u8]) -> bool {
    false
}

#[inline]
fn clean_posix_starts_with(path: &[u8], root: &[u8]) -> bool {
    path.starts_with(root)
        && (path.len() == root.len() || root.len() == 1 || path[root.len()] == b'/')
}

#[derive(Clone, Default, record_storage::Record)]
pub(crate) struct SourceStorage {
    // A successor can execute under its predecessor's completed Product owner.
    pub(crate) build_owner: Option<PackageKeyIdentity>,
    pub(crate) entry: Option<crate::source::entry::NamedSource>,
    pub filesystem: build_consent::source_acquisition::capture::SourceFileSystem, // Captured virtual source filesystem.
    pub source_roots: Arena<SourceRoots>, // Per-source parsed root `ItemHandle` lists.
    pub sources: SourceMap,               // Active `SourceMap` selection cohort.
    pub syntax_trees: SourceSyntax,       // Parsed syntax forest for the active cohort.
    pub resolved_imports: Vec<super::ResolvedSourceImport>, // Discovered imports resolved to paths.
    pub(super) default_package_root: PathBuf, // Root directory of the primary package or standalone project.
    default_package_identity: Option<PackageKeyIdentity>, // Bound `PackageKeyIdentity` (`None` while an anonymous Build is unbound).
    anonymous_capture:
        Option<std::sync::Arc<build_consent::source_acquisition::capture::CapturedSourceTree>>, // Original root capture retained through named and completed source joins.
    pub(crate) unbound_acquisition: Option<crate::CapturedLocalSource>,
    core_capture: Option<crate::CapturedLocalSource>, // Exact core input shared by Build imports, Product typing and owner derivation.
    // Derived solely from the admitted immutable capture. Decoding a source
    // always starts with a fresh slot, never an identity supplied by the record.
    #[record(skip)]
    core_identity: crate::source_assembly::CoreSnapshotIdentity,
    #[record(skip)]
    build_library_capture: crate::source_assembly::SharedInstalledCapture,
    #[record(skip)]
    logical_inventories: crate::source_assembly::SharedLogicalInventories,
    pub(crate) package_roots: Vec<RegisteredPackageRoot>, // Dense registered source-owner rows; inventories belong to their exact capture.
    core_root: Option<PathBuf>, // Installed core package used by both standalone and package builds.
    pub installed_roots: InstalledSourceRoots, // Installed import-only sources, disjoint from authored packages.
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub(crate) struct RegisteredPackageRoot {
    pub(crate) root: PathBuf, // Canonical captured root directory for this package owner.
    local_lineage: Option<build_consent::source_acquisition::ExternalLocalLineage>, // Host lineage used to detect nested local packages across mount spellings.
    pub(crate) identity: Option<PackageKeyIdentity>, // `None` until an anonymous capture is sealed or joined with a named owner.
    pub(crate) build_files: Vec<PathBuf>, // Flat sorted unique list of files selected for Build execution; excluded from implicit Product discovery.
    pub(crate) logical_inventory: Option<super::logical::LogicalSourceInventory>, // Cached per-capture operator-family inventory and retained parses.
}

impl RegisteredPackageRoot {
    pub(crate) fn contains_build_file(&self, path: &Path) -> bool {
        lookup_sorted_by(&self.build_files, |existing| existing.as_path().cmp(path)).is_some()
    }

    pub(crate) fn extend_build_files(&mut self, files: impl IntoIterator<Item = PathBuf>) {
        let prev_len = self.build_files.len();
        self.build_files.extend(files);
        if self.build_files.len() > prev_len
            && !self.build_files.windows(2).all(|pair| pair[0] < pair[1])
        {
            self.build_files.sort_unstable();
            self.build_files.dedup();
        }
    }

    pub(super) fn for_root<'a>(roots: &'a mut Vec<Self>, root: &Path) -> &'a mut Self {
        let position = roots
            .iter()
            .position(|owner| owner.root == root)
            .unwrap_or_else(|| {
                roots.push(Self {
                    root: root.to_path_buf(),
                    local_lineage: None,
                    identity: None,
                    build_files: Vec::new(),
                    logical_inventory: None,
                });
                roots.len() - 1
            });
        &mut roots[position]
    }
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

fn search_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match slice[1..last_index].binary_search_by(compare) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

impl SourceStorage {
    pub(crate) fn seal_product_owner(&mut self) -> Result<bool, Vec<Diagnostic>> {
        let Some(capture) = self.retain_anonymous_owner(&[])? else {
            return Ok(false);
        };
        let local = capture.sources().selected_files().any(|file| {
            file.origin == SourceOrigin::User && file.package_root == self.default_package_root
        });
        let owner = local.then(|| capture.completed_owner([])).transpose()?;
        self.sources = std::sync::Arc::unwrap_or_clone(capture.sources);
        if let Some(owner) = owner {
            self.bind_product_owner(owner)?;
        }
        Ok(owner.is_some())
    }

    pub(crate) fn bind_returned_product(
        &mut self,
        source: &crate::CompletedAnonymousSource,
    ) -> Result<(), Vec<Diagnostic>> {
        source.require_capture(self.unbound_acquisition.as_ref())?;
        self.bind_product_owner(source.owner)
    }

    fn bind_product_owner(&mut self, owner: PackageKeyIdentity) -> Result<(), Vec<Diagnostic>> {
        self.sources
            .bind_anonymous_owner(&self.default_package_root, owner)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        self.default_package_identity = Some(owner);
        for root in &mut self.package_roots {
            if root.root == self.default_package_root && root.identity.is_none() {
                root.identity = Some(owner);
            }
        }
        Ok(())
    }

    // Package sources and core have separate suppliers. Mount the captured
    // core before typing, and reject parsed bytes from any other snapshot.
    pub(crate) fn admit_toolchain_capture(
        &mut self,
        capture: &crate::CapturedLocalSource,
    ) -> Result<(), Vec<Diagnostic>> {
        let root = super::bundled_core_root()?;
        if capture.canonical_live_root() != root {
            return Err(vec![
                Diagnostic::error("internal compiler error: toolchain source does not match the core library root")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]);
        }
        if self
            .core_capture
            .as_ref()
            .is_some_and(|original| original != capture)
        {
            return Err(vec![
                Diagnostic::error("toolchain capture differs from the receiving captured core")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]);
        }
        for file in self
            .sources
            .selected_files()
            .filter(|file| file.path.starts_with(&root))
        {
            let relative = file.path.strip_prefix(&root).map_err(|_| {
                vec![
                    Diagnostic::error("internal compiler error: core library source path escaped its root directory")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
            if file.origin != core_source_origin(&root, &file.path)
                || file.package_identity.is_some()
                || capture.tree().file_bytes(relative).ok() != Some(file.source.as_bytes())
            {
                return Err(vec![
                    Diagnostic::error(
                        "internal compiler error: parsed core source differs from the toolchain source",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]);
            }
        }
        let mut supplier_filesystem =
            build_consent::source_acquisition::capture::SourceFileSystem::new();
        supplier_filesystem
            .add_capture(root.clone(), capture.tree().clone())
            .map_err(|error| {
                vec![
                    Diagnostic::error(format!("cannot retain toolchain source capture: {error}"))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        self.filesystem
            .join_captures(&supplier_filesystem)
            .map_err(|error| {
                vec![
                    Diagnostic::error(format!(
                        "toolchain capture conflicts with the receiving source capture: {error}"
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        self.core_capture = Some(capture.clone());
        Ok(())
    }

    pub(crate) fn root_sources(&self) -> Vec<source_text::SourceId> {
        self.sources
            .selected_files()
            .filter(|file| {
                let owner = if file.dependency_scope == source_provenance::DependencyScope::Build {
                    self.build_owner.or(self.default_package_identity)
                } else {
                    self.default_package_identity
                };
                file.package_root == self.default_package_root && file.package_identity == owner
            })
            .map(|file| file.source_id)
            .collect()
    }

    pub(super) fn default_package_identity(&self) -> Option<PackageKeyIdentity> {
        self.default_package_identity
    }

    pub(crate) fn default_package_root(&self) -> &Path {
        &self.default_package_root
    }

    fn nested_package_roots(
        &self,
        root: &Path,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Vec<PathBuf> {
        let root_bytes = root.as_os_str().as_encoded_bytes();
        let root_clean = is_clean_posix_path(root_bytes);
        let parent = self
            .package_roots
            .iter()
            .find(|owner| {
                let owner_bytes = owner.root.as_os_str().as_encoded_bytes();
                if root_clean && is_clean_posix_path(owner_bytes) {
                    owner_bytes == root_bytes
                } else {
                    owner.root == root
                }
            })
            .and_then(|owner| owner.local_lineage.as_ref());
        let mut nested: Vec<PathBuf> = self
            .package_roots
            .iter()
            .filter_map(|owner| {
                let owner_bytes = owner.root.as_os_str().as_encoded_bytes();
                let owner_clean = root_clean && is_clean_posix_path(owner_bytes);
                if owner_clean {
                    if owner_bytes == root_bytes {
                        return None;
                    }
                    if clean_posix_starts_with(owner_bytes, root_bytes) {
                        return Some(owner.root.clone());
                    }
                } else {
                    if owner.root == root {
                        return None;
                    }
                    if owner.root.starts_with(root) {
                        return Some(owner.root.clone());
                    }
                }
                let (parent, child) = (parent?, owner.local_lineage.as_ref()?);
                if parent.source_context() != child.source_context() {
                    return None;
                }
                let relative = child
                    .canonical_absolute_path()
                    .strip_prefix(parent.canonical_absolute_path())
                    .ok()?;
                (!relative.as_os_str().is_empty()).then(|| root.join(relative))
            })
            .collect();
        if let Ok(paths) = self.filesystem.captured_files(root) {
            for path in paths {
                if path
                    .file_name()
                    .is_some_and(|name| name == crate::build_declarations::BUILD_FILE_NAME)
                    && let Some(package_dir) = path.parent()
                    && package_dir != root
                    && !nested.iter().any(|existing| existing == package_dir)
                    && self.is_build_entry(&path, catalogue)
                {
                    nested.push(package_dir.to_path_buf());
                }
            }
        }
        nested
    }

    fn is_build_entry(
        &self,
        path: &Path,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> bool {
        let Ok(source) = self.filesystem.read_to_string(path) else {
            return false;
        };
        let unit = source_admission::LoadedSource {
            path: path.to_path_buf(),
            source,
            scope: source_provenance::DependencyScope::Build,
            ..Default::default()
        };
        catalogue
            .parsed_units(
                &[unit],
                &mut artifacts::compile_timings::CompileTimings::default(),
            )
            .is_ok_and(|units| units[0].free_machines("build").next().is_some())
    }

    fn is_sibling_root_build_entry(
        &self,
        root: &Path,
        path: &Path,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> bool {
        path.parent() == Some(root)
            && path
                .file_name()
                .is_some_and(|name| name == crate::build_declarations::BUILD_FILE_NAME)
            && self.is_build_entry(path, catalogue)
    }

    /// A named Product checks every declaration owned by its subject, including
    /// modules that no entry imports. Units already checked under Build authority
    /// and an unselected sibling root `build.omg` Build entry enter Product scope
    /// only through its normal entry and import requests.
    pub(crate) fn product_subject_sources(
        &self,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        let root = &self.default_package_root;
        let nested_packages = self.nested_package_roots(root, catalogue);
        let mut build_units: Vec<&Path> = self
            .sources
            .selected_files()
            .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
            .map(|file| file.path.as_path())
            .chain(
                self.package_roots
                    .iter()
                    .filter(|owner| owner.root == *root)
                    .flat_map(|owner| owner.build_files.iter().map(PathBuf::as_path)),
            )
            .collect();
        if build_units.len() > 1 {
            if !build_units.is_sorted() {
                build_units.sort_unstable();
            }
            build_units.dedup();
        }
        let mut paths = self.filesystem.captured_files(root).map_err(|reason| {
            vec![
                Diagnostic::error(format!(
                    "cannot enumerate Product subject {}: {reason}",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })?;
        paths.retain(|path| {
            path.extension().is_some_and(|extension| extension == "omg")
                && lookup_sorted_by(&build_units, |existing| (*existing).cmp(path.as_path()))
                    .is_none()
                && !nested_packages
                    .iter()
                    .any(|package| path.starts_with(package))
                && !self.is_sibling_root_build_entry(root, path, catalogue)
        });
        Ok(paths)
    }

    /// Operator families belong to the owning package. An ordinary declaration
    /// in a different file enters through its own import.
    pub(crate) fn operator_family_sources_for_frontier(
        &mut self,
        frontier: &[(PathBuf, source_provenance::DependencyScope)],
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<Vec<(PathBuf, source_provenance::DependencyScope)>, Vec<Diagnostic>> {
        let mut nested_by_root: Vec<(PathBuf, Vec<PathBuf>)> = Vec::new();
        let mut discovered = Vec::new();
        for (path, scope) in frontier {
            if *scope != source_provenance::DependencyScope::Product {
                continue;
            }
            let (root, _, origin) = self.source_metadata(path, None);
            if origin == source_admission::SourceOrigin::Toolchain
                || self
                    .core_capture
                    .as_ref()
                    .is_some_and(|core| core.canonical_live_root() == root)
            {
                continue;
            }
            let root_index = match search_sorted_by(&nested_by_root, |(existing, _)| {
                existing.as_path().cmp(root.as_path())
            }) {
                Ok(index) => index,
                Err(index) => {
                    let computed = self.nested_package_roots(&root, catalogue);
                    nested_by_root.insert(index, (root.clone(), computed));
                    index
                }
            };
            let paths = self.package_roots.operator_family_sources_with_shared(
                &root,
                path,
                &self.filesystem,
                &nested_by_root[root_index].1,
                Some(&self.logical_inventories),
                catalogue,
            )?;
            discovered.extend(paths.into_iter().map(|found| (found, *scope)));
        }
        Ok(discovered)
    }

    #[cfg(test)]
    pub(crate) fn operator_family_sources(
        &mut self,
        path: &Path,
        scope: source_provenance::DependencyScope,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<Vec<(PathBuf, source_provenance::DependencyScope)>, Vec<Diagnostic>> {
        self.operator_family_sources_for_frontier(&[(path.to_path_buf(), scope)], catalogue)
    }

    pub fn prepare(
        root_path: &Path,
        package_inputs: Option<&crate::PackageCompilationInputs>,
        source_capture: Option<&crate::CapturedLocalSource>,
        project_core: &mut crate::source_assembly::ProjectCore,
        catalogue: &mut source_compiler::representations::source_inputs::SourceCatalogue,
    ) -> Result<Self, Vec<Diagnostic>> {
        if package_inputs.is_some() && source_capture.is_some() {
            return Err(vec![Diagnostic::error(
                "source preparation cannot combine an unbound capture with a supplied package graph",
            ).with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid)]);
        }
        let core_root = super::bundled_core_root()?;
        let mut storage = match package_inputs {
            Some(package_inputs) => {
                package_inputs.validate_for_compilation(root_path, &core_root)?;
                let root_package = package_inputs
                    .package_root(package_inputs.root())
                    .expect("validated package inputs retain their root")
                    .to_path_buf();
                let mut storage = SourceStorage::for_package_compilation(
                    root_package,
                    package_inputs.root(),
                    core_root.clone(),
                    package_inputs.source_filesystem().clone(),
                );
                storage.sources = catalogue.begin_selection();
                storage.register_package_graph(package_inputs);
                storage
                    .sources
                    .retain_product_dependency_scope(package_inputs.dependencies());
                storage
            }
            None => {
                let captured = match source_capture {
                    Some(captured) => captured.clone(),
                    None => crate::capture_anonymous_compilation_source(root_path)?,
                };
                let root = captured.canonical_live_root().to_path_buf();
                let mut storage = SourceStorage::for_compilation(root.clone(), core_root.clone());
                storage
                    .filesystem
                    .add_capture(root, captured.tree().clone())
                    .map_err(|error| {
                        vec![
                            Diagnostic::error(format!(
                                "cannot mount anonymous source capture: {error}"
                            ))
                            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                        ]
                    })?;
                // Ask the mounted view rather than compare path prefixes: the
                // requested root may name the canonical capture through a host
                // link or the other Windows prefix spelling.
                if source_capture.is_some() && !storage.filesystem.routes_into_capture(root_path) {
                    return Err(vec![
                        Diagnostic::error(
                            "compilation root is outside its acquired source capture",
                        )
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                    ]);
                }
                storage.sources = catalogue.begin_selection();
                storage.anonymous_capture = Some(captured.tree().clone());
                if storage.default_package_root == core_root {
                    storage.core_capture = Some(captured.clone());
                }
                storage.unbound_acquisition = Some(captured);
                storage
            }
        };
        // Build imports can select core before a Build machine is typed. Mount
        // that exact immutable input here for package and anonymous sources.
        let core = match &storage.core_capture {
            Some(capture) => capture.clone(),
            None => {
                let capture = project_core.capture(&core_root)?.clone();
                storage.core_identity = std::sync::Arc::clone(&project_core.snapshot_identity);
                capture
            }
        };
        storage.build_library_capture = std::sync::Arc::clone(&project_core.build_library_capture);
        storage.logical_inventories = std::sync::Arc::clone(&project_core.logical_inventories);
        storage.admit_toolchain_capture(&core)?;
        Ok(storage)
    }

    pub(crate) fn core_capture(&self) -> Option<&crate::CapturedLocalSource> {
        self.core_capture.as_ref()
    }

    pub(crate) fn join_package_inputs(
        &mut self,
        inputs: &crate::PackageCompilationInputs,
    ) -> Result<(), Vec<Diagnostic>> {
        let refuse = |reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        };
        if self
            .default_package_identity
            .is_some_and(|owner| owner != inputs.root())
        {
            return Err(refuse(
                "captured Build source already has another named owner".to_owned(),
            ));
        }
        let capture = self
            .anonymous_capture
            .as_ref()
            .ok_or_else(|| refuse("source join requires an unbound Build capture".to_owned()))?;
        inputs
            .validate_unbound_source_join(&self.default_package_root, capture)
            .map_err(refuse)?;
        let mut filesystem = inputs.source_filesystem().clone();
        self.require_disjoint_installed_roots(inputs)?;
        // The captured Build retains the exact core and closed-contract snapshots
        // it already consumed. Source availability does not grant package edges.
        filesystem
            .join_captures(&self.filesystem)
            .map_err(|error| {
                refuse(format!(
                    "cannot retain source captures at Product join: {error}"
                ))
            })?;
        for file in self.sources.selected_files().filter(|file| {
            file.origin == SourceOrigin::User
                && (file.package_identity.is_none()
                    || file.package_root == self.default_package_root)
        }) {
            let path = filesystem.canonicalize(&file.path).map_err(|error| {
                refuse(format!(
                    "cannot resolve anonymous source {} at Product join: {error}",
                    file.path.display()
                ))
            })?;
            if file.package_root == self.default_package_root
                && file.package_identity.is_some_and(|owner| {
                    owner != inputs.root()
                        && !(file.dependency_scope == source_provenance::DependencyScope::Build
                            && Some(owner) == self.build_owner)
                })
            {
                return Err(refuse(
                    "Build source has another named owner at Product join".to_owned(),
                ));
            }
            if inputs.package_for_source(&path) != Some(inputs.root()) {
                return Err(refuse(format!(
                    "anonymous source {} belongs to a different reconciled package at Product join",
                    path.display(),
                )));
            }
        }
        self.sources
            .bind_anonymous_owner(&self.default_package_root, inputs.root())
            .map_err(|reason| refuse(reason.to_owned()))?;
        self.filesystem = filesystem;
        self.default_package_identity = Some(inputs.root());
        self.register_package_graph(inputs);
        self.sources
            .retain_product_dependency_scope(inputs.dependencies());
        // Naming the root does not settle its dependency graph. Keep the
        // same capture so the completed join must prove these bytes again.
        Ok(())
    }

    pub(crate) fn reselect_current_sources(
        &mut self,
        catalogue: &mut source_compiler::representations::source_inputs::SourceCatalogue,
    ) -> Result<Vec<source_admission::LoadedSource>, Vec<Diagnostic>> {
        let primary_source = self.syntax_trees.primary_source();
        let previous = std::mem::replace(&mut self.sources, catalogue.begin_selection());
        if let (Some(build), Some(product)) = (self.build_owner, self.default_package_identity) {
            self.sources
                .retain_returned_product(self.default_package_root.clone(), build, product);
        }
        let mut admitted = Vec::new();
        let mut correspondence = Vec::new();
        for file in previous.selected_files() {
            let current = if file.origin == SourceOrigin::User
                && file.package_root == self.default_package_root
                && file.package_identity == self.default_package_identity
            {
                let current =
                    catalogue
                        .admit_source_occurrence(&mut self.sources, file)
                        .map_err(|message| {
                            vec![Diagnostic::error(message).with_refusal_kind(
                                diagnostics::BuildRefusalKind::SourceImportInvalid,
                            )]
                        })?;
                source_admission::LoadedSource {
                    source_id: current.source_id,
                    path: current.path.clone(),
                    source: current.source.clone(),
                    origin: Some(current.origin),
                    scope: current.dependency_scope,
                }
            } else {
                self.admit_source(
                    source_admission::SourceContents {
                        path: file.path.clone(),
                        source: file.source.clone(),
                        scope: file.dependency_scope,
                    },
                    Some(file.origin),
                    file.resolution_stratum,
                    catalogue,
                )?
            };
            self.sources
                .retain_source_rejoin(file.source_id, current.source_id)
                .map_err(|message| {
                    vec![
                        Diagnostic::error(message)
                            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                    ]
                })?;
            correspondence.push((file.source_id, current.source_id));
            admitted.push(current);
        }
        for (original, preceding) in previous.source_rejoins() {
            let selected = correspondence
                .iter()
                .find_map(|(old, current)| (*old == preceding).then_some(*current))
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "consumer source cohort lost an admitted source correspondence",
                        )
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                    ]
                })?;
            self.sources
                .retain_source_rejoin(original, selected)
                .map_err(|message| {
                    vec![
                        Diagnostic::error(message)
                            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                    ]
                })?;
        }
        self.syntax_trees = if admitted.is_empty() {
            SourceSyntax::default()
        } else {
            let primary = correspondence
                .iter()
                .find_map(|(original, current)| (*original == primary_source).then_some(*current))
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "consumer cohort lost its parser's primary source coordinate",
                        )
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                    ]
                })?;
            SourceSyntax::new(primary)
        };
        self.source_roots = Arena::default();
        self.resolved_imports.clear();
        Ok(admitted)
    }

    pub(crate) fn retain_anonymous_owner(
        &mut self,
        generated: &[(
            source_text::SourceId,
            build_consent::build_output::PackageGeneratedSource,
        )],
    ) -> Result<Option<crate::AnonymousSourceCapture>, Vec<Diagnostic>> {
        if self.default_package_identity.is_some() {
            return Ok(None);
        }
        let Some(capture) = &self.anonymous_capture else {
            return Ok(None);
        };
        for file in self
            .sources
            .selected_files()
            .filter(|file| file.origin == SourceOrigin::User && file.package_identity.is_none())
        {
            if generated
                .iter()
                .any(|(source, _)| *source == file.source_id)
            {
                continue;
            }
            let path = self.filesystem.canonicalize(&file.path).map_err(|error| {
                vec![
                    Diagnostic::error(format!(
                        "cannot resolve anonymous source {}: {error}",
                        file.path.display()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
            if !path.starts_with(&self.default_package_root) {
                return Err(vec![
                    Diagnostic::error(format!(
                        "source {} has no supplied owner outside the anonymous capture",
                        file.path.display()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]);
            }
        }
        let core = self.core_capture.as_ref().ok_or_else(|| {
            vec![
                Diagnostic::error("anonymous source capture lost its core dependency")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        })?;
        let core_identity = self
            .core_identity
            .get_or_init(|| crate::source::anonymous_owner::core_snapshot_identity(core.tree()))
            .clone()
            .map_err(|message| {
                vec![
                    Diagnostic::error(message)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        let contracts = self
            .sources
            .toolchain_source_identities_matching(|file| {
                file.package_root != core.canonical_live_root()
            })
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        Ok(Some(crate::AnonymousSourceCapture {
            build_owner: self.build_owner,
            root: self.default_package_root.clone(),
            capture: capture.clone(),
            acquisition: self.unbound_acquisition.clone(),
            filesystem: self.filesystem.clone(),
            semantic_dependencies: std::iter::once(core_identity)
                .chain(contracts.into_iter().map(|(_, identity)| identity))
                .collect(),
            sources: std::sync::Arc::new(std::mem::take(&mut self.sources)),
            installed_roots: self.installed_roots.clone(),
        }))
    }

    pub(crate) fn for_compilation(default_package_root: PathBuf, core_root: PathBuf) -> Self {
        Self {
            // The acquisition already issued this canonical root. A later host rename
            // or symlink replacement must not change the captured package owner.
            default_package_root,
            core_root: Some(normalize_directory(core_root)),
            ..Self::default()
        }
    }

    pub(crate) fn for_package_compilation(
        default_package_root: PathBuf,
        default_package_identity: PackageKeyIdentity,
        core_root: PathBuf,
        filesystem: build_consent::source_acquisition::capture::SourceFileSystem,
    ) -> Self {
        Self {
            default_package_root: filesystem
                .canonicalize(&default_package_root)
                .unwrap_or(default_package_root),
            filesystem,
            default_package_identity: Some(default_package_identity),
            core_root: Some(normalize_directory(core_root)),
            ..Self::default()
        }
    }

    pub(super) fn admit_installed_root(
        &mut self,
        root: &Path,
        kind: InstalledSourceKind,
    ) -> Result<PathBuf, Vec<Diagnostic>> {
        let refuse = |error| {
            vec![
                Diagnostic::error(format!(
                    "cannot capture installed source root {}: {error}",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        };
        if let Some(existing) = self.check_installed_root_slot(root, kind, &refuse)? {
            return Ok(existing);
        }
        let canonical = self.capture_installed_tree(root)?;
        self.register_installed_sources(canonical.clone(), kind);
        Ok(canonical)
    }

    pub(super) fn admit_shared_build_library(
        &mut self,
        root: &Path,
    ) -> Result<PathBuf, Vec<Diagnostic>> {
        let kind = InstalledSourceKind::BuildLibrary;
        let refuse = |error| {
            vec![
                Diagnostic::error(format!(
                    "cannot capture installed source root {}: {error}",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        };
        if let Some(existing) = self.check_installed_root_slot(root, kind, &refuse)? {
            return Ok(existing);
        }
        let shared = std::sync::Arc::clone(&self.build_library_capture);
        let captured = shared.get_or_init(|| {
            let capture =
                build_consent::source_acquisition::local::operations::capture_local_source_input(
                    root,
                    build_consent::source_acquisition::LocalSourceLimits::default(),
                )
                .map_err(|error| error.to_string())?;
            let canonical = capture.canonical_live_root();
            if canonical != root {
                return Err("designated package directory is redirected".to_owned());
            }
            Ok((canonical.to_path_buf(), capture.tree().clone()))
        });
        match captured {
            Ok((captured_root, tree)) if captured_root == root => {
                self.admit_captured_installed_root(captured_root, std::sync::Arc::clone(tree), kind)
            }
            Ok(_) => self.admit_installed_root(root, kind),
            Err(error) => Err(vec![
                Diagnostic::error(format!(
                    "cannot authenticate installed source tree {}: {error}",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]),
        }
    }

    pub(super) fn admit_captured_installed_root(
        &mut self,
        root: &Path,
        tree: std::sync::Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
        kind: InstalledSourceKind,
    ) -> Result<PathBuf, Vec<Diagnostic>> {
        let refuse = |error| {
            vec![
                Diagnostic::error(format!(
                    "cannot capture installed source root {}: {error}",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        };
        if let Some(existing) = self.check_installed_root_slot(root, kind, &refuse)? {
            return Ok(existing);
        }
        self.filesystem
            .mount_exact_capture(root.to_owned(), tree)
            .map_err(|error| refuse(error.to_string()))?;
        self.register_installed_sources(root.to_owned(), kind);
        Ok(root.to_owned())
    }

    fn check_installed_root_slot(
        &self,
        root: &Path,
        kind: InstalledSourceKind,
        refuse: &dyn Fn(String) -> Vec<Diagnostic>,
    ) -> Result<Option<PathBuf>, Vec<Diagnostic>> {
        let overlaps = |package: &Path| root.starts_with(package) || package.starts_with(root);
        if (!self.default_package_root.as_os_str().is_empty()
            && overlaps(&self.default_package_root))
            || self
                .package_roots
                .iter()
                .any(|package| package.identity.is_some() && overlaps(&package.root))
        {
            return Err(refuse(
                "installed source root overlaps a declared package root".to_owned(),
            ));
        }
        if let Some((existing, registered)) = self.installed_roots.source_for(root) {
            return if root == existing && kind == registered {
                Ok(Some(root.to_owned()))
            } else {
                Err(refuse(
                    "installed source root overlaps another issuer".to_owned(),
                ))
            };
        }
        Ok(None)
    }

    pub(super) fn capture_installed_tree(
        &mut self,
        root: &Path,
    ) -> Result<PathBuf, Vec<Diagnostic>> {
        let refuse = |error: String| {
            vec![
                Diagnostic::error(format!(
                    "cannot authenticate installed source tree {}: {error}",
                    root.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]
        };
        let capture =
            build_consent::source_acquisition::local::operations::capture_local_source_input(
                root,
                build_consent::source_acquisition::LocalSourceLimits::default(),
            )
            .map_err(|error| refuse(error.to_string()))?;
        let canonical = capture.canonical_live_root();
        if canonical != root {
            return Err(refuse("designated package directory is redirected".into()));
        }
        self.filesystem
            .mount_exact_capture(root.to_owned(), capture.tree().clone())
            .map_err(|error| refuse(error.to_string()))?;
        Ok(root.to_owned())
    }

    pub(crate) fn require_disjoint_installed_roots(
        &self,
        inputs: &crate::PackageCompilationInputs,
    ) -> Result<(), Vec<Diagnostic>> {
        for (_, package) in inputs.packages() {
            for (contract, _) in &self.installed_roots.dirs {
                if package.starts_with(contract) || contract.starts_with(package) {
                    return Err(vec![
                        Diagnostic::error(format!(
                            "package source {} overlaps already-issued installed root {}",
                            package.display(),
                            contract.display()
                        ))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                    ]);
                }
            }
        }
        Ok(())
    }

    fn register_installed_sources(&mut self, root: PathBuf, kind: InstalledSourceKind) {
        let roots = &mut self.installed_roots.dirs;
        if !roots.iter().any(|(registered, _)| registered == &root) {
            roots.push((root, kind));
            // Keep deepest paths first so `source_for` matches the most-specific
            // nested installed root on the first `starts_with` hit.
            roots.sort_by_key(|(dir, _)| std::cmp::Reverse(dir.components().count()));
        }
    }

    pub(crate) fn is_installed_source(&self, path: &Path) -> bool {
        self.installed_roots.root_for(path).is_some()
    }

    pub(super) fn register_package_graph(&mut self, graph: &crate::PackageCompilationInputs) {
        for (identity, source) in graph.source_owners() {
            let root = &source.source_root;
            let owner = self.register_package_root(
                root,
                Some(*identity),
                source.build_entries.filenames().map(|file| root.join(file)),
            );
            if let Some(lineage) = &source.local_lineage {
                owner.local_lineage = Some(lineage.clone());
            }
        }
    }

    pub(crate) fn register_package_root(
        &mut self,
        root: &Path,
        identity: Option<PackageKeyIdentity>,
        build_files: impl IntoIterator<Item = PathBuf>,
    ) -> &mut RegisteredPackageRoot {
        // The graph and the selected stages both supply canonical captured paths.
        let owner = RegisteredPackageRoot::for_root(&mut self.package_roots, root);
        owner.identity = owner.identity.or(identity);
        owner.extend_build_files(build_files);
        owner
    }

    pub fn admit_source(
        &mut self,
        contents: source_admission::SourceContents,
        origin_override: Option<SourceOrigin>,
        resolution_stratum: source_admission::SourceResolutionStratum,
        catalogue: &mut source_compiler::representations::source_inputs::SourceCatalogue,
    ) -> Result<source_admission::LoadedSource, Vec<Diagnostic>> {
        let (package_root, mut package_identity, origin) =
            self.source_metadata(&contents.path, origin_override);
        if origin == SourceOrigin::User
            && package_root == self.default_package_root
            && contents.scope == source_provenance::DependencyScope::Build
        {
            package_identity = self.build_owner.or(package_identity);
        }
        let admitted = catalogue
            .admit_checked_instance(
                &mut self.sources,
                contents.path,
                contents.source,
                package_root,
                package_identity,
                origin,
                resolution_stratum,
                contents.scope,
            )
            .map_err(|message| {
                vec![
                    Diagnostic::error(message)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?;
        Ok(source_admission::LoadedSource {
            source_id: admitted.source_id,
            path: admitted.path.clone(),
            source: admitted.source.clone(),
            origin: Some(admitted.origin),
            scope: admitted.dependency_scope,
        })
    }

    pub fn attach_parsed(&mut self, mut parsed: ParsedSourceBatch) {
        for parsed_source in parsed.sources.span_mut_or_empty(parsed.batch) {
            self.source_roots.append(SourceRoots {
                source_id: parsed_source.source_id,
                root_items: std::mem::take(&mut parsed_source.root_items),
                build_imports: if parsed_source.scope == source_provenance::DependencyScope::Build {
                    std::mem::take(&mut parsed_source.imports)
                } else {
                    Vec::new()
                },
            });
        }
    }

    pub fn file_count(&self) -> usize {
        self.source_roots.len()
    }

    fn source_metadata(
        &self,
        path: &Path,
        origin_override: Option<SourceOrigin>,
    ) -> (PathBuf, Option<PackageKeyIdentity>, SourceOrigin) {
        if let Some((root, kind)) = self.installed_roots.source_for(path) {
            return (root.to_owned(), None, kind.origin());
        }
        let path_bytes = path.as_os_str().as_encoded_bytes();
        let path_clean = is_clean_posix_path(path_bytes);
        if let Some(core) = &self.core_root {
            let core_bytes = core.as_os_str().as_encoded_bytes();
            let in_core = if path_clean && is_clean_posix_path(core_bytes) {
                clean_posix_starts_with(path_bytes, core_bytes)
            } else {
                path.starts_with(core)
            };
            if in_core {
                return (core.clone(), None, core_source_origin(core, path));
            }
        }

        if origin_override == Some(SourceOrigin::Toolchain)
            && path == Path::new(source_admission::source_identity::DEFAULT_BUILD_PATH)
        {
            return (path.to_owned(), None, SourceOrigin::Toolchain);
        }

        if origin_override == Some(SourceOrigin::Toolchain) {
            if source_admission::source_identity::is_build_prelude_path(path) {
                return (
                    PathBuf::from(source_admission::source_identity::BUILD_PRELUDE_ROOT),
                    None,
                    SourceOrigin::Toolchain,
                );
            }
            return (
                self.core_root.clone().unwrap_or_default(),
                None,
                SourceOrigin::Toolchain,
            );
        }

        let package = if path_clean
            && self
                .package_roots
                .iter()
                .all(|package| is_clean_posix_path(package.root.as_os_str().as_encoded_bytes()))
        {
            let mut best: Option<(&RegisteredPackageRoot, usize)> = None;
            for package in &self.package_roots {
                let root_bytes = package.root.as_os_str().as_encoded_bytes();
                if clean_posix_starts_with(path_bytes, root_bytes)
                    && best.is_none_or(|(_, best_len)| root_bytes.len() >= best_len)
                {
                    best = Some((package, root_bytes.len()));
                }
            }
            best.map(|(package, _)| package)
        } else {
            self.package_roots
                .iter()
                .filter(|package| path.starts_with(&package.root))
                .max_by_key(|package| package.root.components().count())
        };
        match package {
            Some(package) => (package.root.clone(), package.identity, SourceOrigin::User),
            None => (
                self.default_package_root.clone(),
                self.default_package_identity,
                SourceOrigin::User,
            ),
        }
    }
}

fn core_source_origin(root: &Path, path: &Path) -> SourceOrigin {
    // Build and Product explicitly import installed sandbox protocols.
    let companion = path.strip_prefix(root).ok().and_then(|relative| {
        language_core::bundled_files::BuildCompanionFile::from_package_path(
            "core".as_ref(),
            relative,
        )
    });
    if companion.is_some() {
        SourceOrigin::ToolchainLibrary
    } else {
        SourceOrigin::Toolchain
    }
}

fn normalize_directory(path: PathBuf) -> PathBuf {
    path.canonicalize().unwrap_or(path)
}

#[derive(Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub(super) enum InstalledSourceKind {
    EntryContract,
    BuildLibrary,
}

impl InstalledSourceKind {
    fn origin(self) -> SourceOrigin {
        match self {
            Self::EntryContract => SourceOrigin::ToolchainContract,
            Self::BuildLibrary => SourceOrigin::ToolchainLibrary,
        }
    }
}

#[derive(Clone, Default, record_storage::Record)]
pub(crate) struct InstalledSourceRoots {
    dirs: Vec<(PathBuf, InstalledSourceKind)>, // Sorted by descending component depth so deepest root wins.
}

impl InstalledSourceRoots {
    fn source_for(&self, path: &Path) -> Option<(&Path, InstalledSourceKind)> {
        self.dirs
            .iter()
            .find(|(dir, _)| path.starts_with(dir))
            .map(|(dir, origin)| (dir.as_path(), *origin))
    }

    pub(crate) fn root_for(&self, path: &Path) -> Option<&Path> {
        self.source_for(path).map(|(root, _)| root)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub(crate) struct SourceRoots {
    pub source_id: source_text::SourceId,
    pub root_items: source_compiler::SourceItems,
    pub build_imports: Vec<source_compiler::SourceImport>, // Populated only for `DependencyScope::Build` sources; Product sources stay empty.
}

pub(crate) fn validate_package_source_frontier(
    frontier: Vec<(PathBuf, source_provenance::DependencyScope)>,
    package_inputs: &crate::PackageCompilationInputs,
    source_storage: &SourceStorage,
) -> Result<Vec<(PathBuf, source_provenance::DependencyScope)>, Vec<Diagnostic>> {
    let toolchain_root = super::bundled_core_root()?;
    let mut validated = Vec::with_capacity(frontier.len());
    let mut diagnostics = Vec::new();

    for (source, scope) in frontier {
        let canonical = match source_storage.filesystem.canonicalize(&source) {
            Ok(canonical) => canonical,
            Err(error) => {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "failed to canonicalize package source {} before loading: {error}",
                        source.display()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                );
                continue;
            }
        };
        if canonical.starts_with(&toolchain_root) || source_storage.is_installed_source(&canonical)
        {
            validated.push((canonical, scope));
            continue;
        }

        let Some(owner) = package_inputs.package_for_source(&canonical) else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "package source {} escapes every reconciled source root",
                    canonical.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            );
            continue;
        };
        if owner != package_inputs.root() && package_inputs.dependency_build_file(owner, &canonical)
        {
            diagnostics.push(
                Diagnostic::error(format!(
                    "dependency build file {} may not join the compiled program",
                    canonical.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            );
            continue;
        }
        validated.push((canonical, scope));
    }

    if diagnostics.is_empty() {
        Ok(validated)
    } else {
        Err(diagnostics)
    }
}

#[cfg(test)]
mod tests {
    use super::SourceStorage;
    use source_admission::SourceOrigin;
    use source_admission::SourceResolutionStratum;
    use source_compiler::{ParsedSourceBatch, ParsedSourceSummary};
    use source_provenance::DependencyScope;
    use source_text::{SourceId, SourceSpan, Span};
    use std::{path::PathBuf, sync::Arc};

    #[test]
    fn parsed_instances_retain_source_bytes_with_independent_checked_scopes() {
        let text: Arc<str> = Arc::from("public data Shared {} // retained bytes");
        let retained = Arc::downgrade(&text);
        let mut storage = SourceStorage::default();
        let mut catalogue =
            source_compiler::representations::source_inputs::SourceCatalogue::default();
        let loaded = [DependencyScope::Build, DependencyScope::Product].map(|scope| {
            storage
                .admit_source(
                    source_admission::SourceContents {
                        path: PathBuf::from("shared.omg"),
                        source: text.clone(),
                        scope,
                    },
                    Some(SourceOrigin::Toolchain),
                    SourceResolutionStratum::Base,
                    &mut catalogue,
                )
                .unwrap()
        });
        let mut parsed = ParsedSourceBatch::default();
        parsed.batch =
            parsed
                .sources
                .insert_many(loaded.into_iter().map(|loaded| ParsedSourceSummary {
                    source_id: loaded.source_id,
                    path: loaded.path,
                    source: loaded.source,
                    origin: loaded.origin,
                    root_items: Default::default(),
                    imports: Vec::new(),
                    scope: loaded.scope,
                }));
        storage.attach_parsed(parsed);
        let build = storage.sources.get(SourceId(0)).expect("build instance");
        let product = storage.sources.get(SourceId(1)).expect("product instance");
        assert_eq!(storage.source_roots.len(), 2);
        for (_, roots) in storage.source_roots.iter() {
            assert!(storage.sources.get(roots.source_id).is_some());
        }
        assert!(Arc::ptr_eq(&build.source, &text));
        assert!(Arc::ptr_eq(&product.source, &text));
        assert_ne!(build.source_id, product.source_id);
        assert_eq!(build.dependency_scope, DependencyScope::Build);
        assert_eq!(product.dependency_scope, DependencyScope::Product);
        assert_eq!(build.origin, SourceOrigin::Toolchain);
        assert_eq!(product.origin, SourceOrigin::Toolchain);
        assert_eq!(build.resolution_stratum, SourceResolutionStratum::Base);
        assert_eq!(product.resolution_stratum, SourceResolutionStratum::Base);
        let build_span = SourceSpan::new(build.source_id, Span::new(12, 18));
        let product_span = SourceSpan::new(product.source_id, Span::new(12, 18));
        assert!(
            !storage
                .sources
                .same_checked_instance(build_span, product_span)
        );
        assert!(
            !storage
                .sources
                .reference_can_see_declaration(build_span, product_span)
        );
        drop(text);
        assert!(retained.upgrade().is_some());
        assert_eq!(storage.sources.text_at(product_span), "Shared");
        drop(storage);
        drop(catalogue);
        assert!(retained.upgrade().is_none());
    }

    #[test]
    fn core_capture_admits_matching_parsed_bytes_and_rejects_substitution() {
        let core = crate::source_imports::bundled_core_root().unwrap();
        let capture = crate::capture_anonymous_compilation_source(&core).unwrap();
        let original = capture
            .tree()
            .read_to_string(std::path::Path::new("float/float.omg"))
            .unwrap();
        let edited: Arc<str> = original.replacen(' ', "\t", 1).into();
        assert_eq!(edited.len(), original.len());
        assert_ne!(edited, original);
        for (text, substituted) in [
            (original.clone(), false),
            (edited, true),
            (
                format!("{original}\n// different parsed source bytes\n").into(),
                true,
            ),
        ] {
            let mut storage = SourceStorage::for_package_compilation(
                core.parent().unwrap().join("capture-admission-consumer"),
                semantic_vocabulary::PackageKeyIdentity::from_digest([31; 32]).unwrap(),
                core.clone(),
                build_consent::source_acquisition::capture::SourceFileSystem::new(),
            );
            let mut catalogue =
                source_compiler::representations::source_inputs::SourceCatalogue::default();
            storage.sources = catalogue.begin_selection();
            storage
                .admit_source(
                    source_admission::SourceContents {
                        path: core.join("float/float.omg"),
                        source: text,
                        scope: DependencyScope::Build,
                    },
                    Some(SourceOrigin::Toolchain),
                    SourceResolutionStratum::Base,
                    &mut catalogue,
                )
                .unwrap();
            let admitted = storage.admit_toolchain_capture(&capture);
            if substituted {
                let diagnostics =
                    admitted.expect_err("parsed source cannot replace captured core bytes");
                assert!(
                    diagnostics
                        .iter()
                        .any(|diagnostic| diagnostic.message.contains(
                            "internal compiler error: parsed core source differs from the toolchain source"
                        )),
                    "{diagnostics:?}"
                );
            } else {
                admitted.expect("matching parsed source keeps its exact immutable capture");
                assert_eq!(
                    storage.core_capture.as_ref().unwrap().tree(),
                    capture.tree()
                );
            }
        }
    }

    #[test]
    fn issued_contract_files_keep_their_role_without_loading_unimported_siblings() {
        use build_consent::source_acquisition::capture::{
            CapturedSourceNode, CapturedSourceTree, SourceFileSystem,
        };
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("contract-test-capture");
        let entry = root.join("entry.omg");
        let mut entries = std::collections::BTreeMap::from([(
            PathBuf::from("other"),
            CapturedSourceNode::Directory,
        )]);
        for (name, body) in [
            ("entry.omg", "public data Entry {}"),
            ("sibling.omg", "data PrivateSibling {}"),
            ("other/record.omg", "public data Other {}"),
            ("build.omg", "machine build() {}"),
        ] {
            entries.insert(
                PathBuf::from(name),
                CapturedSourceNode::File {
                    bytes: Arc::from(body.as_bytes()),
                    executable: false,
                },
            );
        }
        let mut filesystem = SourceFileSystem::new();
        filesystem
            .add_capture(
                root.clone(),
                Arc::new(CapturedSourceTree::new(entries).unwrap()),
            )
            .unwrap();
        let mut storage = SourceStorage {
            filesystem,
            ..SourceStorage::default()
        };
        storage.register_installed_sources(root.clone(), super::InstalledSourceKind::EntryContract);
        assert_eq!(
            storage.source_metadata(&entry, None),
            (root.clone(), None, SourceOrigin::ToolchainContract)
        );
        assert_eq!(
            storage
                .source_metadata(&entry, Some(SourceOrigin::Toolchain))
                .2,
            SourceOrigin::ToolchainContract
        );
        assert!(
            storage
                .operator_family_sources(&entry, DependencyScope::Build, &mut Default::default())
                .unwrap()
                .is_empty()
        );
        assert!(
            storage
                .operator_family_sources(&entry, DependencyScope::Product, &mut Default::default())
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn product_join_retains_closed_contract_capture_and_refuses_owner_shadowing() {
        use crate::{BuildDeclarationKind, PackageCompilationInputs, PackageSourceBinding};
        use build_consent::source_acquisition::capture::{CapturedSourceNode, CapturedSourceTree};
        let base = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("contract-join-capture");
        let application = base.join("application");
        let contract = base.join("system");
        let tree = |text: &str| {
            Arc::new(
                CapturedSourceTree::new([(
                    PathBuf::from("main.omg"),
                    CapturedSourceNode::File {
                        bytes: Arc::from(text.as_bytes()),
                        executable: false,
                    },
                )])
                .unwrap(),
            )
        };
        let authored = tree("machine main() {}");
        let closed = tree("public data Original {}");
        let identity = semantic_vocabulary::PackageKeyIdentity::from_digest([97; 32]).unwrap();
        let graph = |root: PathBuf, source: Arc<CapturedSourceTree>| {
            PackageCompilationInputs::new(
                identity,
                BuildDeclarationKind::Package,
                vec![
                    PackageSourceBinding::new(identity, "fixture", root)
                        .with_captured_source(source)
                        .unwrap(),
                ],
                Vec::new(),
            )
            .unwrap()
        };
        let mut storage = SourceStorage {
            default_package_root: application.clone(),
            anonymous_capture: Some(authored.clone()),
            ..SourceStorage::default()
        };
        storage
            .filesystem
            .add_capture(application.clone(), authored.clone())
            .unwrap();
        storage
            .filesystem
            .add_capture(contract.clone(), closed.clone())
            .unwrap();
        storage.register_installed_sources(
            contract.clone(),
            super::InstalledSourceKind::EntryContract,
        );
        for conflicting in [base, contract.clone(), contract.join("nested")] {
            assert!(
                storage
                    .require_disjoint_installed_roots(&graph(conflicting, closed.clone()))
                    .is_err()
            );
        }
        storage
            .join_package_inputs(&graph(application.clone(), authored.clone()))
            .unwrap();
        storage
            .join_package_inputs(&graph(application.clone(), authored.clone()))
            .unwrap();
        let another = semantic_vocabulary::PackageKeyIdentity::from_digest([98; 32]).unwrap();
        let another_owner = PackageCompilationInputs::new(
            another,
            crate::BuildDeclarationKind::Package,
            vec![
                PackageSourceBinding::new(another, "fixture", application.clone())
                    .with_captured_source(authored.clone())
                    .unwrap(),
            ],
            Vec::new(),
        )
        .unwrap();
        assert!(
            storage.join_package_inputs(&another_owner).is_err(),
            "a later named source cannot replace its admitted owner"
        );
        assert!(
            storage
                .join_package_inputs(&graph(application.clone(), tree("changed")))
                .is_err(),
            "the completed join still checks the original captured bytes"
        );
        assert!(
            storage
                .admit_installed_root(&application, super::InstalledSourceKind::EntryContract)
                .is_err()
        );
        assert_eq!(
            storage
                .filesystem
                .read_to_string(&contract.join("main.omg"))
                .unwrap()
                .as_ref(),
            "public data Original {}"
        );
        assert_eq!(
            storage.source_metadata(&contract.join("main.omg"), None).2,
            SourceOrigin::ToolchainContract
        );
    }

    #[test]
    fn implicit_explicit_and_package_core_imports_keep_the_same_owner() {
        let base = std::env::temp_dir().join("omega-core-source-metadata");
        // Installation paths are chosen by the distributor. Its directory name
        // has no bearing on which of its packages the compiler supplies.
        let library = base.join("core");
        let core = library.join("core");
        let path = core.join("storage.omg");
        let mut loose = SourceStorage::for_compilation(base.join("application"), core.clone());
        let system = library.join("system");
        let owner = semantic_vocabulary::PackageKeyIdentity::from_digest([23; 32]).unwrap();
        loose.register_package_root(&system, Some(owner), []);
        assert_eq!(
            loose.source_metadata(&system.join("console.omg"), None),
            (system, Some(owner), SourceOrigin::User)
        );
        let implicit = loose.source_metadata(&path, None);
        let explicit = loose.source_metadata(&path, Some(SourceOrigin::Toolchain));
        assert_eq!(
            implicit, explicit,
            "a parser origin tag must not rename core"
        );
        assert_eq!(implicit.0, core);
        assert_eq!(implicit.1, None);
        assert_eq!(implicit.2, SourceOrigin::Toolchain);
        let supplied = SourceStorage::for_package_compilation(
            base.join("application"),
            semantic_vocabulary::PackageKeyIdentity::from_digest([29; 32]).unwrap(),
            core,
            build_consent::source_acquisition::capture::SourceFileSystem::new(),
        );
        assert_eq!(
            implicit,
            supplied.source_metadata(&path, Some(SourceOrigin::Toolchain))
        );
    }

    #[test]
    fn registered_package_root_build_files_keeps_sorted_unique_paths() {
        let root = PathBuf::from("/pkg");
        let mut owners = Vec::new();
        let owner = super::RegisteredPackageRoot::for_root(&mut owners, &root);
        owner.extend_build_files([
            root.join("z_build.omg"),
            root.join("a_build.omg"),
            root.join("z_build.omg"),
            root.join("m_build.omg"),
        ]);
        assert_eq!(
            owner.build_files,
            vec![
                root.join("a_build.omg"),
                root.join("m_build.omg"),
                root.join("z_build.omg"),
            ]
        );
        assert!(owner.contains_build_file(&root.join("m_build.omg")));
        assert!(!owner.contains_build_file(&root.join("other.omg")));
        owner.extend_build_files([root.join("b_build.omg"), root.join("a_build.omg")]);
        assert_eq!(
            owner.build_files,
            vec![
                root.join("a_build.omg"),
                root.join("b_build.omg"),
                root.join("m_build.omg"),
                root.join("z_build.omg"),
            ]
        );
        assert!(owner.contains_build_file(&root.join("b_build.omg")));
    }
}
