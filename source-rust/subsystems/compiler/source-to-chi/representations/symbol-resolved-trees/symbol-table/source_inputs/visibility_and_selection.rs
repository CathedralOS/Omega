// Source-row storage, selection masks, rejoin bindings, product-dependency
// scoping, and package/stratum visibility predicates on `SourceMap`.

use super::{
    AdmittedBundledFile, AdmittedSource, DependencyEdges, ProductDependencies,
    ReturnedBuildProduct, SharedCataloguePrefix, SourceFileRows, SourceMap, SourceSelection,
    admitted_rows_equal, build_selected_toolchain_identities, insert_selected_id_sorted,
    paths_equal, recognize_bundled_file, same_source,
};
use language_core::bundled_files::{BuildCompanionFile, BundledFile, CompilerLibraryFile};
use source_admission::{SourceFile, SourceOrigin, SourceResolutionStratum};
use source_provenance::{DependencyScope, PackageKeyIdentity};
use source_text::{SourceId, SourceSpan};
use std::path::PathBuf;
use std::sync::Arc;

impl SourceFileRows {
    pub(super) fn from_local(local: Vec<Arc<AdmittedSource>>) -> Self {
        Self {
            shared: None,
            shared_len: 0,
            local,
        }
    }

    pub(super) fn from_catalogue_parts(
        shared: Option<Arc<SharedCataloguePrefix>>,
        shared_len: usize,
        local: Vec<Arc<AdmittedSource>>,
    ) -> Self {
        Self {
            shared,
            shared_len,
            local,
        }
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.shared_len + self.local.len()
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub(super) fn shared_slice(&self) -> &[Arc<AdmittedSource>] {
        match &self.shared {
            Some(prefix) => &prefix.files[..self.shared_len],
            None => &[],
        }
    }

    #[inline]
    pub(super) fn get(&self, index: usize) -> Option<&Arc<AdmittedSource>> {
        if index < self.shared_len {
            self.shared
                .as_ref()
                .and_then(|prefix| prefix.files.get(index))
        } else {
            self.local.get(index - self.shared_len)
        }
    }

    #[inline]
    pub(super) fn iter(
        &self,
    ) -> std::iter::Chain<
        std::slice::Iter<'_, Arc<AdmittedSource>>,
        std::slice::Iter<'_, Arc<AdmittedSource>>,
    > {
        self.shared_slice().iter().chain(self.local.iter())
    }

    pub(super) fn push(&mut self, row: Arc<AdmittedSource>) {
        self.local.push(row);
    }

    pub(super) fn rposition(
        &self,
        mut predicate: impl FnMut(&Arc<AdmittedSource>) -> bool,
    ) -> Option<usize> {
        if let Some(offset) = self.local.iter().rposition(&mut predicate) {
            return Some(self.shared_len + offset);
        }
        self.shared_slice().iter().rposition(predicate)
    }

    pub(super) fn materialize_local(&mut self) -> &mut [Arc<AdmittedSource>] {
        if self.shared_len > 0 {
            let shared_rows = self.shared_slice();
            let mut merged = Vec::with_capacity(shared_rows.len() + self.local.len());
            merged.extend_from_slice(shared_rows);
            merged.append(&mut self.local);
            self.shared = None;
            self.shared_len = 0;
            self.local = merged;
        }
        &mut self.local
    }

    pub(super) fn sync_from_catalogue(
        &mut self,
        shared: Option<&Arc<SharedCataloguePrefix>>,
        shared_len: usize,
        local_files: &[Arc<AdmittedSource>],
    ) {
        let same_shared = match (&self.shared, shared) {
            (Some(current), Some(target)) => {
                Arc::ptr_eq(current, target) && self.shared_len == shared_len
            }
            (None, None) => self.shared_len == 0 && shared_len == 0,
            _ => false,
        };
        if same_shared {
            let previous_local = self.local.len();
            if previous_local < local_files.len() {
                self.local.extend_from_slice(&local_files[previous_local..]);
            }
        } else {
            self.shared = shared.cloned();
            self.shared_len = shared_len;
            self.local.clear();
            self.local.extend_from_slice(local_files);
        }
    }

    pub(super) fn retains_prefix(&self, predecessor: &Self) -> bool {
        if self.len() < predecessor.len() {
            return false;
        }
        let skip_prefix = match (&self.shared, &predecessor.shared) {
            (Some(left_prefix), Some(right_prefix)) if Arc::ptr_eq(left_prefix, right_prefix) => {
                self.shared_len.min(predecessor.shared_len)
            }
            _ => 0,
        };
        for index in skip_prefix..predecessor.len() {
            let left = self.get(index).expect("checked length above");
            let right = predecessor.get(index).expect("checked length above");
            if !admitted_rows_equal(left, right) {
                return false;
            }
        }
        true
    }
}

impl SourceSelection {
    pub(super) fn includes(&self, source: SourceId) -> bool {
        match self {
            Self::All => true,
            Self::Explicit(selected) => selected.get(source.0).copied().unwrap_or(false),
        }
    }
}

impl SourceMap {
    pub fn from_files(files: Vec<SourceFile>) -> Self {
        let files = SourceFileRows::from_local(
            files
                .into_iter()
                .map(|file| Arc::new(AdmittedSource::new(file)))
                .collect(),
        );
        let selection = SourceSelection::All;
        let selected_toolchain_identities = build_selected_toolchain_identities(&files, &selection);
        Self {
            files,
            selected_toolchain_identities,
            selection,
            selected_ids: None,
            verified_catalogue: None,
            has_non_deduplicated_selection: true,
            source_rejoins: Vec::new(),
            product_dependencies: ProductDependencies::new(),
            query_dependencies: None,
            returned_product: None,
        }
    }

    /// Checks that every selected file has a unique logical filename within its
    /// package and dependency scope.
    pub fn validate_logical_filenames(&self) -> Result<(), String> {
        let mut names = Vec::with_capacity(self.files.len());
        for file in self.selected_files() {
            // Skip in-memory Build prelude/default entries that reuse the root path.
            if file.origin.is_toolchain() && file.path == file.package_root {
                continue;
            }
            let name = self
                .logical_filename(file.source_id)
                .ok_or_else(|| {
                    format!(
                        "source `{}` is absent from the source map",
                        file.source_id.0
                    )
                })?
                .map_err(str::to_owned)?;
            let unnamed = file
                .package_identity
                .is_none()
                .then_some((file.package_root.as_ref(), file.origin));
            names.push((file.package_identity, unnamed, file.dependency_scope, name));
        }
        names.sort_unstable_by(|left, right| left.3.cmp(right.3));
        let mut run_start = 0usize;
        while run_start < names.len() {
            let name = names[run_start].3;
            let mut run_end = run_start + 1;
            while run_end < names.len() && names[run_end].3 == name {
                run_end += 1;
            }
            for left in run_start..run_end {
                for right in (left + 1)..run_end {
                    if names[left] == names[right] {
                        return Err(format!(
                            "more than one source was admitted as logical file `{name}` in the same package and source context"
                        ));
                    }
                }
            }
            run_start = run_end;
        }
        Ok(())
    }

    pub fn source_is_selected(&self, source: SourceId) -> bool {
        source.0 < self.files.len() && self.selection.includes(source)
    }

    pub fn retain_source_rejoin(
        &mut self,
        original: SourceId,
        selected: SourceId,
    ) -> Result<(), String> {
        if original == selected {
            return Ok(());
        }
        let before = self
            .get(original)
            .ok_or("source rejoin lost its original file")?;
        let after = self
            .get(selected)
            .ok_or("source rejoin lost its current file")?;
        if !self.source_is_selected(selected)
            || before.origin != SourceOrigin::User
            || before.resolution_stratum == SourceResolutionStratum::CurrentActivationExtension
            || !after.continues_capture_of(before)
        {
            return Err("source rejoin does not preserve its admitted captured instance".into());
        }
        if let Some((_, previous)) = self
            .source_rejoins
            .iter()
            .find(|(source, _)| *source == original)
        {
            if *previous != selected {
                return Err("source rejoin has more than one current destination".into());
            }
        } else {
            self.source_rejoins.push((original, selected));
        }
        Ok(())
    }

    pub fn source_rejoins(&self) -> impl Iterator<Item = (SourceId, SourceId)> + '_ {
        self.source_rejoins.iter().copied()
    }

    pub fn rejoined_source_id(&self, original: &SourceFile) -> Option<SourceId> {
        if self.get(original.source_id)? != original {
            return None;
        }
        if self.source_is_selected(original.source_id) {
            return Some(original.source_id);
        }
        self.source_rejoins.iter().find_map(|(source, selected)| {
            (*source == original.source_id && self.source_is_selected(*selected))
                .then_some(*selected)
        })
    }

    pub fn retain_selected_sources(&mut self, mut keep: impl FnMut(&SourceFile) -> bool) {
        let mut mask = Vec::with_capacity(self.files.len());
        let mut ids = Vec::new();
        for row in self.files.iter() {
            let file = &row.file;
            let included = self.selection.includes(file.source_id) && keep(file);
            mask.push(included);
            if included {
                ids.push(file.source_id);
            }
        }
        self.selection = SourceSelection::Explicit(mask);
        self.selected_ids = Some(ids);
        self.refresh_selected_toolchain_identities();
    }

    pub fn same_product_dependency_scope(
        &self,
        other: &Self,
        requester: PackageKeyIdentity,
    ) -> bool {
        fn scope(
            sources: &SourceMap,
            requester: PackageKeyIdentity,
        ) -> (Option<&ReturnedBuildProduct>, Option<&DependencyEdges>) {
            let returned = sources
                .returned_product
                .as_ref()
                .filter(|returned_product| returned_product.build == requester);
            let product = returned.map_or(requester, |returned_product| returned_product.product);
            (returned, sources.product_dependencies.get(&product))
        }
        scope(self, requester) == scope(other, requester)
    }

    pub fn retains_source_storage(&self, predecessor: &Self) -> bool {
        self.files.retains_prefix(&predecessor.files)
    }

    pub fn select_checked_instance(
        &mut self,
        path: PathBuf,
        source: impl Into<source_admission::SlabStr>,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        dependency_scope: DependencyScope,
    ) -> &SourceFile {
        let source = source.into();
        let retained = self.files.rposition(|row| {
            let file = &row.file;
            file.dependency_scope == dependency_scope
                && file.origin == origin
                && file.resolution_stratum == resolution_stratum
                && file.package_identity == package_identity
                && file.source.len() == source.len()
                && paths_equal(&file.path, &path)
                && paths_equal(&file.package_root, &package_root)
                && same_source(&file.source, &source)
        });
        if let Some(position) = retained {
            if let SourceSelection::Explicit(selected) = &mut self.selection
                && !selected[position]
            {
                selected[position] = true;
                if let Some(ids) = &mut self.selected_ids {
                    insert_selected_id_sorted(ids, SourceId(position));
                }
                if self
                    .files
                    .get(position)
                    .is_some_and(|row| row.file.origin.is_toolchain())
                {
                    self.insert_selected_toolchain_identity(SourceId(position));
                }
            }
            return &self
                .files
                .get(position)
                .expect("retained source exists")
                .file;
        }
        self.add_checked_instance(
            path,
            source,
            package_root,
            package_identity,
            origin,
            resolution_stratum,
            dependency_scope,
        )
    }

    pub fn bind_anonymous_owner(
        &mut self,
        root: &std::path::Path,
        identity: PackageKeyIdentity,
    ) -> Result<(), String> {
        for file in self.selected_files() {
            if file.origin == SourceOrigin::User
                && file.package_identity.is_none()
                && file.package_root.as_ref() != root
            {
                return Err(format!(
                    "source {} has no supplied owner outside the anonymous capture",
                    file.path.display()
                ));
            }
        }
        let mut mutated = false;
        let selection = &self.selection;
        for row in self.files.materialize_local() {
            let file = &row.file;
            if !selection.includes(file.source_id) {
                continue;
            }
            if file.origin == SourceOrigin::User && file.package_identity.is_none() {
                let source = Arc::make_mut(row);
                source.file.package_identity = Some(identity);
                source.bundled = recognize_bundled_file(&source.file);
                mutated = true;
            }
        }
        if mutated {
            self.verified_catalogue = None;
            self.has_non_deduplicated_selection = true;
        }
        Ok(())
    }

    /// Assigns `identity` to unowned user files by appending new instances and
    /// recording rejoins, preserving existing `files` entries for `retains_source_storage`.
    pub fn rebind_anonymous_owner_retaining_storage(
        &mut self,
        root: &std::path::Path,
        identity: PackageKeyIdentity,
    ) -> Result<Vec<(SourceId, SourceId)>, String> {
        let mut to_rebind = Vec::new();
        for file in self.selected_files() {
            if file.origin == SourceOrigin::User && file.package_identity.is_none() {
                if file.package_root.as_ref() != root {
                    return Err(format!(
                        "source {} has no supplied owner outside the anonymous capture",
                        file.path.display()
                    ));
                }
                to_rebind.push(file.clone());
            }
        }
        if to_rebind.is_empty() {
            return Ok(Vec::new());
        }
        let mut remapped = Vec::with_capacity(to_rebind.len());
        for file in to_rebind {
            let new_id = self
                .select_checked_instance(
                    file.path.into_path_buf(),
                    file.source,
                    file.package_root.into_path_buf(),
                    Some(identity),
                    file.origin,
                    file.resolution_stratum,
                    file.dependency_scope,
                )
                .source_id;
            remapped.push((file.source_id, new_id));
        }
        self.retain_selected_sources(|file| {
            remapped
                .binary_search_by_key(&file.source_id.0, |&(old_id, _)| old_id.0)
                .is_err()
        });
        for &(old_id, new_id) in &remapped {
            self.retain_source_rejoin(old_id, new_id)?;
        }
        Ok(remapped)
    }

    pub fn retain_product_dependency_scope<'a>(
        &mut self,
        edges: impl IntoIterator<Item = (PackageKeyIdentity, &'a str, PackageKeyIdentity)>,
    ) {
        for (requester, alias, target) in edges {
            self.product_dependencies
                .get_or_default(requester)
                .insert(Box::from(alias), target);
        }
    }

    pub fn product_dependency_target(
        &self,
        requester: PackageKeyIdentity,
        alias: &str,
    ) -> Option<PackageKeyIdentity> {
        self.product_dependencies
            .get(&requester)?
            .get(alias)
            .copied()
    }

    /// Records the Product package returned by a Build at `root`, so Build
    /// references can resolve declarations and dependencies in that Product.
    pub fn retain_returned_product(
        &mut self,
        root: PathBuf,
        build: PackageKeyIdentity,
        product: PackageKeyIdentity,
    ) {
        self.returned_product = Some(ReturnedBuildProduct {
            root: root.into_boxed_path(),
            build,
            product,
        });
    }

    fn returned_product_for_file(&self, file: &SourceFile) -> Option<&ReturnedBuildProduct> {
        self.returned_product.as_ref().filter(|returned| {
            self.source_is_selected(file.source_id)
                && file.origin == SourceOrigin::User
                && file.dependency_scope == DependencyScope::Build
                && file.package_root == returned.root
                && file.package_identity == Some(returned.build)
        })
    }

    #[cfg(test)]
    fn returned_product_of(&self, occurrence: SourceSpan) -> Option<&ReturnedBuildProduct> {
        let file = self.file_at(occurrence)?;
        self.returned_product_for_file(file)
    }

    #[cfg(test)]
    pub(crate) fn describes_own_product(
        &self,
        reference: SourceSpan,
        declaration: SourceSpan,
    ) -> bool {
        let Some(returned) = self.returned_product_of(reference) else {
            return false;
        };
        self.file_at(declaration).is_some_and(|file| {
            self.source_is_selected(file.source_id)
                && file.origin == SourceOrigin::User
                && file.dependency_scope == DependencyScope::Product
                && file.package_root == returned.root
                && file.package_identity == Some(returned.product)
        })
    }

    /// Returns true if `declaration` is visible in `supplier`'s Product scope.
    pub fn product_description_visible(
        &self,
        supplier: PackageKeyIdentity,
        declaration: &SourceFile,
        public: bool,
    ) -> bool {
        declaration.dependency_scope == DependencyScope::Product
            && self.source_is_selected(declaration.source_id)
            && (declaration.package_identity == Some(supplier)
                || public
                    && (declaration.origin == SourceOrigin::Toolchain
                        && declaration.resolution_stratum == SourceResolutionStratum::Base
                        || self
                            .product_dependencies
                            .get(&supplier)
                            .is_some_and(|edges| {
                                edges
                                    .values()
                                    .any(|target| Some(*target) == declaration.package_identity)
                            })))
    }

    /// Clone this source map with updated bytes for selected authored user files
    /// (used for staged source-rewrite rechecking before committing edits).
    pub fn with_replaced_sources(
        &self,
        overrides: &[(SourceId, source_admission::SlabStr)],
    ) -> Result<Self, String> {
        for (id, _) in overrides {
            let Some(file) = self.get(*id) else {
                return Err(format!("unknown source id {} in staged rewrite", id.0));
            };
            if file.origin != SourceOrigin::User
                || file.resolution_stratum != SourceResolutionStratum::Base
            {
                return Err(format!(
                    "refusing to stage rewrite for non-authored file {}",
                    file.path.display()
                ));
            }
        }
        let mut cloned = self.clone();
        cloned.verified_catalogue = None;
        cloned.has_non_deduplicated_selection = true;
        let local_rows = cloned.files.materialize_local();
        for (id, new_source) in overrides {
            let row = Arc::make_mut(&mut local_rows[id.0]);
            let content_digest = source_provenance::source_content_digest(new_source.as_bytes());
            row.file.source = new_source.clone();
            row.content_digest = content_digest;
            row.digest = Ok(content_digest);
        }
        Ok(cloned)
    }

    pub fn retain_query_dependencies(
        &mut self,
        root: PathBuf,
        dependencies: impl IntoIterator<Item = (String, PackageKeyIdentity)>,
    ) -> Result<(), String> {
        if self.query_dependencies.is_some() {
            return Err("Product query source scope was already supplied".into());
        }
        let mut edges = DependencyEdges::new();
        for (alias, target) in dependencies {
            if edges.insert(alias.into_boxed_str(), target).is_some() {
                return Err("Product query dependency alias is repeated".into());
            }
        }
        self.query_dependencies = Some((root.into_boxed_path(), edges));
        Ok(())
    }

    pub fn product_owner_at(&self, occurrence: SourceSpan) -> Option<PackageKeyIdentity> {
        let file = self.file_at(occurrence)?;
        self.returned_product_for_file(file)
            .map(|returned| returned.product)
            .or(file.package_identity)
    }

    pub fn product_dependency_at(
        &self,
        occurrence: SourceSpan,
        alias: &str,
    ) -> Option<PackageKeyIdentity> {
        self.product_dependencies_at(occurrence)?
            .get(alias)
            .copied()
    }

    pub(crate) fn product_dependencies_at(
        &self,
        occurrence: SourceSpan,
    ) -> Option<&DependencyEdges> {
        let file = self.file_at(occurrence)?;
        if let Some(owner) = self
            .returned_product_for_file(file)
            .map(|returned| returned.product)
            .or(file.package_identity)
        {
            return self.product_dependencies.get(&owner);
        }
        let (root, dependencies) = self.query_dependencies.as_ref()?;
        (file.origin == SourceOrigin::User && file.package_root == *root).then_some(dependencies)
    }

    pub fn add(&mut self, path: PathBuf, source: String) -> &SourceFile {
        let package_root = path
            .parent()
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("."));
        self.add_with_metadata(path, source, package_root, None, SourceOrigin::User)
    }

    pub fn add_with_metadata(
        &mut self,
        path: PathBuf,
        source: String,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
    ) -> &SourceFile {
        self.add_checked_instance(
            path,
            source,
            package_root,
            package_identity,
            origin,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
    }

    pub fn add_checked_instance(
        &mut self,
        path: PathBuf,
        source: impl Into<source_admission::SlabStr>,
        package_root: PathBuf,
        package_identity: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        resolution_stratum: SourceResolutionStratum,
        dependency_scope: DependencyScope,
    ) -> &SourceFile {
        let source = source.into();
        let reused_metadata = origin
            .is_toolchain()
            .then(|| {
                self.files.rposition(|row| {
                    let existing = &row.file;
                    existing.origin == origin
                        && existing.resolution_stratum == resolution_stratum
                        && existing.package_identity == package_identity
                        && existing.source.len() == source.len()
                        && paths_equal(&existing.path, &path)
                        && paths_equal(&existing.package_root, &package_root)
                        && same_source(&existing.source, &source)
                })
            })
            .flatten();
        let source = reused_metadata.map_or(source, |index| {
            self.files
                .get(index)
                .expect("reused toolchain row exists")
                .file
                .source
                .clone()
        });
        let file = SourceFile {
            source_id: SourceId(self.files.len()),
            path: path.into_boxed_path(),
            package_root: package_root.into_boxed_path(),
            package_identity,
            dependency_scope,
            origin,
            resolution_stratum,
            source,
        };
        let source_id = file.source_id;
        let admitted = match reused_metadata {
            Some(index) => {
                let previous = self.files.get(index).expect("reused toolchain row exists");
                AdmittedSource {
                    file,
                    root_hash: previous.root_hash,
                    bundled: previous.bundled,
                    content_digest: previous.content_digest,
                    digest: previous.digest.clone(),
                    logical_filename: previous.logical_filename.clone(),
                }
            }
            None => AdmittedSource::new(file),
        };
        self.files.push(Arc::new(admitted));
        self.verified_catalogue = None;
        self.has_non_deduplicated_selection = true;
        if let SourceSelection::Explicit(selected) = &mut self.selection {
            selected.push(true);
            if let Some(ids) = &mut self.selected_ids {
                ids.push(source_id);
            }
        }
        self.insert_selected_toolchain_identity(source_id);
        &self
            .files
            .get(source_id.0)
            .expect("pushed source row exists")
            .file
    }

    pub fn get(&self, source_id: SourceId) -> Option<&SourceFile> {
        self.files.get(source_id.0).map(|source| &source.file)
    }

    /// Returns the precomputed logical filename for `source_id`, if admitted.
    pub fn logical_filename(&self, source_id: SourceId) -> Option<Result<&str, &str>> {
        self.files
            .get(source_id.0)
            .map(|entry| entry.logical_filename.as_deref().map_err(Box::as_ref))
    }

    /// Returns the recognized bundled core file for `source_id`, if any.
    pub fn bundled_core_file(&self, source_id: SourceId) -> Option<BundledFile> {
        match self.files.get(source_id.0)?.bundled? {
            AdmittedBundledFile::Core(file) => Some(file),
            AdmittedBundledFile::BuildCompanion(_) | AdmittedBundledFile::CompilerLibrary(_) => {
                None
            }
        }
    }

    /// Returns the recognized Build companion file for `source_id`, if any.
    pub fn build_companion_file(&self, source_id: SourceId) -> Option<BuildCompanionFile> {
        match self.files.get(source_id.0)?.bundled? {
            AdmittedBundledFile::BuildCompanion(file) => Some(file),
            AdmittedBundledFile::Core(_) | AdmittedBundledFile::CompilerLibrary(_) => None,
        }
    }

    /// Returns the recognized toolchain compiler library file (`{omega}/compiler/`) for `source_id`, if any.
    pub fn compiler_library_file(&self, source_id: SourceId) -> Option<CompilerLibraryFile> {
        match self.files.get(source_id.0)?.bundled? {
            AdmittedBundledFile::CompilerLibrary(file) => Some(file),
            AdmittedBundledFile::Core(_) | AdmittedBundledFile::BuildCompanion(_) => None,
        }
    }

    pub fn file_at(&self, source_span: SourceSpan) -> Option<&SourceFile> {
        self.get(source_span.source_id)
    }

    pub fn same_package(&self, left: SourceSpan, right: SourceSpan) -> bool {
        if left.source_id == right.source_id {
            return self.get(left.source_id).is_some();
        }
        match (self.file_at(left), self.file_at(right)) {
            (Some(left), Some(right)) => same_package_files(left, right),
            _ => false,
        }
    }

    pub fn same_checked_instance(&self, left: SourceSpan, right: SourceSpan) -> bool {
        if left.source_id == right.source_id {
            return self.get(left.source_id).is_some();
        }
        match (self.file_at(left), self.file_at(right)) {
            (Some(left), Some(right)) => {
                left.dependency_scope == right.dependency_scope && same_package_files(left, right)
            }
            _ => false,
        }
    }

    pub fn reference_can_see_declaration(
        &self,
        reference: SourceSpan,
        declaration: SourceSpan,
    ) -> bool {
        if let SourceSelection::Explicit(_) = &self.selection
            && (!self.source_is_selected(declaration.source_id)
                || (reference.span.start != reference.span.end
                    && !self.source_is_selected(reference.source_id)))
        {
            return false;
        }
        if reference.span.start == reference.span.end {
            return true;
        }
        self.visible_source_pair(reference, declaration)
            .is_some_and(|(reference, declaration)| {
                reference.dependency_scope == declaration.dependency_scope
            })
    }

    pub fn reference_can_see_stratum(
        &self,
        reference: SourceSpan,
        declaration: SourceSpan,
    ) -> bool {
        if reference.span.start == reference.span.end {
            return true;
        }
        self.visible_source_pair(reference, declaration).is_some()
    }

    fn visible_source_pair(
        &self,
        reference: SourceSpan,
        declaration: SourceSpan,
    ) -> Option<(&SourceFile, &SourceFile)> {
        let reference = self.file_at(reference)?;
        let declaration = self.file_at(declaration)?;
        self.reference_can_see_stratum_at(reference, declaration)
            .then_some((reference, declaration))
    }

    fn reference_can_see_stratum_at(
        &self,
        reference: &SourceFile,
        declaration: &SourceFile,
    ) -> bool {
        match declaration.resolution_stratum {
            SourceResolutionStratum::Base => true,
            SourceResolutionStratum::CurrentActivationExtension => {
                reference.dependency_scope == DependencyScope::Product
            }
            SourceResolutionStratum::DependencyActivationExtension => true,
        }
    }

    pub fn len(&self) -> usize {
        self.files.len()
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    pub fn files(&self) -> impl Iterator<Item = &SourceFile> {
        self.files.iter().map(|row| &row.file)
    }

    /*
        This map with every unselected file's path and text removed. Two
        compiles whose selected files, identities and routing agree have equal
        views, whatever else the invocation's catalogue holds.
    */

    pub fn selected_files(&self) -> impl Iterator<Item = &SourceFile> {
        enum SelectedIter<'a> {
            All(
                std::iter::Chain<
                    std::slice::Iter<'a, Arc<AdmittedSource>>,
                    std::slice::Iter<'a, Arc<AdmittedSource>>,
                >,
            ),
            Explicit {
                files: &'a SourceFileRows,
                ids: std::slice::Iter<'a, SourceId>,
            },
        }
        impl<'a> Iterator for SelectedIter<'a> {
            type Item = &'a SourceFile;

            #[inline]
            fn next(&mut self) -> Option<Self::Item> {
                match self {
                    Self::All(iter) => iter.next().map(|row| &row.file),
                    Self::Explicit { files, ids } => ids
                        .next()
                        .map(|id| &files.get(id.0).expect("selected source id in bounds").file),
                }
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                match self {
                    Self::All(iter) => iter.size_hint(),
                    Self::Explicit { ids, .. } => ids.size_hint(),
                }
            }
        }
        match &self.selected_ids {
            Some(ids) => SelectedIter::Explicit {
                files: &self.files,
                ids: ids.iter(),
            },
            None => SelectedIter::All(self.files.iter()),
        }
    }
}

fn same_package_files(left: &SourceFile, right: &SourceFile) -> bool {
    match (left.package_identity, right.package_identity) {
        (Some(left), Some(right)) => left == right,
        (None, None) => left.origin == right.origin && left.package_root == right.package_root,
        _ => false,
    }
}
