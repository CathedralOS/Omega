// Prepares `ImmutableSourceParseCheckpoint` from frozen captures and rejoins `DeferredProductSources` to completed Build outputs and Product entry roots.

use super::imports::{load_imports, load_imports_with_preparse, parse_admitted};
use super::toolchain::append_default_build;
use super::{
    AssembledSyntax, BuildSourceSelection, DeferredProductSources, ImmutableSourceParseCheckpoint,
};
use crate::PackageCompilationInputs;
use crate::source::entry::{CapturedBuildEntry, StageRoots};
use crate::source::source_imports::{
    ImportQueue, PackageImportPhase, SourceStorage, discover_imports, discover_package_imports,
};
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use source_compiler::SourceSyntax;
use source_compiler::representations::declaration_selection::{
    ProductDeclarationRequest, ProductEntryBinding, RootBindingSelection,
};
use std::path::Path;
use std::sync::Arc;

impl Clone for DeferredProductSources {
    fn clone(&self) -> Self {
        Self {
            checkpoint: self.checkpoint.clone_shared(),
        }
    }
}

impl DeferredProductSources {
    pub fn assemble(
        self,
        package_inputs: Option<&PackageCompilationInputs>,
        entries: ProductEntrySources<'_>,
        generated: &[build_consent::build_output::PackageGeneratedSource],
        declarations: &[Arc<ProductDeclarationRequest>],
        build_providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<(usize, AssembledSyntax), Vec<Diagnostic>> {
        self.assemble_with_prepared_closure(
            package_inputs,
            entries,
            generated,
            declarations,
            build_providers,
            timings,
            catalogue,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn assemble_with_prepared_closure(
        self,
        package_inputs: Option<&PackageCompilationInputs>,
        entries: ProductEntrySources<'_>,
        generated: &[build_consent::build_output::PackageGeneratedSource],
        declarations: &[Arc<ProductDeclarationRequest>],
        build_providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
        prepared_closure: Option<PreparedSyntaxClosure>,
    ) -> Result<(usize, AssembledSyntax), Vec<Diagnostic>> {
        let has_generated = !generated.is_empty()
            || package_inputs.is_some_and(|inputs| {
                inputs
                    .dependency_build_handoff_instances()
                    .any(|(_, handoff)| !handoff.sources().is_empty())
            });
        let adopted_closure = prepared_closure.filter(|prepared| {
            !has_generated
                && package_inputs.is_some_and(|inputs| {
                    inputs.compilation_purpose() == prepared.source_inputs.compilation_purpose()
                        && inputs.source_inputs() == prepared.source_inputs.source_inputs()
                })
        });
        if let Some(prepared) = adopted_closure {
            if self.checkpoint.package_source_inputs.is_some() {
                self.checkpoint.validate_child(package_inputs)?;
            }
            let PreparedSyntaxClosure {
                root_path,
                build_source,
                package_imports,
                package_source_inputs,
                roots,
                source_storage,
                imports,
                source_inputs: _,
            } = prepared;
            let checkpoint = ImmutableSourceParseCheckpoint {
                root_path,
                source_storage: Arc::new(SourceStorage::default()),
                build_source,
                package_imports,
                package_source_inputs,
                product_roots: None,
            };
            return checkpoint.assemble_sources_with_prepared_closure(
                package_inputs,
                Some(ProductSourceSelection {
                    roots,
                    generated,
                    entries,
                    declarations,
                }),
                build_providers,
                timings,
                catalogue,
                Some((source_storage, imports)),
            );
        }
        let mut checkpoint = self.checkpoint;
        checkpoint.join_product_inputs(package_inputs, timings, catalogue)?;
        let roots = checkpoint.product_roots.take().ok_or_else(|| {
            vec![
                Diagnostic::error("internal compiler error: incremental Product source state was already consumed")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
            ]
        })?;
        checkpoint.assemble_sources_with_prepared_closure(
            package_inputs,
            Some(ProductSourceSelection {
                roots,
                generated,
                entries,
                declarations,
            }),
            build_providers,
            timings,
            catalogue,
            None,
        )
    }

    /// Assemble the Product's initial import closure concurrently with dependency
    /// handoff opening and retain `(source_storage, imports)` so
    /// `assemble_with_prepared_closure` skips re-walking all files when
    /// `source_inputs` matches and no generated files are present.
    pub fn prepare_syntax_closure(
        self,
        package_inputs: &PackageCompilationInputs,
        entries: ProductEntrySources<'_>,
        generated: &[build_consent::build_output::PackageGeneratedSource],
        declarations: &[Arc<ProductDeclarationRequest>],
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<PreparedSyntaxClosure, Vec<Diagnostic>> {
        let mut checkpoint = self.checkpoint;
        checkpoint.join_product_inputs(Some(package_inputs), timings, catalogue)?;
        let roots = checkpoint.product_roots.take().ok_or_else(|| {
            vec![
                Diagnostic::error(
                    "internal compiler error: incremental Product source state was already consumed",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
            ]
        })?;
        let mut source_storage = Arc::unwrap_or_clone(checkpoint.source_storage);
        let mut imports = ImportQueue::default();
        for source in source_storage.sources.selected_files() {
            imports.mark_loaded(&source.path, source.dependency_scope);
        }
        let selection = ProductSourceSelection {
            roots: Arc::clone(&roots),
            generated,
            entries,
            declarations,
        };
        selection.seed_handoff(
            &mut source_storage,
            &mut imports,
            Some(package_inputs),
            checkpoint
                .build_source
                .is_some_and(|build| build.is_default()),
        )?;
        for request in checkpoint.package_imports.iter() {
            for resolved in
                request.resolve_for_exact_target(package_inputs, &source_storage.sources)?
            {
                imports.enqueue(vec![(resolved.path.clone(), request.importer_scope())])?;
                source_storage.resolved_imports.push(resolved);
            }
        }
        load_imports_with_preparse(
            &mut source_storage,
            &mut imports,
            Some(package_inputs),
            PackageImportPhase::FrozenView,
            timings,
            catalogue,
            true,
        )?;
        Ok(PreparedSyntaxClosure {
            root_path: checkpoint.root_path,
            build_source: checkpoint.build_source,
            package_imports: checkpoint.package_imports,
            package_source_inputs: checkpoint.package_source_inputs,
            roots,
            source_storage,
            imports,
            source_inputs: package_inputs.clone(),
        })
    }
}

/// Retains the joined checkpoint metadata and initial Product import closure
/// assembled concurrently with dependency handoff opening so opening adopts
/// them directly instead of repeating `join_product_inputs` and
/// `load_imports_with_preparse` across every file.
pub struct PreparedSyntaxClosure {
    root_path: std::path::PathBuf,
    build_source: Option<BuildSourceSelection>,
    package_imports: Arc<[crate::source_imports::PendingPackageImport]>,
    package_source_inputs: Option<Arc<crate::PackageCompilationSourceInputs>>,
    roots: Arc<[std::path::PathBuf]>,
    source_storage: SourceStorage,
    imports: ImportQueue,
    source_inputs: PackageCompilationInputs,
}

impl DeferredProductSources {
    /// Assemble only the `Build`-scope sources of this deferred Product so a
    /// Build recheck can run concurrently with dependency handoff waves.
    /// Callers MUST verify `BuildScopeStageInputs::canonical_fingerprint()`
    /// against the full Product assembly before adopting any recheck result.
    pub fn assemble_build_scope_only(
        self,
        package_inputs: Option<&PackageCompilationInputs>,
        build_providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<super::BuildScopeStageInputs, Vec<Diagnostic>> {
        let mut checkpoint = self.checkpoint;
        checkpoint.join_product_inputs(package_inputs, timings, catalogue)?;
        let _ = checkpoint.product_roots.take();
        checkpoint.assemble_build_scope_sources(package_inputs, build_providers, timings, catalogue)
    }
}

/// Roots whose target entry contracts must be available when checking a Product.
#[derive(Default)]
pub struct ProductEntrySources<'a> {
    pub bindings: &'a [ProductEntryBinding], // Target entry bindings whose contract and implementation files must be seeded.
    pub has_registered_tests: bool, // Forces test-runner entry contracts even without an explicit `main` binding.
    pub exclude_product_subject: bool, // Omits unimported validation-subject modules when assembling a narrow Build handoff.
    pub is_shared_library: bool, // Selects shared-library entry contracts instead of executable contracts.
}

pub(super) struct ProductSourceSelection<'a> {
    roots: Arc<[std::path::PathBuf]>, // Product root paths captured at `prepare_in_project` and consumed once here.
    pub(super) generated: &'a [build_consent::build_output::PackageGeneratedSource], // Root package's own Build-generated sources.
    entries: ProductEntrySources<'a>,
    declarations: &'a [Arc<ProductDeclarationRequest>], // Build-evaluated declaration requests whose operand files must enter Product scope.
}

impl ProductSourceSelection<'_> {
    pub(super) const fn includes_product_subject(&self) -> bool {
        !self.entries.exclude_product_subject
    }

    /// Select the Product roots needed for a Build handoff after dependency
    /// Builds have supplied their files. Package-local test groups and
    /// unimported validation-subject modules stay out of the dependency handoff
    /// and are seeded separately when the caller checks the complete package.
    pub(super) fn seed_handoff(
        &self,
        storage: &mut SourceStorage,
        imports: &mut ImportQueue,
        packages: Option<&PackageCompilationInputs>,
        default_build: bool,
    ) -> Result<(), Vec<Diagnostic>> {
        use source_provenance::DependencyScope::Product;
        // Default Build roots select a target after assembly. Admit the
        // candidate entry contracts before resolving any entry; local test
        // groups are seeded separately in `seed_local_tests`.
        crate::source::source_imports::seed_entry_contracts(
            storage,
            imports,
            packages,
            self.entries.bindings,
            default_build,
            self.entries.is_shared_library,
        )?;
        if let Some(named) = &storage.entry
            && named.selected_by(self.entries.bindings)
        {
            imports.seed(named.path.clone(), Product);
        }
        seed_operand_files(
            imports,
            storage,
            packages,
            self.entries.bindings,
            self.declarations,
            false,
        )?;
        if let Some(packages) = packages {
            seed_described_entries(imports, packages, self.entries.bindings);
        }
        for root in self.roots.iter() {
            imports.seed(root.clone(), Product);
        }
        Ok(())
    }

    /// Seed package-local test-runner entry contracts and `builder.tests`
    /// operand files for full-package compilation and review, after handoff
    /// sources have been recorded (`wiki/spec/build/testing.md`).
    pub(super) fn seed_local_tests(
        self,
        storage: &mut SourceStorage,
        imports: &mut ImportQueue,
        packages: Option<&PackageCompilationInputs>,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.entries.has_registered_tests {
            crate::source::source_imports::seed_entry_contracts(
                storage,
                imports,
                packages,
                &[],
                true,
                self.entries.is_shared_library,
            )?;
        }
        seed_operand_files(imports, storage, packages, &[], self.declarations, true)
    }
}

/// Admit the Product instance of each file named by a declaration operand at its Build source.
fn seed_operand_files(
    imports: &mut ImportQueue,
    storage: &mut SourceStorage,
    packages: Option<&PackageCompilationInputs>,
    bindings: &[ProductEntryBinding],
    declarations: &[Arc<ProductDeclarationRequest>],
    only_test_facets: bool,
) -> Result<(), Vec<Diagnostic>> {
    let entry_operands = bindings.iter().flat_map(|binding| {
        let implementation = match &binding.implementation {
            RootBindingSelection::AuthoredPath(path) => Some(path.as_str()),
            RootBindingSelection::Described(_) => None,
        };
        std::iter::once(binding.slot.as_str())
            .chain(implementation)
            .map(|path| (binding.source_span, path))
    });
    let declaration_operands = declarations
        .iter()
        .filter(|request| request.operation.uses_tests_facet() == only_test_facets)
        .flat_map(|request| {
            request
                .operands
                .iter()
                .map(|operand| (operand.source_span, operand.path.as_str()))
        });
    let mut visited: Vec<(source_text::SourceId, &str)> = Vec::new();
    for (span, path) in entry_operands.chain(declaration_operands) {
        let Some(alias) =
            semantic_vocabulary::SourceLocator::parse(path).and_then(|operand| operand.alias)
        else {
            continue;
        };
        let source = storage
            .sources
            .file_at(span)
            .and_then(|source| storage.sources.rejoined_source_id(source))
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("product operand lost its authored Build source")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid)
                        .with_source_span(span),
                ]
            })?;
        if insert_visited_operand(&mut visited, source, alias) {
            let occurrence = source_text::SourceSpan::new(source, span.span);
            for file in crate::source::source_imports::product_file_sources(
                storage, occurrence, alias, packages,
            )? {
                imports.seed(file, source_provenance::DependencyScope::Product);
            }
        }
    }
    Ok(())
}

fn insert_visited_operand<'a>(
    visited: &mut Vec<(source_text::SourceId, &'a str)>,
    source: source_text::SourceId,
    alias: &'a str,
) -> bool {
    if let Some(&(last_source, last_alias)) = visited.last() {
        match last_source
            .0
            .cmp(&source.0)
            .then_with(|| last_alias.cmp(alias))
        {
            std::cmp::Ordering::Less => {
                visited.push((source, alias));
                return true;
            }
            std::cmp::Ordering::Equal => return false,
            std::cmp::Ordering::Greater => {}
        }
    } else {
        visited.push((source, alias));
        return true;
    }
    let last_index = visited.len() - 1;
    match search_sorted_by(
        &visited[..last_index],
        |&(existing_source, existing_alias)| {
            existing_source
                .0
                .cmp(&source.0)
                .then_with(|| existing_alias.cmp(alias))
        },
    ) {
        Ok(_) => false,
        Err(insert_at) => {
            visited.insert(insert_at, (source, alias));
            true
        }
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

fn seed_described_entries(
    imports: &mut ImportQueue,
    packages: &PackageCompilationInputs,
    bindings: &[ProductEntryBinding],
) {
    let mut closure = None;
    for binding in bindings {
        let RootBindingSelection::Described(entry) = &binding.implementation else {
            continue;
        };
        let source = entry.declaration.source();
        let Some(owner) = source.package_identity else {
            continue;
        };
        let capture = packages.source_filesystem();
        if source.origin == source_admission::SourceOrigin::User
            && source.resolution_stratum == source_admission::SourceResolutionStratum::Base
            && source.dependency_scope == source_provenance::DependencyScope::Product
            && packages.package_root(owner) == Some(source.package_root.as_path())
            && packages.package_for_source(&source.path) == Some(owner)
            && closure
                .get_or_insert_with(|| packages.dependency_closure())
                .packages()
                .contains(&owner)
            && capture.has_captured_namespace(&source.package_root)
            && capture.file_bytes_eq(&source.path, source.source.as_bytes())
        {
            imports.seed(source.path.clone(), source.dependency_scope);
        }
    }
}

impl ImmutableSourceParseCheckpoint {
    fn admit_product_inputs(
        &mut self,
        package_inputs: Option<&PackageCompilationInputs>,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.package_source_inputs.is_none()
            && let Some(inputs) = package_inputs
        {
            Arc::make_mut(&mut self.source_storage).join_package_inputs(inputs)?;
            self.package_source_inputs = Some(inputs.source_inputs());
        }
        self.validate_child(package_inputs)
    }

    fn join_product_inputs(
        &mut self,
        package_inputs: Option<&PackageCompilationInputs>,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<(), Vec<Diagnostic>> {
        let Some(inputs) = package_inputs.filter(|_| self.package_source_inputs.is_none()) else {
            return self.validate_child(package_inputs);
        };
        let selected_build = self
            .build_source
            .map(|choice| {
                self.source_storage
                    .sources
                    .get(choice.source_id())
                    .cloned()
                    .map(|file| (choice, file))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "selected Build source disappeared before package join",
                            )
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::SourceAssemblyInvalid,
                            ),
                        ]
                    })
            })
            .transpose()?;
        self.admit_product_inputs(Some(inputs))?;
        let storage = Arc::make_mut(&mut self.source_storage);
        let loaded = storage.reselect_current_sources(&mut catalogue.admission)?;
        storage
            .sources
            .retain_product_dependency_scope(inputs.dependencies());
        let parsed = parse_admitted(storage, loaded.into_iter().collect(), timings, catalogue)?;
        let (discovered, _) =
            discover_package_imports(&parsed, inputs, PackageImportPhase::FrozenView, storage)?;
        storage.attach_parsed(parsed);
        let mut imports = ImportQueue::default();
        for file in storage.sources.selected_files() {
            imports.mark_loaded(&file.path, file.dependency_scope);
        }
        imports.enqueue(discovered)?;
        load_imports(
            storage,
            &mut imports,
            Some(inputs),
            PackageImportPhase::FrozenView,
            timings,
            catalogue,
        )?;
        self.build_source = selected_build
            .map(|(choice, file)| {
                storage
                    .sources
                    .rejoined_source_id(&file)
                    .map(|id| choice.rejoined(id))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "selected Build lost its package-join correspondence",
                            )
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::SourceAssemblyInvalid,
                            ),
                        ]
                    })
            })
            .transpose()?;
        self.package_imports = Arc::from([]);
        Ok(())
    }

    pub fn fork(&mut self) -> Self {
        if let Some(storage) = Arc::get_mut(&mut self.source_storage) {
            storage.syntax_trees.share_pages();
        }
        self.clone_shared()
    }

    pub(super) fn clone_shared(&self) -> Self {
        Self {
            root_path: self.root_path.clone(),
            source_storage: self.source_storage.clone(),
            build_source: self.build_source,
            package_imports: self.package_imports.clone(),
            package_source_inputs: self.package_source_inputs.clone(),
            product_roots: self.product_roots.clone(),
        }
    }

    pub fn root_path(&self) -> &Path {
        &self.root_path
    }

    #[cfg(test)]
    pub fn prepare_from_sources(
        root_path: &Path,
        package_sources: Option<Arc<crate::PackageCompilationSourceInputs>>,
        source_capture: Option<&crate::CapturedLocalSource>,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<Self, Vec<Diagnostic>> {
        let package_inputs = package_sources
            .map(|sources| PackageCompilationInputs::from_parts(sources, Default::default()))
            .transpose()
            .map_err(|errors| {
                errors
                    .into_iter()
                    .map(|error| {
                        Diagnostic::error(error.to_string())
                            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid)
                    })
                    .collect::<Vec<_>>()
            })?;
        Self::prepare(
            CapturedBuildEntry::Initial(root_path),
            package_inputs.as_ref(),
            source_capture,
            timings,
            catalogue,
        )
    }

    pub fn prepare(
        entry: CapturedBuildEntry<'_>,
        package_inputs: Option<&PackageCompilationInputs>,
        source_capture: Option<&crate::CapturedLocalSource>,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::prepare_in_project(
            entry,
            package_inputs,
            source_capture,
            &mut super::ProjectCore::default(),
            timings,
            catalogue,
        )
    }

    /// All members use a single immutable core capture. Each member still
    /// validates its own root and mounts the core in its captured filesystem.
    pub fn prepare_in_project(
        entry: CapturedBuildEntry<'_>,
        package_inputs: Option<&PackageCompilationInputs>,
        source_capture: Option<&crate::CapturedLocalSource>,
        project_core: &mut super::ProjectCore,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<Self, Vec<Diagnostic>> {
        entry.check_capture(package_inputs, source_capture)?;
        let root_path = entry.path();
        let mut source_storage = SourceStorage::prepare(
            root_path,
            package_inputs,
            source_capture,
            project_core,
            &mut catalogue.admission,
        )?;
        if let CapturedBuildEntry::Successor { source_owner, .. } = entry {
            source_storage.build_owner = source_owner.map(|source| source.owner());
        }
        let project = StageRoots::prepare(entry, &mut source_storage, timings)?;
        let predecessors = match entry {
            CapturedBuildEntry::Initial(_) | CapturedBuildEntry::Profile { .. } => &[][..],
            CapturedBuildEntry::Successor {
                previous_build_files,
                ..
            } => previous_build_files,
        };
        let root = source_storage.default_package_root().to_path_buf();
        source_storage.register_package_root(
            &root,
            None,
            predecessors
                .iter()
                .cloned()
                .chain(project.build.iter().map(|(path, _)| path.clone())),
        );
        let mut imports = ImportQueue::default();
        if let Some((path, _)) = &project.build {
            imports.seed(path.clone(), source_provenance::DependencyScope::Build);
        }
        let package_imports = load_imports(
            &mut source_storage,
            &mut imports,
            package_inputs,
            PackageImportPhase::CapturedPrefix,
            timings,
            catalogue,
        )?;
        let build_source = Some(match project.build_entry(&source_storage)? {
            Some(entry) => BuildSourceSelection::authored(entry),
            None => append_default_build(&mut source_storage, timings, catalogue)?,
        });
        Ok(Self {
            root_path: root_path.to_path_buf(),
            source_storage: Arc::new(source_storage),
            build_source,
            package_imports: package_imports.into(),
            package_source_inputs: package_inputs.map(PackageCompilationInputs::source_inputs),
            product_roots: Some(project.product.into()),
        })
    }

    pub(super) fn rejoin_sources(
        &mut self,
        current: &source_compiler::representations::source_inputs::SourceMap,
        package_inputs: Option<&PackageCompilationInputs>,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<(), Vec<Diagnostic>> {
        let previous = &self.source_storage.sources;
        let mut same_coordinates = true;
        let mut selected = Vec::new();
        for file in previous.selected_files() {
            let rejoined = current.rejoined_source_id(file).ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "deferred Product source lost its executed Build correspondence",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
                ]
            })?;
            if rejoined != file.source_id {
                same_coordinates = false;
            }
            selected.push(rejoined);
        }
        if selected.len() > 1 {
            if !selected.is_sorted_by_key(|id| id.0) {
                selected.sort_unstable_by_key(|id| id.0);
            }
            selected.dedup();
        }
        let original_primary = self.source_storage.syntax_trees.primary_source();
        let primary = previous
            .get(original_primary)
            .and_then(|file| current.rejoined_source_id(file))
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "deferred Product parser lost its primary source correspondence",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
                ]
            })?;
        if let Some(build) = self.build_source {
            self.build_source =
                Some(
                    previous
                        .get(build.source_id())
                        .and_then(|file| current.rejoined_source_id(file))
                        .map(|source_id| build.rejoined(source_id))
                        .ok_or_else(|| {
                            vec![Diagnostic::error(
                            "deferred Product lost its authored Build source correspondence",
                        ).with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid)]
                        })?,
                );
        }
        let same_package_inputs = self.package_source_inputs
            == package_inputs.map(PackageCompilationInputs::source_inputs);
        if same_coordinates
            && primary == original_primary
            && same_package_inputs
            && self.package_imports.is_empty()
            && current.source_rejoins().next().is_none()
            && current
                .selected_files()
                .all(|file| previous.get(file.source_id).is_some() || file.origin.is_toolchain())
        {
            // Every checkpoint file kept its exact original `SourceId`, no
            // rejoins occurred, and only toolchain files entered `current`,
            // so the checkpoint's `SourceStorage` is already exact.
            return Ok(());
        }
        let mut sources = current.clone();
        sources.retain_selected_sources(|file| {
            lookup_sorted_by(&selected, |id| id.0.cmp(&file.source_id.0)).is_some()
        });
        if same_coordinates
            && primary == original_primary
            && same_package_inputs
            && sources.selected_files().count() == selected.len()
        {
            Arc::make_mut(&mut self.source_storage).sources = sources;
            return Ok(());
        }
        let loaded = sources
            .selected_files()
            .map(|file| source_admission::LoadedSource {
                source_id: file.source_id,
                path: file.path.clone(),
                source: file.source.clone(),
                origin: Some(file.origin),
                scope: file.dependency_scope,
            })
            .collect::<source_admission::LoadedSources>();
        let storage = Arc::make_mut(&mut self.source_storage);
        storage.sources = sources;
        storage.syntax_trees = SourceSyntax::new(primary);
        storage.source_roots = Default::default();
        storage.resolved_imports.clear();
        let parsed = parse_admitted(storage, loaded, timings, catalogue)?;
        let (discovered, mut requests) = match package_inputs {
            Some(inputs) => discover_package_imports(
                &parsed,
                inputs,
                PackageImportPhase::CapturedPrefix,
                storage,
            )?,
            None => (discover_imports(&parsed, storage)?, Vec::new()),
        };
        storage.attach_parsed(parsed);
        let mut imports = ImportQueue::default();
        for file in storage.sources.selected_files() {
            imports.mark_loaded(&file.path, file.dependency_scope);
        }
        imports.enqueue(discovered)?;
        requests.extend(load_imports(
            storage,
            &mut imports,
            package_inputs,
            PackageImportPhase::CapturedPrefix,
            timings,
            catalogue,
        )?);
        self.package_imports = requests.into();
        Ok(())
    }

    pub(super) fn validate_child(
        &self,
        package_inputs: Option<&PackageCompilationInputs>,
    ) -> Result<(), Vec<Diagnostic>> {
        if package_inputs.map(PackageCompilationInputs::source_inputs) != self.package_source_inputs
        {
            return Err(vec![
                Diagnostic::error(
                    "package source inputs do not match the immutable source checkpoint",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
            ]);
        }
        if let Some(package_inputs) = package_inputs {
            package_inputs.validate_for_compilation_canonical_toolchain(
                &self.root_path,
                &crate::source::source_imports::bundled_core_root_canonical()?,
            )?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::insert_visited_operand;
    use source_text::SourceId;

    #[test]
    fn insert_visited_operand_preserves_sorted_uniqueness_across_tail_and_interior_paths() {
        let mut visited = Vec::new();
        assert!(insert_visited_operand(&mut visited, SourceId(1), "alpha"));
        assert!(!insert_visited_operand(&mut visited, SourceId(1), "alpha"));
        assert!(insert_visited_operand(&mut visited, SourceId(1), "beta"));
        assert!(insert_visited_operand(&mut visited, SourceId(3), "gamma"));
        assert!(!insert_visited_operand(&mut visited, SourceId(1), "beta"));
        assert!(insert_visited_operand(&mut visited, SourceId(2), "delta"));
        assert!(insert_visited_operand(
            &mut visited,
            SourceId(1),
            "aardvark"
        ));
        assert_eq!(
            visited,
            vec![
                (SourceId(1), "aardvark"),
                (SourceId(1), "alpha"),
                (SourceId(1), "beta"),
                (SourceId(2), "delta"),
                (SourceId(3), "gamma"),
            ]
        );
    }
}
