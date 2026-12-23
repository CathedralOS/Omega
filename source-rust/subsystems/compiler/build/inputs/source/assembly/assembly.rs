// We assemble the captured source forest for a Build stage and its deferred
// Product continuation (`ImmutableSourceParseCheckpoint` -> `AssembledSyntax`
// and `DeferredProductSources`). Starting from a frozen `SourceStorage` prefix,
// we fork a shared checkpoint for the deferred Product, admit generated files,
// resolve target-specific package imports and provider source seeds, seed core
// vocabulary and float operations on demand, and append the Build prelude before
// sealing anonymous ownership and sharing parsed syntax pages.

// We stop at a closed, parsed `ParsedStageSources` (`SourceMap`, shared-page
// `SourceSyntax`, and `SourceScopedTopLevelBinding`s) plus `BuildStageSource`
// / `BuildScopeStageInputs` projections. Type checking, Build execution, and
// native lowering belong to `source_compiler` and downstream stages.

// Submodules: `build_entry.rs` mints `BuildSourceSelection`; `checkpoint.rs`
// prepares and rejoins `ImmutableSourceParseCheckpoint` and
// `DeferredProductSources`; `generated.rs` admits dependency-generated files;
// `imports.rs` drives frontier loading and cached parsing; `scoped_sources.rs`
// reselects captures for Product queries and supplied Build libraries;
// `toolchain.rs` seeds default Build, Build prelude, and core vocabulary;
// `tests.rs` verifies cohort isolation and ownership invariants.

mod build_entry;
mod checkpoint;
mod generated;
mod imports;
mod scoped_sources;
#[cfg(test)]
mod tests;
mod toolchain;

pub use crate::source::entry::{CapturedBuildEntry, list_build_profiles};
pub use build_entry::BuildSourceSelection;
pub use checkpoint::{PreparedSyntaxClosure, ProductEntrySources};

use crate::PackageCompilationInputs;
use crate::source::source_imports::{
    GeneratedFiles, ImportQueue, PackageImportPhase, PendingPackageImport, SourceStorage,
    discover_imports, discover_package_imports,
};
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use generated::admit_generated_files;
use imports::{SourceRouting, load_imports, load_imports_with_preparse, parse_admitted};
use std::path::PathBuf;
use std::sync::Arc;
use toolchain::{append_build_prelude, seed_core_vocabulary};

/// The bundled core belongs to one project walk. Keep only the independently
/// captured library here. A package supplied by the caller can never seed it.
#[derive(Clone, Default)]
pub struct ProjectCore {
    /// One installed frontend per walk. Never retains a script or its evaluation.
    pub build_frontend: source_compiler::SourceFrontends,
    capture: Option<crate::CapturedLocalSource>, // Lazily captured bundled core tree, shared across one project walk.
    pub(crate) snapshot_identity: CoreSnapshotIdentity, // Memoized content digest of `capture`.
    pub(crate) core_files: Arc<crate::source::source_imports::SharedCoreFiles>,
    pub(crate) build_library_capture: SharedInstalledCapture, // Memoized capture of the installed Build library.
    pub(crate) build_library_files: Arc<crate::source::source_imports::SharedCoreFiles>,
    pub(crate) logical_inventories: SharedLogicalInventories, // Shared parsed inventories per captured package root.
}

pub(crate) type CoreSnapshotIdentity = Arc<std::sync::OnceLock<Result<[u8; 32], String>>>;
pub(crate) type SharedInstalledCapture = Arc<
    std::sync::OnceLock<
        Result<
            (
                PathBuf,
                Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
            ),
            String,
        >,
    >,
>;

pub(crate) struct SharedLogicalInventoryUnit {
    pub(crate) path: PathBuf,
    pub(crate) declares_operator_family: bool,
    pub(crate) syntax: Option<Arc<source_compiler::RetainedSourceParse>>,
}

pub(crate) struct SharedLogicalInventoryRecord {
    pub(crate) root: PathBuf,
    pub(crate) mount_root: PathBuf,
    pub(crate) tree: Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
    pub(crate) boundaries: Arc<[PathBuf]>, // Discovered `build.omg` subpackage boundaries in the base capture.
    pub(crate) units: Arc<[SharedLogicalInventoryUnit]>,
    pub(crate) by_path: Arc<[u32]>,
    pub(crate) operator_family_indices: Arc<[u32]>, // Indices into `units` where `declares_operator_family` is true.
}

pub(crate) type SharedLogicalInventories =
    Arc<std::sync::RwLock<Vec<SharedLogicalInventoryRecord>>>;

impl ProjectCore {
    /// Populate the shared bundled core capture upfront so cloned handles can
    /// assemble independent dependency Builds concurrently across workers.
    pub fn ensure_core_captured(&mut self) -> Result<(), Vec<Diagnostic>> {
        let core_root = crate::source::source_imports::bundled_core_root()?;
        self.capture(&core_root)?;
        Ok(())
    }

    pub(crate) fn capture(
        &mut self,
        root: &std::path::Path,
    ) -> Result<&crate::CapturedLocalSource, Vec<Diagnostic>> {
        if self.capture.is_none() {
            self.capture = Some(crate::capture_anonymous_compilation_source(root)?);
        }
        Ok(self
            .capture
            .as_ref()
            .expect("a successful core capture is retained"))
    }
}

/// The root capture, selected Build libraries and source map used to check this Build.
#[derive(Clone)]
pub struct BuildStageAcquisition {
    capture: crate::CapturedLocalSource, // Root capture this acquisition belongs to.
    supplied_libraries: Arc<[crate::source_imports::SuppliedBuildLibrary]>, // Caller-supplied Build libraries bound to this capture.
    sources: Arc<source_compiler::representations::source_inputs::SourceMap>, // Exact `SourceMap` identity (`Arc::ptr_eq`) that selected these libraries.
}

impl BuildStageAcquisition {
    /// Caller bindings belong to the particular capture and source map that selected them.
    pub fn supplied_libraries_for_sources(
        &self,
        capture: &crate::CapturedLocalSource,
        sources: &Arc<source_compiler::representations::source_inputs::SourceMap>,
    ) -> Option<Arc<[crate::source_imports::SuppliedBuildLibrary]>> {
        (&self.capture == capture && Arc::ptr_eq(&self.sources, sources))
            .then(|| Arc::clone(&self.supplied_libraries))
    }
}

#[derive(Clone)]
pub struct AssembledSyntax {
    pub parsed: source_compiler::ParsedStageSources,
    pub build_source_acquisition: Option<BuildStageAcquisition>,
    pub anonymous_owner: Option<crate::AnonymousSourceCapture>, // Unbound anonymous capture carried until `Product` sealing.
    pub product_sources: Option<DeferredProductSources>, // Deferred `Product` continuation held during `Build` evaluation.
    pub default_product_entry: Option<source_admission::RetainedDeclaration>,
    pub build_source: Option<BuildSourceSelection>, // Exact authored or compiler-default `Build` source selection.
    pub generated_source_custody: Vec<(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )>, // Admitted dependency-generated sources keyed by `SourceId`.
    pending_build_imports: Vec<source_compiler::PendingBuildImport>,
    pub build_scope_sources: Vec<source_text::SourceId>, // Sorted `SourceId`s owned by the `Build` execution scope.
    /// Sorted `SourceId`s selected before seeding unimported validation-subject modules.
    /// `None` when the subject itself was excluded (so every selected file belongs to the handoff).
    pub handoff_sources: Option<Vec<source_text::SourceId>>,
}

pub(super) fn collect_sorted_source_ids(
    ids: impl Iterator<Item = source_text::SourceId>,
) -> Vec<source_text::SourceId> {
    let mut sorted: Vec<source_text::SourceId> = ids.collect();
    if sorted.len() > 1 {
        if !sorted.is_sorted_by_key(|source_id| source_id.0) {
            sorted.sort_unstable_by_key(|source_id| source_id.0);
        }
        sorted.dedup();
    }
    sorted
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

impl AssembledSyntax {
    /// Sources selected for a Build handoff before seeding unimported
    /// validation-subject modules. Matches `open_pending_for_handoff`.
    pub fn handoff_source_files(&self) -> impl Iterator<Item = &source_admission::SourceFile> {
        self.parsed.files.selected_files().filter(|file| {
            self.handoff_sources.as_ref().is_none_or(|sources| {
                lookup_sorted_by(sources, |id| id.0.cmp(&file.source_id.0)).is_some()
            })
        })
    }

    pub fn build_owner(&self) -> Option<semantic_vocabulary::PackageKeyIdentity> {
        self.parsed
            .files
            .get(self.build_source?.source_id())?
            .package_identity
    }

    /// The Build stage the whole-file check reads before Build runs, with the
    /// root's own files under a check-only owner. `None` when a package graph
    /// already supplies the root's owner.
    pub fn check_only_build_stage_source(
        &self,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<Option<source_compiler::BuildStageSource>, Vec<Diagnostic>> {
        let Some(owner) = &self.anonymous_owner else {
            return Ok(None);
        };
        owner
            .check_only_stage(self.build_stage_source()?, catalogue)
            .map(Some)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
                ]
            })
    }

    pub fn build_stage_source(&self) -> Result<source_compiler::BuildStageSource, Vec<Diagnostic>> {
        let selection = self.build_source.ok_or_else(|| {
            vec![
                Diagnostic::error("Build stage requires a selected declaration")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
            ]
        })?;
        Ok(source_compiler::BuildStageSource {
            parsed: self.parsed.clone(),
            build_sources: self.build_scope_sources.clone(),
            entry: selection.entry(),
            pending_imports: self.pending_build_imports.clone(),
        })
    }

    /// Extract only `Build`-scope files, roots, and bindings from this assembled
    /// stage so a Build recheck never parses or types `Product` files.
    pub fn build_scope_stage_inputs(&self) -> Result<BuildScopeStageInputs, Vec<Diagnostic>> {
        let selection = self.build_source.ok_or_else(|| {
            vec![
                Diagnostic::error("Build stage requires a selected declaration")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
            ]
        })?;
        let mut files = (*self.parsed.files).clone();
        files.retain_selected_sources(|file| {
            file.dependency_scope == source_provenance::DependencyScope::Build
        });
        let files = Arc::new(files);
        let roots = self
            .parsed
            .roots
            .iter()
            .copied()
            .filter(|id| files.source_is_selected(*id))
            .collect();
        let imports = self
            .parsed
            .imports
            .iter()
            .filter(|binding| {
                files.source_is_selected(binding.reference_source())
                    && binding
                        .file_alias_target()
                        .or_else(|| binding.prelude_module_alias())
                        .is_none_or(|(_, target)| files.source_is_selected(target))
            })
            .cloned()
            .collect();
        Ok(BuildScopeStageInputs {
            files,
            roots,
            imports,
            build_sources: self.build_scope_sources.clone(),
            pending_imports: self.pending_build_imports.clone(),
            entry: selection.entry(),
        })
    }
}

/// Build-scope-only source inputs extracted from an assembled stage, ready to
/// parse into a [`source_compiler::BuildStageSource`] without Product files.
#[derive(Clone)]
pub struct BuildScopeStageInputs {
    files: Arc<source_compiler::representations::source_inputs::SourceMap>,
    roots: Vec<source_text::SourceId>,
    imports: Vec<source_compiler::representations::source_symbols::SourceScopedTopLevelBinding>,
    build_sources: Vec<source_text::SourceId>,
    pending_imports: Vec<source_compiler::PendingBuildImport>,
    entry: source_text::SourceSpan,
}

impl BuildScopeStageInputs {
    pub fn files(&self) -> &Arc<source_compiler::representations::source_inputs::SourceMap> {
        &self.files
    }

    /// Canonical content-and-structure fingerprint independent of numeric
    /// `SourceId` assignment, used to fail-closed verify whether a speculative
    /// Build recheck observed the exact same `Build`-scope inputs as the full
    /// Product assembly.
    pub fn canonical_fingerprint(&self) -> [u8; 32] {
        let mut selected: Vec<_> = self.files.selected_files().collect();
        selected.sort_unstable_by(|left, right| {
            left.path
                .cmp(&right.path)
                .then_with(|| left.package_root.cmp(&right.package_root))
                .then_with(|| left.package_identity.cmp(&right.package_identity))
                .then_with(|| (left.origin as u8).cmp(&(right.origin as u8)))
                .then_with(|| {
                    (left.resolution_stratum as u8).cmp(&(right.resolution_stratum as u8))
                })
                .then_with(|| left.dependency_scope.cmp(&right.dependency_scope))
                .then_with(|| left.source_id.0.cmp(&right.source_id.0))
        });
        let mut id_to_canonical: Vec<(usize, usize)> = selected
            .iter()
            .enumerate()
            .map(|(canonical, file)| (file.source_id.0, canonical))
            .collect();
        id_to_canonical.sort_unstable_by_key(|&(source_id, _)| source_id);
        let map_id = |id: source_text::SourceId| -> usize {
            id_to_canonical
                .binary_search_by_key(&id.0, |&(source_id, _)| source_id)
                .map(|slot| id_to_canonical[slot].1)
                .unwrap_or(usize::MAX)
        };

        let mut hasher = wire::crypto::blake3::Hasher::new();
        hasher.update(b"omega.build_scope_stage_inputs.v1\0");
        hasher.update(&(selected.len() as u64).to_le_bytes());
        for file in &selected {
            let path_bytes = file.path.as_os_str().as_encoded_bytes();
            hasher.update(&(path_bytes.len() as u64).to_le_bytes());
            hasher.update(path_bytes);
            let root_bytes = file.package_root.as_os_str().as_encoded_bytes();
            hasher.update(&(root_bytes.len() as u64).to_le_bytes());
            hasher.update(root_bytes);
            match file.package_identity {
                Some(identity) => {
                    hasher.update(&[1]);
                    hasher.update(&identity.digest());
                }
                None => {
                    hasher.update(&[0]);
                }
            }
            hasher.update(&[
                file.origin as u8,
                file.resolution_stratum as u8,
                file.dependency_scope as u8,
            ]);
            hasher.update(&(file.source.len() as u64).to_le_bytes());
            hasher.update(file.source.as_bytes());
        }
        hasher.update(&(self.roots.len() as u64).to_le_bytes());
        for &root in &self.roots {
            hasher.update(&(map_id(root) as u64).to_le_bytes());
        }
        hasher.update(&(self.build_sources.len() as u64).to_le_bytes());
        for &source in &self.build_sources {
            hasher.update(&(map_id(source) as u64).to_le_bytes());
        }
        hasher.update(&(map_id(self.entry.source_id) as u64).to_le_bytes());
        hasher.update(&(self.entry.span.start as u64).to_le_bytes());
        hasher.update(&(self.entry.span.end as u64).to_le_bytes());
        hasher.update(&(self.pending_imports.len() as u64).to_le_bytes());
        for pending in &self.pending_imports {
            hasher.update(&(map_id(pending.source) as u64).to_le_bytes());
            hasher.update(&(pending.span.start as u64).to_le_bytes());
            hasher.update(&(pending.span.end as u64).to_le_bytes());
            if let Some(root) = &pending.target.root {
                hasher.update(&[1]);
                hasher.update(&(root.len() as u64).to_le_bytes());
                hasher.update(root.as_bytes());
            } else {
                hasher.update(&[0]);
            }
            hasher.update(&(pending.target.path.len() as u64).to_le_bytes());
            hasher.update(pending.target.path.as_bytes());
            hasher.update(&(pending.target.alias.len() as u64).to_le_bytes());
            hasher.update(pending.target.alias.as_bytes());
            hasher.update(&(pending.declarations.len() as u64).to_le_bytes());
            for decl in &pending.declarations {
                hasher.update(&(decl.start as u64).to_le_bytes());
                hasher.update(&(decl.end as u64).to_le_bytes());
            }
        }
        let mut remapped_imports = self.imports.clone();
        for binding in &mut remapped_imports {
            binding.remap_sources(|id| source_text::SourceId(map_id(id)));
        }
        if let Ok(encoded) =
            record_storage::encode(&remapped_imports, record_storage::RecordLimits::default())
        {
            hasher.update(&(encoded.len() as u64).to_le_bytes());
            hasher.update(&encoded);
        } else {
            // Fail closed by mixing an unmatchable nonce if encoding ever fails.
            hasher.update(b"encode-failed");
        }
        *hasher.finalize().as_bytes()
    }

    pub fn prepare(
        self,
        timings: &mut CompileTimings,
    ) -> Result<source_compiler::BuildStageSource, Vec<Diagnostic>> {
        let loaded: source_admission::LoadedSources = self
            .files
            .selected_files()
            .map(|file| source_admission::LoadedSource {
                source_id: file.source_id,
                path: file.path.clone(),
                source: Arc::clone(&file.source),
                origin: Some(file.origin),
                scope: file.dependency_scope,
            })
            .collect();
        let mut syntax = source_compiler::SourceSyntax::new(self.entry.source_id);
        source_compiler::SourceInput(loaded).append_with_toolchain_store(&mut syntax, timings)?;
        syntax.share_pages();
        Ok(source_compiler::BuildStageSource {
            parsed: source_compiler::ParsedStageSources {
                syntax,
                files: self.files,
                roots: self.roots,
                imports: self.imports,
            },
            build_sources: self.build_sources,
            entry: self.entry,
            pending_imports: self.pending_imports,
        })
    }
}

#[derive(record_storage::Record)]
pub struct ImmutableSourceParseCheckpoint {
    root_path: PathBuf, // Entry path used to validate child package inputs.
    source_storage: Arc<SourceStorage>, // Frozen captured prefix shared via `Arc` across target forks.
    build_source: Option<BuildSourceSelection>, // Authored or compiler-default Build entry selected at prepare time.
    package_imports: Arc<[PendingPackageImport]>, // Cross-package imports deferred until target-specific `PackageCompilationInputs` arrive.
    package_source_inputs: Option<Arc<crate::PackageCompilationSourceInputs>>, // Must match child `PackageCompilationInputs::source_inputs()` on `assemble`.
    product_roots: Option<Arc<[PathBuf]>>, // `Some` before Product assembly; taken once when `DeferredProductSources::assemble` runs.
}

#[derive(record_storage::Record)]
pub struct DeferredProductSources {
    checkpoint: ImmutableSourceParseCheckpoint,
}

impl ImmutableSourceParseCheckpoint {
    pub fn assemble(
        self,
        package_inputs: Option<&PackageCompilationInputs>,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<(usize, AssembledSyntax), Vec<Diagnostic>> {
        self.validate_child(package_inputs)?;
        self.assemble_sources(package_inputs, None, providers, timings, catalogue)
    }

    fn assemble_sources(
        self,
        package_inputs: Option<&PackageCompilationInputs>,
        product: Option<checkpoint::ProductSourceSelection<'_>>,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<(usize, AssembledSyntax), Vec<Diagnostic>> {
        self.assemble_sources_with_prepared_closure(
            package_inputs,
            product,
            providers,
            timings,
            catalogue,
            None,
        )
    }

    fn assemble_sources_with_prepared_closure(
        mut self,
        package_inputs: Option<&PackageCompilationInputs>,
        product: Option<checkpoint::ProductSourceSelection<'_>>,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
        adopted_closure: Option<(SourceStorage, ImportQueue)>,
    ) -> Result<(usize, AssembledSyntax), Vec<Diagnostic>> {
        let deferred_product = self.product_roots.is_some().then(|| self.fork());
        let source_scope = if deferred_product.is_some() {
            source_provenance::DependencyScope::Build
        } else {
            source_provenance::DependencyScope::Product
        };
        let own_files = product
            .as_ref()
            .map_or(&[][..], |product| product.generated);
        let seed_product_subject = deferred_product.is_none()
            && package_inputs.is_some()
            && product
                .as_ref()
                .is_some_and(checkpoint::ProductSourceSelection::includes_product_subject);
        let (mut source_storage, mut imports, generated_source_custody, adopted) =
            if let Some((source_storage, imports)) = adopted_closure {
                (source_storage, imports, Vec::new(), true)
            } else {
                let mut source_storage = Arc::unwrap_or_clone(self.source_storage);
                let mut imports = ImportQueue::default();
                for source in source_storage.sources.selected_files() {
                    imports.mark_loaded(&source.path, source.dependency_scope);
                }
                let generated_source_custody = match package_inputs {
                    Some(package_inputs) => admit_generated_files(
                        &mut source_storage,
                        &mut imports,
                        GeneratedFiles::for_package(package_inputs, own_files, source_scope)?,
                        SourceRouting::Compilation {
                            package_inputs: Some(package_inputs),
                            phase: PackageImportPhase::FrozenView,
                        },
                        timings,
                        catalogue,
                    )?,
                    None if !own_files.is_empty() => {
                        return Err(vec![Diagnostic::error(
                        "generated-source final compilation requires package-aware source custody",
                    ).with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid)]);
                    }
                    None => Vec::new(),
                };
                if let Some(product) = &product {
                    product.seed_handoff(
                        &mut source_storage,
                        &mut imports,
                        package_inputs,
                        self.build_source.is_some_and(|build| build.is_default()),
                    )?;
                }
                (source_storage, imports, generated_source_custody, false)
            };
        macro_rules! load_phase {
            ($phase:expr) => {
                load_imports(
                    &mut source_storage,
                    &mut imports,
                    package_inputs,
                    $phase,
                    timings,
                    catalogue,
                )
            };
        }
        let mut verified_selection_sources = crate::package::VerifiedSourceTable::default();
        let mut last_selection_seed_count: Option<usize> = None;
        let load_selection_seeds =
            |source_storage: &mut SourceStorage,
             imports: &mut ImportQueue,
             verified_selection_sources: &mut crate::package::VerifiedSourceTable,
             last_selection_seed_count: &mut Option<usize>,
             timings: &mut CompileTimings,
             catalogue: &mut source_compiler::CompilationSources|
             -> Result<(), Vec<Diagnostic>> {
                let Some(inputs) = package_inputs else {
                    return Ok(());
                };
                let current_selected_count = source_storage.sources.selected_files().count();
                if *last_selection_seed_count == Some(current_selected_count) {
                    return Ok(());
                }
                loop {
                    let seeds = inputs.product_selection_source_seeds_in_filesystem(
                        Some(&source_storage.sources),
                        &source_storage.filesystem,
                        verified_selection_sources,
                    )?;
                    let mut added = false;
                    let selected_product_paths: Vec<&std::path::Path> = if seeds.is_empty() {
                        Vec::new()
                    } else {
                        let mut paths: Vec<&std::path::Path> = source_storage
                            .sources
                            .selected_files()
                            .filter(|file| {
                                file.dependency_scope == source_provenance::DependencyScope::Product
                            })
                            .map(|file| file.path.as_path())
                            .collect();
                        paths.sort_unstable();
                        paths
                    };
                    for seed in seeds {
                        let already_selected = imports
                            .contains(&seed, source_provenance::DependencyScope::Product)
                            || selected_product_paths
                                .binary_search(&seed.as_path())
                                .is_ok();
                        if !already_selected {
                            imports.seed(seed, source_provenance::DependencyScope::Product);
                            added = true;
                        }
                    }
                    if !added {
                        *last_selection_seed_count =
                            Some(source_storage.sources.selected_files().count());
                        return Ok(());
                    }
                    load_imports(
                        source_storage,
                        imports,
                        package_inputs,
                        PackageImportPhase::FrozenView,
                        timings,
                        catalogue,
                    )?;
                }
            };
        if !adopted {
            if let Some(package_inputs) = package_inputs {
                for request in self.package_imports.iter() {
                    for resolved in request
                        .resolve_for_exact_target(package_inputs, &source_storage.sources)
                        .map_err(|mut diagnostics| {
                            crate::attribute_diagnostics(
                                &mut diagnostics,
                                &source_storage.sources,
                                Some(package_inputs),
                            );
                            diagnostics
                        })?
                    {
                        imports.enqueue(vec![(resolved.path.clone(), request.importer_scope())])?;
                        source_storage.resolved_imports.push(resolved);
                    }
                }
            }
            load_imports_with_preparse(
                &mut source_storage,
                &mut imports,
                package_inputs,
                PackageImportPhase::FrozenView,
                timings,
                catalogue,
                true,
            )?;
        }
        imports::load_provider_sources(
            &mut source_storage,
            &mut imports,
            imports::SourceRouting::Compilation {
                package_inputs,
                phase: PackageImportPhase::FrozenView,
            },
            providers,
            timings,
            catalogue,
        )?;
        if deferred_product.is_none() {
            load_selection_seeds(
                &mut source_storage,
                &mut imports,
                &mut verified_selection_sources,
                &mut last_selection_seed_count,
                timings,
                catalogue,
            )?;
        }
        let core_root = crate::source::source_imports::bundled_core_root()?;
        seed_core_vocabulary(&mut imports, &core_root, source_scope);
        // Final Product assembly still retains Build-scope sources so Build
        // recheck can rejoin and verify the Build entry's bodies; keep the
        // Build-scope core catalog cohort present alongside Product's.
        if source_scope != source_provenance::DependencyScope::Build
            && source_storage
                .sources
                .selected_files()
                .any(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
        {
            seed_core_vocabulary(
                &mut imports,
                &core_root,
                source_provenance::DependencyScope::Build,
            );
        }
        load_phase!(PackageImportPhase::FrozenView)?;
        let mut handoff_sources = seed_product_subject.then(|| {
            collect_sorted_source_ids(
                source_storage
                    .sources
                    .selected_files()
                    .map(|file| file.source_id),
            )
        });
        if seed_product_subject {
            if let Some(product) = product {
                product.seed_local_tests(&mut source_storage, &mut imports, package_inputs)?;
            }
            for path in source_storage.product_subject_sources(catalogue)? {
                imports.seed(path, source_provenance::DependencyScope::Product);
            }
            load_phase!(PackageImportPhase::FrozenView)?;
            load_selection_seeds(
                &mut source_storage,
                &mut imports,
                &mut verified_selection_sources,
                &mut last_selection_seed_count,
                timings,
                catalogue,
            )?;
        }
        if deferred_product.is_none() && source_storage.seal_product_owner()? {
            handoff_sources = None;
            let loaded = source_storage.reselect_current_sources(&mut catalogue.admission)?;
            if let Some(inputs) = package_inputs {
                source_storage
                    .sources
                    .retain_product_dependency_scope(inputs.dependencies());
            }
            let parsed = parse_admitted(
                &mut source_storage,
                loaded.into_iter().collect(),
                timings,
                catalogue,
            )?;
            let discovered = match package_inputs {
                Some(inputs) => {
                    discover_package_imports(
                        &parsed,
                        inputs,
                        PackageImportPhase::FrozenView,
                        &mut source_storage,
                    )?
                    .0
                }
                None => discover_imports(&parsed, &mut source_storage)?,
            };
            source_storage.attach_parsed(parsed);
            imports.enqueue(discovered)?;
            load_phase!(PackageImportPhase::FrozenView)?;
        }
        if let Some(original) = self.build_source {
            let file = source_storage
                .sources
                .get(original.source_id())
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error("source preparation lost its authored Build source")
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::SourceAssemblyInvalid,
                            ),
                    ]
                })?;
            self.build_source = Some(
                source_storage
                    .sources
                    .rejoined_source_id(file)
                    .map(|source_id| original.rejoined(source_id))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "selected Build source has no admitted consumer correspondence",
                            )
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::SourceAssemblyInvalid,
                            ),
                        ]
                    })?,
            );
        }
        let product_sources = deferred_product
            .map(|mut checkpoint| {
                checkpoint.rejoin_sources(
                    &source_storage.sources,
                    package_inputs,
                    timings,
                    catalogue,
                )?;
                Ok::<_, Vec<Diagnostic>>(DeferredProductSources { checkpoint })
            })
            .transpose()?;
        let before_prelude = handoff_sources.as_ref().map(|_| {
            collect_sorted_source_ids(
                source_storage
                    .sources
                    .selected_files()
                    .map(|file| file.source_id),
            )
        });
        let mut source_scoped_top_level_bindings = append_build_prelude(
            &mut source_storage,
            &mut imports,
            SourceRouting::Compilation {
                package_inputs,
                phase: PackageImportPhase::FrozenView,
            },
            self.build_source,
            timings,
            catalogue,
        )?;
        if let (Some(handoff), Some(before)) = (&mut handoff_sources, before_prelude) {
            let mut appended = false;
            for file in source_storage.sources.selected_files() {
                if lookup_sorted_by(&before, |id| id.0.cmp(&file.source_id.0)).is_none() {
                    handoff.push(file.source_id);
                    appended = true;
                }
            }
            if appended && handoff.len() > 1 {
                if !handoff.is_sorted_by_key(|source_id| source_id.0) {
                    handoff.sort_unstable_by_key(|source_id| source_id.0);
                }
                handoff.dedup();
            }
        }
        source_scoped_top_level_bindings.extend(
            crate::source::source_imports::retain_import_bindings(&source_storage, None)?,
        );
        let pending_build_imports =
            crate::source::source_imports::pending_build_imports(&source_storage);
        let root_sources = source_storage.root_sources();
        let source_file_count = source_storage.file_count();
        let build_scope_sources = collect_sorted_source_ids(
            source_storage
                .sources
                .selected_files()
                .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
                .map(|file| file.source_id),
        );
        let capture = source_storage.retain_anonymous_owner(&generated_source_custody)?;
        let (sources, anonymous_owner) = match capture {
            Some(capture) => (capture.sources().clone(), Some(capture)),
            None => (Arc::new(source_storage.sources), None),
        };
        let default_product_entry = match (&source_storage.entry, self.build_source) {
            (Some(named), Some(build)) if build.is_default() => named.product_main(&sources)?,
            _ => None,
        };
        source_storage.syntax_trees.share_pages();
        let syntax = AssembledSyntax {
            parsed: source_compiler::ParsedStageSources {
                roots: root_sources,
                syntax: source_storage.syntax_trees,
                files: Arc::clone(&sources),
                imports: source_scoped_top_level_bindings,
            },
            build_source_acquisition: None,
            anonymous_owner,
            product_sources,
            default_product_entry,
            build_source: self.build_source,
            generated_source_custody,
            build_scope_sources,
            handoff_sources,
            pending_build_imports,
        };
        Ok((source_file_count, syntax))
    }

    /// Assemble only `Build`-scope sources (providers, Build-scope core
    /// vocabulary, and Build prelude) without loading Product-scope files.
    pub(super) fn assemble_build_scope_sources(
        mut self,
        package_inputs: Option<&PackageCompilationInputs>,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
        catalogue: &mut source_compiler::CompilationSources,
    ) -> Result<BuildScopeStageInputs, Vec<Diagnostic>> {
        let mut source_storage = Arc::unwrap_or_clone(self.source_storage);
        let mut imports = ImportQueue::default();
        for source in source_storage.sources.selected_files() {
            imports.mark_loaded(&source.path, source.dependency_scope);
        }
        imports::load_provider_sources(
            &mut source_storage,
            &mut imports,
            imports::SourceRouting::Compilation {
                package_inputs,
                phase: PackageImportPhase::FrozenView,
            },
            providers,
            timings,
            catalogue,
        )?;
        let core_root = crate::source::source_imports::bundled_core_root()?;
        if source_storage
            .sources
            .selected_files()
            .any(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
        {
            seed_core_vocabulary(
                &mut imports,
                &core_root,
                source_provenance::DependencyScope::Build,
            );
        }
        load_imports(
            &mut source_storage,
            &mut imports,
            package_inputs,
            PackageImportPhase::FrozenView,
            timings,
            catalogue,
        )?;
        if let Some(original) = self.build_source {
            let file = source_storage
                .sources
                .get(original.source_id())
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error("source preparation lost its authored Build source")
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::SourceAssemblyInvalid,
                            ),
                    ]
                })?;
            self.build_source = Some(
                source_storage
                    .sources
                    .rejoined_source_id(file)
                    .map(|source_id| original.rejoined(source_id))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "selected Build source has no admitted consumer correspondence",
                            )
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::SourceAssemblyInvalid,
                            ),
                        ]
                    })?,
            );
        }
        let mut source_scoped_top_level_bindings = append_build_prelude(
            &mut source_storage,
            &mut imports,
            SourceRouting::Compilation {
                package_inputs,
                phase: PackageImportPhase::FrozenView,
            },
            self.build_source,
            timings,
            catalogue,
        )?;
        source_scoped_top_level_bindings.extend(
            crate::source::source_imports::retain_import_bindings(&source_storage, None)?,
        );
        let pending_build_imports =
            crate::source::source_imports::pending_build_imports(&source_storage);
        let root_sources = source_storage.root_sources();
        let build_scope_sources = collect_sorted_source_ids(
            source_storage
                .sources
                .selected_files()
                .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
                .map(|file| file.source_id),
        );
        let selection = self.build_source.ok_or_else(|| {
            vec![
                Diagnostic::error("Build stage requires a selected declaration")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::SourceAssemblyInvalid),
            ]
        })?;
        let mut files = source_storage.sources;
        files.retain_selected_sources(|file| {
            file.dependency_scope == source_provenance::DependencyScope::Build
        });
        let files = Arc::new(files);
        let roots = root_sources
            .into_iter()
            .filter(|id| files.source_is_selected(*id))
            .collect();
        let imports = source_scoped_top_level_bindings
            .into_iter()
            .filter(|binding| {
                files.source_is_selected(binding.reference_source())
                    && binding
                        .file_alias_target()
                        .or_else(|| binding.prelude_module_alias())
                        .is_none_or(|(_, target)| files.source_is_selected(target))
            })
            .collect();
        Ok(BuildScopeStageInputs {
            files,
            roots,
            imports,
            build_sources: build_scope_sources,
            pending_imports: pending_build_imports,
            entry: selection.entry(),
        })
    }
}
