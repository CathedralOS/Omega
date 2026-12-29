// Bundles parsed stage syntax, admitted source maps, root IDs, and import bindings for one Build or Product compilation.

use crate::source_inputs::SourceMap;
use crate::source_symbols::SourceScopedTopLevelBinding;
use crate::{CompilationSources, CompileTimings, SourceInput, SourceSyntax};
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_files::{LoadedSource, LoadedSources};
use source_text::SourceId;
use std::sync::Arc;

#[derive(Default, Clone)]
pub struct ParsedStageSources {
    pub syntax: SourceSyntax, // May hold deferred units until `into_side_table_request` materializes them.
    pub files: Arc<SourceMap>, // Admitted source files; every entry in `roots` must be selected here.
    pub roots: Vec<SourceId>, // Non-empty for any `parse*` result; `roots[0]` seeds the initial primary source.
    pub imports: Vec<SourceScopedTopLevelBinding>, // Pre-wired top-level import bindings for Stage 02 resolution.
}

impl ParsedStageSources {
    /// Parse an independently acquired capture through the numbered source stages.
    pub fn parse(
        files: Arc<SourceMap>,
        roots: Vec<SourceId>,
        imports: Vec<SourceScopedTopLevelBinding>,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::parse_using(files, roots, imports, |input, syntax, timings| {
            input.append_with_toolchain_store(syntax, timings)
        })
    }

    /// Parse a new source selection with the current invocation's toolchain units.
    pub fn parse_in_compilation(
        files: Arc<SourceMap>,
        roots: Vec<SourceId>,
        imports: Vec<SourceScopedTopLevelBinding>,
        catalogue: &mut CompilationSources,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::parse_using(files, roots, imports, |input, syntax, timings| {
            let files = input.0.sources.span_or_empty(input.0.batch);
            let retained = catalogue.toolchain_parsed_units(files, timings)?;
            input.append_reusing_arcs(syntax, timings, retained)
        })
    }

    fn parse_using(
        files: Arc<SourceMap>,
        roots: Vec<SourceId>,
        imports: Vec<SourceScopedTopLevelBinding>,
        append: impl FnOnce(
            SourceInput,
            &mut SourceSyntax,
            &mut CompileTimings,
        ) -> Result<crate::ParsedSourceBatch, Vec<Diagnostic>>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let primary = roots.first().copied().ok_or_else(|| {
            vec![
                Diagnostic::error("stage has no root source")
                    .with_refusal_kind(DriverRefusalKind::MissingRootSource),
            ]
        })?;
        let loaded: LoadedSources = files
            .selected_files()
            .map(|file| LoadedSource {
                source_id: file.source_id,
                path: file.path.clone(),
                source: file.source.clone(),
                origin: Some(file.origin),
                scope: file.dependency_scope,
            })
            .collect();
        let mut syntax = SourceSyntax::new(primary);
        append(
            SourceInput(loaded),
            &mut syntax,
            &mut CompileTimings::default(),
        )?;
        Ok(Self {
            syntax,
            files,
            roots,
            imports,
        })
    }

    fn require_selected_roots(&self, primary: SourceId) -> Result<(), Vec<Diagnostic>> {
        if self.files.source_is_selected(primary)
            && self
                .roots
                .iter()
                .all(|id| self.files.source_is_selected(*id))
        {
            return Ok(());
        }
        Err(vec![
            Diagnostic::error("stage root is outside its selected sources")
                .with_refusal_kind(DriverRefusalKind::UnselectedStageRoot),
        ])
    }

    /// Project the same Build-query headers for eager and deferred sources.
    /// Source identities come from admission, never from a discovery page.
    pub fn declaration_headers(
        &self,
        primary: SourceId,
    ) -> Result<impl Iterator<Item = crate::DeclarationHeader<'_>>, Vec<Diagnostic>> {
        self.require_selected_roots(primary)?;
        let syntax = self.syntax.trees.as_ref();
        let materialized = syntax
            .root_items()
            .filter_map(move |item| crate::DeclarationHeader::from_item(syntax, item));
        let deferred = self
            .syntax
            .deferred
            .iter()
            .flat_map(|file| file.unit.declarations(file.id));
        Ok(materialized.chain(deferred))
    }

    /// Convert parsed stage sources directly into an additive side-table pipeline
    /// request over frozen `SyntaxTrees`, bypassing `SymbolResolvedTrees` and `TypedTrees`.
    pub fn into_side_table_request(
        mut self,
        primary: SourceId,
    ) -> Result<crate::driver::side_table_pipeline::SideTablePipelineRequest, Vec<Diagnostic>> {
        self.require_selected_roots(primary)?;
        self.syntax.set_primary_source(primary);
        if !self.syntax.deferred.is_empty() {
            self.syntax
                .materialize_all_deferred(&mut CompileTimings::default())?;
        }
        let syntax = Arc::unwrap_or_clone(self.syntax.trees);
        Ok(
            crate::driver::side_table_pipeline::SideTablePipelineRequest {
                resolution: syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
                    syntax,
                    sources: Some(self.files),
                    top_level_bindings: self.imports,
                },
                imported_interfaces: Vec::new(),
                specialization_requests: Vec::new(),
                compile_time_requests: Vec::new(),
                entry_specialization: None,
                entry_machine_name: None,
                entry_binding: None,
                optimization: Default::default(),
                proof_policy: Default::default(),
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    #[test]
    fn parsed_stage_sources_into_side_table_request_checks_without_typed_trees() {
        let mut files = SourceMap::default();
        let entry_id = files
            .add_with_metadata(
                PathBuf::from("main.omg"),
                "machine main() -> u64 reaches none { 42 }".to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let parsed = ParsedStageSources::parse(Arc::new(files), vec![entry_id], Vec::new())
            .expect("stage sources parse cleanly");

        // Unselected primary source fails closed with UnselectedStageRoot.
        let unselected = SourceId(999);
        let refusal = parsed
            .clone()
            .into_side_table_request(unselected)
            .err()
            .expect("unselected primary source must fail closed");
        assert_eq!(
            refusal[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::UnselectedStageRoot
            ))
        );

        assert!(parsed.declaration_headers(unselected).is_err());

        // Reading retained parses in place names the same declarations at the
        // same admitted spans as the assembled forest.
        let named = |syntax: &syntax_trees::SyntaxTrees, item: &syntax_trees::item::Item| {
            let machine = item.as_machine().expect("the fixture declares machines");
            (
                machine.name.as_str(syntax).to_owned(),
                machine.name.source_span(),
            )
        };
        let deferred = ParsedStageSources::parse_using(
            Arc::clone(&parsed.files),
            vec![entry_id],
            Vec::new(),
            |input, syntax, timings| {
                let retained = SourceInput(input.0.clone())
                    .into_parsed_units(timings)?
                    .into_iter()
                    .map(|unit| Some(Arc::new(unit)))
                    .collect();
                input.append_reusing_arcs(syntax, timings, retained)
            },
        )
        .expect("retained stage sources parse cleanly");
        assert!(!deferred.syntax.deferred.is_empty());
        let in_place: Vec<_> = deferred
            .declaration_headers(entry_id)
            .expect("selected primary source")
            .map(|header| (header.name.to_owned(), header.span))
            .collect();

        let request = parsed
            .into_side_table_request(entry_id)
            .expect("selected primary source builds side-table request");
        let assembled = &request.resolution.syntax;
        assert_eq!(
            in_place,
            assembled
                .root_items()
                .map(|item| named(assembled, item))
                .collect::<Vec<_>>()
        );
        let checked = crate::driver::side_table_pipeline::check_syntax_via_side_tables(request)
            .expect("side-table request checks cleanly without TypedTrees");
        assert!(checked.checked.checked_instruction_count() > 0);
    }

    #[test]
    fn shared_parsed_table_isolates_admission_and_build_catalog() {
        let parent = SourcePreparation::default();
        let mut parent_selection = parent.catalogue().unwrap().admission.begin_selection();
        let parent_id = parent
            .catalogue()
            .unwrap()
            .admission
            .admit_checked_instance(
                &mut parent_selection,
                PathBuf::from("parent/main.omg"),
                "data Parent {}",
                PathBuf::from("parent"),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .unwrap()
            .source_id;
        let _ = parent.build_catalog.set(Vec::new());

        let loaded = LoadedSource {
            source_id: parent_id,
            path: PathBuf::from("shared/unit.omg").into_boxed_path(),
            source: source_files::SlabStr::from("data Shared {}"),
            ..Default::default()
        };
        let parent_unit = parent
            .catalogue()
            .unwrap()
            .parsed_units(
                std::slice::from_ref(&loaded),
                &mut CompileTimings::default(),
            )
            .unwrap()
            .pop()
            .unwrap();

        let child = parent.with_shared_parsed_table();
        // Child starts with isolated source IDs and an unset build_catalog.
        assert_eq!(child.catalogue().unwrap().admission.len(), 0);
        assert!(child.build_catalog.get().is_none());
        // Child reuses the exact retained parsed unit from the shared table.
        let mut child_timings = CompileTimings::enabled();
        let child_unit = child
            .catalogue()
            .unwrap()
            .parsed_units(std::slice::from_ref(&loaded), &mut child_timings)
            .unwrap()
            .pop()
            .unwrap();
        assert!(Arc::ptr_eq(&parent_unit, &child_unit));
        assert!(child_timings.phases().is_empty());
    }
}

/// The admitted files and reusable frontend state for one invocation.
#[derive(Clone, Default)]
pub struct SourcePreparation {
    catalogue: std::sync::Arc<std::sync::Mutex<crate::CompilationSources>>, // Shared across forks only via explicit `fork_catalogue()` clones.
    /// Reusing a judged float catalog changes the declarations lowered into Psi.
    /// Keep it with the source IDs so a private bundled Build starts with the
    /// same declarations during initial planning and lazy materialization.
    pub build_catalog: Arc<std::sync::OnceLock<Vec<source_admission::SourceFile>>>,
    pub frontends: SourceFrontends,
}

impl SourcePreparation {
    /// Drop retained compilation sources and build-stage frontends in parallel.
    pub fn parallel_drop(self) {
        let Self {
            catalogue,
            build_catalog,
            frontends,
        } = self;
        if worker_budget::current_workers() <= 1 {
            drop(catalogue);
            drop(build_catalog);
            drop(frontends);
            return;
        }
        worker_budget::join(
            || {
                if let Ok(mutex) = std::sync::Arc::try_unwrap(catalogue) {
                    let sources = mutex
                        .into_inner()
                        .unwrap_or_else(|error| error.into_inner());
                    sources.parallel_drop();
                }
            },
            || {
                worker_budget::join(|| drop(frontends), || drop(build_catalog));
            },
        );
    }

    pub fn release_catalogue(&self) {
        if let Ok(mut catalogue) = self.catalogue.lock() {
            catalogue.clear();
        }
        self.frontends.clear();
    }

    pub fn release_retained_frontends(&self) {
        self.frontends.clear();
    }

    pub fn catalogue(
        &self,
    ) -> Result<std::sync::MutexGuard<'_, crate::CompilationSources>, Vec<diagnostics::Diagnostic>>
    {
        self.catalogue.lock().map_err(|_| {
            vec![
                diagnostics::Diagnostic::error("source catalogue owner is poisoned")
                    .with_refusal_kind(diagnostics::DriverRefusalKind::RetainedSourceStateInvalid),
            ]
        })
    }

    pub fn fork_catalogue(&self) -> Result<Self, Vec<diagnostics::Diagnostic>> {
        let mut guard = self.catalogue()?;
        guard.admission.freeze_for_fork();
        let forked = guard.fork();
        drop(guard);
        Ok(Self {
            catalogue: std::sync::Arc::new(std::sync::Mutex::new(forked)),
            build_catalog: Arc::clone(&self.build_catalog),
            frontends: self.frontends.clone(),
        })
    }

    /// Starts a fresh preparation with isolated `admission` source IDs,
    /// isolated `build_catalog`, and isolated `frontends`, sharing only the
    /// immutable content-addressed `ParsedUnitTable` with `self`.
    pub fn with_shared_parsed_table(&self) -> Self {
        let sources = self
            .catalogue
            .lock()
            .map(|guard| guard.with_shared_parsed_table())
            .unwrap_or_default();
        Self {
            catalogue: std::sync::Arc::new(std::sync::Mutex::new(sources)),
            build_catalog: Arc::new(std::sync::OnceLock::new()),
            frontends: SourceFrontends::default(),
        }
    }
}

#[derive(Clone)]
pub struct SourceFrontends {
    build: Arc<std::sync::RwLock<Box<[Arc<super::compile_build::BuildPrelude>]>>>,
    pub(super) finished_prelude_storage:
        Arc<prepared_typed_trees_to_lowered_program::FinishedPreludeStorageLedger>,
    pub(super) verified_preludes: Arc<lowered_program_to_checked_program::VerifiedBuildPreludes>,
}

impl Default for SourceFrontends {
    fn default() -> Self {
        Self {
            build: Arc::new(std::sync::RwLock::new(Box::new([]))),
            finished_prelude_storage: Arc::new(
                prepared_typed_trees_to_lowered_program::FinishedPreludeStorageLedger::new(),
            ),
            verified_preludes: Arc::new(
                lowered_program_to_checked_program::VerifiedBuildPreludes::default(),
            ),
        }
    }
}

impl SourceFrontends {
    pub fn clear(&self) {
        let released_prelude = if let Ok(mut guard) = self.build.write() {
            let had_entries = !guard.is_empty();
            *guard = Box::new([]);
            had_entries
        } else {
            false
        };
        self.finished_prelude_storage.clear();
        self.verified_preludes.clear();
        if released_prelude {
            worker_budget::purge_phase_memory();
        }
    }

    pub(super) fn find_build_prelude(
        &self,
        matches: impl Fn(&super::compile_build::BuildPrelude) -> bool,
    ) -> Option<Arc<super::compile_build::BuildPrelude>> {
        let guard = self.build.read().ok()?;
        guard.iter().find(|entry| matches(entry)).map(Arc::clone)
    }

    pub(super) fn insert_build_prelude(
        &self,
        matches: impl Fn(&super::compile_build::BuildPrelude) -> bool,
        prelude: Arc<super::compile_build::BuildPrelude>,
    ) -> Arc<super::compile_build::BuildPrelude> {
        if let Ok(mut guard) = self.build.write() {
            if let Some(existing) = guard.iter().find(|entry| matches(entry)) {
                return Arc::clone(existing);
            }
            let mut entries = Vec::with_capacity(guard.len() + 1);
            entries.extend(guard.iter().cloned());
            entries.push(Arc::clone(&prelude));
            *guard = entries.into_boxed_slice();
        }
        prelude
    }

    pub(crate) fn finished_prelude_storage(
        &self,
    ) -> &prepared_typed_trees_to_lowered_program::FinishedPreludeStorageLedger {
        &self.finished_prelude_storage
    }

    pub(crate) fn verified_preludes(
        &self,
    ) -> &lowered_program_to_checked_program::VerifiedBuildPreludes {
        &self.verified_preludes
    }
}

impl crate::StageSource<'_> {
    pub fn declaration_source_key(self) -> Option<[u8; 32]> {
        let mut hasher = wire::crypto::blake3::Hasher::new();
        hasher.update(b"omega.stage_source.declaration_source_key.v1\0");
        let mut files: Vec<_> = self.parsed.files.files().collect();
        files.sort_by_key(|file| file.source_id.0);
        hasher.update(&(files.len() as u64).to_le_bytes());
        for file in files {
            hasher.update(&file.source_id.0.to_le_bytes());
            let selected = self.parsed.files.source_is_selected(file.source_id);
            hasher.update(&[u8::from(selected)]);
            let path = file.path.to_string_lossy();
            hasher.update(&(path.len() as u64).to_le_bytes());
            hasher.update(path.as_bytes());
            let origin_tag: u8 = match file.origin {
                source_admission::SourceOrigin::User => 1,
                source_admission::SourceOrigin::Toolchain => 2,
                source_admission::SourceOrigin::ToolchainLibrary => 3,
                source_admission::SourceOrigin::ToolchainContract => 4,
            };
            hasher.update(&[origin_tag]);
            let scope_tag: u8 = match file.dependency_scope {
                source_provenance::DependencyScope::Build => 1,
                source_provenance::DependencyScope::Product => 2,
            };
            hasher.update(&[scope_tag]);
            if let Some(pkg) = file.package_identity {
                hasher.update(&[1]);
                hasher.update(&pkg.digest());
            } else {
                hasher.update(&[0]);
            }
            let text = file.source.as_bytes();
            hasher.update(&(text.len() as u64).to_le_bytes());
            hasher.update(text);
        }
        hasher.update(&(self.parsed.roots.len() as u64).to_le_bytes());
        for root in &self.parsed.roots {
            hasher.update(&root.0.to_le_bytes());
        }
        let mut writer = record_storage::RecordWriter::new(record_storage::RecordLimits::default());
        record_storage::Record::write(&self.parsed.imports, &mut writer).ok()?;
        let imports_bytes = writer.finish();
        hasher.update(&(imports_bytes.len() as u64).to_le_bytes());
        hasher.update(&imports_bytes);
        Some(*hasher.finalize().as_bytes())
    }
}
