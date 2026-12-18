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
                source: Arc::clone(&file.source),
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

    /// Convert parsed stage sources directly into an additive side-table pipeline
    /// request over frozen `SyntaxTrees`, bypassing `SymbolResolvedTrees` and `TypedTrees`.
    pub fn into_side_table_request(
        mut self,
        primary: SourceId,
    ) -> Result<crate::driver::side_table_pipeline::SideTablePipelineRequest, Vec<Diagnostic>> {
        if !self.files.source_is_selected(primary)
            || self
                .roots
                .iter()
                .any(|id| !self.files.source_is_selected(*id))
        {
            return Err(vec![
                Diagnostic::error("stage root is outside its selected sources")
                    .with_refusal_kind(DriverRefusalKind::UnselectedStageRoot),
            ]);
        }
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

        let request = parsed
            .into_side_table_request(entry_id)
            .expect("selected primary source builds side-table request");
        let checked = crate::driver::side_table_pipeline::check_syntax_via_side_tables(request)
            .expect("side-table request checks cleanly without TypedTrees");
        assert!(checked.checked.checked_instruction_count() > 0);
    }
}

/// The admitted files and reusable frontend state for one invocation.
#[derive(Clone, Default)]
pub struct SourcePreparation {
    catalogue: std::sync::Arc<std::sync::Mutex<crate::CompilationSources>>, // Shared across forks only via explicit `fork_catalogue()` clones.
    pub frontends: SourceFrontends,
}

impl SourcePreparation {
    pub fn release_catalogue(&self) {
        if let Ok(mut catalogue) = self.catalogue.lock() {
            catalogue.clear();
        }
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
        let forked = self.catalogue()?.fork();
        Ok(Self {
            catalogue: std::sync::Arc::new(std::sync::Mutex::new(forked)),
            frontends: self.frontends.clone(),
        })
    }
}

#[derive(Clone, Default)]
pub struct SourceFrontends;

impl SourceFrontends {
    pub fn clear(&self) {}
}

impl crate::StageSource<'_> {
    pub fn declaration_source_key(self) -> Option<[u8; 32]> {
        None
    }
}
