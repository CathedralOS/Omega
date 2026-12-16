//! The parser output, capture and import bindings supplied to one Build or Product.

use crate::driver::resolve_and_type::ResolveAndTypeRequest;
use crate::source_inputs::SourceMap;
use crate::source_symbols::SourceScopedTopLevelBinding;
use crate::{CompilationSources, CompileTimings, SourceInput, SourceSyntax};
use diagnostics::{Diagnostic, DriverRefusalKind};
use source_files::{LoadedSource, LoadedSources};
use source_text::SourceId;
use std::sync::Arc;

#[derive(Default, Clone)]
pub struct ParsedStageSources {
    pub syntax: SourceSyntax,
    pub files: Arc<SourceMap>,
    pub roots: Vec<SourceId>,
    pub imports: Vec<SourceScopedTopLevelBinding>,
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

    pub(crate) fn into_request(
        mut self,
        host: &'static str,
        purpose: source_provenance::DependencyScope,
        primary: SourceId,
    ) -> Result<ResolveAndTypeRequest, Vec<Diagnostic>> {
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
        let source_items = self.syntax.take_selected_items(&self.files)?;
        Ok(ResolveAndTypeRequest {
            syntax: self.syntax,
            source_items,
            root_sources: self.roots,
            sources: self.files,
            top_level_bindings: self.imports,
            build_helper_identity: host,
            purpose,
            selection_authority: None,
            frontends: Default::default(),
            core_scope: Default::default(),
            body_demand: Default::default(),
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
                    retained_base: None,
                },
                specialization_requests: Vec::new(),
                compile_time_requests: Vec::new(),
                entry_specialization: None,
                entry_machine_name: None,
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
