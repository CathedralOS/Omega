//! The project walk owns the installed frontend. Only the toolchain enters
//! its prefix. Every activation retains its own admission map and proceeds
//! through lowering, judgment, publication, grants and evaluation.
use super::*;
use crate::source_symbols::SourceScopedTopLevelBinding;
use artifacts::compile_timings::{BoundaryCounts, source};
use source_admission::{SourceFile, SourceOrigin};
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::item::Item;
use syntax_trees_to_symbol_resolved_trees::BuildPreludeSymbols;

pub(crate) struct BuildPrelude {
    files: Vec<SourceFile>,
    imports: Vec<SourceScopedTopLevelBinding>,
    symbols: BuildPreludeSymbols,
    ast: syntax_trees::SyntaxTrees,
    tables: storage::BuildTables,
    symbol_count: u64,
    node_count: u64,
    declarations: symbol_resolved_trees_to_typed_trees::BuildTypeDeclarations,
    prepared: typed_trees_to_prepared_typed_trees::PreparedBuildPrelude,
    lowered_declarations: Option<prepared_typed_trees_to_lowered_program::BuildPreludeDeclarations>,
    finished_prelude_storage: prepared_typed_trees_to_lowered_program::FinishedPreludeStorageLedger,
    verified_prelude: lowered_program_to_checked_program::VerifiedPreludeLedger,
}

// Count new slots at the stage that creates them. Lowering still sees the
// full program, including all previously prepared bodies.
fn symbols(table: &symbol_resolved_trees::side_table::ResolvedSideTable) -> u64 {
    crate::ResolvedStageCounts::from_side_table(table).symbol_count
}

fn nodes(program: &TypedSyntaxProgram) -> u64 {
    let typed = &program.typed;
    (typed.expr_types.len() + typed.local_types.len() + typed.type_ref_types.len()) as u64
}

fn type_counts(program: &TypedSyntaxProgram, base: Option<&BuildPrelude>) -> BoundaryCounts {
    BoundaryCounts::new(
        symbols(&program.resolved) - base.map_or(0, |prefix| prefix.symbol_count),
        "symbols",
        nodes(program) - base.map_or(0, |prefix| prefix.node_count),
        "typed_nodes",
    )
}

impl BuildPrelude {
    pub(super) fn prelude_lowering_reuse(
        &self,
    ) -> prepared_typed_trees_to_lowered_program::BuildPreludeLoweringReuse<'_> {
        prepared_typed_trees_to_lowered_program::BuildPreludeLoweringReuse {
            declarations: self.lowered_declarations.as_ref(),
            finished_storage: Some(&self.finished_prelude_storage),
        }
    }

    /// Content-keyed lowering reuse only (no prefix declaration snapshot) for
    /// Build compilations that could not take the append-only frontend path.
    pub(super) fn prelude_content_lowering_reuse(
        &self,
    ) -> prepared_typed_trees_to_lowered_program::BuildPreludeLoweringReuse<'_> {
        prepared_typed_trees_to_lowered_program::BuildPreludeLoweringReuse {
            declarations: None,
            finished_storage: Some(&self.finished_prelude_storage),
        }
    }

    pub(super) fn verified_prelude(
        &self,
    ) -> &lowered_program_to_checked_program::VerifiedPreludeLedger {
        &self.verified_prelude
    }

    pub(super) fn recycle(
        &self,
        mut program: TypedSyntaxProgram,
        prepared: prepared_source::side_table::PreparedSideTable,
    ) {
        self.tables.recycle(&mut program);
        self.prepared.recycle(prepared);
    }

    fn compile(
        parsed: &ParsedStageSources,
        imports: Vec<SourceScopedTopLevelBinding>,
        timings: &mut CompileTimings,
    ) -> Option<Self> {
        let mut capture = (*parsed.files).clone();
        capture.retain_selected_sources(|file| file.origin == SourceOrigin::Toolchain);
        let mut syntax = parsed.syntax.clone();
        syntax
            .deferred
            .retain(|unit| capture.source_is_selected(unit.id));
        syntax.set_primary_source(syntax.deferred.first()?.id);
        let files = syntax
            .deferred
            .iter()
            .map(|unit| capture.get(unit.id).cloned())
            .collect::<Option<Vec<_>>>()?;
        syntax.materialize_all_deferred(timings).ok()?;
        syntax.share_pages();
        let ast = Arc::unwrap_or_clone(syntax.trees);
        let (index, resolved) = timings.record_scope_counted(
            source::RESOLVE,
            |_| BuildPreludeSymbols::resolve(ast, &capture, &imports),
            |result| {
                result
                    .as_ref()
                    .map_or_else(BoundaryCounts::none, |(_, program)| {
                        BoundaryCounts::new(
                            program.ast.syntax_node_count() as u64,
                            "syntax_nodes",
                            symbols(&program.side_table),
                            "symbols",
                        )
                    })
            },
        )?;
        let (program, declarations) = timings.record_scope_counted(
            source::TYPE,
            |_| TypedSyntaxProgram::type_build_prelude(resolved),
            |(program, _)| type_counts(program, None),
        );
        let declarations = declarations?;
        require_typed(&program).ok()?;
        let prepared = timings.record_scope_counted(
            source::PREPARE,
            |_| {
                typed_trees_to_prepared_typed_trees::PreparedBuildPrelude::prepare(
                    &program.ast,
                    &program.dense_index,
                    &program.resolved,
                    &program.typed,
                )
            },
            |prepared| {
                BoundaryCounts::new(
                    nodes(&program),
                    "typed_nodes",
                    prepared.body_count() as u64,
                    "prepared_bodies",
                )
            },
        );
        if !prepared.is_ok() {
            return None;
        }
        let lowered_declarations =
            prepared_typed_trees_to_lowered_program::BuildPreludeDeclarations::prepare(
                &program.ast,
                &program.dense_index,
                &program.resolved,
                &program.typed,
            );
        Some(Self {
            files,
            imports,
            symbols: index,
            declarations,
            symbol_count: symbols(&program.resolved),
            node_count: nodes(&program),
            ast: program.ast,
            tables: storage::BuildTables::new(program.resolved, program.typed),
            prepared,
            lowered_declarations,
            finished_prelude_storage:
                prepared_typed_trees_to_lowered_program::FinishedPreludeStorageLedger::new(),
            verified_prelude: lowered_program_to_checked_program::VerifiedPreludeLedger::new(),
        })
    }
}

impl BuildStageSource {
    pub fn prepare_in_project(
        mut self,
        frontends: &crate::SourceFrontends,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildInterval, Vec<Diagnostic>> {
        // A failed speculative append always returns to the original compiler
        // with the pristine capture, including its diagnostic ordering.
        if providers.is_empty()
            && self.pending_imports.is_empty()
            && let Some(interval) = self.append_in_project(frontends, providers, timings)
        {
            return Ok(interval);
        }
        self.prepare_side_table_with_frontends(frontends, providers, timings)
    }

    /// Resolve and type through the standard side-table path while attaching
    /// any already-compiled project `BuildPrelude` for content-keyed Stage 05
    /// storage reuse and Stage 06 verified-prelude reuse.
    pub fn prepare_side_table_with_frontends(
        self,
        frontends: &crate::SourceFrontends,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildInterval, Vec<Diagnostic>> {
        let mut interval = self.prepare_side_table(providers, timings)?;
        if frontends.build.get().and_then(Option::as_ref).is_some() {
            interval.frontend = Some(frontends.clone());
        }
        Ok(interval)
    }

    fn append_in_project(
        &mut self,
        frontends: &crate::SourceFrontends,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
    ) -> Option<SideTableBuildInterval> {
        let parsed = &self.parsed;
        let source = self.entry.source_id;
        let files = &parsed.files;
        let syntax = &parsed.syntax;
        let installed = |id| {
            files
                .get(id)
                .is_some_and(|file| file.origin == SourceOrigin::Toolchain)
        };
        if !files.source_is_selected(source)
            || !parsed.roots.iter().all(|id| files.source_is_selected(*id))
            || files.get(source)?.origin != SourceOrigin::User
            || syntax.trees.syntax_node_count() != 0
            || files.selected_files().any(|file| {
                file.dependency_scope != source_provenance::DependencyScope::Build
                    || (file.source_id != source
                        && (!matches!(
                            file.origin,
                            SourceOrigin::Toolchain | SourceOrigin::ToolchainLibrary
                        ) || file.package_identity.is_some()))
            })
            || syntax.deferred.iter().any(|unit| {
                !files.source_is_selected(unit.id)
                    || files.bundled_core_file(unit.id)
                        == Some(language_core::bundled_files::BundledFile::CoreFloatOperations)
            })
        {
            return None;
        }
        let mut appended = crate::SourceSyntax::new(source);
        for unit in syntax.deferred.iter().filter(|unit| !installed(unit.id)) {
            let script = &unit.unit.parsed_unit().ok()?.syntax;
            if !script.roots.mathematical_definitions.is_empty()
                || !script.roots.constant_extent_probes.is_empty()
                || super::prelude::needs_float_operations(script)
            {
                return None;
            }
            for item in script.root_items() {
                if let Item::Use(_) = item {
                    continue;
                }
                let Item::Machine(machine) = item else {
                    return None;
                };
                if machine.attached_data.is_some()
                    || machine.bodyless
                    || machine.boundary
                    || machine.spelling.is_some()
                    || !machine.satisfies.is_empty()
                    || !machine.type_parameters.is_empty()
                    || !machine.conformance_bounds.is_empty()
                {
                    return None;
                }
            }
            appended.deferred.push(unit.clone());
        }
        if !appended.deferred.iter().any(|unit| unit.id == source) {
            return None;
        }
        let imports = parsed
            .imports
            .iter()
            .filter(|binding| installed(binding.reference_source()));
        if imports.clone().any(|binding| {
            binding
                .file_alias_target()
                .or_else(|| binding.prelude_module_alias())
                .is_some_and(|(_, target)| !installed(target))
        }) {
            return None;
        }
        let prefix = frontends
            .build
            .get_or_init(|| {
                BuildPrelude::compile(parsed, imports.clone().cloned().collect(), timings)
            })
            .as_ref()?;
        if !imports.eq(&prefix.imports)
            || !syntax
                .deferred
                .iter()
                .filter(|unit| installed(unit.id))
                .map(|unit| files.get(unit.id))
                .eq(prefix.files.iter().map(Some))
        {
            return None;
        }
        appended.trees = Arc::new(prefix.ast.clone());
        appended.set_primary_source(source);
        appended.materialize_all_deferred(timings).ok()?;
        let ast = Arc::unwrap_or_clone(appended.trees);
        let local: Vec<_> = parsed
            .imports
            .iter()
            .filter(|binding| !installed(binding.reference_source()))
            .cloned()
            .collect();
        let (bindings, types) = prefix.tables.checkout();
        let resolved = timings.record_scope_counted(
            source::RESOLVE,
            |_| {
                prefix.symbols.append_entry(
                    bindings,
                    ast,
                    prefix.ast.root_item_count(),
                    files,
                    &local,
                )
            },
            |result| {
                result
                    .as_ref()
                    .map_or_else(BoundaryCounts::none, |program| {
                        BoundaryCounts::new(
                            (program.ast.syntax_node_count() - prefix.ast.syntax_node_count())
                                as u64,
                            "syntax_nodes",
                            symbols(&program.side_table) - prefix.symbol_count,
                            "symbols",
                        )
                    })
            },
        )?;
        let program = timings.record_scope_counted(
            source::TYPE,
            |_| {
                TypedSyntaxProgram::append_build_entry(
                    resolved,
                    &prefix.declarations,
                    types,
                    prefix.ast.root_item_count(),
                )
            },
            |result| {
                result
                    .as_ref()
                    .map_or_else(BoundaryCounts::none, |program| {
                        type_counts(program, Some(prefix))
                    })
            },
        )?;
        let providers = BuildProviders::resolve(&program, files, providers).ok()?;
        let prepared = timings.record_scope_counted(
            source::PREPARE,
            |_| {
                typed_trees_to_prepared_typed_trees::prepare_appended_build_entry(
                    &program.ast,
                    &program.dense_index,
                    &program.resolved,
                    &program.typed,
                    &prefix.prepared,
                )
            },
            |result| {
                result
                    .as_ref()
                    .map_or_else(BoundaryCounts::none, |prepared| {
                        BoundaryCounts::new(
                            nodes(&program) - prefix.node_count,
                            "typed_nodes",
                            (prepared.specs.len() - prefix.prepared.body_count()) as u64,
                            "prepared_bodies",
                        )
                    })
            },
        )?;
        // Only now can we move the original bindings. Every fallback above
        // needs the full capture for resolution and diagnostics.
        let build_file_aliases = self.file_aliases();
        Some(SideTableBuildInterval {
            providers,
            program,
            files: Arc::clone(files),
            build_sources: std::mem::take(&mut self.build_sources),
            entry: self.entry,
            imports: std::mem::take(&mut self.parsed.imports),
            build_file_aliases,
            appended: Some(prepared),
            appended_prefix: true,
            frontend: Some(frontends.clone()),
        })
    }

    pub(super) fn file_aliases(&self) -> Vec<(SourceId, String, SourceId)> {
        self.parsed
            .imports
            .iter()
            .filter_map(|binding| {
                let (alias, target) = binding.file_alias_target()?;
                Some((binding.reference_source(), alias.to_owned(), target))
            })
            .collect()
    }
}
