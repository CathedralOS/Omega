// Compiles Build-stage programs (`BuildStageSource`) and suspended-Build
// Product declaration queries (`ProductDeclarationSource`) over frozen
// `SyntaxTrees` and Stage 02–03 side-tables (`SideTableBuildInterval`).
// `prepare_side_table` resolves and types the stage (routing unavailable Build
// imports through `imports::DeferredBuildImports`), `selected_machine_at` and
// `rejoin_build_activation` pin the exact entry machine declaration, and
// `judge_and_publish` runs Stages 04–07 — dropping
// `PreparedSideTable` and `TypedSyntaxProgram` at the Stage 05 translation
// cliff before Stage 06 checking and Stage 07 publication.

// This module handles Build-stage compilation, whole-subject Build checking
// (`check_whole_subject_with_timings`), and Product declaration frontier
// queries. Full Product compilation, target deployment, and native binding
// materialization live in `compile_product/`.
use crate::{CompileTimings, ParsedStageSources};
use checked_program_to_psi as production;
use checked_program_to_psi::ProducedTerminalProgram;
use diagnostics::{Diagnostic, DriverRefusalKind};
use prepared_source::ConstantRead;
use semantic_vocabulary::PackageKeyIdentity;
pub(super) mod imports;
mod prelude;
mod session;
pub mod stdlib_build;
mod storage;
pub(super) use session::BuildPrelude;
use source_text::{SourceId, Span};
use std::sync::Arc;
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};

/// A Build import without a supplied module binding for this invocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingBuildImport {
    pub source: SourceId,
    pub span: Span,
    pub target: crate::SourceImportTarget,
    pub declarations: Vec<Span>,
}

/// The parsed files selected by the package capture, including an explicit Build entry.
#[derive(Clone)]
pub struct BuildStageSource {
    pub parsed: ParsedStageSources,
    pub build_sources: Vec<SourceId>, // Sorted by `SourceId` when passed to `requires_provisional_subject_check`.
    pub pending_imports: Vec<PendingBuildImport>, // Unavailable imports deferred until a declaration actually references them.
    pub entry: source_text::SourceSpan,
}

/// Body and provider roots fixed for one Build activation or its recheck.
#[derive(Clone, Copy)]
pub struct BuildSourceCheck<'a> {
    pub providers: &'a crate::InterpretedProviderSelections,
    /// A directly checked Build owns every declaration in its entry file.
    /// A dependency activation checks only the entry and what it reaches.
    pub check_entry_file: bool,
}

/// Entry selection is resolved against the same syntax and symbols as the providers.
pub enum BuildEntry<'a> {
    Selected,
    Retained {
        subject: Option<PackageKeyIdentity>,
        declaration: &'a source_admission::RetainedDeclaration,
    },
}

use crate::compile_product::provider_declarations::SideTableProviderSelection;

struct BuildProviders {
    explicit: Vec<SideTableProviderSelection>,
    defaults: Vec<SideTableProviderSelection>,
}

impl BuildProviders {
    // Pruning deferred declarations can change symbol IDs. Rejoin against
    // each actual resolution, retaining only the final interval's symbols.
    fn resolve(
        program: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
        files: &crate::source_inputs::SourceMap,
        selections: &crate::InterpretedProviderSelections,
    ) -> Result<Self, Vec<Diagnostic>> {
        let rejoin = |rows: &[_], defaults| {
            crate::compile_product::provider_declarations::rejoin_in_scope_from_side_tables(
                &program.ast,
                &program.dense_index,
                &program.resolved,
                files,
                rows,
                source_provenance::DependencyScope::Build,
                defaults,
            )
        };
        Ok(Self {
            explicit: rejoin(&selections.overrides, false)?,
            defaults: rejoin(&selections.defaults, true)?,
        })
    }
}

/// Typed Build interval with its resolved interpreter provider declarations.
pub struct SideTableBuildInterval {
    appended: Option<prepared_source::side_table::PreparedSideTable>,
    appended_prefix: Option<Arc<BuildPrelude>>,
    frontend: Option<crate::SourceFrontends>,
    providers: BuildProviders,
    pub(crate) program: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub(crate) files: Arc<crate::source_inputs::SourceMap>,
    pub build_sources: Vec<SourceId>,
    pub(crate) entry: source_text::SourceSpan,
    pub(crate) build_file_aliases: Vec<(SourceId, Box<str>, SourceId)>,
    pub(crate) imports: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
}

impl SideTableBuildInterval {
    pub fn source_map(&self) -> &Arc<crate::source_inputs::SourceMap> {
        &self.files
    }

    pub fn source_files(&self) -> impl Iterator<Item = &source_admission::SourceFile> {
        self.files.files()
    }

    /// Rejoin a retained Build activation declaration directly against frozen
    /// `SyntaxTrees` + `SourceMap`.
    pub fn rejoin_build_activation(
        &self,
        subject: Option<PackageKeyIdentity>,
        declaration: &source_admission::RetainedDeclaration,
    ) -> Result<syntax_trees::declarations::ItemHandle, &'static str> {
        use source_provenance::DependencyScope;
        use syntax_trees::item::Item;

        if declaration.kind() != symbols::SymbolKind::Machine {
            return Err("retained declaration is absent or changed in the admitted source context");
        }
        let mut selected: Option<(
            syntax_trees::declarations::ItemHandle,
            &source_admission::SourceFile,
        )> = None;
        for &item_handle in &self.program.ast.roots.items {
            let Item::Machine(machine) = self.program.ast.root_item(item_handle) else {
                continue;
            };
            let span = machine.name.source_span();
            if span.span != declaration.span() || !self.files.source_is_selected(span.source_id) {
                continue;
            }
            let Some(source_file) = self.files.file_at(span) else {
                continue;
            };
            if !(source_file.continues_capture_of(declaration.source())
                || (source_file.origin == source_admission::SourceOrigin::User
                    && declaration.source().continues_capture_of(source_file)))
            {
                continue;
            }
            if let Some((existing, _)) = selected
                && existing != item_handle
            {
                return Err("retained declaration is ambiguous in the admitted source context");
            }
            selected = Some((item_handle, source_file));
        }
        let Some((matched_handle, matched_file)) = selected else {
            return Err("retained declaration is absent or changed in the admitted source context");
        };
        let file = declaration.source();
        let default_path =
            std::path::Path::new(source_admission::source_identity::DEFAULT_BUILD_PATH);
        let toolchain_default = file.origin == source_admission::SourceOrigin::Toolchain
            && file.path.as_ref() == default_path
            && file.package_root.as_ref() == default_path
            && file.package_identity.is_none()
            && file.dependency_scope == DependencyScope::Build;
        if !toolchain_default {
            let requested = matched_file.package_identity == subject
                || ((subject.is_none() || matched_file.package_identity.is_none())
                    && matched_file.origin == source_admission::SourceOrigin::User);
            let admitted = self.files.source_is_selected(matched_file.source_id)
                && !matched_file.origin.is_toolchain()
                && matched_file.dependency_scope == DependencyScope::Build
                && matched_file.source_id == self.entry.source_id
                && requested;
            if !admitted {
                return Err(
                    "selected Build activation is outside the package's admitted Build sources",
                );
            }
        }
        Ok(matched_handle)
    }

    /// Collect all rejoinable `const` declaration coordinates directly from
    /// frozen `SyntaxTrees` + `SourceMap`.
    pub fn rejoinable_const_declarations(&self) -> Vec<(source_admission::SourceFile, Span, u64)> {
        use syntax_trees::item::Item;

        let mut declarations = Vec::new();
        for &item_handle in &self.program.ast.roots.items {
            let Item::Const(constant) = self.program.ast.root_item(item_handle) else {
                continue;
            };
            let span = constant.name.source_span();
            let Some(source_file) = self.files.file_at(span) else {
                continue;
            };
            let Some(slot) = self.program.dense_index.item_slot(item_handle) else {
                continue;
            };
            declarations.push((source_file.clone(), span.span, u64::from(slot)));
        }
        declarations
    }

    /// Retain the exact authored machine declaration coordinate directly from
    /// frozen `SyntaxTrees` + `SourceMap`.
    pub fn retain_machine_declaration(
        &self,
        item_handle: syntax_trees::declarations::ItemHandle,
    ) -> Result<source_admission::RetainedDeclaration, &'static str> {
        let syntax_trees::item::Item::Machine(machine) = self.program.ast.root_item(item_handle)
        else {
            return Err("selected declaration has no machine syntax item");
        };
        let span = machine.name.source_span();
        let source_file = self
            .files
            .file_at(span)
            .ok_or("selected declaration lost its source custody")?;
        Ok(
            source_admission::RetainedDeclaration::from_source_occurrence(
                source_file.clone(),
                span.span,
                symbols::SymbolKind::Machine,
            ),
        )
    }

    /// Returns whether the user Build sources declare any boundary trait,
    /// conformance, or non-entry top-level machine directly from frozen
    /// `SyntaxTrees` + `SourceMap`.
    pub fn requires_provisional_subject_check(
        &self,
        build_sources: &[SourceId],
        entry_span: Option<source_text::SourceSpan>,
    ) -> bool {
        use syntax_trees::item::Item;

        let is_user_build = |span: source_text::SourceSpan| {
            build_sources
                .binary_search_by_key(&span.source_id.0, |id| id.0)
                .is_ok()
                && self
                    .files
                    .get(span.source_id)
                    .is_some_and(|file| file.origin == source_admission::SourceOrigin::User)
        };
        for &item_handle in &self.program.ast.roots.items {
            match self.program.ast.root_item(item_handle) {
                Item::Trait(trait_def)
                    if trait_def.is_boundary && is_user_build(trait_def.name.source_span()) =>
                {
                    return true;
                }
                Item::Conformance(conformance)
                    if is_user_build(
                        conformance
                            .alias
                            .as_ref()
                            .map(|alias| alias.source_span())
                            .unwrap_or_else(|| conformance.trait_name.source_span()),
                    ) =>
                {
                    return true;
                }
                Item::Machine(machine) => {
                    let span = machine.name.source_span();
                    if is_user_build(span) && Some(span) != entry_span {
                        return true;
                    }
                }
                Item::Trait(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::TypeAlias(_) => {}
            }
        }
        false
    }

    /// Returns source-free `(source_span, is_selected, item_handle)` candidate
    /// rows for Build entry machine selection directly from frozen `SyntaxTrees`.
    pub fn machine_selection_entries(
        &self,
    ) -> Vec<(
        source_text::SourceSpan,
        bool,
        syntax_trees::declarations::ItemHandle,
    )> {
        use syntax_trees::item::Item;

        self.program
            .ast
            .roots
            .items
            .iter()
            .filter_map(|&item_handle| {
                let Item::Machine(machine) = self.program.ast.root_item(item_handle) else {
                    return None;
                };
                let span = machine.name.source_span();
                let selected = self.files.source_is_selected(span.source_id);
                Some((span, selected, item_handle))
            })
            .collect()
    }

    /// Only a unique selected declaration at the issued source coordinate may run.
    pub fn selected_machine_at(
        &self,
        entry: source_text::SourceSpan,
    ) -> Result<syntax_trees::declarations::ItemHandle, Vec<Diagnostic>> {
        let mut candidates = self
            .machine_selection_entries()
            .into_iter()
            .filter(|(span, selected, _)| *selected && *span == entry);
        match (candidates.next(), candidates.next()) {
            (Some((_, _, item)), None) => Ok(item),
            _ => Err(vec![
                Diagnostic::error("Build entry has no unique matching source declaration")
                    .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid)
                    .with_source_span(entry),
            ]),
        }
    }

    /// Select the Build entry and run Stages 04–07. The caller cannot change
    /// provider selections or supply a machine handle from another interval.
    pub fn judge_and_publish(
        self,
        entry: BuildEntry<'_>,
        publication: terminal_codec::TerminalPublication,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildJudgment, Vec<Diagnostic>> {
        self.judge_entry(entry, publication, None, None, timings)
    }

    /// Select the Build entry and run Stages 04–07 with an explicit
    /// [`crate::ProofSession`] (used when emitting explicit shipped stdlib
    /// Format 332 Build `.psi` artifacts).
    pub fn judge_and_publish_with_proof_session(
        self,
        entry: BuildEntry<'_>,
        publication: terminal_codec::TerminalPublication,
        proof_session: &crate::ProofSession,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildJudgment, Vec<Diagnostic>> {
        self.judge_entry(entry, publication, None, Some(proof_session), timings)
    }

    /// A whole-subject recheck and its retained activation have identical
    /// source and provider inputs. They diverge only at the lowering roots.
    pub fn check_subject_and_publish(
        self,
        entry: BuildEntry<'_>,
        publication: terminal_codec::TerminalPublication,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildJudgment, Vec<Diagnostic>> {
        let (provider_conformance_symbols, prepared_provider_selections) =
            self.resolve_provider_selections()?;
        let (prepared, folded_under_providers) =
            self.prepare_bodies(&prepared_provider_selections, timings)?;
        self.lower_subject(
            &prepared,
            &provider_conformance_symbols,
            &prepared_provider_selections,
            timings,
        )?
        .check(timings)?;
        self.judge_entry(
            entry,
            publication,
            Some((prepared, folded_under_providers)),
            None,
            timings,
        )
    }

    fn judge_entry(
        mut self,
        entry: BuildEntry<'_>,
        publication: terminal_codec::TerminalPublication,
        prepared: Option<(prepared_source::side_table::PreparedSideTable, bool)>,
        proof_session: Option<&crate::ProofSession>,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildJudgment, Vec<Diagnostic>> {
        use lowered_program_to_checked_program::{
            AdvisoryRequest, PublicationJudgmentRequest, VerifiedPreludeRequest,
        };
        use prepared_source::side_table::SpecId;
        use prepared_typed_trees_to_lowered_program::SideTableLoweringInput;
        use syntax_trees::item::Item;

        let entry_item = match entry {
            BuildEntry::Selected => self.selected_machine_at(self.entry)?,
            BuildEntry::Retained {
                subject,
                declaration,
            } => self
                .rejoin_build_activation(subject, declaration)
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
                    ]
                })?,
        };
        let (entry_name, entry_span, build_receiver_validation) =
            match self.program.ast.root_item(entry_item) {
                Item::Machine(machine) => (
                    Arc::from(machine.name.as_str(&self.program.ast)),
                    machine.name.source_span(),
                    validate_side_table_build_receiver(&self.program, entry_item, machine),
                ),
                _ => {
                    return Err(vec![
                        Diagnostic::error("selected Build entry is not a machine declaration")
                            .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
                    ]);
                }
            };
        let entry_slot = self
            .program
            .dense_index
            .item_slot(entry_item)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("selected Build entry has no dense syntax slot")
                        .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
                ]
            })?;
        let rejoinable_constants = self.rejoinable_const_declarations();
        let (provider_conformance_symbols, prepared_provider_selections) =
            self.resolve_provider_selections()?;

        let (prepared, folded_under_providers) = match prepared {
            Some(prepared_with_provenance) => prepared_with_provenance,
            None => match self
                .appended
                .take()
                .filter(|_| prepared_provider_selections.is_empty())
            {
                Some(mut prepared) => {
                    let folded_under_providers = self.settle_prepared_constants(&mut prepared)?;
                    (prepared, folded_under_providers)
                }
                None => self.prepare_bodies(&prepared_provider_selections, timings)?,
            },
        };
        let Self {
            providers: _,
            program,
            files,
            appended: _,
            appended_prefix,
            frontend,
            build_sources: _,
            entry: _,
            build_file_aliases,
            imports,
        } = self;

        let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();
        stats.record_syntax(&program.ast);
        stats.record_resolved_side_table(&program.resolved);
        stats.record_typed_side_table(&program.typed);
        stats.record_prepared_side_table(&prepared);

        let evaluated_constants = collect_evaluated_constant_reads(
            &program.ast,
            &program.dense_index,
            &program.resolved,
            &prepared,
            files.as_ref(),
        );

        let entry_specialization = prepared
            .specs
            .iter()
            .enumerate()
            .find(|(_, spec)| !spec.is_nested && spec.declaration_index == entry_slot)
            .map(|(slot_index, _)| SpecId::from_zero_based(slot_index))
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(format!(
                        "Build entry machine `{entry_name}` was not specialized in Stage 04 side table"
                    ))
                    .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
                ]
            })?;

        let mut declaration_usage = crate::DeclarationUsageAdvisories::default();
        declaration_usage.observe_side_tables(
            crate::driver::declaration_usage::UsageSideTables {
                syntax: &program.ast,
                dense_index: &program.dense_index,
                resolved: &program.resolved,
                typed: &program.typed,
                prepared: &prepared,
            },
            files.as_ref(),
            crate::driver::declaration_usage::AdvisoryRoots::Build(entry_span.source_id),
        );

        let prepared_bodies = stats.prepared.machine_count;
        let prelude_reuse = frontend
            .as_ref()
            .map(|shared| {
                let declarations = appended_prefix
                    .as_deref()
                    .and_then(|prefix| prefix.lowered_declarations());
                prepared_typed_trees_to_lowered_program::BuildPreludeLoweringReuse {
                    declarations,
                    finished_storage: Some(shared.finished_prelude_storage()),
                }
            })
            .unwrap_or_default();
        let mut pipeline = crate::driver::frontend_pipeline::FrontendPipeline::new(
            crate::driver::frontend_pipeline::FrontendMode::Build,
            timings,
        );
        // Stage 05: lower to canonical Terminal Psi and drop all frontend tables at the cliff.
        let prepared_typed_trees_to_lowered_program::SideTableLoweredOutput {
            elaboration,
            calls: collected_calls,
            ..
        } = pipeline.stage05_lower_compilation(
            SideTableLoweringInput {
                syntax: &program.ast,
                dense_index: &program.dense_index,
                resolved: &program.resolved,
                typed: &program.typed,
                prepared: &prepared,
                entry_specialization: Some(entry_specialization),
            },
            prepared_typed_trees_to_lowered_program::SideTableLoweringRequest {
                sources: Some(files.as_ref()),
                provider_conformance_symbols: &provider_conformance_symbols,
                prepared_provider_selections: &prepared_provider_selections,
                publication,
                prelude_reuse,
                ..Default::default()
            },
            prepared_bodies,
            Some(&mut stats),
        )?;
        let lowered_instructions = elaboration.lowered_instruction_count();

        let resolved_provider_backings = resolve_build_provider_readiness_backings(
            &elaboration,
            &program,
            &files,
            &build_file_aliases,
        )?;

        let prelude_source_mask: Option<Vec<bool>> = if frontend.is_some() {
            let is_toolchain_source = |source_id: source_text::SourceId| {
                files
                    .get(source_id)
                    .is_some_and(|file| file.origin.is_toolchain())
            };
            let mask: Vec<bool> = elaboration
                .module
                .machines
                .iter()
                .enumerate()
                .map(|(slot, machine)| {
                    if slot == 0 {
                        return false;
                    }
                    let Some(machine_sources) = elaboration.sources.get(machine.id) else {
                        return false;
                    };
                    let mut saw_span = false;
                    for (_, origin) in machine_sources.blocks.iter() {
                        if let Some(span) = origin.span() {
                            saw_span = true;
                            if !is_toolchain_source(span.source_id) {
                                return false;
                            }
                        }
                    }
                    for (_, origin) in machine_sources.operations.iter() {
                        if let Some(span) = origin.span() {
                            saw_span = true;
                            if !is_toolchain_source(span.source_id) {
                                return false;
                            }
                        }
                    }
                    for (_, origin) in machine_sources.edges.iter() {
                        if let Some(span) = origin.span() {
                            saw_span = true;
                            if !is_toolchain_source(span.source_id) {
                                return false;
                            }
                        }
                    }
                    saw_span
                })
                .collect();
            Some(mask)
        } else {
            None
        };

        // Drop all frontend AST and side-table memory at the Stage 05 cliff so
        // Stage 06 checking and Stage 07 publication stay source-free and bounded.
        if let Some(prefix) = appended_prefix {
            prefix.recycle(program, prepared);
        } else {
            drop(prepared);
            drop(program);
        }

        // Stage 06: source-free checking.
        artifacts::compile_timings::counters::record_lowered_machines(
            elaboration.module.machines.len(),
        );
        let lowered = TerminalCompilation::Prepared(PreparedCompilation::new(
            RootPurpose::Execution,
            elaboration,
        ));
        let verified_prelude = frontend.as_ref().zip(prelude_source_mask.as_deref()).map(
            |(shared, prelude_source_mask)| VerifiedPreludeRequest {
                preludes: shared.verified_preludes(),
                prelude_source_mask,
            },
        );
        let (checked, _advisories) = pipeline.stage06_judge(
            lowered,
            lowered_instructions,
            PublicationJudgmentRequest {
                // Build execution never reports optional branch warnings.
                advisories: AdvisoryRequest::Discard,
                verified_prelude,
                proof_session,
                ..Default::default()
            },
        )?;

        // Stage 07: source-free publication + AcceptedTerminalSummary.
        let produced = pipeline.stage07_publish(&checked, publication)?;
        let closure = Arc::clone(checked.program());
        let dependency_calls = crate::compile_product::build_side_table_dependency_calls(
            checked.program().elaboration(),
            checked.program().module(),
            &collected_calls,
            &imports,
        );
        let accepted = Arc::new(crate::publication::AcceptedTerminalSummary::new(
            production::AcceptedTerminalSummary::from_checked_program(closure, publication)
                .with_dependency_calls(dependency_calls),
            files,
        ));

        Ok(SideTableBuildJudgment {
            invocation: SideTableBuildInvocation {
                accepted,
                produced,
                entry_name,
                entry_span,
                build_receiver_validation,
                rejoinable_constants,
                evaluated_constants,
                folded_under_providers,
                resolved_provider_backings,
            },
            declaration_usage,
            stats,
        })
    }

    /// Check every user machine and conformance in this Build interval via
    /// Stages `04 -> 05 -> 06` (`entry_specialization: None`).
    pub fn check_whole_subject_with_timings(
        self,
        timings: &mut CompileTimings,
    ) -> Result<(Vec<ConstantRead>, crate::DeclarationUsageAdvisories), Vec<Diagnostic>> {
        let (provider_conformance_symbols, prepared_provider_selections) =
            self.resolve_provider_selections()?;
        let (prepared, _folded_under_providers) =
            self.prepare_bodies(&prepared_provider_selections, timings)?;
        let subject = self.lower_subject(
            &prepared,
            &provider_conformance_symbols,
            &prepared_provider_selections,
            timings,
        )?;
        drop(prepared);
        drop(self);
        subject.check(timings)
    }

    fn resolve_provider_selections(
        &self,
    ) -> Result<
        (
            Vec<(u32, bool)>,
            Vec<
                prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection,
            >,
        ),
        Vec<Diagnostic>,
    >{
        use prepared_typed_trees_to_lowered_program::side_table_lowering::{
            DeclaredBoundaryMethod, PreparedProviderSelection,
        };
        use semantic_vocabulary::source_selections::ProductTarget;
        use syntax_trees::item::Item;

        let mut provider_conformance_symbols: Vec<(u32, bool)> = Vec::new();
        let mut prepared_provider_selections: Vec<PreparedProviderSelection> = Vec::new();
        if self.providers.explicit.is_empty() && self.providers.defaults.is_empty() {
            return Ok((provider_conformance_symbols, prepared_provider_selections));
        }

        let interpreter_target = ProductTarget::Interpreter.canonical_name();
        let choices =
            crate::compile_product::provider_choices::prepare_provider_choices_from_side_tables(
                &self.providers.explicit,
                &self.providers.defaults,
                Some(interpreter_target),
            )?;
        for selection in &choices.selections {
            let Some(trait_def) = self
                .program
                .resolved
                .unique_item_for_symbol(&self.program.ast, selection.subject.symbol)
                .and_then(|handle| {
                    let Item::Trait(trait_def) = self.program.ast.root_item(handle) else {
                        return None;
                    };
                    trait_def.is_boundary.then_some(trait_def)
                })
            else {
                continue;
            };
            let Some(conformance) = self
                .program
                .resolved
                .unique_item_for_symbol(&self.program.ast, selection.provider.symbol)
                .and_then(|handle| {
                    let Item::Conformance(conformance) = self.program.ast.root_item(handle) else {
                        return None;
                    };
                    Some(conformance)
                })
            else {
                continue;
            };
            if self
                .program
                .resolved
                .conformance_trait(selection.provider.symbol)
                != Some(selection.subject.symbol)
            {
                return Err(vec![Diagnostic::error(
                    "selected Build provider does not implement the resolved boundary service",
                )]);
            }
            let conf_sym = selection.provider.symbol.raw();
            if !provider_conformance_symbols
                .iter()
                .any(|&(symbol, _)| symbol == conf_sym)
            {
                provider_conformance_symbols.push((conf_sym, true));
            }
            let schema_name = trait_def.name.as_str(&self.program.ast).to_owned();
            let provider_name = conformance
                .alias
                .as_ref()
                .map(|alias| alias.as_str(&self.program.ast))
                .unwrap_or(&selection.provider.path)
                .to_owned();
            let package = self
                .files
                .get(conformance.trait_name.source_span().source_id)
                .and_then(|file| file.package_identity);
            let custody = match package {
                Some(pkg) => {
                    semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(pkg)
                }
                None => semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            };
            let methods = DeclaredBoundaryMethod::for_trait_with_parents(
                &self.program.ast,
                &self.program.dense_index,
                &self.program.resolved,
                selection.subject.symbol,
                trait_def,
            )
            .map_err(|reason| vec![Diagnostic::error(reason)])?;
            if methods.is_empty() {
                continue;
            }
            if !prepared_provider_selections.iter().any(|row| {
                row.selected
                    && row.target_name.as_ref() == interpreter_target
                    && row.trait_symbol_id == selection.subject.symbol.raw()
                    && row.conformance_symbol_id == conf_sym
            }) {
                prepared_provider_selections.push(PreparedProviderSelection {
                    composition_mode: selection.composition_mode,
                    target_name: std::sync::Arc::from(interpreter_target),
                    schema_name: std::sync::Arc::from(schema_name),
                    schema_application: None,
                    trait_symbol_id: selection.subject.symbol.raw(),
                    provider_name: std::sync::Arc::from(provider_name),
                    provider_application: None,
                    conformance_symbol_id: conf_sym,
                    subject_type_args: Vec::new(),
                    subject_type_arg_domains: Vec::new(),
                    provider_type_args: Vec::new(),
                    provider_type_arg_refs: Vec::new(),
                    package,
                    custody,
                    selected: true,
                    physical_entry: None,
                    exported: false,
                    methods,
                    member_overrides: Vec::new(),
                });
            }
        }
        Ok((provider_conformance_symbols, prepared_provider_selections))
    }

    fn settle_prepared_constants(
        &self,
        prepared: &mut prepared_source::side_table::PreparedSideTable,
    ) -> Result<bool, Vec<Diagnostic>> {
        let interpreter_target =
            semantic_vocabulary::source_selections::ProductTarget::Interpreter.canonical_name();
        let targets = [interpreter_target];
        crate::driver::prepare_typed_source::settle_stage04_side_table_constants_with_providers(
            &self.program,
            prepared,
            &[],
            crate::compile_time_invocations::ConstantProviderInputs {
                targets: &targets,
                explicit: &self.providers.explicit,
                defaults: &self.providers.defaults,
            },
        )
    }

    fn prepare_bodies(
        &self,
        prepared_provider_selections: &[prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection],
        timings: &mut CompileTimings,
    ) -> Result<(prepared_source::side_table::PreparedSideTable, bool), Vec<Diagnostic>> {
        let program = &self.program;
        let typed_nodes = session::nodes(program);
        let explicit_provider_bindings: Vec<
            typed_trees_to_prepared_typed_trees::ExplicitProviderBinding,
        > = prepared_provider_selections
            .iter()
            .map(
                |row| typed_trees_to_prepared_typed_trees::ExplicitProviderBinding {
                    requirement_symbol_id: row.trait_symbol_id,
                    provider_symbol_id: row.conformance_symbol_id,
                    kind: prepared_source::side_table::ProviderBindingKind::BoundaryRequirement,
                },
            )
            .collect();
        let mut prepared = crate::driver::frontend_pipeline::FrontendPipeline::new(
            crate::driver::frontend_pipeline::FrontendMode::Build,
            timings,
        )
        .stage04_prepare(
            program,
            typed_nodes,
            typed_trees_to_prepared_typed_trees::PreparationOptions {
                explicit_provider_bindings: &explicit_provider_bindings,
                ..Default::default()
            },
            false,
        )?;
        let folded_under_providers = self.settle_prepared_constants(&mut prepared)?;
        Ok((prepared, folded_under_providers))
    }

    fn lower_subject(
        &self,
        prepared: &prepared_source::side_table::PreparedSideTable,
        provider_conformance_symbols: &[(u32, bool)],
        prepared_provider_selections: &[prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection],
        timings: &mut CompileTimings,
    ) -> Result<LoweredBuildSubject, Vec<Diagnostic>> {
        use prepared_typed_trees_to_lowered_program::{
            SideTableLoweringInput, SideTableLoweringRequest,
        };

        let Self {
            program,
            files,
            entry,
            ..
        } = self;
        let evaluated_constants = collect_evaluated_constant_reads(
            &program.ast,
            &program.dense_index,
            &program.resolved,
            prepared,
            files.as_ref(),
        );
        let mut declaration_usage = crate::DeclarationUsageAdvisories::default();
        declaration_usage.observe_side_tables(
            crate::driver::declaration_usage::UsageSideTables {
                syntax: &program.ast,
                dense_index: &program.dense_index,
                resolved: &program.resolved,
                typed: &program.typed,
                prepared,
            },
            files.as_ref(),
            crate::driver::declaration_usage::AdvisoryRoots::Build(entry.source_id),
        );

        let prepared_bodies =
            crate::driver::frontend_stats::PreparedStageCounts::from_side_table(prepared)
                .machine_count;
        let publication = terminal_codec::TerminalPublication::Invocation;
        let elaboration = crate::driver::frontend_pipeline::FrontendPipeline::new(
            crate::driver::frontend_pipeline::FrontendMode::Build,
            timings,
        )
        .stage05_lower_compilation(
            SideTableLoweringInput {
                syntax: &program.ast,
                dense_index: &program.dense_index,
                resolved: &program.resolved,
                typed: &program.typed,
                prepared,
                entry_specialization: None,
            },
            SideTableLoweringRequest {
                sources: Some(files.as_ref()),
                provider_conformance_symbols,
                prepared_provider_selections,
                publication,
                ..Default::default()
            },
            prepared_bodies,
            None,
        )?
        .elaboration;
        let lowered_instructions = elaboration.lowered_instruction_count();
        artifacts::compile_timings::counters::record_lowered_machines(
            elaboration.module.machines.len(),
        );
        let lowered = TerminalCompilation::Prepared(PreparedCompilation::new(
            RootPurpose::Execution,
            elaboration,
        ));
        Ok(LoweredBuildSubject {
            lowered,
            lowered_instructions,
            evaluated_constants,
            declaration_usage,
        })
    }
}

struct LoweredBuildSubject {
    lowered: TerminalCompilation,
    lowered_instructions: u64,
    evaluated_constants: Vec<ConstantRead>,
    declaration_usage: crate::DeclarationUsageAdvisories,
}

impl LoweredBuildSubject {
    fn check(
        self,
        timings: &mut CompileTimings,
    ) -> Result<(Vec<ConstantRead>, crate::DeclarationUsageAdvisories), Vec<Diagnostic>> {
        use lowered_program_to_checked_program::{AdvisoryRequest, PublicationJudgmentRequest};
        let Self {
            lowered,
            lowered_instructions,
            evaluated_constants,
            declaration_usage,
        } = self;
        let (_checked, _advisories) = crate::driver::frontend_pipeline::FrontendPipeline::new(
            crate::driver::frontend_pipeline::FrontendMode::Build,
            timings,
        )
        .stage06_judge(
            lowered,
            lowered_instructions,
            PublicationJudgmentRequest {
                advisories: AdvisoryRequest::Discard,
                ..Default::default()
            },
        )?;

        Ok((evaluated_constants, declaration_usage))
    }
}

fn collect_evaluated_constant_reads(
    ast: &syntax_trees::SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    prepared: &prepared_source::side_table::PreparedSideTable,
    files: &crate::source_inputs::SourceMap,
) -> Vec<ConstantRead> {
    use prepared_source::side_table::PreparedConstValue;
    use syntax_trees::item::Item;

    let mut boundary_traits: Vec<u32> = ast
        .root_item_handles()
        .iter()
        .copied()
        .filter(
            |&item| matches!(ast.root_item(item), Item::Trait(trait_def) if trait_def.is_boundary),
        )
        .filter_map(|item| {
            resolved
                .item_symbol(dense_index, item)
                .map(|symbol| symbol.raw())
        })
        .collect();
    boundary_traits.sort_unstable();
    boundary_traits.dedup();

    let mut reads = Vec::new();
    for &item_handle in &ast.roots.items {
        let Item::Const(constant) = ast.root_item(item_handle) else {
            continue;
        };
        if let Some(const_type_sym) =
            resolved.type_symbol(dense_index, constant.declaration.type_reference)
            && boundary_traits.binary_search(&const_type_sym.raw()).is_ok()
        {
            continue;
        }
        if constant.value().is_valid()
            && matches!(
                ast.expressions.expression(constant.value()),
                syntax_trees::expression::ExpressionNode::RequirementBinding(_)
            )
        {
            continue;
        }
        let span = constant.name.source_span();
        let Some(source_file) = files.file_at(span) else {
            continue;
        };
        if source_file.origin.is_toolchain() {
            continue;
        }
        let value = resolved
            .item_symbol(dense_index, item_handle)
            .and_then(|symbol_id| prepared.symbol_const_id(symbol_id.raw()))
            .and_then(|value_id| match prepared.const_value(value_id)? {
                PreparedConstValue::Uint(value) => Some(numeric_literals::EvaluatedConstant::from(
                    format!("u:{value}"),
                )),
                PreparedConstValue::Int(value) => Some(numeric_literals::EvaluatedConstant::from(
                    format!("i:{value}"),
                )),
                PreparedConstValue::Bool(value) => Some(numeric_literals::EvaluatedConstant::from(
                    format!("b:{value}"),
                )),
                PreparedConstValue::FloatBits(bits) => Some(
                    numeric_literals::EvaluatedConstant::from(format!("f64bits:{bits:016x}")),
                ),
                PreparedConstValue::NullaryCase { symbol_id } => Some(
                    numeric_literals::EvaluatedConstant::from(format!("case:{symbol_id}")),
                ),
                PreparedConstValue::EvaluatedRef { .. } => {
                    prepared.evaluated_constant(value_id).cloned()
                }
            });
        let declaration = source_admission::RetainedDeclaration::from_source_occurrence(
            source_file.clone(),
            span.span,
            symbols::SymbolKind::Const,
        );
        reads.push(ConstantRead::from_evaluated(
            constant.name.as_str(ast).to_owned(),
            Some(declaration),
            value,
        ));
    }
    reads
}

/// Source-free provider backing identity resolved from a Build's authored
/// `Build::await_provider::<Requirement, Backing>(builder)` call before the
/// Stage 05 AST cliff.
#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
pub struct ResolvedBuildProviderBacking {
    pub operand_path: Box<str>,
    pub package: PackageKeyIdentity,
    pub declaration_path: Box<str>,
    pub requirement: Box<str>,
    pub application: Box<str>,
}

fn resolve_build_provider_readiness_backings(
    elaboration: &terminal_check_tables::program::Elaboration,
    program: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    build_file_aliases: &[(SourceId, Box<str>, SourceId)],
) -> Result<Vec<ResolvedBuildProviderBacking>, Vec<Diagnostic>> {
    use language_core::build_operations::BuildOperation;
    use syntax_trees::item::Item;
    use terminal_check_tables::program::LoweredBuildSelection;

    let mut resolved_backings = Vec::new();
    let mut readiness_index: Option<(
        Vec<syntax_trees::item::ItemHandle>,
        arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>,
    )> = None;
    for call in &elaboration.build_selection_calls {
        let LoweredBuildSelection::Declaration {
            operation: BuildOperation::ProviderReadiness,
            operands,
            ..
        } = &call.selection
        else {
            continue;
        };
        let [_requirement_operand, backing_operand] = operands.as_ref() else {
            return Err(vec![
                Diagnostic::error(
                    "Build provider readiness requires a requirement and a backing operand",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
            ]);
        };
        let operand_path = backing_operand
            .path
            .iter()
            .map(|(segment, _)| segment.as_ref())
            .collect::<Vec<_>>()
            .join("::");
        if resolved_backings
            .iter()
            .any(|existing: &ResolvedBuildProviderBacking| {
                existing.operand_path.as_ref() == operand_path.as_str()
            })
        {
            continue;
        }
        let operand_span = backing_operand
            .path
            .first()
            .map(|(_, span)| *span)
            .unwrap_or_default();
        let refuse = |detail: &str| {
            vec![
                Diagnostic::error(detail)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid)
                    .with_source_span(operand_span),
            ]
        };
        let (target_source, target_name) = if operand_path.starts_with('|') {
            let locator = semantic_vocabulary::SourceLocator::parse(&operand_path).ok_or_else(
                || {
                    refuse("Build provider backing has no visible public implementation in its supplied library")
                },
            )?;
            let Some(alias) = locator.alias else {
                return Err(refuse(
                    "Build provider backing has no visible public implementation in its supplied library",
                ));
            };
            let mut targets: Vec<SourceId> = build_file_aliases
                .iter()
                .filter_map(|(importer, name, target)| {
                    (*importer == operand_span.source_id && name.as_ref() == alias)
                        .then_some(*target)
                })
                .collect();
            targets.sort_unstable_by_key(|id| id.0);
            targets.dedup();
            let resolved_target = match targets.as_slice() {
                [target] => Some(*target),
                [] => crate::driver::compile_product::ProductNames {
                    sources: files,
                    resolved: &program.resolved,
                }
                .resolve(operand_span.source_id, &operand_path)
                .map(|(source, _)| source)
                .map_err(|_| {
                    refuse("Build provider backing has no visible public implementation in its supplied library")
                })?,
                _ => {
                    return Err(refuse(
                        "Build provider backing has no visible public implementation in its supplied library",
                    ));
                }
            };
            (resolved_target, locator.declaration.to_owned())
        } else {
            (Some(operand_span.source_id), operand_path.clone())
        };
        let (public_aliased_conformances, trait_by_symbol) =
            readiness_index.get_or_insert_with(|| {
                let mut conformances = Vec::new();
                let mut traits = arena::FlatFnvMap::new();
                for &handle in program.ast.root_item_handles() {
                    match program.ast.root_item(handle) {
                        Item::Conformance(conformance)
                            if conformance.is_public && conformance.alias.is_some() =>
                        {
                            conformances.push(handle);
                        }
                        Item::Trait(_) => {
                            if let Some(symbol) =
                                program.resolved.item_symbol(&program.dense_index, handle)
                                && !traits.contains_key(symbol.raw())
                            {
                                traits.insert(symbol.raw(), handle);
                            }
                        }
                        Item::Conformance(_)
                        | Item::Const(_)
                        | Item::Data(_)
                        | Item::Domain(_)
                        | Item::Machine(_)
                        | Item::Measure(_)
                        | Item::Package(_)
                        | Item::TypeAlias(_)
                        | Item::Use(_) => {}
                    }
                }
                (conformances, traits)
            });
        let mut matches = public_aliased_conformances
            .iter()
            .copied()
            .filter_map(|handle| {
                let Item::Conformance(conformance) = program.ast.root_item(handle) else {
                    return None;
                };
                let alias = conformance.alias.as_ref()?;
                let span = alias.source_span();
                if alias.as_str(&program.ast) != target_name {
                    return None;
                }
                if target_source.is_some_and(|expected| span.source_id != expected) {
                    return None;
                }
                let file = files.get(span.source_id)?;
                let package = file.package_identity?;
                let (trait_name, trait_source) = program
                    .resolved
                    .item_symbol(&program.dense_index, handle)
                    .and_then(|symbol| program.resolved.conformance_trait(symbol))
                    .and_then(|trait_symbol| trait_by_symbol.get(trait_symbol.raw()).copied())
                    .and_then(|item| {
                        let Item::Trait(trait_def) = program.ast.root_item(item) else {
                            return None;
                        };
                        Some((
                            trait_def.name.as_str(&program.ast).to_owned(),
                            Some(trait_def.name.source_span().source_id),
                        ))
                    })
                    .unwrap_or_else(|| {
                        (conformance.trait_name.as_str(&program.ast).to_owned(), None)
                    });
                let (requirement, application) = elaboration
                    .module
                    .interfaces
                    .service_schemas
                    .iter()
                    .find(|schema| {
                        schema.surface.identities.text(schema.surface.trait_name)
                            == trait_name.as_str()
                    })
                    .and_then(|schema| {
                        Some((
                            elaboration
                                .module
                                .identities
                                .text(schema.declaration)?
                                .to_owned(),
                            elaboration
                                .module
                                .identities
                                .text(schema.application)
                                .unwrap_or("")
                                .to_owned(),
                        ))
                    })
                    .unwrap_or_else(|| {
                        use application_identity::type_identity::encoding::{
                            CoordinateTag, atom, byte_atom, compound,
                        };
                        use application_identity::type_identity::vocabulary::{
                            NameForm, OwnerForm,
                        };
                        let canonical_declaration = trait_source
                            .and_then(|source_id| {
                                if let Some(digest) = files
                                    .bundled_core_file(source_id)
                                    .and_then(|core| core.core_revision_digest())
                                {
                                    Some(compound(
                                        NameForm::Nominal,
                                        [
                                            byte_atom(OwnerForm::ToolchainSource, digest),
                                            atom(CoordinateTag::Path, trait_name.as_str()),
                                        ],
                                    ))
                                } else {
                                    let pkg = files.get(source_id)?.package_identity?;
                                    Some(compound(
                                        NameForm::Nominal,
                                        [
                                            byte_atom(OwnerForm::Package, &pkg.digest()),
                                            atom(CoordinateTag::Path, trait_name.as_str()),
                                        ],
                                    ))
                                }
                            })
                            .unwrap_or_else(|| trait_name.clone());
                        (canonical_declaration, trait_name)
                    });
                Some(ResolvedBuildProviderBacking {
                    operand_path: Box::from(operand_path.as_str()),
                    package,
                    declaration_path: Box::from(target_name.as_str()),
                    requirement: requirement.into_boxed_str(),
                    application: application.into_boxed_str(),
                })
            });
        let found = match (matches.next(), matches.next()) {
            (Some(backing), None) => backing,
            _ => {
                return Err(refuse(
                    "Build provider backing has no visible public implementation in its supplied library",
                ));
            }
        };
        resolved_backings.push(found);
    }
    Ok(resolved_backings)
}

/// Checked Build invocation produced from a [`SideTableBuildInterval`]
/// through Stages `04 -> 05 -> 06 -> 07`.
pub struct SideTableBuildInvocation {
    pub accepted: Arc<crate::publication::AcceptedTerminalSummary>,
    pub produced: ProducedTerminalProgram,
    pub entry_name: Arc<str>,
    pub entry_span: source_text::SourceSpan,
    pub build_receiver_validation:
        Result<symbol_resolved_trees::side_table::SymbolId, &'static str>,
    pub rejoinable_constants: Vec<(source_admission::SourceFile, Span, u64)>,
    pub evaluated_constants: Vec<ConstantRead>,
    pub folded_under_providers: bool,
    pub resolved_provider_backings: Vec<ResolvedBuildProviderBacking>,
}

fn validate_side_table_build_receiver(
    program: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    entry_item: syntax_trees::declarations::ItemHandle,
    machine: &syntax_trees::declarations::Machine,
) -> Result<symbol_resolved_trees::side_table::SymbolId, &'static str> {
    use typed_trees::side_table::{REFERENCE_ACCESS_MUTABLE, TypeId, TypeKind};

    if machine.attached_data.is_some()
        || !program.ast.roots.items.contains(&entry_item)
        || program
            .resolved
            .item_symbol(&program.dense_index, entry_item)
            .is_none()
    {
        return Err("Build entry must be a free machine in the selected Build source");
    }
    let entry = program
        .ast
        .items
        .state_handles(machine.states)
        .first()
        .ok_or("Build entry has no source entry state")?;
    let state = program.ast.items.state(*entry);
    let [parameter] = program.ast.items.state_parameters(state.parameters) else {
        return Err("Build activation requires its one original BuildPlan parameter");
    };
    let parameter = program.ast.items.state_parameter(*parameter);
    let pool = &program.typed.type_pool;
    let reference = program
        .type_reference_type(parameter.type_reference)
        .and_then(|ty| pool.row(ty))
        .filter(|row| {
            !parameter.is_const
                && !parameter.relevance.is_erased()
                && row.kind == TypeKind::Reference
                && row.data_second == REFERENCE_ACCESS_MUTABLE
        })
        .ok_or("Build entry requires an executable mutable borrow of BuildPlan")?;

    let invalid = "Build entry receiver must name the exact toolchain BuildPlan type";
    let referent = TypeId::new(reference.data_first)
        .and_then(|ty| pool.row(ty))
        .filter(|row| matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance))
        .ok_or(invalid)?;
    program
        .resolved
        .unique_intrinsic(symbol_resolved_trees::side_table::IntrinsicDeclaration::BuildPlan)
        .filter(|plan| plan.raw() == referent.data_first)
        .ok_or(invalid)
}

/// Complete Build compilation judgment carrying the published
/// invocation summary, executable Psi program, declaration usage, and stats.
pub struct SideTableBuildJudgment {
    pub invocation: SideTableBuildInvocation,
    pub declaration_usage: crate::DeclarationUsageAdvisories,
    pub stats: crate::driver::frontend_stats::FrontendStageStats,
}

/// Product declaration frontier backed by frozen
/// [`syntax_trees::SyntaxTrees`] and Stage 02–03 additive side-tables.
#[cfg(test)]
pub(crate) struct SideTableProductDeclarations {
    pub(crate) files: Arc<crate::source_inputs::SourceMap>,
}

#[cfg(test)]
impl SideTableProductDeclarations {
    /// Rejoin a Build query's authored locations to this admitted side-table
    /// declaration frontier.
    pub(crate) fn rejoin_product_query_origin(
        &self,
        authored: &crate::source_inputs::SourceMap,
        occurrence: source_text::SourceSpan,
        selecting: Option<source_text::SourceSpan>,
    ) -> Result<(source_text::SourceSpan, Option<source_text::SourceSpan>), String> {
        let author = authored
            .file_at(occurrence)
            .ok_or("Product query lost its authored source occurrence")?;
        let selected = self
            .files
            .rejoined_source_id(author)
            .ok_or("Product query author lost its admitted source correspondence")?;
        let occurrence = source_text::SourceSpan::new(selected, occurrence.span);
        let selecting = selecting
            .map(|span| {
                let author = authored
                    .file_at(span)
                    .ok_or("declaration query lost its selecting source")?;
                let selected = self
                    .files
                    .rejoined_source_id(author)
                    .ok_or("declaration query lost its selecting source correspondence")?;
                Ok::<_, String>(source_text::SourceSpan::new(selected, span.span))
            })
            .transpose()?;
        Ok((occurrence, selecting))
    }
}

fn resolve_and_type_stage_via_side_tables(
    mut parsed: ParsedStageSources,
    entry: source_text::SourceSpan,
    providers: &crate::InterpretedProviderSelections,
    deferred: imports::DeferredBuildImports,
    timings: &mut CompileTimings,
) -> Result<
    (
        symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
        Arc<crate::source_inputs::SourceMap>,
    ),
    Vec<Diagnostic>,
> {
    let primary = entry.source_id;
    if !parsed.files.source_is_selected(primary)
        || parsed
            .roots
            .iter()
            .any(|id| !parsed.files.source_is_selected(*id))
    {
        return Err(vec![
            Diagnostic::error("stage root is outside its selected sources")
                .with_refusal_kind(DriverRefusalKind::UnselectedStageRoot),
        ]);
    }
    parsed.syntax.set_primary_source(primary);
    parsed.syntax.materialize_all_deferred(timings)?;
    let syntax = Arc::unwrap_or_clone(parsed.syntax.trees);
    let files = parsed.files;
    let imports = parsed.imports;
    // Resolution and typing borrow the frozen syntax. On a deferred refusal
    // reclaim it from the typed program and change only the selected roots.
    let retry = (!deferred.is_empty()).then(|| imports.clone());
    let resolution = syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
        syntax,
        sources: Some(Arc::clone(&files)),
        top_level_bindings: imports,
    };
    let mut pipeline = crate::driver::frontend_pipeline::FrontendPipeline::new(
        crate::driver::frontend_pipeline::FrontendMode::Build,
        timings,
    );
    let (resolved, mut resolved_symbols) = pipeline.stage02_resolve(
        resolution,
        syntax_trees_to_symbol_resolved_trees::ResolutionOptions::default(),
        None,
    );
    let resolved = if resolved.is_ok() {
        resolved
    } else {
        let Some(imports) = retry.filter(|_| deferred.all_refusals_are_deferred(&resolved)) else {
            return Err(diagnostics::DiagnosticStage::Checking
                .attribute(deferred.resolution_diagnostics(&resolved)));
        };
        let program = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        let pruned = prune_unreachable_deferred_build_declarations(
            program,
            files.as_ref(),
            entry,
            providers,
            &deferred,
        )?;
        let clean_resolution = syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
            syntax: pruned,
            sources: Some(Arc::clone(&files)),
            top_level_bindings: imports,
        };
        let clean_resolved =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(clean_resolution);
        if !clean_resolved.is_ok() {
            return Err(diagnostics::DiagnosticStage::Checking
                .attribute(deferred.resolution_diagnostics(&clean_resolved)));
        }
        resolved_symbols = crate::driver::frontend_stats::ResolvedStageCounts::from_side_table(
            &clean_resolved.side_table,
        )
        .symbol_count;
        clean_resolved
    };
    let program = pipeline.stage03_type(
        resolved,
        resolved_symbols,
        None,
        crate::driver::frontend_pipeline::Stage03TypeOptions::default(),
    )?;
    Ok((program, files))
}

fn root_item_anchor_span(
    syntax: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::declarations::ItemHandle,
) -> source_text::SourceSpan {
    use syntax_trees::item::Item;
    match syntax.root_item(handle) {
        Item::Machine(item) => item.name.source_span(),
        Item::Trait(item) => item.name.source_span(),
        Item::Conformance(item) => item.alias.as_ref().map_or_else(
            || item.trait_name.source_span(),
            |alias| alias.source_span(),
        ),
        Item::Data(item) => item.name.source_span(),
        Item::Const(item) => item.declaration.name.source_span(),
        Item::TypeAlias(item) => item.name.source_span(),
        Item::Domain(item) => item.name.source_span(),
        Item::Measure(item) => syntax
            .items
            .identifier_path_members(item.name)
            .first()
            .map_or_else(source_text::SourceSpan::default, |id| id.source_span()),
        Item::Package(item) => syntax
            .items
            .identifier_path_members(item.path)
            .first()
            .map_or_else(source_text::SourceSpan::default, |id| id.source_span()),
        Item::Use(item) => item.span,
    }
}

/// Computes each root item's half-open byte range `(source_id, start, end)` within
/// its source file from sorted root anchor positions.
type RootRange = (source_text::SourceId, usize, usize);

fn root_item_ranges(syntax: &syntax_trees::SyntaxTrees) -> (Vec<RootRange>, Vec<usize>) {
    let handles = syntax.root_item_handles();
    let mut order: Vec<(usize, source_text::SourceId, usize)> = handles
        .iter()
        .copied()
        .enumerate()
        .map(|(index, handle)| {
            let anchor = root_item_anchor_span(syntax, handle);
            (index, anchor.source_id, anchor.span.start)
        })
        .collect();
    order.sort_unstable_by_key(|&(_, source_id, start)| (source_id.0, start));
    let mut ranges = vec![(source_text::SourceId(0), 0usize, 0usize); handles.len()];
    for order_index in 0..order.len() {
        let (index, source_id, start) = order[order_index];
        let end = order
            .get(order_index + 1)
            .filter(|&&(_, next_src, _)| next_src == source_id)
            .map_or(usize::MAX, |&(_, _, next_start)| next_start);
        ranges[index] = (source_id, start, end);
    }
    (
        ranges,
        order.into_iter().map(|(index, _, _)| index).collect(),
    )
}

fn range_contains(range: RootRange, span: source_text::SourceSpan) -> bool {
    range.0 == span.source_id && range.1 <= span.span.start && span.span.end <= range.2
}

/// When a Build stage has unavailable `DeferredBuildImports` whose only
/// Stage 02 refusals belong to declarations referencing those imports, check
/// whether any such declaration is reachable from the Build entry or its
/// selected interpreter providers. Reachable deferred declarations fail closed
/// with their import refusal; unreachable ones are pruned before clean
/// re-resolution and typing.
fn prune_unreachable_deferred_build_declarations(
    program: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    entry: source_text::SourceSpan,
    providers: &crate::InterpretedProviderSelections,
    deferred: &imports::DeferredBuildImports,
) -> Result<syntax_trees::SyntaxTrees, Vec<Diagnostic>> {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::Item;

    let root_handles = program.ast.root_item_handles();
    let (ranges, order) = root_item_ranges(&program.ast);

    let mut is_deferred = vec![false; root_handles.len()];
    for (index, &(source_id, start, end)) in ranges.iter().enumerate() {
        if deferred.has_declaration_in_range(source_id, start, end) {
            is_deferred[index] = true;
        }
    }

    // Fail closed if any typing refusal occurred outside a deferred declaration.
    for refusal in program.typed.refusals() {
        let inside_deferred = ranges
            .iter()
            .enumerate()
            .any(|(index, &range)| is_deferred[index] && range_contains(range, refusal.span));
        if !inside_deferred {
            return Err(program.typing_diagnostics());
        }
    }

    // Stage 02 assigns one-based symbol IDs. Only item symbols can own roots.
    let last_symbol = program
        .resolved
        .item_syms
        .as_slice()
        .iter()
        .copied()
        .max()
        .unwrap_or(0);
    let mut symbol_to_root = vec![usize::MAX; last_symbol as usize + 1];
    for (index, &handle) in root_handles.iter().enumerate() {
        if let Some(symbol) = program.resolved.item_symbol(&program.dense_index, handle) {
            symbol_to_root[symbol.raw() as usize] = index;
        }
    }
    let lookup_root = |symbol: u32| {
        symbol_to_root
            .get(symbol as usize)
            .copied()
            .filter(|&index| index != usize::MAX)
    };

    let owner_of = |span: source_text::SourceSpan| -> Option<usize> {
        // An empty span on a shared endpoint belongs to the first matching
        // declaration in root order, just as for the refusal check above.
        let first = order.partition_point(|&index| {
            let (source, _, end) = ranges[index];
            (source.0, end) < (span.source_id.0, span.span.end)
        });
        order[first..]
            .iter()
            .copied()
            .take_while(|&index| range_contains(ranges[index], span))
            .min()
    };

    // Build adjacency list between root items from typed call targets,
    // resolved expression symbols, and resolved type references.
    let mut heads = vec![None; root_handles.len()];
    let mut edges = Vec::with_capacity(root_handles.len());
    let mut link = |owner: usize, target: usize| {
        let previous = heads[owner].replace(edges.len());
        edges.push((target, previous));
    };
    let mut resolved_call_callees = vec![false; program.dense_index.expressions.len()];
    for dense_index in 0..program.dense_index.expressions.len() {
        let Some(expr_handle) = program.dense_index.expressions.handle_at(dense_index) else {
            continue;
        };
        let expression_slot = dense_index as u32;
        if let Some(target_sym) = program.typed.call_target_for_expression(expression_slot) {
            let expression_node = program.ast.expressions.expression(expr_handle);
            let expression_span = program.ast.expressions.source_span(expr_handle);
            if let ExpressionNode::Call(call) = expression_node
                && let Some(callee_slot) = program.dense_index.expression_slot(call.callee)
            {
                resolved_call_callees[callee_slot as usize] = true;
            }
            if let (Some(owner), Some(target)) =
                (owner_of(expression_span), lookup_root(target_sym))
            {
                link(owner, target);
            }
        }
    }
    for (dense_index, resolved_callee) in resolved_call_callees.into_iter().enumerate() {
        if resolved_callee {
            continue;
        }
        let Some(expr_handle) = program.dense_index.expressions.handle_at(dense_index) else {
            continue;
        };
        if let Some(target_sym) = program
            .resolved
            .expression_symbol(&program.dense_index, expr_handle)
        {
            let expression_span = program.ast.expressions.source_span(expr_handle);
            if let (Some(owner), Some(target)) =
                (owner_of(expression_span), lookup_root(target_sym.raw()))
            {
                link(owner, target);
            }
        }
    }
    for dense_index in 0..program.dense_index.type_references.len() {
        let Some(ty_handle) = program.dense_index.type_references.handle_at(dense_index) else {
            continue;
        };
        if let Some(target_sym) = program
            .resolved
            .type_symbol(&program.dense_index, ty_handle)
        {
            use syntax_trees::types::TypeReferenceNode;
            let ty_span = match program.ast.type_references.type_reference(ty_handle) {
                TypeReferenceNode::Named(ident) => Some(ident.source_span()),
                TypeReferenceNode::Generic { base_name, .. } => Some(base_name.source_span()),
                TypeReferenceNode::StaticSelection(arg)
                | TypeReferenceNode::ConstructorCarrier(arg) => {
                    arg.path.last().map(|ident| ident.source_span())
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => None,
            };
            if let Some(ty_span) = ty_span
                && let (Some(owner), Some(target)) =
                    (owner_of(ty_span), lookup_root(target_sym.raw()))
            {
                link(owner, target);
            }
        }
    }

    // Seed reachability from the Build entry and any selected interpreter providers.
    let mut visited = vec![false; root_handles.len()];
    let mut worklist = Vec::new();
    for (index, &handle) in root_handles.iter().enumerate() {
        if let Item::Machine(machine) = program.ast.root_item(handle)
            && machine.name.source_span() == entry
        {
            visited[index] = true;
            worklist.push(index);
        }
    }
    if !providers.is_empty() {
        let BuildProviders { explicit, defaults } =
            BuildProviders::resolve(&program, files, providers)?;
        for selection in explicit.iter().chain(defaults.iter()) {
            if let Some(target) = lookup_root(selection.provider.symbol.raw())
                && !visited[target]
            {
                visited[target] = true;
                worklist.push(target);
            }
        }
    }

    while let Some(current) = worklist.pop() {
        let mut cursor = heads[current];
        while let Some(edge) = cursor {
            let (next, previous) = edges[edge];
            cursor = previous;
            if !visited[next] {
                visited[next] = true;
                worklist.push(next);
            }
        }
    }

    let reached_deferred_ranges: Vec<(source_text::SourceId, usize, usize)> = ranges
        .iter()
        .enumerate()
        .filter(|&(index, _)| visited[index] && is_deferred[index])
        .map(|(_, &range)| range)
        .collect();
    if !reached_deferred_ranges.is_empty() {
        deferred.require_in_ranges(&reached_deferred_ranges)?;
    }

    let mut indices = 0..root_handles.len();
    let mut syntax = program.ast;
    syntax.roots.items.retain(|_| {
        let index = indices.next().expect("one reachability row per root");
        !is_deferred[index] || visited[index]
    });
    Ok(syntax)
}

pub(super) fn resolve_and_type_declarations(
    resolution: syntax_trees_to_symbol_resolved_trees::ResolutionRequest,
    member: &syntax_trees_to_symbol_resolved_trees::MemberTypes,
) -> Result<symbol_resolved_trees_to_typed_trees::TypedMemberTypes, Vec<Diagnostic>> {
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_member_types(resolution, member);
    if !resolved.program.is_ok() {
        return Err(
            imports::DeferredBuildImports::default().resolution_diagnostics(&resolved.program)
        );
    }
    let typed = symbol_resolved_trees_to_typed_trees::type_resolved_member_types(
        resolved,
        &member.references,
    );
    require_typed(typed.declarations())?;
    Ok(typed)
}

pub(super) fn resolve_and_type_declarations_with_base(
    base: &mut syntax_trees_to_symbol_resolved_trees::MemberQueryBase,
    member: &syntax_trees_to_symbol_resolved_trees::MemberTypes,
) -> Result<symbol_resolved_trees_to_typed_trees::TypedMemberTypes, Vec<Diagnostic>> {
    let resolved =
        syntax_trees_to_symbol_resolved_trees::resolve_member_types_with_base(base, member);
    if !resolved.program.is_ok() {
        let diagnostics =
            imports::DeferredBuildImports::default().resolution_diagnostics(&resolved.program);
        base.restore(resolved.program.ast, resolved.program.dense_index);
        return Err(diagnostics);
    }
    let typed = symbol_resolved_trees_to_typed_trees::type_resolved_member_types(
        resolved,
        &member.references,
    );
    if let Err(diagnostics) = require_typed(typed.declarations()) {
        let program = typed.into_declarations();
        base.restore(program.ast, program.dense_index);
        return Err(diagnostics);
    }
    Ok(typed)
}

fn require_typed(
    typed_program: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
) -> Result<(), Vec<Diagnostic>> {
    if !typed_program.is_ok() {
        return Err(typed_program.typing_diagnostics());
    }
    Ok(())
}

/// Source selected for declaration queries issued by a suspended Build.
pub struct ProductDeclarationSource(BuildStageSource);

/// Exact assembled input frontier of a `ProductDeclarationSource`.
///
/// Two assembled declaration queries with the same base inputs and identical
/// frontiers feed identical inputs into `ProductDeclarationSource::prepare`.
#[derive(Clone, PartialEq, Eq)]
pub struct ProductDeclarationFrontier {
    roots: Vec<SourceId>,
    selected_files: Vec<(
        SourceId,
        std::path::PathBuf,
        source_provenance::DependencyScope,
        Option<PackageKeyIdentity>,
    )>,
    imports: Vec<crate::representations::source_symbols::SourceScopedTopLevelBinding>,
    build_sources: Vec<SourceId>,
    pending_imports: Vec<PendingBuildImport>,
    entry: source_text::SourceSpan,
}

impl ProductDeclarationSource {
    pub fn new(source: BuildStageSource) -> Self {
        Self(source)
    }

    pub fn parsed(&self) -> &ParsedStageSources {
        &self.0.parsed
    }

    pub fn frontier(&self) -> ProductDeclarationFrontier {
        let mut selected_files: Vec<_> = self
            .0
            .parsed
            .files
            .selected_files()
            .map(|file| {
                (
                    file.source_id,
                    file.path.to_path_buf(),
                    file.dependency_scope,
                    file.package_identity,
                )
            })
            .collect();
        if selected_files.len() > 1
            && !selected_files.is_sorted_by_key(|(source_id, _, _, _)| source_id.0)
        {
            selected_files.sort_unstable_by_key(|(source_id, _, _, _)| source_id.0);
        }
        let mut build_sources = self.0.build_sources.clone();
        if build_sources.len() > 1 {
            if !build_sources.is_sorted_by_key(|source_id| source_id.0) {
                build_sources.sort_unstable_by_key(|source_id| source_id.0);
            }
            build_sources.dedup();
        }
        ProductDeclarationFrontier {
            roots: self.0.parsed.roots.clone(),
            selected_files,
            imports: self.0.parsed.imports.clone(),
            build_sources,
            pending_imports: self.0.pending_imports.clone(),
            entry: self.0.entry,
        }
    }

    /// Resolve and type Product declarations directly over frozen `SyntaxTrees`
    /// and Stage 02–03 additive side-tables.
    #[cfg(test)]
    pub(crate) fn prepare_side_table(
        self,
        timings: &mut CompileTimings,
    ) -> Result<SideTableProductDeclarations, Vec<Diagnostic>> {
        let deferred = imports::DeferredBuildImports::new(self.0.pending_imports)?;
        let (program, files) = resolve_and_type_stage_via_side_tables(
            self.0.parsed,
            self.0.entry,
            &crate::InterpretedProviderSelections::default(),
            deferred,
            timings,
        )?;
        let _ = program;
        Ok(SideTableProductDeclarations { files })
    }
}

impl BuildStageSource {
    /// Parse the command-line profile grammar for a free declaration in the entry file.
    /// The source span selects the machine even if an import uses the same spelling.
    pub fn named_profile(
        name: &str,
        declaration: source_text::Span,
    ) -> Option<(&str, source_text::Span)> {
        let profile = name.strip_prefix("build_profile_")?;
        Some((profile, declaration))
    }

    /// Resolve and type this Build stage directly over frozen `SyntaxTrees` and
    /// Stage 02–03 additive side-tables.
    pub fn prepare_side_table(
        self,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildInterval, Vec<Diagnostic>> {
        let build_file_aliases = self.file_aliases();
        let deferred = imports::DeferredBuildImports::new(self.pending_imports)?;
        let entry = self.entry;
        let build_sources = self.build_sources;
        let imports = self.parsed.imports.clone();
        let (program, files) = resolve_and_type_stage_via_side_tables(
            self.parsed,
            entry,
            providers,
            deferred,
            timings,
        )?;
        let providers = BuildProviders::resolve(&program, &files, providers)?;
        Ok(SideTableBuildInterval {
            appended: None,
            appended_prefix: None,
            frontend: None,
            providers,
            program,
            files,
            build_sources,
            entry,
            build_file_aliases,
            imports,
        })
    }
}

impl crate::StageSource<'_> {}

impl crate::SourcePreparation {
    /// Join independent Build tasks on the shared compiler budget.
    pub fn join_build_work<Local: Send, Isolated: Send>(
        local: impl FnOnce() -> Local + Send,
        isolated: impl FnOnce() -> Isolated + Send,
    ) -> (Local, Isolated) {
        worker_budget::join(local, isolated)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;
    use std::path::PathBuf;

    fn build_stage_from_source(
        path: &str,
        root: &str,
        owner: Option<PackageKeyIdentity>,
        origin: SourceOrigin,
        text: &str,
    ) -> (BuildStageSource, SourceId, Span) {
        let mut sources = SourceMap::default();
        let source_id = sources
            .add_checked_instance(
                PathBuf::from(path),
                text.to_owned(),
                PathBuf::from(root),
                owner,
                origin,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let files = Arc::new(sources);
        let parsed = ParsedStageSources::parse(files, vec![source_id], Vec::new()).unwrap();
        let entry_offset = text.find("build").expect("entry machine name in fixture");
        let entry_span = Span::new(entry_offset, entry_offset + "build".len());
        let stage = BuildStageSource {
            parsed,
            build_sources: vec![source_id],
            pending_imports: Vec::new(),
            entry: source_text::SourceSpan::new(source_id, entry_span),
        };
        (stage, source_id, entry_span)
    }

    #[test]
    fn deferred_build_import_follows_transitive_calls() {
        for (body, reachable) in [("7u64", false), ("helper()", true)] {
            let text = format!(
                "use missing.omg;\n\
                 machine helper() -> u64 reaches none {{ |missing|::value() }}\n\
                 machine build() -> u64 reaches none {{ {body} }}\n"
            );
            let (mut stage, source, _) = build_stage_from_source(
                "package/build.omg",
                "package",
                None,
                SourceOrigin::User,
                &text,
            );
            let syntax = stage.parsed.syntax.clone().into_trees();
            let syntax_trees::item::Item::Use(import) =
                syntax.root_item(syntax.root_item_handles()[0])
            else {
                panic!("fixture starts with a file import");
            };
            stage.pending_imports.push(PendingBuildImport {
                source,
                span: import.span.span,
                target: crate::SourceImportTarget {
                    root: None,
                    alias: "missing".into(),
                    path: "missing.omg".into(),
                },
                declarations: syntax
                    .items
                    .file_qualifiers(import.qualifiers)
                    .iter()
                    .map(|usage| usage.declaration)
                    .collect(),
            });
            let result =
                stage.prepare_side_table(&Default::default(), &mut CompileTimings::default());
            if reachable {
                let errors = result
                    .err()
                    .expect("the reachable call requires its import");
                assert!(
                    errors.iter().any(|error| error.refusal_kind
                        == Some(DriverRefusalKind::MissingBuildImport.into())),
                    "{errors:?}"
                );
            } else {
                result.expect("an unused helper does not require its import");
            }
        }
    }

    #[test]
    fn side_table_build_interval_prepares_rejoins_and_enforces_owner_boundaries() {
        let source_text = "const LIMIT: u64 = 7u64;\nmachine build() -> u64 { LIMIT }\n";
        let (anonymous_stage, _, _) = build_stage_from_source(
            "package/build.omg",
            "package",
            None,
            SourceOrigin::User,
            source_text,
        );
        let mut timings = CompileTimings::default();
        let anonymous_interval = anonymous_stage
            .prepare_side_table(&Default::default(), &mut timings)
            .unwrap();
        let consts = anonymous_interval.rejoinable_const_declarations();
        assert_eq!(consts.len(), 1);
        assert_eq!(
            consts[0].0.path.as_ref(),
            std::path::Path::new("package/build.omg")
        );

        let anonymous_entry = anonymous_interval
            .program
            .ast
            .roots
            .items
            .iter()
            .copied()
            .find(|&handle| {
                matches!(
                    anonymous_interval.program.ast.root_item(handle),
                    syntax_trees::item::Item::Machine(_)
                )
            })
            .unwrap();
        let retained = anonymous_interval
            .retain_machine_declaration(anonymous_entry)
            .unwrap();

        // Anonymous capture can be promoted to a real package owner on rejoin.
        let real_owner = PackageKeyIdentity::from_digest([11; 32]).unwrap();
        let (owned_stage, _, _) = build_stage_from_source(
            "package/build.omg",
            "package",
            Some(real_owner),
            SourceOrigin::User,
            source_text,
        );
        let owned_interval = owned_stage
            .prepare_side_table(&Default::default(), &mut timings)
            .unwrap();
        let rejoined_handle = owned_interval
            .rejoin_build_activation(Some(real_owner), &retained)
            .unwrap();
        assert!(matches!(
            owned_interval.program.ast.root_item(rejoined_handle),
            syntax_trees::item::Item::Machine(_)
        ));

        // Wrong subject owner must be refused fail-closed.
        let other_owner = PackageKeyIdentity::from_digest([22; 32]).unwrap();
        let err = owned_interval
            .rejoin_build_activation(Some(other_owner), &retained)
            .unwrap_err();
        assert!(err.contains("outside"), "{err}");

        // Toolchain default Build entry rejoins even under a named subject.
        let default_text = "machine build() -> u64 { 0u64 }\n";
        let (default_stage, _, _) = build_stage_from_source(
            source_admission::source_identity::DEFAULT_BUILD_PATH,
            source_admission::source_identity::DEFAULT_BUILD_PATH,
            None,
            SourceOrigin::Toolchain,
            default_text,
        );
        let default_interval = default_stage
            .prepare_side_table(&Default::default(), &mut timings)
            .unwrap();
        let default_entry = default_interval.program.ast.roots.items[0];
        let default_retained = default_interval
            .retain_machine_declaration(default_entry)
            .unwrap();
        assert_eq!(
            default_interval
                .rejoin_build_activation(Some(real_owner), &default_retained)
                .unwrap(),
            default_entry
        );
    }

    #[test]
    fn side_table_product_declarations_rejoins_query_origin_without_typed_trees() {
        let source_text = "const ANSWER: u64 = 42u64;\nmachine build() -> u64 { ANSWER }\n";
        let (authored_stage, authored_id, entry_span) = build_stage_from_source(
            "package/build.omg",
            "package",
            None,
            SourceOrigin::User,
            source_text,
        );
        let authored_files = Arc::clone(&authored_stage.parsed.files);
        let product_source = ProductDeclarationSource::new(authored_stage);
        let mut timings = CompileTimings::default();
        let declarations = product_source.prepare_side_table(&mut timings).unwrap();

        let occurrence = source_text::SourceSpan::new(authored_id, entry_span);
        let (rejoined_occurrence, rejoined_selecting) = declarations
            .rejoin_product_query_origin(&authored_files, occurrence, Some(occurrence))
            .unwrap();
        assert_eq!(rejoined_occurrence.span, entry_span);
        assert_eq!(rejoined_selecting, Some(rejoined_occurrence));

        // Unknown authored source must be refused.
        let missing = source_text::SourceSpan::new(SourceId(999), entry_span);
        assert!(
            declarations
                .rejoin_product_query_origin(&authored_files, missing, None)
                .is_err()
        );
    }

    #[test]
    fn side_table_build_interval_checks_provisional_subject_and_machine_selection() {
        let mut timings = CompileTimings::default();

        // Entry-only user Build needs no provisional whole-subject check.
        let (entry_only_stage, source_id, entry_span) = build_stage_from_source(
            "package/build.omg",
            "package",
            None,
            SourceOrigin::User,
            "machine build() -> u64 { 0u64 }\n",
        );
        let entry_only = entry_only_stage
            .prepare_side_table(&Default::default(), &mut timings)
            .unwrap();
        let entry_source_span = source_text::SourceSpan::new(source_id, entry_span);
        assert!(
            !entry_only.requires_provisional_subject_check(&[source_id], Some(entry_source_span))
        );
        let entries = entry_only.machine_selection_entries();
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].0, entry_source_span);
        assert!(entries[0].1);

        // Extra top-level user machine requires provisional subject check.
        let (extra_machine_stage, source_id, entry_span) = build_stage_from_source(
            "package/build.omg",
            "package",
            None,
            SourceOrigin::User,
            "machine helper() -> u64 { 1u64 }\nmachine build() -> u64 { helper() }\n",
        );
        let extra_machine = extra_machine_stage
            .prepare_side_table(&Default::default(), &mut timings)
            .unwrap();
        assert!(extra_machine.requires_provisional_subject_check(
            &[source_id],
            Some(source_text::SourceSpan::new(source_id, entry_span)),
        ));
    }

    #[test]
    fn side_table_build_stage_compiles_judges_and_publishes_without_typed_trees() {
        let mut timings = CompileTimings::default();
        let (stage, source_id, entry_span) = build_stage_from_source(
            "package/build.omg",
            "package",
            None,
            SourceOrigin::User,
            "const LIMIT: u64 = 42;\nmachine build() -> u64 reaches none { LIMIT }\n",
        );
        let judged = stage
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    crate::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .expect(
                "Build stage should compile, judge, and publish Invocation Psi via additive side-tables",
            );
        assert!(judged.invocation.accepted.is_invocation());
        assert!(judged.invocation.accepted.source_map().is_some());
        assert!(judged.invocation.accepted.entry().is_some());
        let module = judged.invocation.produced.view().module();
        assert!(module.entry.is_some());
        assert!(module.identities.invocation_scope().is_some());
        assert_eq!(
            judged.invocation.entry_span,
            source_text::SourceSpan::new(source_id, entry_span)
        );
        assert_eq!(judged.invocation.rejoinable_constants.len(), 1);

        let (mut missing, _, _) = build_stage_from_source(
            "package/build.omg",
            "package",
            None,
            SourceOrigin::User,
            "const LIMIT: u64 = 42;\nmachine build() -> u64 reaches none { LIMIT }\n",
        );
        missing.entry = source_text::SourceSpan::new(source_id, Span::new(0, 1));
        let refusal = missing
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    crate::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .err()
            .expect("missing entry");
        assert!(
            refusal[0]
                .message
                .contains("no unique matching source declaration")
        );

        // Negative twin: unproved postcondition must fail closed in Stage 06.
        let (bad_stage, _, _) = build_stage_from_source(
            "package/build.omg",
            "package",
            None,
            SourceOrigin::User,
            "machine build(x: u64) -> u64 ensures result > 100 reaches none { x }\n",
        );
        let refusal = bad_stage
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    crate::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .err()
            .expect("unproved Build postcondition must fail closed");
        assert!(!refusal.is_empty());
    }

    fn request_stage(installed: bool) -> BuildStageSource {
        let contract = r#"
public data BuildPlan<'storage> { arguments: @'storage[@'storage[u8]]; }
public data DependencyOptions [copy] {}
public data DependencyRegistration [copy] {}
public data ChildFilesystem<'view> {}
"#;
        let requests = r#"
public boundary trait BuildRequestOperations {
    machine register_path_dependency<'plan, 'view>(
        builder: @BuildPlan<'plan>, explicit_alias: bool8, alias: @[u8], location: @[u8],
        max_reach: DependencyOptions, filesystem: @ChildFilesystem<'view>
    ) -> DependencyRegistration reaches none;
}
"#;
        let entry = r#"
machine build(builder: @mutable BuildPlan) {
    let filesystem: ChildFilesystem = ChildFilesystem {};
    _ = BuildRequestOperations::register_path_dependency(builder, false, "", "a", DependencyOptions {}, @filesystem);
    _ = BuildRequestOperations::register_path_dependency(builder, false, "", "b", DependencyOptions {}, @filesystem);
}
"#;
        let mut sources = SourceMap::default();
        let build_text = if installed {
            entry.to_owned()
        } else {
            format!("{entry}{requests}")
        };
        let prelude = if installed {
            format!("{contract}{requests}")
        } else {
            contract.to_owned()
        };
        let build_id = sources
            .add_checked_instance(
                "package/build.omg".into(),
                build_text,
                "package".into(),
                PackageKeyIdentity::from_digest([7; 32]),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let root = source_admission::source_identity::BUILD_PRELUDE_ROOT;
        let prelude_id = sources
            .add_checked_instance(
                root.into(),
                prelude,
                root.into(),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let offset = entry.find("build(").unwrap();
        let parsed =
            ParsedStageSources::parse(Arc::new(sources), vec![build_id, prelude_id], Vec::new())
                .expect("Build request fixture parses");
        BuildStageSource {
            parsed,
            build_sources: vec![build_id],
            pending_imports: Vec::new(),
            entry: source_text::SourceSpan::new(build_id, Span::new(offset, offset + 5)),
        }
    }

    #[test]
    fn side_table_build_stage_retains_only_installed_request_sites() {
        let mut timings = CompileTimings::default();
        let installed = request_stage(true)
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    crate::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .expect("installed requests compile");
        let produced = &installed.invocation.produced;
        let calls = produced
            .build_requests()
            .calls_for(produced.view())
            .unwrap();
        assert_eq!(calls.len(), 2);
        assert_eq!(
            calls[0].action,
            production::TerminalBuildRequestOperation::PathDependency
        );
        assert_eq!(calls[1].action, calls[0].action);
        assert_eq!(calls[0].site.machine, calls[1].site.machine);
        assert_eq!(calls[0].site.boundary, calls[1].site.boundary);
        assert_ne!(calls[0].site.operation, calls[1].site.operation);
        let module = produced.view().module();
        for request in calls.iter() {
            let machine = module
                .machine(request.site.machine)
                .expect("published machine");
            assert!(machine.boundary_invocations().any(|invocation| {
                invocation.boundary == request.site.boundary
                    && invocation.site
                        == semantic_vocabulary::InvocationSite::Operation(request.site.operation)
            }));
        }

        let (other, _, _) = build_stage_from_source(
            "package/build.omg",
            "package",
            None,
            SourceOrigin::User,
            "machine build() -> u64 reaches none { 42u64 }\n",
        );
        let other = other
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    crate::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .unwrap();
        assert!(
            produced
                .build_requests()
                .calls_for(other.invocation.produced.view())
                .is_none()
        );

        let imitation = request_stage(false)
            .prepare_side_table(&Default::default(), &mut timings)
            .and_then(|interval| {
                interval.judge_and_publish(
                    crate::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut timings,
                )
            })
            .expect("the same ordinary boundary can compile without Build authority");
        let user = &imitation.invocation.produced;
        assert!(
            user.build_requests()
                .calls_for(user.view())
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn side_table_build_bind_checks_designated_product_operands() {
        let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let prelude = r#"
public data Build { marker: u64; }
public boundary trait BuildBindingOperations {
    machine prepare(builder: @Build) -> u64 reaches none;
    machine bind(activation: u64) reaches none;
    machine select(activation: u64) reaches none;
    machine select_provider<Value>(activation: u64, target: u64, option: Value) reaches none;
    machine bind_native<Locator>(activation: u64, target: u64, locator: Locator) reaches none;
}
public machine build_selection_receiver<'activation>(builder: @'activation mutable Build) -> @'activation mutable Build {
    builder
}
"#;
        let build_text = r#"
use main.omg as entries;
machine build(builder: @mutable Build) {
    Build::bind(builder, linux_x86_64::ProgramEntry, |entries|::one);
}
"#;
        let build_id = sources
            .add_checked_instance(
                "package/build.omg".into(),
                build_text,
                "package".into(),
                Some(package),
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let prelude_id = sources
            .add_checked_instance(
                source_admission::source_identity::BUILD_PRELUDE_ROOT.into(),
                prelude,
                source_admission::source_identity::BUILD_PRELUDE_ROOT.into(),
                None,
                SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let product_id = sources
            .add_checked_instance(
                "package/main.omg".into(),
                "machine one() reaches none {}",
                "package".into(),
                Some(package),
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let offset = build_text.find("build(").expect("build entry");
        let entry = source_text::SourceSpan::new(build_id, Span::new(offset, offset + 5));
        let parsed = ParsedStageSources::parse(
            Arc::new(sources),
            vec![build_id, prelude_id, product_id],
            vec![
                crate::source_symbols::SourceScopedTopLevelBinding::new(
                    build_id, prelude_id, "Build",
                ),
                crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                    build_id, product_id, "entries",
                ),
            ],
        )
        .expect("Build::bind fixture parses");
        let stage = BuildStageSource {
            parsed,
            build_sources: vec![build_id],
            pending_imports: Vec::new(),
            entry,
        };
        let judgment = stage
            .prepare_side_table(&Default::default(), &mut CompileTimings::default())
            .and_then(|interval| {
                interval.judge_and_publish(
                    crate::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut CompileTimings::default(),
                )
            })
            .expect("Build::bind fixture compiles cleanly via additive side tables");
        assert!(judgment.invocation.accepted.is_invocation());
        let module = judgment.invocation.produced.view().module();
        assert!(module.entry.is_some());
        assert!(module.identities.invocation_scope().is_some());

        // Native locators must come from the installed core declaration.
        let widened_build = r#"
use main.omg as entries;
use {omega}/language/core/process/external_binding.omg as native;
const linux_x86_64: u64 = 1;
machine build(builder: @mutable Build) {
    Build::select_provider::<|entries|::Output, |entries|::Writer>(builder, linux_x86_64);
    Build::select_representation::<|entries|::Handle, |entries|::Word>(builder);
    Build::bind_native::<|entries|::Output::write>(builder, linux_x86_64, |native|::ForeignBinding::<0, 0, 0>::Syscall { number: 1 });
    Build::accept_boundary::<|entries|::Output>(builder);
    Build::bind(builder, linux_x86_64::ProgramEntry, |entries|::one);
}
"#;
        let compile_selection = |widened_build: &str| {
            let mut widened_sources = crate::source_inputs::SourceMap::default();
            let widened_build_id = widened_sources
                .add_checked_instance(
                    PathBuf::from("package/build.omg"),
                    widened_build,
                    PathBuf::from("package"),
                    Some(package),
                    SourceOrigin::User,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Build,
                )
                .source_id;
            let widened_prelude_id = widened_sources
                .add_checked_instance(
                    PathBuf::from("<build-prelude>"),
                    prelude,
                    PathBuf::from("<build-prelude>"),
                    None,
                    SourceOrigin::Toolchain,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Build,
                )
                .source_id;
            let widened_product_id = widened_sources
                .add_checked_instance(
                    PathBuf::from("package/main.omg"),
                    "public machine one() -> u64 reaches none { 1 }\n",
                    PathBuf::from("package"),
                    Some(package),
                    SourceOrigin::User,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Product,
                )
                .source_id;
            let core =
                PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../source/library/core");
            let mut core_file = |relative: &str| {
                let path = core.join(relative);
                let text = std::fs::read_to_string(&path).expect("read bundled core declaration");
                widened_sources
                    .add_checked_instance(
                        path,
                        text,
                        core.clone(),
                        None,
                        SourceOrigin::Toolchain,
                        SourceResolutionStratum::Base,
                        DependencyScope::Build,
                    )
                    .source_id
            };
            let external = core_file("process/external_binding.omg");
            let reflection = core_file("types/reflect.omg");
            let option = core_file("types/option.omg");
            let policy = core_file("numeric/numeric_policy.omg");
            let integer = core_file("numeric/integer.omg");
            let widened_offset = widened_build.find("build(").expect("build entry");
            use crate::source_symbols::SourceScopedTopLevelBinding as Binding;
            let widened_parsed = ParsedStageSources::parse(
                Arc::new(widened_sources),
                vec![
                    widened_build_id,
                    widened_prelude_id,
                    widened_product_id,
                    external,
                    reflection,
                    option,
                    policy,
                    integer,
                ],
                vec![
                    Binding::file_import(widened_build_id, external, "native"),
                    Binding::file_import(external, reflection, "reflection"),
                    Binding::file_import(reflection, option, "option"),
                    Binding::file_import(reflection, policy, "numeric_policy"),
                    Binding::file_import(policy, integer, "integer"),
                    Binding::new(widened_build_id, widened_prelude_id, "Build"),
                    Binding::product_file_import(widened_build_id, widened_product_id, "entries"),
                ],
            )
            .expect("widened Build::* fixture parses");
            let widened_stage = BuildStageSource {
                parsed: widened_parsed,
                build_sources: vec![widened_build_id],
                pending_imports: Vec::new(),
                entry: source_text::SourceSpan::new(
                    widened_build_id,
                    Span::new(widened_offset, widened_offset + 5),
                ),
            };
            widened_stage
                .prepare_side_table(&Default::default(), &mut CompileTimings::default())
                .and_then(|interval| {
                    interval.judge_and_publish(
                        crate::BuildEntry::Selected,
                        terminal_codec::TerminalPublication::Invocation,
                        &mut CompileTimings::default(),
                    )
                })
        };
        let targeted_representation =
            widened_build.replace("::Word>(builder)", "::Word>(builder, linux_x86_64)");
        let errors = compile_selection(&targeted_representation)
            .err()
            .expect("representation selection is not target-specific");
        assert!(
            errors.iter().any(|error| error
                .message
                .contains("invalid targeted Build selection arguments")),
            "{errors:?}"
        );
        compile_selection(widened_build)
            .expect("widened Build::* operations must compile cleanly via side tables");
        for operands in [
            "::<|entries|::Output, |entries|::Writer>",
            "::<|entries|::Output::write>",
        ] {
            let errors = compile_selection(&widened_build.replace(operands, ""))
                .err()
                .expect("a missing declaration operand must fail");
            assert!(
                errors.iter().any(|error| error
                    .message
                    .contains("wrong number of Build declaration operands")),
                "{errors:?}"
            );
        }

        let bogus_build = r#"
machine build(builder: @mutable Build) {
    Build::bogus_operation(builder);
}
"#;
        let mut bogus_sources = crate::source_inputs::SourceMap::default();
        let bogus_build_id = bogus_sources
            .add_checked_instance(
                PathBuf::from("package/build.omg"),
                bogus_build,
                PathBuf::from("package"),
                Some(package),
                SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let bogus_prelude_id = bogus_sources
            .add_checked_instance(
                PathBuf::from("<build-prelude>"),
                prelude,
                PathBuf::from("<build-prelude>"),
                None,
                SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let bogus_offset = bogus_build.find("build(").expect("build entry");
        let bogus_parsed = ParsedStageSources::parse(
            Arc::new(bogus_sources),
            vec![bogus_build_id, bogus_prelude_id],
            vec![crate::source_symbols::SourceScopedTopLevelBinding::new(
                bogus_build_id,
                bogus_prelude_id,
                "Build",
            )],
        )
        .expect("bogus Build::* fixture parses");
        let bogus_stage = BuildStageSource {
            parsed: bogus_parsed,
            build_sources: vec![bogus_build_id],
            pending_imports: Vec::new(),
            entry: source_text::SourceSpan::new(
                bogus_build_id,
                Span::new(bogus_offset, bogus_offset + 5),
            ),
        };
        assert!(
            bogus_stage
                .prepare_side_table(&Default::default(), &mut CompileTimings::default())
                .and_then(|interval| interval.judge_and_publish(
                    crate::BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut CompileTimings::default()
                ))
                .is_err(),
            "unknown Build::* operation must fail closed"
        );
    }

    fn unescape_prelude_string_literal(raw: &str) -> String {
        let inner = raw
            .strip_prefix('"')
            .and_then(|rest| rest.strip_suffix('"'))
            .expect("quoted prelude string literal");
        let mut output = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(character) = chars.next() {
            if character != '\\' {
                output.push(character);
                continue;
            }
            match chars.next().expect("escape sequence in prelude literal") {
                'n' => output.push('\n'),
                'r' => output.push('\r'),
                't' => output.push('\t'),
                '\\' => output.push('\\'),
                '"' => output.push('"'),
                '\'' => output.push('\''),
                '0' => output.push('\0'),
                other => panic!("unexpected escape \\{other} in installed_prelude.omg"),
            }
        }
        output
    }

    fn load_installed_build_prelude(repo_root: &std::path::Path) -> Vec<(String, String)> {
        let prelude_path = repo_root.join(
            "source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed/installed_prelude.omg",
        );
        let text = std::fs::read_to_string(&prelude_path)
            .unwrap_or_else(|error| panic!("failed reading {}: {error}", prelude_path.display()));
        let mut paths = Vec::new();
        let mut sources = Vec::new();
        let mut in_paths = false;
        let mut in_sources = false;
        let mut expect_source_line = false;
        for line in text.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("public machine unit_path(") {
                in_paths = true;
                in_sources = false;
                continue;
            }
            if trimmed.starts_with("public machine unit_source(") {
                in_paths = false;
                in_sources = true;
                continue;
            }
            if in_paths && let Some((_, rhs)) = trimmed.split_once("->") {
                let rhs = rhs.trim().trim_end_matches(',');
                if rhs != "\"\"" && rhs.starts_with('"') {
                    paths.push(unescape_prelude_string_literal(rhs));
                }
            }
            if in_sources {
                if expect_source_line {
                    let literal = trimmed.trim_end_matches(',');
                    sources.push(unescape_prelude_string_literal(literal));
                    expect_source_line = false;
                } else if trimmed.ends_with("->") && !trimmed.starts_with('_') {
                    expect_source_line = true;
                }
            }
        }
        assert_eq!(paths.len(), 9, "expected 9 build prelude unit paths");
        assert_eq!(sources.len(), 9, "expected 9 build prelude unit sources");
        paths.into_iter().zip(sources).collect()
    }

    fn collect_build_omg_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        let mut children: Vec<std::path::PathBuf> = entries
            .filter_map(|entry| entry.ok().map(|entry| entry.path()))
            .collect();
        children.sort();
        for path in children {
            if path.is_dir() {
                collect_build_omg_files(&path, out);
            } else if path.file_name().and_then(|name| name.to_str()) == Some("build.omg") {
                out.push(path);
            }
        }
    }

    fn resolve_build_import_file(
        repo_root: &std::path::Path,
        importer_root: &std::path::Path,
        importer_origin: SourceOrigin,
        importer_scope: source_provenance::DependencyScope,
        use_root: Option<&str>,
        components: &[String],
    ) -> Option<(
        std::path::PathBuf,
        std::path::PathBuf,
        SourceOrigin,
        source_provenance::DependencyScope,
    )> {
        let joined = components.join("/");
        let (base_dir, relative, origin, scope) = match use_root {
            None => (
                importer_root.to_path_buf(),
                joined.as_str(),
                importer_origin,
                importer_scope,
            ),
            Some("omega") => {
                if let Some(core_rel) = joined.strip_prefix("language/core/") {
                    (
                        repo_root.join("source/library/core"),
                        core_rel,
                        SourceOrigin::Toolchain,
                        source_provenance::DependencyScope::Build,
                    )
                } else if let Some(build_rel) = joined.strip_prefix("build/") {
                    (
                        repo_root.join("source/library/build"),
                        build_rel,
                        SourceOrigin::Toolchain,
                        source_provenance::DependencyScope::Build,
                    )
                } else {
                    (
                        repo_root.join("source/library"),
                        joined.as_str(),
                        SourceOrigin::Toolchain,
                        source_provenance::DependencyScope::Build,
                    )
                }
            }
            Some(pkg_name) => {
                let bundled_pkg = repo_root.join("source/library").join(pkg_name);
                if bundled_pkg.is_dir() {
                    (
                        bundled_pkg,
                        joined.as_str(),
                        SourceOrigin::Toolchain,
                        source_provenance::DependencyScope::Product,
                    )
                } else {
                    let sibling_pkg = importer_root.join(pkg_name);
                    if sibling_pkg.is_dir() {
                        (
                            sibling_pkg,
                            joined.as_str(),
                            SourceOrigin::User,
                            source_provenance::DependencyScope::Product,
                        )
                    } else {
                        let parent_pkg = importer_root
                            .parent()
                            .map(|parent| parent.join(pkg_name))
                            .filter(|dir| dir.is_dir())?;
                        (
                            parent_pkg,
                            joined.as_str(),
                            SourceOrigin::User,
                            source_provenance::DependencyScope::Product,
                        )
                    }
                }
            }
        };
        let candidates = [
            base_dir.join(relative),
            base_dir.join(format!("{relative}.omg")),
            base_dir.join(relative).join("mod.omg"),
        ];
        for candidate in candidates {
            if candidate.is_file() {
                return Some((candidate, base_dir, origin, scope));
            }
        }
        None
    }

    fn compile_samples_build_omg_files(
        repo_root: &std::path::Path,
        build_files: &[std::path::PathBuf],
        print_diag: bool,
    ) -> Vec<(String, Result<(), Vec<crate::Diagnostic>>)> {
        use syntax_trees::item::Item;
        let prelude_units = load_installed_build_prelude(repo_root);

        let mut base_sources = crate::source_inputs::SourceMap::default();
        let mut base_syntax = crate::SourceSyntax::new(source_text::SourceId(0));
        let mut prelude_decls_source_id = source_text::SourceId(0);
        let mut prelude_modules: Vec<(String, source_text::SourceId)> = Vec::new();
        let mut base_roots: Vec<source_text::SourceId> = Vec::new();
        let mut loaded_paths: Vec<std::path::PathBuf> = Vec::new();
        let mut base_id_by_path: Vec<(std::path::PathBuf, source_text::SourceId)> = Vec::new();

        for (unit_path, unit_source) in &prelude_units {
            let path_buf = std::path::PathBuf::from(unit_path);
            let source_id = base_sources
                .add_checked_instance(
                    path_buf.clone(),
                    unit_source.clone(),
                    std::path::PathBuf::from("<build-prelude>"),
                    None,
                    SourceOrigin::Toolchain,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Build,
                )
                .source_id;
            if unit_path == "<build-prelude>" {
                prelude_decls_source_id = source_id;
            } else if let Some(rest) = unit_path.strip_prefix("<build-prelude>/")
                && let Some(namespace) = rest.strip_suffix("/mod.omg")
            {
                prelude_modules.push((namespace.to_owned(), source_id));
            }
            let tokens = crate::test_support::frontend_fixture::Lexer::new(unit_source)
                .tokenize()
                .expect("lex prelude");
            let mut unit_trees =
                syntax_trees::SyntaxTrees::new_with_generation(source_id, (source_id.0 as u32) + 2);
            source_parser::parse_with_shared_source(
                &mut unit_trees,
                source_id,
                source_admission::SlabStr::from(unit_source.as_str()),
                &tokens,
            )
            .expect("parse prelude");
            let trees_mut = std::sync::Arc::make_mut(&mut base_syntax.trees);
            trees_mut.adopt_page(unit_trees);
            base_roots.push(source_id);
            loaded_paths.push(path_buf.clone());
            base_id_by_path.push((path_buf, source_id));
        }

        let mut pending_imports = Vec::new();
        {
            let syntax_ref = &*base_syntax.trees;
            for &item_handle in syntax_ref.root_item_handles() {
                if let Item::Use(use_item) = syntax_ref.root_item(item_handle) {
                    let root = use_item.root.as_ref().map(|r| r.as_str(syntax_ref));
                    let components: Vec<String> = syntax_ref
                        .items
                        .identifier_path_members(use_item.components)
                        .iter()
                        .map(|c| c.as_str(syntax_ref).to_owned())
                        .collect();
                    if let Some(found) = resolve_build_import_file(
                        repo_root,
                        repo_root,
                        SourceOrigin::Toolchain,
                        source_provenance::DependencyScope::Build,
                        root,
                        &components,
                    ) {
                        pending_imports.push(found);
                    }
                }
            }
        }
        while let Some((file_path, pkg_root, origin, scope)) = pending_imports.pop() {
            if loaded_paths.contains(&file_path) {
                continue;
            }
            let Ok(file_text) = std::fs::read_to_string(&file_path) else {
                continue;
            };
            let source_id = base_sources
                .add_checked_instance(
                    file_path.clone(),
                    file_text.clone(),
                    pkg_root.clone(),
                    None,
                    origin,
                    source_admission::SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;
            let tokens = crate::test_support::frontend_fixture::Lexer::new(&file_text)
                .tokenize()
                .expect("lex core prelude dep");
            let mut unit_trees =
                syntax_trees::SyntaxTrees::new_with_generation(source_id, (source_id.0 as u32) + 2);
            source_parser::parse_with_shared_source(
                &mut unit_trees,
                source_id,
                source_admission::SlabStr::from(file_text.as_str()),
                &tokens,
            )
            .expect("parse core prelude dep");
            for &item_handle in unit_trees.root_item_handles() {
                if let Item::Use(use_item) = unit_trees.root_item(item_handle) {
                    let root = use_item.root.as_ref().map(|r| r.as_str(&unit_trees));
                    let components: Vec<String> = unit_trees
                        .items
                        .identifier_path_members(use_item.components)
                        .iter()
                        .map(|c| c.as_str(&unit_trees).to_owned())
                        .collect();
                    let importer_root = file_path
                        .ancestors()
                        .find(|dir| *dir == pkg_root.as_path())
                        .unwrap_or(&pkg_root);
                    if let Some(found) = resolve_build_import_file(
                        repo_root,
                        importer_root,
                        origin,
                        scope,
                        root,
                        &components,
                    ) {
                        pending_imports.push(found);
                    }
                }
            }
            let trees_mut = std::sync::Arc::make_mut(&mut base_syntax.trees);
            trees_mut.adopt_page(unit_trees);
            base_roots.push(source_id);
            loaded_paths.push(file_path.clone());
            base_id_by_path.push((file_path, source_id));
        }

        let mut results = Vec::with_capacity(build_files.len());
        for build_path in build_files {
            let Ok(build_text) = std::fs::read_to_string(build_path) else {
                continue;
            };
            let mut sources = base_sources.clone();
            let mut syntax = base_syntax.clone();
            let mut roots = base_roots.clone();
            let mut sample_loaded = loaded_paths.clone();
            let mut id_by_path = base_id_by_path.clone();
            let sample_dir = build_path.parent().unwrap_or(repo_root);

            let build_source_id = sources
                .add_checked_instance(
                    build_path.clone(),
                    build_text.clone(),
                    sample_dir.to_path_buf(),
                    None,
                    SourceOrigin::User,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Build,
                )
                .source_id;
            let Ok(build_tokens) =
                crate::test_support::frontend_fixture::Lexer::new(&build_text).tokenize()
            else {
                continue;
            };
            let mut build_trees = syntax_trees::SyntaxTrees::new_with_generation(
                build_source_id,
                (build_source_id.0 as u32) + 2,
            );
            if source_parser::parse_with_shared_source(
                &mut build_trees,
                build_source_id,
                source_admission::SlabStr::from(build_text.as_str()),
                &build_tokens,
            )
            .is_err()
            {
                continue;
            }
            let entry_span = build_trees.root_item_handles().iter().find_map(|&handle| {
                let Item::Machine(machine) = build_trees.root_item(handle) else {
                    return None;
                };
                (machine.name.as_str(&build_trees) == "build").then_some(machine.name.source_span())
            });
            let Some(entry) = entry_span else {
                continue;
            };

            let mut import_queue = Vec::new();
            let mut top_level_bindings =
                vec![crate::source_symbols::SourceScopedTopLevelBinding::new(
                    build_source_id,
                    prelude_decls_source_id,
                    "Build",
                )];
            for &item_handle in build_trees.root_item_handles() {
                if let Item::Use(use_item) = build_trees.root_item(item_handle) {
                    let root = use_item.root.as_ref().map(|r| r.as_str(&build_trees));
                    let alias = use_item.alias.as_str(&build_trees).to_owned();
                    let components: Vec<String> = build_trees
                        .items
                        .identifier_path_members(use_item.components)
                        .iter()
                        .map(|c| c.as_str(&build_trees).to_owned())
                        .collect();
                    if let Some(found) = resolve_build_import_file(
                        repo_root,
                        sample_dir,
                        SourceOrigin::User,
                        source_provenance::DependencyScope::Product,
                        root,
                        &components,
                    ) {
                        import_queue.push((build_source_id, Some(alias), found));
                    }
                }
            }
            let sibling_main = sample_dir.join("main.omg");
            if sibling_main.is_file() && !build_text.contains("BuildProduct::InterpretedBuild") {
                import_queue.push((
                    build_source_id,
                    None,
                    (
                        sibling_main,
                        sample_dir.to_path_buf(),
                        SourceOrigin::User,
                        source_provenance::DependencyScope::Product,
                    ),
                ));
            }
            {
                let trees_mut = std::sync::Arc::make_mut(&mut syntax.trees);
                trees_mut.adopt_page(build_trees);
            }
            roots.insert(0, build_source_id);
            sample_loaded.push(build_path.clone());
            id_by_path.push((build_path.clone(), build_source_id));

            while let Some((importer_id, alias, (file_path, pkg_root, origin, scope))) =
                import_queue.pop()
            {
                let target_id = if let Some((_, existing_id)) =
                    id_by_path.iter().find(|(path, _)| *path == file_path)
                {
                    *existing_id
                } else {
                    let Ok(file_text) = std::fs::read_to_string(&file_path) else {
                        continue;
                    };
                    let source_id = sources
                        .add_checked_instance(
                            file_path.clone(),
                            file_text.clone(),
                            pkg_root.clone(),
                            None,
                            origin,
                            source_admission::SourceResolutionStratum::Base,
                            scope,
                        )
                        .source_id;
                    let Ok(tokens) =
                        crate::test_support::frontend_fixture::Lexer::new(&file_text).tokenize()
                    else {
                        continue;
                    };
                    let mut parsed_trees = syntax_trees::SyntaxTrees::new_with_generation(
                        source_id,
                        (source_id.0 as u32) + 2,
                    );
                    if source_parser::parse_with_shared_source(
                        &mut parsed_trees,
                        source_id,
                        source_admission::SlabStr::from(file_text.as_str()),
                        &tokens,
                    )
                    .is_err()
                    {
                        continue;
                    }
                    for &item_handle in parsed_trees.root_item_handles() {
                        if let Item::Use(use_item) = parsed_trees.root_item(item_handle) {
                            let root = use_item.root.as_ref().map(|r| r.as_str(&parsed_trees));
                            let sub_alias = use_item.alias.as_str(&parsed_trees).to_owned();
                            let components: Vec<String> = parsed_trees
                                .items
                                .identifier_path_members(use_item.components)
                                .iter()
                                .map(|c| c.as_str(&parsed_trees).to_owned())
                                .collect();
                            if let Some(found) = resolve_build_import_file(
                                repo_root,
                                &pkg_root,
                                origin,
                                scope,
                                root,
                                &components,
                            ) {
                                import_queue.push((source_id, Some(sub_alias), found));
                            }
                        }
                    }
                    let trees_mut = std::sync::Arc::make_mut(&mut syntax.trees);
                    trees_mut.adopt_page(parsed_trees);
                    roots.push(source_id);
                    sample_loaded.push(file_path.clone());
                    id_by_path.push((file_path, source_id));
                    source_id
                };
                if let Some(alias) = alias {
                    let binding = if scope == source_provenance::DependencyScope::Product
                        && importer_id == build_source_id
                    {
                        crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                            importer_id,
                            target_id,
                            alias,
                        )
                    } else {
                        crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                            importer_id,
                            target_id,
                            alias,
                        )
                    };
                    if !top_level_bindings.contains(&binding) {
                        top_level_bindings.push(binding);
                    }
                }
            }

            for file in sources.selected_files() {
                if file.dependency_scope == source_provenance::DependencyScope::Build {
                    for (namespace, module_source_id) in &prelude_modules {
                        top_level_bindings.push(
                            crate::source_symbols::SourceScopedTopLevelBinding::prelude_module(
                                file.source_id,
                                *module_source_id,
                                namespace,
                            ),
                        );
                    }
                }
            }

            syntax.set_primary_source(build_source_id);
            let parsed = crate::ParsedStageSources {
                syntax,
                files: std::sync::Arc::new(sources),
                roots,
                imports: top_level_bindings,
            };
            let stage = BuildStageSource {
                parsed,
                build_sources: vec![build_source_id],
                pending_imports: Vec::new(),
                entry,
            };
            let rel = build_path
                .strip_prefix(repo_root)
                .unwrap_or(build_path.as_path())
                .to_string_lossy()
                .replace('\\', "/");
            let outcome = stage
                .prepare_side_table(&Default::default(), &mut CompileTimings::default())
                .and_then(|interval| {
                    interval.judge_and_publish(
                        crate::BuildEntry::Selected,
                        terminal_codec::TerminalPublication::Invocation,
                        &mut CompileTimings::default(),
                    )
                })
                .map(|_| ());
            if print_diag && let Err(ref diagnostics) = outcome {
                for diag in diagnostics {
                    eprintln!(
                        "  DIAG {rel}: stage={:?} span={:?} msg={}",
                        diag.stage, diag.source_span, diag.message
                    );
                }
            }
            results.push((rel, outcome));
        }
        results
    }

    #[test]
    fn build_activation_borrow_and_exp_log_side_table_twins() {
        let repo_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../..")
            .canonicalize()
            .expect("canonical repo root");
        let cases: &[(&str, bool)] = &[
            ("samples/programs/verification/exp_log/build.omg", true),
            (
                "samples/spec/build/build_activation_borrow/local/build.omg",
                true,
            ),
            (
                "samples/spec/build/build_activation_borrow/controls/entry_return/build.omg",
                true,
            ),
            (
                "samples/spec/build/build_activation_borrow/parameter/build.omg",
                true,
            ),
            (
                "samples/spec/build/build_activation_borrow/controls/invalid_entry_return/build.omg",
                false,
            ),
            (
                "samples/spec/build/build_activation_borrow/controls/receiver_imported_alias/build.omg",
                false,
            ),
        ];
        let paths: Vec<std::path::PathBuf> =
            cases.iter().map(|(rel, _)| repo_root.join(rel)).collect();
        let outcomes = compile_samples_build_omg_files(&repo_root, &paths, false);
        assert_eq!(outcomes.len(), cases.len());
        for ((rel, should_pass), (actual_rel, outcome)) in cases.iter().zip(outcomes) {
            assert_eq!(actual_rel, *rel);
            if *should_pass {
                assert!(
                    outcome.is_ok(),
                    "expected {rel} to pass side-table build compilation, got: {:?}",
                    outcome.err()
                );
            } else {
                assert!(
                    outcome.is_err(),
                    "expected negative control {rel} to fail closed on side-table build compilation"
                );
            }
        }
    }

    #[test]
    #[ignore = "full 2,047-file samples/**/build.omg Stage 02->07 sweep; run with -- --ignored --nocapture"]
    fn side_table_compiles_samples_build_omg_sweep() {
        let repo_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../..")
            .canonicalize()
            .expect("canonical repo root");
        let filter = std::env::var("OMEGA_BUILD_SWEEP_FILTER").ok();
        let stride: usize = std::env::var("OMEGA_BUILD_SWEEP_STRIDE")
            .ok()
            .and_then(|s| s.parse().ok())
            .filter(|&n| n >= 1)
            .unwrap_or(1);
        let mut build_files = Vec::new();
        collect_build_omg_files(&repo_root.join("samples"), &mut build_files);
        build_files.sort();
        let selected: Vec<std::path::PathBuf> = build_files
            .into_iter()
            .enumerate()
            .filter(|(index, build_path)| {
                if let Some(ref needle) = filter {
                    build_path
                        .to_string_lossy()
                        .replace('\\', "/")
                        .contains(needle.as_str())
                } else {
                    index % stride == 0
                }
            })
            .map(|(_, path)| path)
            .collect();

        let outcomes = compile_samples_build_omg_files(&repo_root, &selected, filter.is_some());
        let mut total = 0usize;
        let mut passed = 0usize;
        let mut failed = 0usize;
        let mut stage_counts: Vec<(String, usize)> = Vec::new();
        let mut buckets: Vec<(String, usize, String)> = Vec::new();
        for (rel, outcome) in outcomes {
            total += 1;
            match outcome {
                Ok(()) => passed += 1,
                Err(diagnostics) => {
                    failed += 1;
                    let first = &diagnostics[0];
                    let stage_label = format!("{:?}", first.stage);
                    if let Some((_, count)) =
                        stage_counts.iter_mut().find(|(k, _)| *k == stage_label)
                    {
                        *count += 1;
                    } else {
                        stage_counts.push((stage_label.clone(), 1));
                    }
                    let key = format!("{stage_label}: {}", first.message);
                    if let Some((_, count, _)) = buckets.iter_mut().find(|(k, _, _)| *k == key) {
                        *count += 1;
                    } else {
                        buckets.push((key, 1, rel));
                    }
                }
            }
        }
        stage_counts.sort_by_key(|entry| std::cmp::Reverse(entry.1));
        buckets.sort_by_key(|entry| std::cmp::Reverse(entry.1));
        eprintln!(
            "BUILD_OMG_STAGE02_07_SWEEP total={total} passed={passed} failed={failed} stride={stride}"
        );
        for (stage, count) in &stage_counts {
            eprintln!("  STAGE {count:4}  {stage}");
        }
        for (key, count, example) in buckets.iter().take(25) {
            eprintln!("  BUCKET {count:4}  {key}  (e.g. {example})");
        }
    }

    #[test]
    fn build_folds_pure_machine_and_provider_constants_and_rejects_diverging_targets() {
        use retained_product_selections::{RetainedProviderSelection, RetainedProviderSubject};
        use semantic_vocabulary::source_selections::{CompositionMode, ProductTarget};
        use source_admission::RetainedDeclaration;
        use source_declarations::declaration_selection::BuildSelectionOrigin;

        let text = r#"
boundary trait ValueSource {
    machine val() -> u64 reaches none;
}

ProviderOne satisfies ValueSource {
    machine val() -> u64 reaches none { 11u64 }
}

ProviderTwo satisfies ValueSource {
    machine val() -> u64 reaches none { 29u64 }
}

machine double_five() -> u64 reaches none { 10u64 }
machine read_provider_val() -> u64 { ValueSource::val() }

const PURE_VAL: u64 = double_five();
const PROVIDER_VAL: u64 = read_provider_val();

machine build() -> u64 reaches none {
    PURE_VAL + PROVIDER_VAL
}
"#;
        let (stage, source_id, entry_span) = build_stage_from_source(
            "package/build.omg",
            "package",
            None,
            SourceOrigin::User,
            text,
        );
        let source_file = stage
            .parsed
            .files
            .get(source_id)
            .expect("fixture source file")
            .clone();
        let span_of = |needle: &str| {
            let offset = text.find(needle).expect("needle present in fixture");
            Span::new(offset, offset + needle.len())
        };
        let trait_decl = RetainedDeclaration::from_source_occurrence(
            source_file.clone(),
            span_of("ValueSource"),
            symbols::SymbolKind::Trait,
        );
        let provider_one_decl = RetainedDeclaration::from_source_occurrence(
            source_file.clone(),
            span_of("ProviderOne"),
            symbols::SymbolKind::Conformance,
        );
        let provider_two_decl = RetainedDeclaration::from_source_occurrence(
            source_file.clone(),
            span_of("ProviderTwo"),
            symbols::SymbolKind::Conformance,
        );
        let entry_decl = RetainedDeclaration::from_source_occurrence(
            source_file,
            entry_span,
            symbols::SymbolKind::Machine,
        );
        let origin = BuildSelectionOrigin::from_retained_parts(
            entry_decl.clone(),
            entry_decl,
            entry_span,
            None,
        )
        .expect("valid build selection origin");

        let make_selection =
            |provider: RetainedDeclaration, identity: &str, target: Option<ProductTarget>| {
                RetainedProviderSelection {
                    subject: RetainedProviderSubject::Declaration {
                        declaration: trait_decl.clone(),
                        identity: Box::from("ValueSource"),
                        application: None,
                    },
                    provider,
                    record_constants: Vec::new(),
                    provider_identity: Box::from(identity),
                    provider_application: None,
                    target,
                    composition_mode: CompositionMode::Fused,
                    origin: origin.clone(),
                }
            };

        // Positive twin: Build selects ProviderOne and folds both PURE_VAL and PROVIDER_VAL.
        let mut providers_one = crate::InterpretedProviderSelections::default();
        providers_one.extend_package_defaults([make_selection(
            provider_one_decl.clone(),
            "ProviderOne",
            Some(ProductTarget::Interpreter),
        )]);
        let judgment_one = stage
            .clone()
            .prepare_side_table(&providers_one, &mut CompileTimings::default())
            .and_then(|interval| {
                interval.judge_and_publish(
                    BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut CompileTimings::default(),
                )
            })
            .expect("Build with provider-folded constant must compile and settle");
        assert!(
            judgment_one.invocation.folded_under_providers,
            "provider-folded Build constant must set folded_under_providers"
        );
        let pure_read = judgment_one
            .invocation
            .evaluated_constants
            .iter()
            .find(|read| read.name.as_ref() == "PURE_VAL")
            .expect("PURE_VAL recorded in evaluated_constants");
        assert_eq!(
            pure_read.value.as_ref().and_then(|v| v.encoding()),
            Some("i:10")
        );
        let provider_read_one = judgment_one
            .invocation
            .evaluated_constants
            .iter()
            .find(|read| read.name.as_ref() == "PROVIDER_VAL")
            .expect("PROVIDER_VAL recorded in evaluated_constants");
        assert_eq!(
            provider_read_one.value.as_ref().and_then(|v| v.encoding()),
            Some("i:11")
        );

        // Selecting ProviderTwo produces a distinct settled constant value.
        let mut providers_two = crate::InterpretedProviderSelections::default();
        providers_two.extend_package_defaults([make_selection(
            provider_two_decl.clone(),
            "ProviderTwo",
            Some(ProductTarget::Interpreter),
        )]);
        let judgment_two = stage
            .clone()
            .prepare_side_table(&providers_two, &mut CompileTimings::default())
            .and_then(|interval| {
                interval.judge_and_publish(
                    BuildEntry::Selected,
                    terminal_codec::TerminalPublication::Invocation,
                    &mut CompileTimings::default(),
                )
            })
            .expect("Build with ProviderTwo must compile and settle");
        assert!(judgment_two.invocation.folded_under_providers);
        let provider_read_two = judgment_two
            .invocation
            .evaluated_constants
            .iter()
            .find(|read| read.name.as_ref() == "PROVIDER_VAL")
            .expect("PROVIDER_VAL recorded under ProviderTwo");
        assert_eq!(
            provider_read_two.value.as_ref().and_then(|v| v.encoding()),
            Some("i:29")
        );

        // Negative twin: two realized Product targets selecting diverging providers for
        // PROVIDER_VAL must fail closed naming both diverging targets.
        let interval = stage
            .prepare_side_table(&Default::default(), &mut CompileTimings::default())
            .expect("interval resolves and types");
        let mut prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
            &interval.program.ast,
            &interval.program.dense_index,
            &interval.program.resolved,
            &interval.program.typed,
        );
        let diverging_selections = [
            make_selection(
                provider_one_decl,
                "ProviderOne",
                Some(ProductTarget::LinuxX86_64),
            ),
            make_selection(
                provider_two_decl,
                "ProviderTwo",
                Some(ProductTarget::WindowsX86_64),
            ),
        ];
        let diverging_explicit =
            crate::compile_product::provider_declarations::rejoin_in_scope_from_side_tables(
                &interval.program.ast,
                &interval.program.dense_index,
                &interval.program.resolved,
                &interval.files,
                &diverging_selections,
                source_provenance::DependencyScope::Build,
                false,
            )
            .expect("rejoin diverging target selections");
        let target_names = [
            ProductTarget::LinuxX86_64.canonical_name(),
            ProductTarget::WindowsX86_64.canonical_name(),
        ];
        let diagnostics =
            crate::driver::prepare_typed_source::settle_stage04_side_table_constants_with_providers(
                &interval.program,
                &mut prepared,
                &[],
                crate::compile_time_invocations::ConstantProviderInputs {
                    targets: &target_names,
                    explicit: &diverging_explicit,
                    defaults: &[],
                },
            )
            .expect_err("diverging target providers must fail closed");
        let joined = diagnostics::join_messages(&diagnostics);
        assert!(
            joined.contains("linux_x86_64") && joined.contains("windows_x86_64"),
            "diverging target diagnostic must name both targets: {joined}"
        );
    }
}
