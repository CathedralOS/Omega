//! Check the complete Build program before its activation. The host may
//! inspect the checked program to admit filesystem access before publishing it.
use crate::compile_time_invocations::{InvocationSourceConsent, SourceCompletionAccounting};
use crate::driver::judge_lowered_source;
#[cfg(feature = "legacy-typed-trees")]
use crate::driver::prepare_typed_source::{
    InvocationProviders, SourceAdmission, SourcePreparationFailure, SourcePreparationRequest,
};
#[cfg(feature = "legacy-typed-trees")]
use crate::driver::resolve_and_type::ResolveAndTypeRequest;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
use crate::{CompileTimings, ParsedStageSources, SourcePreparation};
use checked_program_to_psi as production;
use checked_program_to_psi::ProducedTerminalProgram;
#[cfg(feature = "legacy-typed-trees")]
use checked_program_to_psi::{AcceptedTerminalSource, PreparedTerminalPublication};
use declaration_scope::PackageDeclarationScope;
use diagnostics::{Diagnostic, DriverRefusalKind};
use lowered_source_publication::Compilation as TerminalSourceCompilation;
use prepared_source::ConstantRead;
use semantic_vocabulary::PackageKeyIdentity;
pub(super) mod imports;
use source_text::{SourceId, Span};
use std::sync::Arc;
use symbols::SymbolHandle;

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
    pub build_sources: Vec<SourceId>,
    pub pending_imports: Vec<PendingBuildImport>,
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

/// The complete typed source of one Build invocation.
#[cfg(feature = "legacy-typed-trees")]
pub struct TypedBuildInterval {
    pub program: Arc<TypedTrees>,
}

#[cfg(feature = "legacy-typed-trees")]
impl TypedBuildInterval {
    /// Returns the admitted source map carried by this Build interval without
    /// requiring callers to inspect legacy `TypedTrees` internals.
    pub fn source_map(&self) -> Option<Arc<crate::source_inputs::SourceMap>> {
        self.program.symbols.source_map()
    }

    /// Returns the admitted source files carried by this Build interval without
    /// requiring callers to inspect legacy `TypedTrees` internals.
    pub fn source_files(&self) -> impl Iterator<Item = &source_admission::SourceFile> {
        self.program.symbols.source_files()
    }

    /// Retains the exact authored source occurrence for `symbol` without
    /// exposing legacy `SymbolTable` lookup details to Build evaluation.
    pub fn retain_declaration(
        &self,
        symbol: SymbolHandle,
    ) -> Result<source_admission::RetainedDeclaration, &'static str> {
        crate::source_symbols::retain_declaration(&self.program.symbols, symbol)
    }

    /// Returns whether the user Build sources declare any boundary trait,
    /// conformance, or non-entry top-level machine requiring a provisional
    /// whole-subject check before execution.
    pub fn requires_provisional_subject_check(
        &self,
        build_sources: &[SourceId],
        entry_span: Option<source_text::SourceSpan>,
    ) -> bool {
        let Some(sources) = self.program.symbols.source_map() else {
            return true;
        };
        let contains_source = |source_id: SourceId| {
            build_sources
                .binary_search_by_key(&source_id.0, |id| id.0)
                .is_ok()
        };
        let is_user_build = |span: source_text::SourceSpan| {
            contains_source(span.source_id)
                && sources
                    .get(span.source_id)
                    .is_some_and(|file| file.origin == source_admission::SourceOrigin::User)
        };
        if self.program.traits().iter().any(|trait_def| {
            trait_def.is_boundary
                && self
                    .program
                    .symbols
                    .symbol_source_span(trait_def.symbol)
                    .is_some_and(is_user_build)
        }) {
            return true;
        }
        if self.program.conformances().iter().any(|conformance| {
            self.program
                .symbols
                .symbol_source_span(conformance.symbol)
                .is_some_and(is_user_build)
        }) {
            return true;
        }
        self.program.machines().iter().any(|machine| {
            let parent = self.program.symbols.get(machine.symbol).parent;
            let is_top_level = !parent.is_valid()
                || !matches!(
                    self.program.symbols.get(parent).kind,
                    symbols::SymbolKind::Machine | symbols::SymbolKind::State
                );
            is_top_level
                && self
                    .program
                    .symbols
                    .symbol_source_span(machine.symbol)
                    .is_some_and(|span| is_user_build(span) && Some(span) != entry_span)
        })
    }

    /// Observe Build import usage for `stage` without exposing `TypedTrees`
    /// directly to Build planning.
    pub fn observe_file_imports(
        &self,
        stage: &ParsedStageSources,
        advisories: &mut crate::FileImportAdvisories,
    ) {
        advisories.observe_build(stage, &self.program);
    }

    /// Returns source-free `(source_span, is_selected, symbol)` candidate rows
    /// for Build entry machine selection without exposing `TypedTrees`.
    pub fn machine_selection_entries(&self) -> Vec<(source_text::SourceSpan, bool, SymbolHandle)> {
        self.program
            .machines()
            .iter()
            .filter_map(|machine| {
                let span = self.program.symbols.symbol_source_span(machine.symbol)?;
                let selected = self
                    .program
                    .symbols
                    .symbol_source_is_selected(machine.symbol);
                Some((span, selected, machine.symbol))
            })
            .collect()
    }
}

/// Zero-`TypedTrees` typed Build interval backed by frozen [`syntax_trees::SyntaxTrees`]
/// and Stage 02–03 additive side-tables (`ResolvedSideTable`, `TypedSideTable`).
pub struct SideTableBuildInterval {
    pub(crate) program: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub(crate) files: Arc<crate::source_inputs::SourceMap>,
    #[allow(dead_code)]
    pub(crate) build_sources: Vec<SourceId>,
    pub(crate) entry: source_text::SourceSpan,
}

impl SideTableBuildInterval {
    pub fn source_map(&self) -> &Arc<crate::source_inputs::SourceMap> {
        &self.files
    }

    pub fn source_files(&self) -> impl Iterator<Item = &source_admission::SourceFile> {
        self.files.files()
    }

    /// Rejoin a retained Build activation declaration directly against frozen
    /// `SyntaxTrees` + `SourceMap` without touching legacy `TypedTrees`.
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
            if !source_file.continues_capture_of(declaration.source()) {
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
            && file.path == default_path
            && file.package_root == default_path
            && file.package_identity.is_none()
            && file.dependency_scope == DependencyScope::Build;
        if !toolchain_default {
            let requested = matched_file.package_identity == subject
                || (subject.is_none()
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
    /// frozen `SyntaxTrees` + `SourceMap` without touching legacy `TypedTrees`.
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
    #[allow(dead_code)]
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
    /// `SyntaxTrees` + `SourceMap` without touching legacy `TypedTrees`.
    #[allow(dead_code)]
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
                _ => {}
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

    /// Run Stages `04 -> 05 -> 06 -> 07` on this side-table Build interval for
    /// `entry_item`, dropping all frontend AST and side-table memory at the Stage 05
    /// translation cliff and publishing an [`AcceptedTerminalSummary`] +
    /// [`ProducedTerminalProgram`] without `TypedTrees`.
    pub fn judge_and_publish_with_timings(
        self,
        entry_item: syntax_trees::declarations::ItemHandle,
        publication: terminal_codec::TerminalPublication,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildJudgment, Vec<Diagnostic>> {
        use diagnostics::DiagnosticStage;
        use lowered_program_to_checked_program::{ProofWorkPolicy, judge_publication};
        use prepared_source::side_table::SpecId;
        use prepared_typed_trees_to_lowered_program::{
            SideTableLoweringInput, lower_from_side_tables_with_publication,
        };
        use syntax_trees::item::Item;

        let (entry_name, entry_span, build_receiver_validation) =
            match self.program.ast.root_item(entry_item) {
                Item::Machine(machine) => (
                    machine.name.as_str(&self.program.ast).to_owned(),
                    machine.name.source_span(),
                    validate_side_table_build_receiver(
                        &self.program,
                        self.files.as_ref(),
                        entry_item,
                        machine,
                    ),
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

        let Self {
            program,
            files,
            build_sources: _,
            entry: _,
        } = self;

        let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();
        stats.record_syntax(&program.ast);
        stats.record_resolved_side_table(&program.resolved);
        stats.record_typed_side_table(&program.typed);

        // Stage 04: prepare additive side-table over frozen SyntaxTrees.
        let prepared =
            timings.record_result(artifacts::compile_timings::source::PREPARE, || {
                let prepared =
                    typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_requests(
                        &program.ast,
                        &program.dense_index,
                        &program.resolved,
                        &program.typed,
                        &[],
                    );
                if !prepared.is_ok() {
                    let diagnostics = prepared
                        .refusals()
                        .iter()
                        .map(|refusal| {
                            Diagnostic::error(format!(
                                "Build side-table preparation refused ({:?})",
                                refusal.kind
                            ))
                        })
                        .collect();
                    return Err(DiagnosticStage::Preparation.attribute(diagnostics));
                }
                Ok(prepared)
            })?;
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
            &program.ast,
            &program.dense_index,
            &program.resolved,
            &prepared,
            files.as_ref(),
            crate::driver::declaration_usage::AdvisoryRoots::Build(entry_span.source_id),
        );

        // Stage 05: lower to canonical Terminal Psi and drop all frontend tables at the cliff.
        let elaboration = timings
            .record_result(artifacts::compile_timings::source::LOWER, || {
                lower_from_side_tables_with_publication(
                    SideTableLoweringInput {
                        syntax: &program.ast,
                        dense_index: &program.dense_index,
                        resolved: &program.resolved,
                        typed: &program.typed,
                        prepared: &prepared,
                        entry_specialization: Some(entry_specialization),
                    },
                    publication,
                )
                .map_err(|refusal| {
                    vec![Diagnostic::error(format!(
                        "Build side-table lowering refused ({:?} at {:?}: {})",
                        refusal.reason, refusal.site, refusal.detail
                    ))]
                })
            })
            .map_err(|rows| DiagnosticStage::Lowering.attribute(rows))?;
        stats.record_lowered_elaboration(&elaboration);

        drop(prepared);
        drop(program);

        // Stage 06: source-free checking.
        let lowered =
            crate::driver::side_table_pipeline::SideTableLoweredCompilation::from_elaboration(
                elaboration,
            );
        let (checked, _advisories) = timings
            .record_result(artifacts::compile_timings::source::CHECK, || {
                judge_publication(lowered, Default::default(), ProofWorkPolicy::default())
            })
            .map_err(|rows| DiagnosticStage::Checking.attribute(rows))?;

        // Stage 07: source-free publication + AcceptedTerminalSummary.
        let produced = checked_program_to_psi::publish_checked_program(
            checked.program(),
            publication,
            timings,
        )?;
        let closure = Arc::clone(checked.program());
        let accepted = Arc::new(
            production::AcceptedTerminalSummary::from_checked_program(closure, publication)
                .with_source_map(files),
        );

        Ok(SideTableBuildJudgment {
            invocation: SideTableBuildInvocation {
                accepted,
                produced,
                entry_name,
                entry_span,
                build_receiver_validation,
                rejoinable_constants,
                evaluated_constants,
            },
            declaration_usage,
            stats,
        })
    }

    /// Check every user machine and conformance in this Build interval via
    /// Stages `04 -> 05 -> 06` (`entry_specialization: None`) without
    /// constructing legacy `TypedTrees`.
    pub fn check_whole_subject_with_timings(
        self,
        timings: &mut CompileTimings,
    ) -> Result<(Vec<ConstantRead>, crate::DeclarationUsageAdvisories), Vec<Diagnostic>> {
        use diagnostics::DiagnosticStage;
        use lowered_program_to_checked_program::{ProofWorkPolicy, judge_publication};
        use prepared_typed_trees_to_lowered_program::{
            SideTableLoweringInput, lower_from_side_tables_with_publication,
        };

        let Self {
            program,
            files,
            build_sources: _,
            entry,
        } = self;

        let prepared =
            timings.record_result(artifacts::compile_timings::source::PREPARE, || {
                let prepared =
                    typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_requests(
                        &program.ast,
                        &program.dense_index,
                        &program.resolved,
                        &program.typed,
                        &[],
                    );
                if !prepared.is_ok() {
                    let diagnostics = prepared
                        .refusals()
                        .iter()
                        .map(|refusal| {
                            Diagnostic::error(format!(
                                "Build side-table preparation refused ({:?})",
                                refusal.kind
                            ))
                        })
                        .collect();
                    return Err(DiagnosticStage::Preparation.attribute(diagnostics));
                }
                Ok(prepared)
            })?;

        let evaluated_constants = collect_evaluated_constant_reads(
            &program.ast,
            &program.dense_index,
            &program.resolved,
            &prepared,
            files.as_ref(),
        );
        let mut declaration_usage = crate::DeclarationUsageAdvisories::default();
        declaration_usage.observe_side_tables(
            &program.ast,
            &program.dense_index,
            &program.resolved,
            &prepared,
            files.as_ref(),
            crate::driver::declaration_usage::AdvisoryRoots::Build(entry.source_id),
        );

        let publication = terminal_codec::TerminalPublication::Invocation;
        let elaboration = timings
            .record_result(artifacts::compile_timings::source::LOWER, || {
                lower_from_side_tables_with_publication(
                    SideTableLoweringInput {
                        syntax: &program.ast,
                        dense_index: &program.dense_index,
                        resolved: &program.resolved,
                        typed: &program.typed,
                        prepared: &prepared,
                        entry_specialization: None,
                    },
                    publication,
                )
                .map_err(|refusal| {
                    vec![Diagnostic::error(format!(
                        "Build side-table lowering refused ({:?} at {:?}: {})",
                        refusal.reason, refusal.site, refusal.detail
                    ))]
                })
            })
            .map_err(|rows| DiagnosticStage::Lowering.attribute(rows))?;

        drop(prepared);
        drop(program);

        let lowered =
            crate::driver::side_table_pipeline::SideTableLoweredCompilation::from_elaboration(
                elaboration,
            );
        let (_checked, _advisories) = timings
            .record_result(artifacts::compile_timings::source::CHECK, || {
                judge_publication(lowered, Default::default(), ProofWorkPolicy::default())
            })
            .map_err(|rows| DiagnosticStage::Checking.attribute(rows))?;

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

    let mut reads = Vec::new();
    for &item_handle in &ast.roots.items {
        let Item::Const(constant) = ast.root_item(item_handle) else {
            continue;
        };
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
                PreparedConstValue::Uint(v) => {
                    Some(numeric_literals::EvaluatedConstant::from(format!("u:{v}")))
                }
                PreparedConstValue::Int(v) => {
                    Some(numeric_literals::EvaluatedConstant::from(format!("i:{v}")))
                }
                PreparedConstValue::Bool(v) => {
                    Some(numeric_literals::EvaluatedConstant::from(format!("b:{v}")))
                }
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

/// Zero-`TypedTrees` checked Build invocation produced from a [`SideTableBuildInterval`]
/// through Stages `04 -> 05 -> 06 -> 07`.
pub struct SideTableBuildInvocation {
    pub accepted: Arc<production::AcceptedTerminalSummary>,
    pub produced: ProducedTerminalProgram,
    pub entry_name: String,
    pub entry_span: source_text::SourceSpan,
    pub build_receiver_validation: Result<(), String>,
    pub rejoinable_constants: Vec<(source_admission::SourceFile, Span, u64)>,
    pub evaluated_constants: Vec<ConstantRead>,
}

fn validate_side_table_build_receiver(
    program: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    entry_item: syntax_trees::declarations::ItemHandle,
    machine: &syntax_trees::declarations::Machine,
) -> Result<(), String> {
    use checked_program_to_psi::{
        BuildReceiverParameterFact, BuildReceiverSourceContext, SideTableBuildReceiverContext,
    };
    use syntax_trees::item::Item;
    use typed_trees::side_table::{
        REFERENCE_ACCESS_MUTABLE, REFERENCE_ACCESS_SHARED, TypeId, TypeKind,
    };

    let selected_raw = program
        .resolved
        .item_symbol(&program.dense_index, entry_item)
        .map(|symbol| symbol.raw())
        .unwrap_or(0);
    let selected = symbols::SymbolHandle::from_parts(selected_raw, 1);
    let is_free_root_machine =
        machine.attached_data.is_none() && program.ast.roots.items.contains(&entry_item);
    let state_handles = program.ast.items.state_handles(machine.states);
    let has_entry_state = !state_handles.is_empty();

    let mut entry_parameters = Vec::new();
    if let Some(&entry_state_handle) = state_handles.first() {
        let entry_state = program.ast.items.state(entry_state_handle);
        for &parameter_handle in program.ast.items.state_parameters(entry_state.parameters) {
            let parameter = program.ast.items.state_parameter(parameter_handle);
            let mut reference_access = None;
            let mut referee_symbol = None;
            let mut referee_is_data = false;
            let mut referee_name = "";
            let mut referee_source_id = None;

            if let Some(parameter_type) = program.type_reference_type(parameter.type_reference)
                && let Some(parameter_row) = program.typed.type_pool.row(parameter_type)
                && parameter_row.kind == TypeKind::Reference
            {
                reference_access = match parameter_row.data_second {
                    REFERENCE_ACCESS_MUTABLE => Some(language_core::ReferenceAccess::Mutable),
                    REFERENCE_ACCESS_SHARED => Some(language_core::ReferenceAccess::Shared),
                    _ => None,
                };
                if let Some(referent_type) = TypeId::new(parameter_row.data_first)
                    && let Some(referent_row) = program.typed.type_pool.row(referent_type)
                    && matches!(
                        referent_row.kind,
                        TypeKind::Data | TypeKind::GenericInstance
                    )
                {
                    let referent_symbol_id = referent_row.data_first;
                    for &candidate_item in &program.ast.roots.items {
                        if program
                            .resolved
                            .item_symbol(&program.dense_index, candidate_item)
                            .map(|symbol| symbol.raw())
                            == Some(referent_symbol_id)
                        {
                            referee_symbol =
                                Some(symbols::SymbolHandle::from_parts(referent_symbol_id, 1));
                            if let Item::Data(data) = program.ast.root_item(candidate_item) {
                                referee_is_data = true;
                                referee_name = data.name.as_str(&program.ast);
                                referee_source_id = Some(data.name.source_span().source_id);
                            }
                            break;
                        }
                    }
                }
            }

            entry_parameters.push(BuildReceiverParameterFact {
                is_const: parameter.is_const,
                is_erased: parameter.relevance.is_erased(),
                reference_access,
                referee_symbol,
                referee_is_data,
                referee_name,
                referee_source_id,
            });
        }
    }

    let context = SideTableBuildReceiverContext {
        sources: files,
        selected,
        is_free_root_machine,
        has_entry_state,
        entry_parameters: &entry_parameters,
    };
    context.build_plan_receiver_symbol(selected).map(|_| ())
}

/// Complete zero-`TypedTrees` Build compilation judgment carrying the published
/// invocation summary, executable Psi program, declaration usage, and stats.
pub struct SideTableBuildJudgment {
    pub invocation: SideTableBuildInvocation,
    pub declaration_usage: crate::DeclarationUsageAdvisories,
    pub stats: crate::driver::frontend_stats::FrontendStageStats,
}

/// Zero-`TypedTrees` Product declaration frontier backed by frozen
/// [`syntax_trees::SyntaxTrees`] and Stage 02–03 additive side-tables.
#[allow(dead_code)]
pub(crate) struct SideTableProductDeclarations {
    pub(crate) program: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub(crate) files: Arc<crate::source_inputs::SourceMap>,
}

#[allow(dead_code)]
impl SideTableProductDeclarations {
    pub(crate) fn source_map(&self) -> &Arc<crate::source_inputs::SourceMap> {
        &self.files
    }

    /// Rejoin a Build query's authored locations to this admitted side-table
    /// declaration frontier without touching legacy `TypedTrees`.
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
    primary: SourceId,
    timings: &mut CompileTimings,
) -> Result<
    (
        symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
        Arc<crate::source_inputs::SourceMap>,
    ),
    Vec<Diagnostic>,
> {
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
    let resolution = syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
        syntax,
        sources: Some(Arc::clone(&files)),
        top_level_bindings: parsed.imports,
        retained_base: None,
    };
    let resolved_program = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(resolution);
    if !resolved_program.is_ok() {
        return Err(resolved_program
            .side_table
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table resolution refused ({:?})",
                    refusal.kind
                ))
                .with_source_span(refusal.span)
            })
            .collect());
    }
    let typed_program =
        symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_program);
    if !typed_program.is_ok() {
        return Err(typed_program
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!("side-table typing refused ({:?})", refusal.kind))
                    .with_source_span(refusal.span)
            })
            .collect());
    }
    Ok((typed_program, files))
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
                    file.path.clone(),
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

    #[cfg(feature = "legacy-typed-trees")]
    pub fn prepare(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
    ) -> Result<crate::compile_product::ProductDeclarations, Vec<Diagnostic>> {
        self.prepare_with_timings(preparation, host, authority, &mut CompileTimings::default())
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn prepare_with_timings(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        timings: &mut CompileTimings,
    ) -> Result<crate::compile_product::ProductDeclarations, Vec<Diagnostic>> {
        self.prepare_for_entry_files_with_timings(preparation, host, authority, Vec::new(), timings)
    }

    /// Resolve and type declarations for Product queries, completing machine
    /// bodies only in `entry_files` (such as Build files carrying executed
    /// provider selection occurrences for successor admission).
    #[cfg(feature = "legacy-typed-trees")]
    pub fn prepare_for_entry_files(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        entry_files: Vec<SourceId>,
    ) -> Result<crate::compile_product::ProductDeclarations, Vec<Diagnostic>> {
        self.prepare_for_entry_files_with_timings(
            preparation,
            host,
            authority,
            entry_files,
            &mut CompileTimings::default(),
        )
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn prepare_for_entry_files_with_timings(
        self,
        _preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        entry_files: Vec<SourceId>,
        timings: &mut CompileTimings,
    ) -> Result<crate::compile_product::ProductDeclarations, Vec<Diagnostic>> {
        let entry = self.0.entry_declaration();
        let _ = imports::DeferredBuildImports::new(self.0.pending_imports)?;
        let mut request = self.0.parsed.into_request(
            host,
            source_provenance::DependencyScope::Build,
            self.0.entry.source_id,
        )?;
        request.selection_authority = authority;
        request.body_demand =
            crate::driver::resolve_and_type::BodyDemandRequest::DeclarationEntryFiles(entry_files);
        let checkpoint = request
            .with_build_entry(entry.as_ref())
            .prepare_declarations(timings)?;
        Ok(crate::compile_product::ProductDeclarations::new(
            checkpoint.shared_typed(),
        ))
    }

    /// Resolve and type Product declarations directly over frozen `SyntaxTrees`
    /// and Stage 02–03 additive side-tables without constructing `TypedTrees`.
    #[allow(dead_code)]
    pub(crate) fn prepare_side_table(
        self,
        timings: &mut CompileTimings,
    ) -> Result<SideTableProductDeclarations, Vec<Diagnostic>> {
        let _ = imports::DeferredBuildImports::new(self.0.pending_imports)?;
        let (program, files) =
            resolve_and_type_stage_via_side_tables(self.0.parsed, self.0.entry.source_id, timings)?;
        Ok(SideTableProductDeclarations { program, files })
    }
}

impl BuildStageSource {
    /// Only free machines in the initial entry file declare profiles.
    pub const PROFILE_PREFIX: &'static str = "build_profile_";

    #[cfg(feature = "legacy-typed-trees")]
    pub fn prepare(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        check: BuildSourceCheck<'_>,
    ) -> Result<TypedBuildInterval, Vec<Diagnostic>> {
        self.prepare_with_timings(
            preparation,
            host,
            authority,
            check,
            &mut CompileTimings::default(),
        )
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn prepare_with_timings(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        check: BuildSourceCheck<'_>,
        timings: &mut CompileTimings,
    ) -> Result<TypedBuildInterval, Vec<Diagnostic>> {
        let program =
            self.typed_source_scoped(&preparation.frontends, host, authority, check, timings)?;
        program
            .check_build_provider_declarations()
            .map_err(|error| vec![error])?;
        Ok(TypedBuildInterval { program })
    }

    /// Resolve and type this Build stage directly over frozen `SyntaxTrees` and
    /// Stage 02–03 additive side-tables without constructing legacy `TypedTrees`.
    pub fn prepare_side_table(
        self,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildInterval, Vec<Diagnostic>> {
        let _ = imports::DeferredBuildImports::new(self.pending_imports)?;
        let entry = self.entry;
        let build_sources = self.build_sources;
        let (program, files) =
            resolve_and_type_stage_via_side_tables(self.parsed, entry.source_id, timings)?;
        Ok(SideTableBuildInterval {
            program,
            files,
            build_sources,
            entry,
        })
    }

    /// Compile, check, and publish this Build stage end-to-end through Stages
    /// `02 -> 03 -> 04 -> 05 -> 06 -> 07` over additive side-tables without
    /// constructing legacy `TypedTrees`.
    pub fn compile_side_table_with_timings(
        self,
        timings: &mut CompileTimings,
    ) -> Result<SideTableBuildJudgment, Vec<Diagnostic>> {
        let entry_span = self.entry;
        let interval = self.prepare_side_table(timings)?;
        let entry_item = interval.selected_machine_at(entry_span)?;
        interval.judge_and_publish_with_timings(
            entry_item,
            terminal_codec::TerminalPublication::Invocation,
            timings,
        )
    }

    /// Rejoin the selected Build entry over frozen `SyntaxTrees` + additive
    /// side-tables without constructing legacy `TypedTrees`.
    #[allow(dead_code)]
    pub fn rejoin_build_entry_side_table(
        self,
        subject: Option<PackageKeyIdentity>,
        declaration: &source_admission::RetainedDeclaration,
        timings: &mut CompileTimings,
    ) -> Result<
        (
            SideTableBuildInterval,
            syntax_trees::declarations::ItemHandle,
        ),
        Vec<Diagnostic>,
    > {
        let interval = self.prepare_side_table(timings)?;
        let entry = interval
            .rejoin_build_activation(subject, declaration)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
                ]
            })?;
        Ok((interval, entry))
    }

    /// Rejoin the selected Build entry in the assembled Product sources so the
    /// Build evaluator can check the constants demanded by that entry.
    #[cfg(feature = "legacy-typed-trees")]
    pub fn rejoin_build_entry(
        self,
        frontends: &crate::SourceFrontends,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        subject: Option<PackageKeyIdentity>,
        declaration: &source_admission::RetainedDeclaration,
        check: BuildSourceCheck<'_>,
        timings: &mut CompileTimings,
    ) -> Result<(Arc<TypedTrees>, SymbolHandle), Vec<Diagnostic>> {
        let typed = self.typed_source_scoped(frontends, host, authority, check, timings)?;
        let entry = crate::source_state::source_subjects::rejoin_build_activation(
            &typed,
            subject,
            declaration,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
            ]
        })?;
        Ok((typed, entry))
    }

    fn entry_declaration(&self) -> Option<source_admission::RetainedDeclaration> {
        self.parsed.files.get(self.entry.source_id).map(|file| {
            source_admission::RetainedDeclaration::from_source_occurrence(
                file.clone(),
                self.entry.span,
                symbols::SymbolKind::Machine,
            )
        })
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn typed_source_scoped(
        self,
        frontends: &crate::SourceFrontends,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        check: BuildSourceCheck<'_>,
        timings: &mut CompileTimings,
    ) -> Result<Arc<TypedTrees>, Vec<Diagnostic>> {
        let checkpoint = self
            .request(frontends, host, authority, check)?
            .prepare(timings)?;
        Ok(checkpoint.shared_typed())
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn request(
        self,
        frontends: &crate::SourceFrontends,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        check: BuildSourceCheck<'_>,
    ) -> Result<ResolveAndTypeRequest, Vec<Diagnostic>> {
        let entry_span = self.entry;
        let subject_files: Vec<_> = self
            .parsed
            .files
            .selected_files()
            .filter(|file| {
                file.dependency_scope == source_provenance::DependencyScope::Build
                    && ((file.origin == source_admission::SourceOrigin::User
                        && check.check_entry_file
                        && file.source_id == entry_span.source_id)
                        || (file.origin == source_admission::SourceOrigin::Toolchain
                            && source_admission::source_identity::is_build_prelude_path(
                                &file.path,
                            )))
            })
            .map(|file| file.source_id)
            .collect();
        let entry = self.entry_declaration();
        let pending = imports::DeferredBuildImports::new(self.pending_imports)?;
        let providers = check.providers;
        let mut provider_conformances =
            Vec::with_capacity(providers.overrides.len() + providers.defaults.len());
        for choice in &providers.overrides {
            provider_conformances.push((
                choice.provider.source().path.clone(),
                choice.provider.span(),
            ));
        }
        for choice in &providers.defaults {
            if !providers.overrides.is_empty()
                && providers
                    .overrides
                    .iter()
                    .any(|selected| selected.subject == choice.subject)
            {
                continue;
            }
            provider_conformances.push((
                choice.provider.source().path.clone(),
                choice.provider.span(),
            ));
        }
        let mut request = self.parsed.into_request(
            host,
            source_provenance::DependencyScope::Build,
            self.entry.source_id,
        )?;
        request.frontends = frontends.clone();
        request.core_scope = crate::driver::resolve_and_type::PrecheckedCoreScope {
            optimizations: Default::default(),
            target_profiles: vec![host.to_owned()],
        };
        request.selection_authority = authority;
        request.body_demand = crate::driver::resolve_and_type::BodyDemandRequest::BuildDemand {
            entry_machine: entry_span,
            subject_files,
            provider_conformances,
            pending,
        };
        Ok(request.with_build_entry(entry.as_ref()))
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub struct BuildInvocationJudgment {
    pub invocation: CheckedBuildInvocation,
    pub constants: Vec<ConstantRead>,
    pub accounting: SourceCompletionAccounting,
    pub declaration_usage: crate::DeclarationUsageAdvisories,
}

/// Carries the source consent used to check this invocation through publication.
#[cfg(feature = "legacy-typed-trees")]
pub struct CheckedBuildInvocation {
    accepted: AcceptedTerminalSource,
    invocation_sources: Option<Arc<dyn InvocationSourceConsent>>,
}

#[cfg(feature = "legacy-typed-trees")]
impl CheckedBuildInvocation {
    pub fn judge(
        typed: &TypedTrees,
        entry: SymbolHandle,
        subjects: &[Option<PackageKeyIdentity>],
        declaration_scope: Option<Arc<PackageDeclarationScope>>,
        invocation_sources: Option<Arc<dyn InvocationSourceConsent>>,
        providers: &crate::InterpretedProviderSelections,
    ) -> Result<BuildInvocationJudgment, SourcePreparationFailure> {
        Self::judge_with_timings(
            typed,
            entry,
            subjects,
            declaration_scope,
            invocation_sources,
            providers,
            &mut CompileTimings::default(),
        )
    }

    pub fn judge_with_timings(
        typed: &TypedTrees,
        entry: SymbolHandle,
        subjects: &[Option<PackageKeyIdentity>],
        declaration_scope: Option<Arc<PackageDeclarationScope>>,
        invocation_sources: Option<Arc<dyn InvocationSourceConsent>>,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
    ) -> Result<BuildInvocationJudgment, SourcePreparationFailure> {
        use crate::compile_product::provider_declarations;
        use source_provenance::DependencyScope;

        let uncharged = |diagnostics| SourcePreparationFailure {
            diagnostics,
            accounting: Default::default(),
        };
        // The complete entry file belongs to a subject Build. Other files enter
        // this private program through the declarations the entry and its selected
        // providers actually need. Product checks have their own full subjects.
        let build_invocation_entry = typed
            .symbols
            .symbol_provenance_source_span(entry)
            .ok_or_else(|| {
                uncharged(vec![
                    Diagnostic::error("Build entry has no matching source declaration")
                        .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
                ])
            })?;
        let mut program = typed.clone();
        program.build_invocation_entry = Some(build_invocation_entry);
        let overrides = provider_declarations::rejoin_in_scope(
            &mut program,
            &providers.overrides,
            DependencyScope::Build,
            false,
        )
        .map_err(uncharged)?;
        let defaults = provider_declarations::rejoin_in_scope(
            &mut program,
            &providers.defaults,
            DependencyScope::Build,
            true,
        )
        .map_err(uncharged)?;
        let mut roots = Vec::with_capacity(overrides.len() + defaults.len());
        roots.extend(
            overrides
                .iter()
                .chain(&defaults)
                .map(|choice| choice.provider_type.symbol),
        );
        let compilation = TerminalSourceCompilation {
            declaration_metadata: &[],
            entries: &[entry],
            subjects,
            purpose: DependencyScope::Build,
            selected: &roots,
            calling: None,
            providers: None,
            bindings: &[],
            supplies: &[],
        };
        let request = SourcePreparationRequest {
            program,
            accounting: Default::default(),
            admission: SourceAdmission {
                invocation_sources: invocation_sources.clone(),
                layout_selection_authority: declaration_scope,
                ..Default::default()
            },
            compilation,
        };
        let judged = request.judge_with_timings(
            terminal_codec::TerminalPublication::Invocation,
            InvocationProviders {
                targets: &[
                    semantic_vocabulary::source_selections::ProductTarget::Interpreter
                        .canonical_name(),
                ],
                overrides: &overrides,
                defaults: &defaults,
            },
            timings,
        )?;
        let constants = judged.accepted.constants_read();
        let mut build_roots = Vec::with_capacity(1 + roots.len());
        build_roots.push(entry);
        build_roots.extend(roots);
        let mut declaration_usage = crate::DeclarationUsageAdvisories::default();
        timings.record_result(
            artifacts::compile_timings::StageMeta::new(
                "Build/declaration usage",
                "AcceptedTerminalSource",
                "DeclarationUsageAdvisories",
            ),
            || {
                declaration_usage
                    .observe(
                        judged.accepted.source(),
                        subjects,
                        DependencyScope::Build,
                        &build_roots,
                        &[],
                    )
                    .map_err(|reason| {
                        uncharged(vec![Diagnostic::error(reason).with_refusal_kind(
                            DriverRefusalKind::DeclarationUsageObservationFailed,
                        )])
                    })
            },
        )?;
        Ok(BuildInvocationJudgment {
            invocation: Self {
                accepted: judged.accepted,
                invocation_sources,
            },
            constants,
            accounting: judged.accounting,
            declaration_usage,
        })
    }

    pub fn accepted(&self) -> &AcceptedTerminalSource {
        &self.accepted
    }

    /// Returns the authored source span of `symbol` without requiring callers
    /// to reach through `accepted().source().symbols`.
    pub fn entry_source_span(&self, symbol: SymbolHandle) -> Option<source_text::SourceSpan> {
        self.accepted.source().symbols.symbol_source_span(symbol)
    }

    /// Returns the admitted source map of this checked Build invocation without
    /// requiring callers to reach through `accepted().source().symbols`.
    pub fn source_map(&self) -> Option<Arc<crate::source_inputs::SourceMap>> {
        self.accepted.source().symbols.source_map()
    }

    /// Returns source-free `(SourceFile, Span, const_id)` rows for every `const`
    /// declaration in this checked Build invocation so constant-rejoin checks do
    /// not depend on `TypedTrees`.
    pub fn rejoinable_const_declarations(&self) -> Vec<(source_admission::SourceFile, Span, u64)> {
        let typed = self.accepted.source();
        typed
            .const_declarations()
            .iter()
            .filter_map(|constant| {
                let span = typed.symbols.symbol_source_span(constant.symbol)?;
                let source_file = typed.symbols.source_file(span)?;
                let identity = (u64::from(constant.symbol.arena_index()) << 32)
                    | u64::from(constant.symbol.generation());
                Some((source_file.clone(), span.span, identity))
            })
            .collect()
    }

    pub fn prepare_publication(self) -> Result<PreparedBuildInvocation, Vec<Diagnostic>> {
        self.prepare_publication_with_timings(&mut CompileTimings::default())
    }

    pub fn prepare_publication_with_timings(
        self,
        timings: &mut CompileTimings,
    ) -> Result<PreparedBuildInvocation, Vec<Diagnostic>> {
        let publication = self
            .accepted
            .prepare_publication_timed(self.invocation_sources.as_deref(), timings)?;
        Ok(PreparedBuildInvocation {
            accepted: self.accepted,
            publication,
        })
    }
}

/// Keeps the host operations inspected during admission with the code that will run.
#[cfg(feature = "legacy-typed-trees")]
pub struct PreparedBuildInvocation {
    accepted: AcceptedTerminalSource,
    publication: PreparedTerminalPublication,
}

#[cfg(feature = "legacy-typed-trees")]
impl PreparedBuildInvocation {
    pub fn uses_build_filesystem(&self) -> bool {
        self.publication.uses_build_filesystem()
    }

    pub fn publish(
        self,
    ) -> Result<(AcceptedTerminalSource, ProducedTerminalProgram), Vec<Diagnostic>> {
        self.publish_with_timings(&mut CompileTimings::default())
    }

    pub fn publish_with_timings(
        self,
        timings: &mut CompileTimings,
    ) -> Result<(AcceptedTerminalSource, ProducedTerminalProgram), Vec<Diagnostic>> {
        let produced = self.publication.publish(timings)?;
        Ok((self.accepted, produced))
    }
}

impl crate::StageSource<'_> {
    /// Check the selected package and the declared implementation before installing its code in Build.
    #[cfg(feature = "legacy-typed-trees")]
    pub fn produce_build_provider(
        self,
        deployment: &str,
        declaration_path: &str,
    ) -> Result<production::ProducedBuildProvider, Vec<Diagnostic>> {
        let package = self.product.subject.ok_or_else(|| {
            vec![
                Diagnostic::error("Build provider production requires an acquired package")
                    .with_refusal_kind(DriverRefusalKind::MissingNamedPackage),
            ]
        })?;
        if !self.product.calling_targets.contains(&deployment) {
            return Err(vec![
                Diagnostic::error(format!(
                    "Build provider source did not select deployment target `{deployment}`"
                ))
                .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
            ]);
        }
        let mut timings = crate::CompileTimings::default();
        let (product, resolved) = self.resolve(&mut timings)?;
        let checked = product.judge(
            resolved,
            crate::compile_product::ProductEntry::BuildBindings,
            &mut SourceCompletionAccounting::default(),
            &mut timings,
        )?;
        let publication = checked.terminal_publication();
        let accepted = publication.accepted()?;
        let supply = AcceptedTerminalSource::build_backing_supply(
            accepted.source(),
            package,
            declaration_path,
        )?;
        let mut roster = publication.unpublished_roster()?.clone();
        if !roster.supplies.contains(&supply) {
            roster.supplies.push(supply);
        }
        let supplied = judge_lowered_source::SourcePublication::judge(
            accepted.prepared().clone(),
            roster,
            publication.optimizations()?.clone(),
            &mut timings,
        )?;
        supplied
            .accepted()?
            .produce_build_provider(package, declaration_path)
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
        let anonymous_interval = anonymous_stage.prepare_side_table(&mut timings).unwrap();
        let consts = anonymous_interval.rejoinable_const_declarations();
        assert_eq!(consts.len(), 1);
        assert_eq!(consts[0].0.path, PathBuf::from("package/build.omg"));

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
        let (owned_interval, rejoined_handle) = owned_stage
            .rejoin_build_entry_side_table(Some(real_owner), &retained, &mut timings)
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
        let default_interval = default_stage.prepare_side_table(&mut timings).unwrap();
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
        let entry_only = entry_only_stage.prepare_side_table(&mut timings).unwrap();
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
            .prepare_side_table(&mut timings)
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
        let judged = stage.compile_side_table_with_timings(&mut timings).expect(
            "Build stage should compile, judge, and publish Invocation Psi without TypedTrees",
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
            .compile_side_table_with_timings(&mut timings)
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
            .compile_side_table_with_timings(&mut timings)
            .err()
            .expect("unproved Build postcondition must fail closed");
        assert!(!refusal.is_empty());
    }

    #[test]
    fn side_table_build_bind_fixture_fails_closed_until_build_bind_lowering_lands() {
        let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let prelude = r#"
public data Build { marker: u64; }
public boundary trait BuildBindingOperations {
    machine prepare(builder: @Build) -> u64 reaches none;
    machine bind(activation: u64) reaches none;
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
            .compile_side_table_with_timings(&mut CompileTimings::default())
            .expect("Build::bind fixture compiles cleanly via additive side tables");
        assert!(judgment.invocation.accepted.is_invocation());
        let module = judgment.invocation.produced.view().module();
        assert!(module.entry.is_some());
        assert!(module.identities.invocation_scope().is_some());

        // Also verify widened Build::* operations (`select_provider`, `bind_native`,
        // `accept_boundary`, `exclude_crash`) lower cleanly, while an unknown
        // `Build::bogus` fails closed.
        let widened_build = r#"
use main.omg as entries;
const linux_x86_64: u64 = 1;
machine build(builder: @mutable Build) {
    Build::select_provider(builder, linux_x86_64);
    Build::select_representation(builder, linux_x86_64);
    Build::bind_native(builder, linux_x86_64);
    Build::accept_boundary(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |entries|::one);
}
"#;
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
        let widened_offset = widened_build.find("build(").expect("build entry");
        let widened_parsed = ParsedStageSources::parse(
            Arc::new(widened_sources),
            vec![widened_build_id, widened_prelude_id, widened_product_id],
            vec![
                crate::source_symbols::SourceScopedTopLevelBinding::new(
                    widened_build_id,
                    widened_prelude_id,
                    "Build",
                ),
                crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                    widened_build_id,
                    widened_product_id,
                    "entries",
                ),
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
            .compile_side_table_with_timings(&mut CompileTimings::default())
            .expect("widened Build::* operations must compile cleanly via side tables");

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
                .compile_side_table_with_timings(&mut CompileTimings::default())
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
            "source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs/installed_prelude.omg",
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
            let mut unit_trees = syntax_trees::SyntaxTrees::new(source_id);
            source_parser::parse_with_origin(
                &mut unit_trees,
                source_id,
                std::sync::Arc::from(unit_source.as_str()),
                Some(true),
                &tokens,
            )
            .expect("parse prelude");
            let trees_mut = std::sync::Arc::make_mut(&mut base_syntax.trees);
            trees_mut.begin_page((source_id.0 as u32) + 2);
            trees_mut.extend_from(&unit_trees);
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
            let mut unit_trees = syntax_trees::SyntaxTrees::new(source_id);
            source_parser::parse_with_origin(
                &mut unit_trees,
                source_id,
                std::sync::Arc::from(file_text.as_str()),
                Some(origin == SourceOrigin::Toolchain),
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
            trees_mut.begin_page((source_id.0 as u32) + 2);
            trees_mut.extend_from(&unit_trees);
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
            let mut build_trees = syntax_trees::SyntaxTrees::new(build_source_id);
            if source_parser::parse_with_origin(
                &mut build_trees,
                build_source_id,
                std::sync::Arc::from(build_text.as_str()),
                Some(false),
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
                trees_mut.begin_page((build_source_id.0 as u32) + 2);
                trees_mut.extend_from(&build_trees);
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
                    let mut parsed_trees = syntax_trees::SyntaxTrees::new(source_id);
                    if source_parser::parse_with_origin(
                        &mut parsed_trees,
                        source_id,
                        std::sync::Arc::from(file_text.as_str()),
                        Some(origin == SourceOrigin::Toolchain),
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
                    trees_mut.begin_page((source_id.0 as u32) + 2);
                    trees_mut.extend_from(&parsed_trees);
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
                .compile_side_table_with_timings(&mut CompileTimings::default())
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
}
