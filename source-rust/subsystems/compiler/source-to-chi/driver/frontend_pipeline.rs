// Mechanism (Notes Last Updated: 2026-12-30)
//
// Single shared Stages 02 -> 07 frontend orchestrator parameterized by
// `FrontendMode::{Standalone, Build, Product}`. All three driver entrypoints
// (`side_table_pipeline`, `compile_build`, and `compile_product`) route stage
// sequencing, `CompileTimings` / `BoundaryCounts`, `FrontendStageStats`,
// lowered-machine counters, and stage diagnostic conversion through this
// module instead of maintaining three diverging copies.
//
// Scope Boundary
//
// This module owns target-neutral stage transitions from `ResolutionRequest`
// (`Stage 02`) through `ProducedTerminalProgram` (`Stage 07`). Mode-specific
// policy admission (Build receiver/provider readiness, Product policy/export
// bindings, Standalone core bundling) remains in its owning driver module.

use crate::CompileTimings;
use crate::driver::frontend_stats::{
    FrontendStageStats, PreparedStageCounts, ResolvedStageCounts, SyntaxStageCounts,
    TypedStageCounts,
};
use artifacts::compile_timings::{BoundaryCounts, StageMeta, source as stages};
use checked_program_to_psi::{
    AcceptedTerminalSummary, PreparedTerminalPublication, ProducedTerminalProgram,
};
use chi_internal::handoff::{LoweredSideTableBodies, SideTableLoweredOutput};
use chi_to_lowered_program::{
    FinishedPreludeStorageLedger, SideTableFinishExtractedOptions, SideTableFinishRequest,
    finish_extracted_side_table_bodies, finish_lowered_side_table_compilation,
};
use diagnostics::{Diagnostic, DiagnosticStage};
use lowered_program_to_checked_program::{
    AcceptedAdvisories, CheckedPublication, PublicationJudgmentRequest, PublicationRejection,
    judge_publication, judge_publication_with_analyses, with_slow_check_timings,
};
use prepared_source::side_table::PreparedSideTable;
use prepared_typed_trees_to_chi::{
    BuildPreludeDeclarations, ClosedNativeSpecialization, PreparedProviderSelection,
    SideTableCallingPolicySpec, SideTableEntryScope, SideTableExtractRequest,
    SideTableLoweringInput, SideTableTarget, build_source_origin_map,
    extract_side_table_bodies_with_tail_plan,
};
use std::sync::Arc;
use std::time::{Duration, Instant};
use symbol_resolved_trees::side_table::ResolvedSyntaxProgram;
use symbol_resolved_trees_to_typed_trees::{TypedSyntaxProgram, type_resolved_syntax_program};
use syntax_trees_to_symbol_resolved_trees::{
    DeferredStdlibResolution, ResolutionOptions, ResolutionRequest, resolve_side_table,
    resolve_side_table_with_deferred_stdlib,
};
use terminal_check_tables::TerminalCompilation;
use terminal_codec::{PublicationUse, TerminalPublication};
use terminal_semantics::ReusableModuleAnalyses;
use typed_trees_to_prepared_typed_trees::{
    PreparationOptions, prepare_product_side_table, prepare_syntax_side_table_with_options,
};

/// Compilation mode governing stage timings, counters, and diagnostic
/// attribution across the shared Stages `02 -> 07` frontend pipeline.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FrontendMode {
    Standalone,
    Build,
    Product,
}

impl FrontendMode {
    fn attribute_lowering_diagnostics(self, diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
        match self {
            Self::Build => DiagnosticStage::Lowering.attribute(diagnostics),
            Self::Standalone | Self::Product => diagnostics,
        }
    }

    fn attribute_checking_diagnostics(self, diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
        match self {
            Self::Build => DiagnosticStage::Checking.attribute(diagnostics),
            Self::Standalone | Self::Product => diagnostics,
        }
    }
}

/// Optional Product-only diagnostic specialization for Stage 03 typing.
#[derive(Default)]
pub(crate) struct Stage03TypeOptions<'a> {
    pub sources: Option<&'a crate::source_inputs::SourceMap>,
    pub review_contract_diagnostics: bool,
}

/// Namespace the enclosing machine using its admitted package directory.
#[cold]
pub(crate) fn resolution_diagnostics(
    resolved_program: &ResolvedSyntaxProgram,
    sources: Option<&crate::source_inputs::SourceMap>,
) -> Vec<Diagnostic> {
    let mut diagnostics = resolved_program.resolution_diagnostics();
    if let Some(sources) = sources {
        for (diagnostic, refusal) in diagnostics
            .iter_mut()
            .zip(resolved_program.side_table.refusals())
        {
            use symbol_resolved_trees::side_table::TypeLookup;
            if let Some(TypeLookup::ValueLookup(Some(owner)) | TypeLookup::Call(Some(owner))) =
                refusal.type_lookup
                && let syntax_trees::item::Item::Machine(machine) =
                    resolved_program.ast.root_item(owner)
                && let Some(file) = sources.get(machine.name.source_span().source_id)
                && let Ok(namespace) = file.directory_namespace()
                && !namespace.is_empty()
            {
                diagnostic.message.push_str(&format!(
                    " ({}::{})",
                    namespace.join("::"),
                    machine.name.as_str(&resolved_program.ast)
                ));
            }
        }
    }
    diagnostics
}

/// Stage 05 reports source violations in the language of the authored rule.
/// Keep the authored span and leave internal table coordinates out of the message.
#[cold]
#[inline(never)]
pub(crate) fn lowering_diagnostics(refusal: terminal_check_tables::Refusal) -> Vec<Diagnostic> {
    let mut diagnostic = match refusal.reason {
        terminal_check_tables::RefusalReason::Unestablished => {
            Diagnostic::error(format!("unestablished storage: {}", refusal.detail))
                .with_refusal_kind(diagnostics::CheckingRefusalKind::UnestablishedStorage)
        }
        terminal_check_tables::RefusalReason::Violation => Diagnostic::error(refusal.detail)
            .with_refusal_kind(diagnostics::CheckingRefusalKind::RuleViolation),
        terminal_check_tables::RefusalReason::ConflictingLoan(_) => {
            Diagnostic::error(refusal.detail)
                .with_refusal_kind(diagnostics::CheckingRefusalKind::ConflictingLoan)
        }
        terminal_check_tables::RefusalReason::Unsupported => {
            Diagnostic::error(format!("unsupported construct: {}", refusal.detail))
        }
        terminal_check_tables::RefusalReason::ForeignIdentity => Diagnostic::error(format!(
            "invalid reference during lowering: {}",
            refusal.detail
        )),
        terminal_check_tables::RefusalReason::Unproved(_)
        | terminal_check_tables::RefusalReason::NotConserved
        | terminal_check_tables::RefusalReason::Conflict
        | terminal_check_tables::RefusalReason::ExceededCeiling(_) => {
            Diagnostic::error(refusal.detail)
        }
    };
    diagnostic.source_span = refusal.source_span;
    DiagnosticStage::Lowering.attribute(vec![diagnostic])
}

/// Optional Build-prelude reuse handles supplied across extraction (`source-to-chi`)
/// and lowering (`chi-to-psi`) for activations sharing one immutable `BuildPrelude`.
#[derive(Clone, Copy, Default)]
pub(crate) struct BuildPreludeLoweringReuse<'a> {
    pub declarations: Option<&'a BuildPreludeDeclarations>,
    pub finished_storage: Option<&'a FinishedPreludeStorageLedger>,
}

/// Driver-level Stage 05 request spanning extraction (`prepared-typed-trees-to-chi`)
/// and lowering (`chi-to-lowered-program`).
#[derive(Default)]
pub(crate) struct SideTableLoweringRequest<'a> {
    pub sources: Option<&'a crate::source_inputs::SourceMap>,
    pub target: SideTableTarget<'a>,
    pub entry_scope: SideTableEntryScope,
    pub extra_root_symbols: &'a [u32],
    pub provider_conformance_symbols: &'a [(u32, bool)],
    pub calling_policy_specs: &'a [SideTableCallingPolicySpec],
    pub prepared_provider_selections: &'a [PreparedProviderSelection],
    pub closed_native_specializations: &'a [ClosedNativeSpecialization],
    pub selected_mathematical_exports:
        &'a [terminal_check_tables::mathematics::MathematicalExportSelection],
    pub publication: terminal_codec::TerminalPublication,
    pub collect_mathematics: bool,
    pub prelude_reuse: BuildPreludeLoweringReuse<'a>,
}

/// Runs Stage 05 extraction (`source-to-chi`) followed by Stage 00 lowering
/// (`chi-to-psi`), recording any newly captured Build-prelude tail plan.
pub(crate) fn lower_side_table_compilation(
    input: SideTableLoweringInput<'_>,
    request: SideTableLoweringRequest<'_>,
) -> terminal_check_tables::Checked<SideTableLoweredOutput> {
    let origin_map = request.sources.map(build_source_origin_map);
    let extract_request = SideTableExtractRequest {
        sources: request.sources,
        target: request.target,
        entry_scope: request.entry_scope,
        extra_root_symbols: request.extra_root_symbols,
        provider_conformance_symbols: request.provider_conformance_symbols,
        calling_policy_specs: request.calling_policy_specs,
        prepared_provider_selections: request.prepared_provider_selections,
        closed_native_specializations: request.closed_native_specializations,
        mathematical_subject_sources: None,
        selected_mathematical_exports: request.selected_mathematical_exports,
        publication: request.publication,
        collect_mathematics: request.collect_mathematics,
        allow_external_chi_boundaries: false,
        prelude_declarations: request.prelude_reuse.declarations,
    };
    let (extracted, pending) = extract_side_table_bodies_with_tail_plan(input, &extract_request)?;
    let bodies = finish_extracted_side_table_bodies(
        extracted,
        SideTableFinishExtractedOptions {
            sources: origin_map.as_ref(),
            prelude_ledger: request.prelude_reuse.finished_storage,
        },
    )?;
    let mut output = finish_lowered_side_table_compilation(
        bodies,
        SideTableFinishRequest {
            sources: origin_map.as_ref(),
            prelude_ledger: request.prelude_reuse.finished_storage,
        },
    )?;
    if let (Some(declarations), Some(pending), Some(captured)) = (
        request.prelude_reuse.declarations,
        pending,
        output.captured_frozen_tail.take(),
    ) {
        declarations.record_tail_plan(pending, captured);
    }
    Ok(output)
}

/// Shared Stages `02 -> 07` driver bound to one [`FrontendMode`] and timing sink.
pub(crate) struct FrontendPipeline<'a> {
    mode: FrontendMode,
    timings: &'a mut CompileTimings,
}

impl<'a> FrontendPipeline<'a> {
    pub(crate) fn new(mode: FrontendMode, timings: &'a mut CompileTimings) -> Self {
        Self { mode, timings }
    }

    /// Stage 02: resolve frozen `SyntaxTrees` into additive `ResolvedSideTable`,
    /// recording stage timings, boundary counts, and optional frontend stats.
    pub(crate) fn stage02_resolve(
        &mut self,
        resolution: ResolutionRequest,
        options: ResolutionOptions<'_, '_>,
        stats: Option<&mut FrontendStageStats>,
    ) -> (ResolvedSyntaxProgram, u64) {
        let mut resolved_symbols = 0;
        let resolved = self.timings.record_scope_counted(
            stages::RESOLVE,
            |_| resolve_side_table(resolution, options),
            |resolved| {
                resolved_symbols =
                    ResolvedStageCounts::from_side_table(&resolved.side_table).symbol_count;
                BoundaryCounts::new(
                    SyntaxStageCounts::from_syntax_trees(&resolved.ast).total_node_count,
                    "syntax_nodes",
                    resolved_symbols,
                    "symbols",
                )
            },
        );
        if let Some(stats) = stats {
            stats.record_resolved_side_table(&resolved.side_table);
            if resolved_symbols == 0 {
                resolved_symbols = stats.resolved.symbol_count;
            }
        }
        (resolved, resolved_symbols)
    }

    /// Stage 02 (pausable stdlib): resolve declarations and live bodies while
    /// keeping unreferenced stdlib bodies paused until Product policy admission.
    pub(crate) fn stage02_resolve_with_deferred_stdlib(
        &mut self,
        resolution: ResolutionRequest,
        options: ResolutionOptions<'_, '_>,
    ) -> (ResolvedSyntaxProgram, Option<DeferredStdlibResolution>) {
        let syntax_nodes =
            SyntaxStageCounts::from_syntax_trees(&resolution.syntax).total_node_count;
        self.timings
            .record_scope(stages::RESOLVE_SOURCE, |timings| {
                timings.record_scope_counted(
                    stages::RESOLVE,
                    |_| resolve_side_table_with_deferred_stdlib(resolution, options),
                    |(resolved, _)| {
                        BoundaryCounts::new(
                            syntax_nodes,
                            "syntax_nodes",
                            ResolvedStageCounts::from_side_table(&resolved.side_table).symbol_count,
                            "symbols",
                        )
                    },
                )
            })
    }

    /// Stage 03: type-check a `ResolvedSyntaxProgram` into `TypedSyntaxProgram`,
    /// recording stage timings, stats, and mode-specific typing diagnostics.
    pub(crate) fn stage03_type(
        &mut self,
        resolved: ResolvedSyntaxProgram,
        resolved_symbols: u64,
        stats: Option<&mut FrontendStageStats>,
        options: Stage03TypeOptions<'_>,
    ) -> Result<TypedSyntaxProgram, Vec<Diagnostic>> {
        match self.mode {
            FrontendMode::Product => {
                let typed = self.timings.record_scope_counted(
                    stages::TYPE,
                    |_| type_resolved_syntax_program(resolved),
                    |typed| {
                        BoundaryCounts::new(
                            resolved_symbols,
                            "symbols",
                            TypedStageCounts::from_side_table(&typed.typed).total_node_count,
                            "typed_nodes",
                        )
                    },
                );
                if let Some(stats) = stats {
                    self.timings.record_scope(
                        StageMeta::new(
                            "Product/count typed nodes",
                            "TypedTrees",
                            "TypedStageCounts",
                        ),
                        |_| stats.record_typed_side_table(&typed.typed),
                    );
                }
                if !typed.is_ok() {
                    let diagnostics = self.timings.record_scope_counted(
                        StageMeta::new("Product/type diagnostics", "TypeRefusals", "Diagnostics"),
                        |_| {
                            let mut diagnostics = if let Some(sources) = options.sources {
                                typed.typing_diagnostics_with_source_names(|source_id| {
                                    sources
                                        .get(source_id)
                                        .and_then(|file| file.path.file_stem())
                                        .and_then(|stem| stem.to_str())
                                })
                            } else {
                                typed.typing_diagnostics()
                            };
                            if options.review_contract_diagnostics {
                                for (diagnostic, refusal) in
                                    diagnostics.iter_mut().zip(typed.refusals())
                                {
                                    if refusal.kind
                                        == typed_trees::side_table::TypeRefusalKind::TypeMismatch
                                        && crate::compile_product::package_review::in_contract(
                                            &typed.ast,
                                            refusal.span,
                                        )
                                    {
                                        *diagnostic =
                                            Diagnostic::error("clause operand types differ")
                                                .with_source_span(refusal.span);
                                    }
                                }
                            }
                            diagnostics
                        },
                        |rows| {
                            BoundaryCounts::new(
                                typed.refusals().len() as u64,
                                "refusals",
                                rows.len() as u64,
                                "diagnostics",
                            )
                        },
                    );
                    self.timings.record_scope(
                        StageMeta::new(
                            "Product/release rejected syntax",
                            "TypedSyntax",
                            "Diagnostics",
                        ),
                        |_| drop(typed),
                    );
                    return Err(diagnostics);
                }
                Ok(typed)
            }
            FrontendMode::Build => self.timings.record_result_counted(
                stages::TYPE,
                || {
                    let typed = type_resolved_syntax_program(resolved);
                    if !typed.is_ok() {
                        return Err(typed.typing_diagnostics());
                    }
                    Ok(typed)
                },
                |result: &Result<TypedSyntaxProgram, Vec<Diagnostic>>| match result {
                    Ok(typed) => BoundaryCounts::new(
                        resolved_symbols,
                        "symbols",
                        TypedStageCounts::from_side_table(&typed.typed).total_node_count,
                        "typed_nodes",
                    ),
                    Err(_) => BoundaryCounts::input(resolved_symbols, "symbols"),
                },
            ),
            FrontendMode::Standalone => {
                let typed = type_resolved_syntax_program(resolved);
                if let Some(stats) = stats {
                    stats.record_typed_side_table(&typed.typed);
                }
                if !typed.is_ok() {
                    return Err(typed.typing_diagnostics());
                }
                Ok(typed)
            }
        }
    }

    fn record_stage04_prepare(
        &mut self,
        typed_nodes: u64,
        fail_on_refusal: bool,
        run_prepare: impl FnOnce() -> PreparedSideTable,
    ) -> Result<PreparedSideTable, Vec<Diagnostic>> {
        self.timings.record_result_counted(
            stages::PREPARE,
            || {
                let prepared = run_prepare();
                if fail_on_refusal && !prepared.is_ok() {
                    return Err(
                        crate::driver::prepare_typed_source::preparation_diagnostics(&prepared),
                    );
                }
                Ok(prepared)
            },
            |result| match result {
                Ok(prepared) => BoundaryCounts::new(
                    typed_nodes,
                    "typed_nodes",
                    PreparedStageCounts::from_side_table(prepared).machine_count,
                    "prepared_bodies",
                ),
                Err(_) => BoundaryCounts::input(typed_nodes, "typed_nodes"),
            },
        )
    }

    /// Stage 04 (Build): prepare read-only typed side-tables for lowering, recording stage timings
    /// and `typed_nodes -> prepared_bodies` counts.
    pub(crate) fn stage04_prepare(
        &mut self,
        typed: &TypedSyntaxProgram,
        typed_nodes: u64,
        options: PreparationOptions<'_>,
        fail_on_refusal: bool,
    ) -> Result<PreparedSideTable, Vec<Diagnostic>> {
        self.record_stage04_prepare(typed_nodes, fail_on_refusal, || {
            prepare_syntax_side_table_with_options(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                &typed.typed,
                options,
            )
        })
    }

    /// Stage 04 (Standalone/Product): prepare typed side-tables for lowering and close
    /// callback record arguments first used in generic bodies.
    pub(crate) fn stage04_prepare_product(
        &mut self,
        typed: &mut TypedSyntaxProgram,
        typed_nodes: u64,
        options: PreparationOptions<'_>,
        fail_on_refusal: bool,
    ) -> Result<PreparedSideTable, Vec<Diagnostic>> {
        self.record_stage04_prepare(typed_nodes, fail_on_refusal, || {
            prepare_product_side_table(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                &mut typed.typed,
                options,
            )
        })
    }

    /// Stage 05 (single-phase): lower prepared side-tables into `SideTableLoweredOutput`,
    /// recording stage timings, boundary counts, lowered-machine counters, and diagnostics.
    pub(crate) fn stage05_lower_compilation(
        &mut self,
        input: SideTableLoweringInput<'_>,
        request: SideTableLoweringRequest<'_>,
        prepared_bodies: u64,
        stats: Option<&mut FrontendStageStats>,
    ) -> Result<SideTableLoweredOutput, Vec<Diagnostic>> {
        let lowered = self
            .timings
            .record_result_counted(
                stages::LOWER,
                || lower_side_table_compilation(input, request).map_err(lowering_diagnostics),
                |result| match result {
                    Ok(output) => BoundaryCounts::new(
                        prepared_bodies,
                        "prepared_bodies",
                        output.elaboration.lowered_instruction_count(),
                        "lowered_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(prepared_bodies, "prepared_bodies"),
                },
            )
            .map_err(|rows| self.mode.attribute_lowering_diagnostics(rows))?;
        if let Some(stats) = stats {
            stats.record_lowered_elaboration(&lowered.elaboration);
        }
        Ok(lowered)
    }

    /// Stage 05b (two-phase finish): elaborate storage after frontend tables have
    /// been dropped at the translation cliff, attributing the combined Stage 05
    /// wall time (`phase_a_elapsed + phase_b_elapsed`).
    pub(crate) fn stage05_finish_lowered(
        &mut self,
        bodies: LoweredSideTableBodies,
        request: SideTableFinishRequest<'_>,
        prepared_bodies: u64,
        phase_a_elapsed: Duration,
    ) -> Result<SideTableLoweredOutput, Vec<Diagnostic>> {
        let phase_b_start = Instant::now();
        let lowered = finish_lowered_side_table_compilation(bodies, request)
            .map_err(lowering_diagnostics)
            .map_err(|rows| self.mode.attribute_lowering_diagnostics(rows));
        let total_elapsed = phase_a_elapsed + phase_b_start.elapsed();
        match lowered {
            Ok(output) => {
                if self.timings.is_enabled() {
                    self.timings.add_completed_with_counts(
                        stages::LOWER,
                        total_elapsed.as_micros(),
                        BoundaryCounts::new(
                            prepared_bodies,
                            "prepared_bodies",
                            output.elaboration.lowered_instruction_count(),
                            "lowered_instructions",
                        ),
                    );
                }
                Ok(output)
            }
            Err(diagnostics) => {
                if self.timings.is_enabled() {
                    self.timings.add_completed_with_counts(
                        stages::LOWER,
                        total_elapsed.as_micros(),
                        BoundaryCounts::input(prepared_bodies, "prepared_bodies"),
                    );
                }
                Err(diagnostics)
            }
        }
    }

    /// Stage 06: obtain the sole source-free checker verdict (`judge_publication`),
    /// recording stage timings, boundary counts, and Build judgment counters.
    pub(crate) fn stage06_judge(
        &mut self,
        compilation: TerminalCompilation,
        lowered_instructions: u64,
        request: PublicationJudgmentRequest<'_>,
    ) -> Result<(CheckedPublication<TerminalCompilation>, AcceptedAdvisories), Vec<Diagnostic>>
    {
        let mode = self.mode;
        self.timings
            .record_result_counted(
                stages::CHECK,
                || {
                    if mode == FrontendMode::Build {
                        artifacts::compile_timings::counters::record_compile_time_judgment();
                    }
                    judge_publication(compilation, request)
                        .map_err(PublicationRejection::into_diagnostics)
                },
                |result| match result {
                    Ok(_) => BoundaryCounts::new(
                        lowered_instructions,
                        "lowered_instructions",
                        lowered_instructions,
                        "checked_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(lowered_instructions, "lowered_instructions"),
                },
            )
            .map_err(|rows| mode.attribute_checking_diagnostics(rows))
    }

    /// Stage 06 (with retained module analyses for Product publication).
    pub(crate) fn stage06_judge_with_analyses(
        &mut self,
        compilation: TerminalCompilation,
        lowered_instructions: u64,
        request: PublicationJudgmentRequest<'_>,
    ) -> Result<
        (
            CheckedPublication<TerminalCompilation>,
            AcceptedAdvisories,
            Option<ReusableModuleAnalyses>,
        ),
        Vec<Diagnostic>,
    > {
        let mode = self.mode;
        self.timings
            .record_scope(stages::JUDGE_SOURCE, |timings| {
                let slow_check = timings.is_enabled();
                timings.record_result_counted(
                    stages::CHECK,
                    || {
                        with_slow_check_timings(slow_check, || {
                            judge_publication_with_analyses(compilation, request)
                                .map_err(PublicationRejection::into_diagnostics)
                        })
                    },
                    |result| match result {
                        Ok(_) => BoundaryCounts::new(
                            lowered_instructions,
                            "lowered_instructions",
                            lowered_instructions,
                            "checked_instructions",
                        ),
                        Err(_) => {
                            BoundaryCounts::input(lowered_instructions, "lowered_instructions")
                        }
                    },
                )
            })
            .map_err(|rows| mode.attribute_checking_diagnostics(rows))
    }

    /// Stage 07: publish a checked program into a portable or invocation Psi artifact.
    pub(crate) fn stage07_publish(
        &mut self,
        checked: &CheckedPublication<TerminalCompilation>,
        publication: TerminalPublication,
    ) -> Result<ProducedTerminalProgram, Vec<Diagnostic>> {
        PreparedTerminalPublication::from_checked_program(checked.program(), publication)?
            .publish(self.timings)
    }

    /// Stage 07 (owned/shared): publish with zero-copy owned compaction when
    /// `pre_summary`'s checked program has a single owner, falling back to borrowed
    /// publication otherwise, and return the sealed [`AcceptedTerminalSummary`].
    pub(crate) fn stage07_publish_summary_owned<Output, F>(
        &mut self,
        pre_summary: AcceptedTerminalSummary,
        publication: TerminalPublication,
        compact_remainder: bool,
        publication_use: PublicationUse,
        finish_publish: F,
    ) -> Result<(Result<Output, Vec<Diagnostic>>, AcceptedTerminalSummary), Vec<Diagnostic>>
    where
        F: FnOnce(
            PreparedTerminalPublication,
            &mut CompileTimings,
        ) -> Result<Output, Vec<Diagnostic>>,
    {
        let (program_arc, dependency_calls) = pre_summary
            .into_checked_program_and_calls()
            .expect("product summary owns checked program");
        let (psi, program_arc) = match Arc::try_unwrap(program_arc) {
            Ok(program) => {
                let (psi, remainder) = self.timings.record_scope(stages::EMIT_PSI, |timings| {
                    let (prepared_pub, remainder) =
                        PreparedTerminalPublication::from_checked_program_owned(
                            program,
                            publication,
                            compact_remainder,
                            publication_use,
                        )?;
                    let psi = finish_publish(prepared_pub, timings)?;
                    Ok::<_, Vec<Diagnostic>>((psi, remainder))
                })?;
                (Ok(psi), Arc::new(remainder))
            }
            Err(program_arc) => {
                let psi = self.timings.record_scope(stages::EMIT_PSI, |timings| {
                    let prepared_pub = PreparedTerminalPublication::from_checked_program(
                        &program_arc,
                        publication,
                    )?;
                    finish_publish(prepared_pub, timings)
                });
                (psi, program_arc)
            }
        };
        let inner_summary = AcceptedTerminalSummary::from_checked_program(program_arc, publication)
            .with_dependency_calls(dependency_calls);
        Ok((psi, inner_summary))
    }
}

/// Runs the shared standalone Stages `02 -> 06` or `02 -> 07` frontend pipeline
/// through [`FrontendPipeline`].
pub(crate) fn run_frontend_pipeline(
    mode: FrontendMode,
    request: crate::driver::side_table_pipeline::SideTablePipelineRequest,
    policies: &crate::driver::side_table_pipeline::SideTablePolicyBindings,
    timings: &mut CompileTimings,
) -> Result<crate::driver::side_table_pipeline::SideTableCheckedProgram, Vec<Diagnostic>> {
    debug_assert_eq!(mode, FrontendMode::Standalone);
    let started = Instant::now();
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let mut stats = FrontendStageStats::default();
    let mut pipeline = FrontendPipeline::new(mode, timings);

    let compilation = crate::driver::side_table_pipeline::lower_syntax_with_pipeline(
        &mut pipeline,
        request,
        policies,
        &mut stats,
    )?;
    let lowered_instructions = compilation.lowered_instruction_count();
    let (checked, advisories) = pipeline.stage06_judge(
        compilation,
        lowered_instructions,
        PublicationJudgmentRequest {
            selections: optimization,
            policy: proof_policy,
            ..Default::default()
        },
    )?;

    stats.record_baseline(started.elapsed());
    Ok(
        crate::driver::side_table_pipeline::SideTableCheckedProgram {
            checked,
            advisories,
            stats,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frontend_mode_attributes_build_diagnostics_only() {
        let diag = vec![Diagnostic::error("example refusal")];
        let build_lower = FrontendMode::Build.attribute_lowering_diagnostics(diag.clone());
        assert_eq!(build_lower[0].stage, Some(DiagnosticStage::Lowering));
        let build_check = FrontendMode::Build.attribute_checking_diagnostics(diag.clone());
        assert_eq!(build_check[0].stage, Some(DiagnosticStage::Checking));

        let standalone = FrontendMode::Standalone.attribute_checking_diagnostics(diag.clone());
        assert_eq!(standalone[0].stage, None);
        let product = FrontendMode::Product.attribute_lowering_diagnostics(diag);
        assert_eq!(product[0].stage, None);
    }

    #[test]
    fn frontend_pipeline_standalone_fail_closed_diagnostics_match() {
        let source_text = "machine main() -> u64 { missing_symbol }";
        let source_id = source_text::SourceId(1);
        let mut scratch = tokens::TokenScratch::default();
        let tokens =
            source_lexer::lex_unit_reusing(source_text, &mut scratch).expect("lexes cleanly");
        let mut syntax = syntax_trees::SyntaxTrees::default();
        source_parser::parse_with_shared_source(
            &mut syntax,
            source_id,
            source_files::SlabStr::from(source_text),
            &tokens,
        )
        .expect("parses cleanly");
        let request =
            crate::driver::side_table_pipeline::SideTablePipelineRequest::from_syntax_trees(syntax);
        let mut timings = CompileTimings::default();
        let err = run_frontend_pipeline(
            FrontendMode::Standalone,
            request,
            &crate::driver::side_table_pipeline::SideTablePolicyBindings::default(),
            &mut timings,
        )
        .err()
        .expect("unresolved identifier must fail closed");
        assert!(
            err.iter()
                .any(|diagnostic| diagnostic.message.contains("UndeclaredIdentifier")),
            "expected undeclared diagnostic, got {err:?}"
        );
    }
}
