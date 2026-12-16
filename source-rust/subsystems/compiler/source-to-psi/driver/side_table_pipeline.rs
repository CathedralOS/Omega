//! End-to-end additive zero-copy frontend pipeline (`Stages 02 -> 03 -> 04 -> 05 -> 06`).
//!
//! Moves frozen [`syntax_trees::SyntaxTrees`] forward through additive side-tables
//! (`ResolvedSideTable`, `TypedSideTable`, `PreparedSideTable`), lowers directly to
//! canonical Terminal Psi (`Elaboration`), and drops all frontend tables at the Stage 05
//! translation cliff before Stage 06 checking (`judge_publication`) runs.

use std::time::Instant;

use artifacts::compile_timings::CompileTimings;
use checked_program_to_psi::{ProducedTerminalProgram, publish_checked_program};
use diagnostics::Diagnostic;
use lowered_program_to_checked_program::{
    AcceptedAdvisories, CheckedPublication, ProofWorkPolicy, judge_publication,
};
use optimization::PsiOptimizationSelections;
use prepared_source::side_table::SpecId;
use prepared_typed_trees_to_lowered_program::{SideTableLoweringInput, lower_from_side_tables};
use syntax_trees_to_symbol_resolved_trees::{ResolutionRequest, resolve_to_side_table};
use terminal_check_tables::compilation::CompilationForPublication;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};
use typed_trees_to_prepared_typed_trees::{
    SpecializationRequest, prepare_syntax_side_table_with_requests,
};

use crate::driver::frontend_stats::FrontendStageStats;

#[cfg(test)]
mod tests;

/// Request for compiling frozen [`syntax_trees::SyntaxTrees`] through the additive
/// side-table frontend (`Stages 02 -> 06`).
pub struct SideTablePipelineRequest {
    pub resolution: ResolutionRequest,
    pub specialization_requests: Vec<SpecializationRequest>,
    pub entry_specialization: Option<SpecId>,
    pub optimization: PsiOptimizationSelections,
    pub proof_policy: ProofWorkPolicy,
}

impl SideTablePipelineRequest {
    /// Creates a default additive pipeline request from frozen [`syntax_trees::SyntaxTrees`].
    pub fn from_syntax_trees(syntax: syntax_trees::SyntaxTrees) -> Self {
        Self {
            resolution: ResolutionRequest {
                syntax,
                sources: None,
                top_level_bindings: Vec::new(),
                retained_base: None,
            },
            specialization_requests: Vec::new(),
            entry_specialization: None,
            optimization: PsiOptimizationSelections::default(),
            proof_policy: ProofWorkPolicy::default(),
        }
    }
}

/// Source-free lowered Terminal Psi compilation wrapper for Stage 06 checking.
///
/// Carrying `Source = ()` enforces that frozen `SyntaxTrees` and all Stage 02–04
/// additive side-tables are dropped at the Stage 05 translation cliff before Stage 06.
pub struct SideTableLoweredCompilation {
    program: TerminalCompilation,
}

impl SideTableLoweredCompilation {
    fn from_elaboration(elaboration: Elaboration) -> Self {
        let prepared = PreparedCompilation {
            root_purpose: RootPurpose::Execution,
            synchronization_providers: Vec::new(),
            closure: Ok(elaboration),
            further: Vec::new(),
            arrivals: Vec::new(),
            forms: Vec::new(),
            witnesses: Vec::new(),
            specializations: arena::IdTable::default(),
            selection_witnesses: Vec::new(),
            mathematics: Default::default(),
        };
        Self {
            program: TerminalCompilation::Prepared(prepared),
        }
    }
}

impl CompilationForPublication for SideTableLoweredCompilation {
    type Source = ();

    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source) {
        (self.program, ())
    }
}

/// Verified Stage 06 publication result produced by the additive side-table frontend.
pub struct SideTableCheckedProgram {
    pub checked: CheckedPublication<SideTableLoweredCompilation>,
    pub advisories: AcceptedAdvisories,
    pub stats: FrontendStageStats,
}

/// Runs Stages `02 -> 03 -> 04 -> 05` over frozen [`syntax_trees::SyntaxTrees`] and additive
/// side-tables, explicitly dropping `SyntaxTrees` and all side-tables at the Stage 05
/// translation cliff before returning canonical Terminal Psi ([`Elaboration`]).
pub fn lower_syntax_to_psi_via_side_tables(
    request: SideTablePipelineRequest,
    mut stats: Option<&mut FrontendStageStats>,
) -> Result<Elaboration, Vec<Diagnostic>> {
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_syntax(&request.resolution.syntax);
    }

    // Stage 02: SyntaxTrees -> ResolvedSyntaxProgram (zero-copy move).
    let resolved_program = resolve_to_side_table(request.resolution);
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_resolved_side_table(&resolved_program.side_table);
    }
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

    // Stage 03: ResolvedSyntaxProgram -> TypedSyntaxProgram (zero-copy move).
    let typed_program =
        symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_program);
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_typed_side_table(&typed_program.typed);
    }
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

    // Stage 04: (&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable) -> PreparedSideTable.
    let prepared = prepare_syntax_side_table_with_requests(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
        &request.specialization_requests,
    );
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_prepared_side_table(&prepared);
    }
    if !prepared.is_ok() {
        return Err(prepared
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table preparation refused ({:?})",
                    refusal.kind
                ))
            })
            .collect());
    }

    // Stage 05: translation cliff -> canonical Terminal Psi (`Elaboration`).
    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &typed_program.ast,
        dense_index: &typed_program.dense_index,
        resolved: &typed_program.resolved,
        typed: &typed_program.typed,
        prepared: &prepared,
        entry_specialization: request.entry_specialization,
    })
    .map_err(|refusal| {
        vec![Diagnostic::error(format!(
            "side-table lowering refused ({:?})",
            refusal.reason
        ))]
    })?;

    if let Some(stage_stats) = stats {
        stage_stats.record_lowered_elaboration(&elaboration);
    }

    // Explicitly drop all frontend AST and side-table memory at the translation cliff.
    drop(prepared);
    drop(typed_program);

    Ok(elaboration)
}

/// Runs the complete additive side-table pipeline (`Stages 02 -> 06`), dropping all frontend
/// tables at the Stage 05 translation cliff before Stage 06 checking (`judge_publication`).
pub fn check_syntax_via_side_tables(
    request: SideTablePipelineRequest,
) -> Result<SideTableCheckedProgram, Vec<Diagnostic>> {
    let started = Instant::now();
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let mut stats = FrontendStageStats::default();

    let elaboration = lower_syntax_to_psi_via_side_tables(request, Some(&mut stats))?;
    let compilation = SideTableLoweredCompilation::from_elaboration(elaboration);
    let (checked, advisories) = judge_publication(compilation, optimization, proof_policy)?;

    stats.record_baseline(started.elapsed());
    Ok(SideTableCheckedProgram {
        checked,
        advisories,
        stats,
    })
}

/// Runs the complete additive side-table pipeline (`Stages 02 -> 07`), dropping all frontend
/// tables at the Stage 05 translation cliff before Stage 06 checking and publishing directly
/// through Stage 07's source-free [`publish_checked_program`] into a portable [`ProducedTerminalProgram`].
pub fn publish_syntax_via_side_tables(
    request: SideTablePipelineRequest,
) -> Result<ProducedTerminalProgram, Vec<Diagnostic>> {
    publish_syntax_via_side_tables_with_timings(
        request,
        terminal_codec::TerminalPublication::Portable,
        &mut CompileTimings::default(),
    )
}

/// Runs the complete additive side-table pipeline (`Stages 02 -> 07`) with an explicit
/// [`terminal_codec::TerminalPublication`] mode and [`CompileTimings`] collector.
pub fn publish_syntax_via_side_tables_with_timings(
    request: SideTablePipelineRequest,
    kind: terminal_codec::TerminalPublication,
    timings: &mut CompileTimings,
) -> Result<ProducedTerminalProgram, Vec<Diagnostic>> {
    let checked = check_syntax_via_side_tables(request)?;
    publish_checked_program(checked.checked.program(), kind, timings)
}
