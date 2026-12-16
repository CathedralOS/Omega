//! End-to-end additive zero-copy frontend pipeline (`Stages 02 -> 03 -> 04 -> 05 -> 06`).
//!
//! Moves frozen [`syntax_trees::SyntaxTrees`] forward through additive side-tables
//! (`ResolvedSideTable`, `TypedSideTable`, `PreparedSideTable`), lowers directly to
//! canonical Terminal Psi (`Elaboration`), and drops all frontend tables at the Stage 05
//! translation cliff before Stage 06 checking (`judge_publication`) runs.

use std::path::Path;
use std::sync::Arc;
use std::time::Instant;

use artifacts::compile_timings::CompileTimings;
use checked_program_to_psi::{
    ProducedTerminalProgram, emit_modular_psi_from_checked_program, publish_checked_program,
};
use diagnostics::Diagnostic;
use language_core::bundled_files::BundledFile;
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
use crate::driver::side_table_core_store::{bundled_core_snapshot, default_bundled_core_snapshot};

#[cfg(test)]
mod tests;

/// Request for compiling frozen [`syntax_trees::SyntaxTrees`] through the additive
/// side-table frontend (`Stages 02 -> 06`).
pub struct SideTablePipelineRequest {
    pub resolution: ResolutionRequest,
    pub specialization_requests: Vec<SpecializationRequest>,
    pub compile_time_requests:
        Vec<crate::compile_time_invocations::side_table::SideTableExecutionRequest>,
    pub entry_specialization: Option<SpecId>,
    pub entry_machine_name: Option<String>,
    pub optimization: PsiOptimizationSelections,
    pub proof_policy: ProofWorkPolicy,
}

/// Default bundled `omega::language::core` files preloaded by
/// [`SideTablePipelineRequest::with_bundled_core`] so ordinary programs using
/// array/slice indexing or `Nat::BoundedDistance` termination ranking compile
/// without manual toolchain wiring.
pub const DEFAULT_BUNDLED_CORE_FILES: &[BundledFile] =
    &[BundledFile::CoreIndexing, BundledFile::CoreNat];

/// Bundled `core/proof/algebra.omg` source required by `core/math/nat.omg`
/// (`CommutativeSemiring` conformances for `Nat`).
const BUNDLED_CORE_ALGEBRA_SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../source/library/core/proof/algebra.omg"
));

fn append_toolchain_core_unit(
    syntax: &mut syntax_trees::SyntaxTrees,
    sources: &mut crate::source_inputs::SourceMap,
    scratch: &mut tokens::TokenScratch,
    relative: &str,
    source_text: &str,
) -> Result<(), Vec<Diagnostic>> {
    let core_root = Path::new("core");
    let path = core_root.join(relative);
    if sources
        .files()
        .any(|file| file.origin == source_admission::SourceOrigin::Toolchain && file.path == path)
    {
        return Ok(());
    }
    let source_id = sources
        .add_with_metadata(
            path,
            source_text.to_owned(),
            core_root.to_path_buf(),
            None,
            source_admission::SourceOrigin::Toolchain,
        )
        .source_id;
    let lexed = source_lexer::lex_unit_reusing(source_text, scratch).map_err(|error| {
        vec![Diagnostic::error(format!(
            "bundled core file `{relative}` failed to lex: {error:?}"
        ))]
    })?;
    source_parser::parse_with_origin(
        syntax,
        source_id,
        Arc::from(source_text),
        Some(true),
        &lexed,
    )
    .map_err(|error| {
        vec![Diagnostic::error(format!(
            "bundled core file `{relative}` failed to parse: {error:?}"
        ))]
    })?;
    Ok(())
}

/// Parses and appends bundled `omega::language::core` files as
/// `SourceOrigin::Toolchain` units under the `core` package root into `syntax`
/// and `sources`.
pub fn append_bundled_core_files(
    syntax: &mut syntax_trees::SyntaxTrees,
    sources: &mut crate::source_inputs::SourceMap,
    files: &[BundledFile],
) -> Result<(), Vec<Diagnostic>> {
    let mut scratch = tokens::TokenScratch::default();
    for &file in files {
        if file == BundledFile::CoreNat {
            let foundation_source =
                std::str::from_utf8(bundled_declarations::bytes(BundledFile::CoreFoundation))
                    .map_err(|_| {
                        vec![Diagnostic::error(
                            "bundled core file `proof/foundation.omg` is not valid UTF-8",
                        )]
                    })?;
            append_toolchain_core_unit(
                syntax,
                sources,
                &mut scratch,
                BundledFile::CoreFoundation.core_relative_path(),
                foundation_source,
            )?;
            append_toolchain_core_unit(
                syntax,
                sources,
                &mut scratch,
                "proof/algebra.omg",
                BUNDLED_CORE_ALGEBRA_SOURCE,
            )?;
        }
        let relative = file.core_relative_path();
        let source_text = std::str::from_utf8(bundled_declarations::bytes(file)).map_err(|_| {
            vec![Diagnostic::error(format!(
                "bundled core file `{relative}` is not valid UTF-8"
            ))]
        })?;
        append_toolchain_core_unit(syntax, sources, &mut scratch, relative, source_text)?;
    }
    Ok(())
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
            compile_time_requests: Vec::new(),
            entry_specialization: None,
            entry_machine_name: None,
            optimization: PsiOptimizationSelections::default(),
            proof_policy: ProofWorkPolicy::default(),
        }
    }

    /// Attaches pure compile-time execution requests settled through
    /// `compile_time_invocations::side_table::settle_side_table_demands`
    /// between Stage 04 preparation and Stage 05 lowering.
    pub fn with_compile_time_requests(
        mut self,
        requests: Vec<crate::compile_time_invocations::side_table::SideTableExecutionRequest>,
    ) -> Self {
        self.compile_time_requests = requests;
        self
    }

    /// Selects a named top-level monomorphic machine as the Stage 05 entry
    /// when `entry_specialization` is not explicitly specified.
    pub fn with_entry_machine_name(mut self, name: impl Into<String>) -> Self {
        self.entry_machine_name = Some(name.into());
        self
    }

    /// Creates an additive pipeline request with [`DEFAULT_BUNDLED_CORE_FILES`]
    /// preloaded as `SourceOrigin::Toolchain` units into `syntax` and `sources`.
    pub fn with_bundled_core(
        syntax: syntax_trees::SyntaxTrees,
        sources: crate::source_inputs::SourceMap,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::with_bundled_core_files(syntax, sources, DEFAULT_BUNDLED_CORE_FILES)
    }

    /// Creates an additive pipeline request with the specified bundled
    /// `omega::language::core` files preloaded into `syntax` and `sources`.
    pub fn with_bundled_core_files(
        mut syntax: syntax_trees::SyntaxTrees,
        mut sources: crate::source_inputs::SourceMap,
        files: &[BundledFile],
    ) -> Result<Self, Vec<Diagnostic>> {
        append_bundled_core_files(&mut syntax, &mut sources, files)?;
        let mut request = Self::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::new(sources));
        Ok(request)
    }
    /// Creates an additive pipeline request by overlaying `user_sources` onto the
    /// process-cached [`crate::driver::side_table_core_store::SideTableCoreSnapshot`]
    /// (`OnceLock` / `Arc`-shared bundled core) without re-lexing or re-parsing core.
    pub fn from_cached_bundled_core(
        user_sources: &[(&str, &str)],
    ) -> Result<Self, Vec<Diagnostic>> {
        default_bundled_core_snapshot()?.overlay_user_request(user_sources)
    }

    /// Creates an additive pipeline request by overlaying `user_sources` onto the
    /// process-cached [`crate::driver::side_table_core_store::SideTableCoreSnapshot`]
    /// for the specified bundled `files` without re-lexing or re-parsing core.
    pub fn from_cached_bundled_core_files(
        files: &[BundledFile],
        user_sources: &[(&str, &str)],
    ) -> Result<Self, Vec<Diagnostic>> {
        bundled_core_snapshot(files)?.overlay_user_request(user_sources)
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
    let mut prepared = prepare_syntax_side_table_with_requests(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
        &request.specialization_requests,
    );
    if !prepared.is_ok() {
        if let Some(stage_stats) = stats.as_deref_mut() {
            stage_stats.record_prepared_side_table(&prepared);
        }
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

    // Settle explicit compile-time demands (constants, fixed-layout policies,
    // domain access policies) directly through `compile_time_invocations::side_table`.
    if !request.compile_time_requests.is_empty() {
        crate::compile_time_invocations::side_table::settle_side_table_demands(
            &typed_program.ast,
            &typed_program.dense_index,
            &typed_program.resolved,
            &typed_program.typed,
            &mut prepared,
            &request.compile_time_requests,
        )?;
    }
    if let Some(stage_stats) = stats.as_deref_mut() {
        stage_stats.record_prepared_side_table(&prepared);
    }

    let entry_specialization = match request.entry_specialization {
        Some(spec_id) => Some(spec_id),
        None => match request.entry_machine_name.as_deref() {
            Some(entry_name) => {
                let matched = find_entry_specialization_by_name(
                    &typed_program.ast,
                    &typed_program.dense_index,
                    &prepared,
                    entry_name,
                );
                if matched.is_none() {
                    return Err(vec![Diagnostic::error(format!(
                        "side-table pipeline could not find entry machine `{entry_name}`"
                    ))]);
                }
                matched
            }
            None => None,
        },
    };

    // Stage 05: translation cliff -> canonical Terminal Psi (`Elaboration`).
    let elaboration = lower_from_side_tables(SideTableLoweringInput {
        syntax: &typed_program.ast,
        dense_index: &typed_program.dense_index,
        resolved: &typed_program.resolved,
        typed: &typed_program.typed,
        prepared: &prepared,
        entry_specialization,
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

/// Modular `.psi` (`PSIMOD\0\0`) + naturally 64-byte-aligned Section 6 summary (`PSIALN\0\0`)
/// published end-to-end by [`publish_modular_psi_via_side_tables`].
pub struct SideTableModularPsiPublication {
    pub modular_bytes: Vec<u8>,
    pub summary: terminal_codec::InterfaceSummarySection,
    pub aligned_summaries: terminal_codec::AlignedMachineSummaryBuffer,
    pub stats: FrontendStageStats,
}

impl SideTableModularPsiPublication {
    /// Opens a zero-copy, zero-allocation 64-byte-aligned read-only view over the emitted
    /// `PSIALN\0\0` machine summary table under the caller's explicit trust policy.
    pub fn open_aligned_view(
        &self,
        policy: &terminal_codec::InterfaceSummaryTrustPolicy,
    ) -> Result<terminal_codec::AlignedMachineSummaryView<'_>, terminal_codec::InterfaceSummaryError>
    {
        terminal_codec::AlignedMachineSummaryView::open(self.aligned_summaries.as_bytes(), policy)
    }
}

/// Runs the complete Mark 3 + additive side-table pipeline (`Stages 02 -> 07`):
/// - Stages 02–05 resolve, type, prepare, and lower over frozen `SyntaxTrees` + additive
///   side-tables (optionally overlaid onto a cached `SideTableCoreSnapshot`), explicitly
///   dropping all frontend AST and side-table memory at the Stage 05 translation cliff.
/// - Stage 06 verifies the lowered Terminal Psi via `judge_publication`.
/// - Stage 07 emits a modular `PSIMOD\0\0` container (Section 6 interface summary +
///   canonical `PSITERM\0` semantic module) directly from the `CheckedProgram` (source-free)
///   and encodes a naturally 64-byte-aligned `PSIALN\0\0` summary buffer for zero-copy reads.
pub fn publish_modular_psi_via_side_tables(
    request: SideTablePipelineRequest,
) -> Result<SideTableModularPsiPublication, Vec<Diagnostic>> {
    let checked = check_syntax_via_side_tables(request)?;
    let (modular_bytes, summary) = emit_modular_psi_from_checked_program(checked.checked.program())
        .map_err(|error| {
            vec![Diagnostic::error(format!(
                "modular Psi Section 6 emission failed: {error:?}"
            ))]
        })?;
    let aligned_summaries =
        terminal_codec::encode_aligned_machine_summaries(&summary).map_err(|error| {
            vec![Diagnostic::error(format!(
                "aligned Section 6 machine summary encoding failed: {error:?}"
            ))]
        })?;
    Ok(SideTableModularPsiPublication {
        modular_bytes,
        summary,
        aligned_summaries,
        stats: checked.stats,
    })
}

fn find_entry_specialization_by_name(
    syntax: &syntax_trees::SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    prepared: &prepared_source::side_table::PreparedSideTable,
    entry_name: &str,
) -> Option<SpecId> {
    let target_decl_index = syntax.roots.items.iter().copied().find_map(|handle| {
        let machine = syntax.root_item(handle).as_machine()?;
        if machine.name.as_str(syntax) == entry_name {
            dense_index.items.slot_index(handle)
        } else {
            None
        }
    })?;
    prepared.specs.iter().enumerate().find_map(|(index, spec)| {
        if spec.declaration_index == target_decl_index && spec.type_args.length == 0 {
            Some(SpecId::from_zero_based(index))
        } else {
            None
        }
    })
}

/// Returns `true` when `product` is a standalone, policy-free compilation that
/// can execute end-to-end through the additive side-table pipeline without
/// constructing legacy `SymbolResolvedTrees`, `TypedTrees`, or `PreparedTypedTrees`.
pub(crate) fn is_standalone_side_table_eligible(
    product: &crate::compile_product::ProductSourceInputs<'_>,
) -> bool {
    product.policy.activation.is_none()
        && product.policy.declared.is_empty()
        && product.policy.executed.is_empty()
        && product.policy.native_bindings.is_empty()
        && product.policy.native_exports.is_empty()
        && product.policy.exclusions.is_empty()
        && product.default_provider_selections.is_empty()
        && product.native_bindings.evaluation.is_none()
        && product.native_bindings.packages.is_empty()
        && product.root_binding_requests.is_empty()
        && product.reach_policy.edges.is_empty()
        && product.targets.is_empty()
        && product.calling_targets.is_empty()
        && product.realization_targets.is_empty()
        && product.declaration_scope.is_none()
        && product.build_accounting.is_none()
}

/// Builds a [`SideTablePipelineRequest`] from already-parsed [`crate::ParsedStageSources`]
/// and [`crate::compile_product::ProductSourceInputs`], materializing any deferred
/// toolchain parses into a local syntax copy so the caller retains its original
/// `StageSource` intact if needed.
pub(crate) fn side_table_request_from_stage_source(
    parsed: &crate::ParsedStageSources,
    product: &crate::compile_product::ProductSourceInputs<'_>,
    entry_machine_name: Option<&str>,
    timings: &mut CompileTimings,
) -> Result<SideTablePipelineRequest, Vec<Diagnostic>> {
    let mut syntax_copy = parsed.syntax.clone();
    let mut source_items = syntax_copy.take_selected_items(&parsed.files)?;
    syntax_copy.materialize_deferred(&parsed.files, &mut source_items, timings)?;
    let syntax = Arc::unwrap_or_clone(syntax_copy.trees);
    let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
    request.resolution.sources = Some(Arc::clone(&parsed.files));
    request.resolution.top_level_bindings = parsed.imports.clone();
    request.optimization = product.optimizations.clone();
    request.proof_policy =
        ProofWorkPolicy::with_index_expansion_terms(product.proof_index_expansion_terms)
            .with_automatic_discharge(product.automatic_discharge);
    request.entry_machine_name = entry_machine_name.map(str::to_owned);
    Ok(request)
}

/// Compiles and seals an eligible standalone [`crate::StageSource`] directly
/// through Stages `02 -> 07` via the additive side-table pipeline (zero
/// `SymbolResolvedTrees`, zero `TypedTrees`, zero `PreparedTypedTrees`).
pub(crate) fn publish_standalone_stage_via_side_tables(
    parsed: &crate::ParsedStageSources,
    product: &crate::compile_product::ProductSourceInputs<'_>,
    entry_machine_name: Option<&str>,
    timings: &mut CompileTimings,
) -> Result<(crate::PublishedPsi, SideTableCheckedProgram), Vec<Diagnostic>> {
    use artifacts::compile_timings::source as stages;

    let started = Instant::now();
    let request =
        side_table_request_from_stage_source(parsed, product, entry_machine_name, timings)?;
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let mut stats = FrontendStageStats::default();

    let elaboration = timings.record_scope(stages::RESOLVE_SOURCE, |_| {
        lower_syntax_to_psi_via_side_tables(request, Some(&mut stats))
    })?;
    let compilation = SideTableLoweredCompilation::from_elaboration(elaboration);
    let (checked, advisories) = timings.record_scope(stages::JUDGE_SOURCE, |_| {
        judge_publication(compilation, optimization, proof_policy)
    })?;
    let artifact = timings.record_scope(stages::EMIT_PSI, |timings| {
        let produced = publish_checked_program(
            checked.program(),
            terminal_codec::TerminalPublication::Portable,
            timings,
        )?;
        let sealed = produced.into_portable_publication().map_err(|error| {
            vec![Diagnostic::error(format!(
                "side-table portable publication seal failed: {error:?}"
            ))]
        })?;
        Ok::<_, Vec<Diagnostic>>(Arc::new(sealed))
    })?;

    stats.record_baseline(started.elapsed());
    Ok((
        artifact,
        SideTableCheckedProgram {
            checked,
            advisories,
            stats,
        },
    ))
}
