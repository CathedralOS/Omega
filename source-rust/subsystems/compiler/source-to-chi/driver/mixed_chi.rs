#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

//! Unified mixed source + external Chi compilation driver (`Stages 02 -> 07`).
//!
//! Runs Stages 02–05a over authored `.omg` source, extracts the live
//! [`chi_admission::ReceivingEnvironment`] and [`HostEnvironmentBindings`],
//! admits and splices external Chi into the SAME [`ExtractedSideTableBodies`],
//! drops all frontend tables at the translation cliff, runs unchanged Stage 05b,
//! judges the combined call graph through Stage 06 (`judge_publication` — the
//! sole soundness checker), and seals portable `PublishedPsi` at Stage 07.

use std::sync::Arc;

use artifacts::compile_timings::CompileTimings;
use checked_program_to_psi::publish_checked_program;
use chi::{AdmittedChi, ChiModule, ChiOrigin};
use chi_admission::{ReceivingEnvironment, admit_external_chi};
use chi_to_lowered_program::external_chi::{
    ChiOriginTable, ExternalChiLowerError, MixedChiStubBinding,
    build_receiving_environment_from_extracted, splice_admitted_chi_into_extracted,
};
use chi_wire::{ChiDecodeAndAdmitError, ChiDecodeLimits, decode_and_admit_chi};
use diagnostics::Diagnostic;
use lowered_program_to_checked_program::{
    ProofSession, PublicationJudgmentRequest, judge_publication,
};
use prepared_typed_trees_to_chi::{
    SideTableEntryScope, SideTableExtractRequest, SideTableLoweringInput, build_source_origin_map,
    extract_side_table_bodies, extract_side_table_declaration_forms,
};
use semantic_vocabulary::MachineId;
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};
use terminal_codec::TerminalPublication;

use crate::driver::frontend_pipeline::{
    FrontendMode, FrontendPipeline, Stage03TypeOptions, lowering_diagnostics,
    resolution_diagnostics,
};
use crate::driver::frontend_stats::FrontendStageStats;
use crate::driver::side_table_pipeline::SideTablePipelineRequest;
use crate::{PublishedPsi, StageSource};

/// External Chi payload supplied to a mixed source + Chi compilation once the
/// receiving environment has been extracted from authored `.omg` source.
pub enum MixedChiInput {
    /// Already-admitted external Chi validated against the live `ReceivingEnvironment`.
    Admitted(AdmittedChi),
    /// Untrusted in-memory `ChiModule` validated through `chi-admission` against
    /// the live `ReceivingEnvironment`.
    Module(ChiModule),
    /// Untrusted `CHI\0` v1 wire bytes decoded by `chi-wire` and validated through
    /// `chi-admission` against the live `ReceivingEnvironment`.
    WireBytes(Box<[u8]>),
}

/// Checked and sealed portable Psi artifact produced from a mixed source + Chi
/// compilation.
#[derive(Debug, Clone)]
pub struct MixedCompiledProduct {
    psi: PublishedPsi,
    entry: MachineId,
    chi_machines: Box<[(Box<str>, MachineId)]>,
    bound_stubs: Box<[(Box<str>, MachineId)]>,
    stats: FrontendStageStats,
}

impl MixedCompiledProduct {
    #[inline]
    pub fn psi(&self) -> &PublishedPsi {
        &self.psi
    }

    #[inline]
    pub fn into_psi(self) -> PublishedPsi {
        self.psi
    }

    #[inline]
    pub fn entry(&self) -> MachineId {
        self.entry
    }

    pub fn chi_machine_id(&self, name: &str) -> Option<MachineId> {
        self.chi_machines
            .iter()
            .find(|(machine_name, _)| machine_name.as_ref() == name)
            .map(|(_, machine_id)| *machine_id)
    }

    pub fn chi_machines(&self) -> &[(Box<str>, MachineId)] {
        &self.chi_machines
    }

    pub fn bound_stubs(&self) -> &[(Box<str>, MachineId)] {
        &self.bound_stubs
    }

    pub fn stats(&self) -> &FrontendStageStats {
        &self.stats
    }
}

/// Compile authored `.omg` [`StageSource`] together with external Chi supplied
/// against the live [`ReceivingEnvironment`] through ONE unified Stage 05b /
/// Stage 06 / Stage 07 pipeline.
pub fn compile_mixed_source_and_chi<F>(
    source: &StageSource<'_>,
    bound_stubs: &[MixedChiStubBinding],
    proof_session: Option<&ProofSession>,
    timings: &mut CompileTimings,
    provide_chi: F,
) -> Result<MixedCompiledProduct, Vec<Diagnostic>>
where
    F: FnOnce(&ReceivingEnvironment) -> Result<MixedChiInput, Vec<Diagnostic>>,
{
    let request = SideTablePipelineRequest::from_stage_source(source, None, timings)?;
    compile_mixed_source_and_chi_request(request, bound_stubs, proof_session, timings, provide_chi)
}

/// Compile a [`SideTablePipelineRequest`] (authored `.omg` source in memory or
/// loaded from disk) together with external Chi supplied against the live
/// [`ReceivingEnvironment`] through ONE unified Stage 05b / Stage 06 / Stage 07
/// pipeline.
pub fn compile_mixed_source_and_chi_request<F>(
    request: SideTablePipelineRequest,
    bound_stubs: &[MixedChiStubBinding],
    proof_session: Option<&ProofSession>,
    timings: &mut CompileTimings,
    provide_chi: F,
) -> Result<MixedCompiledProduct, Vec<Diagnostic>>
where
    F: FnOnce(&ReceivingEnvironment) -> Result<MixedChiInput, Vec<Diagnostic>>,
{
    let mut stats = FrontendStageStats::default();
    let mut pipeline = FrontendPipeline::new(FrontendMode::Standalone, timings);

    stats.record_syntax(&request.resolution.syntax);
    let files = request.resolution.sources.clone();

    // Stages 02 -> 04 over authored `.omg` source.
    let (resolved_program, resolved_symbols) = pipeline.stage02_resolve(
        request.resolution,
        syntax_trees_to_symbol_resolved_trees::ResolutionOptions {
            deferred_test_groups: None,
            deferred_stdlib_sources: None,
        },
        Some(&mut stats),
    );
    if !resolved_program.is_ok() {
        return Err(resolution_diagnostics(&resolved_program, files.as_deref()));
    }

    let mut typed_program = pipeline.stage03_type(
        resolved_program,
        resolved_symbols,
        Some(&mut stats),
        Stage03TypeOptions::default(),
    )?;

    let mut prepared = pipeline.stage04_prepare_product(
        &mut typed_program,
        stats.typed.total_node_count,
        typed_trees_to_prepared_typed_trees::PreparationOptions {
            specialization_requests: &request.specialization_requests,
            explicit_provider_bindings: &[],
            ..Default::default()
        },
        false,
    )?;

    crate::driver::prepare_typed_source::settle_stage04_side_table_constants(
        &typed_program,
        &mut prepared,
        &request.compile_time_requests,
    )?;
    stats.record_prepared_side_table(&prepared);

    // Select authored entry specialization (`request.entry_machine_name` or default `main`/`entry`).
    let find_spec_by_name = |name: &str| {
        let target_decl_index = typed_program
            .ast
            .root_item_handles()
            .iter()
            .copied()
            .find_map(|handle| {
                let machine = typed_program.ast.root_item(handle).as_machine()?;
                if machine.name.as_str(&typed_program.ast) == name {
                    typed_program.dense_index.items.slot_index(handle)
                } else {
                    None
                }
            })?;
        prepared.specs.iter().enumerate().find_map(|(index, spec)| {
            (spec.declaration_index == target_decl_index && spec.type_args.length == 0)
                .then(|| prepared_source::side_table::SpecId::from_zero_based(index))
        })
    };
    let entry_specialization = match request.entry_specialization {
        Some(spec_id) => Some(spec_id),
        None => match request.entry_machine_name.as_deref() {
            Some(entry_name) => {
                let matched = find_spec_by_name(entry_name);
                if matched.is_none() {
                    return Err(vec![Diagnostic::error(format!(
                        "mixed source + Chi pipeline could not find entry machine `{entry_name}`"
                    ))]);
                }
                matched
            }
            None => ["main", "entry", "entry_start"]
                .into_iter()
                .find_map(find_spec_by_name),
        },
    };

    // Collect every concrete non-generic user machine symbol as an extra root
    // so authored helpers called exclusively from generated Chi are extracted
    // into `ExtractedSideTableBodies` and exposed in `ReceivingEnvironment`.
    let mut extra_root_symbols: Vec<u32> = Vec::new();
    for &handle in typed_program.ast.root_item_handles() {
        let syntax_trees::item::Item::Machine(machine) = typed_program.ast.root_item(handle) else {
            continue;
        };
        if !machine.type_parameters.is_empty() || machine.bodyless {
            continue;
        }
        let is_user_source = files.as_deref().is_none_or(|sources| {
            sources
                .get(machine.name.source_span().source_id)
                .is_some_and(|file| file.origin == source_admission::SourceOrigin::User)
        });
        if !is_user_source {
            continue;
        }
        if let Some(symbol) = typed_program
            .resolved
            .item_symbol(&typed_program.dense_index, handle)
            && !extra_root_symbols.contains(&symbol.raw())
        {
            extra_root_symbols.push(symbol.raw());
        }
    }

    // Stage 05a: extract authored bodies + declaration forms.
    let source_origin_map = files.as_deref().map(build_source_origin_map);
    let mut extracted = extract_side_table_bodies(
        SideTableLoweringInput {
            syntax: &typed_program.ast,
            dense_index: &typed_program.dense_index,
            resolved: &typed_program.resolved,
            typed: &typed_program.typed,
            prepared: &prepared,
            entry_specialization,
        },
        &SideTableExtractRequest {
            sources: files.as_deref(),
            entry_scope: SideTableEntryScope::PrimaryFile,
            extra_root_symbols: &extra_root_symbols,
            collect_mathematics: true,
            allow_external_chi_boundaries: true,
            ..Default::default()
        },
    )
    .map_err(lowering_diagnostics)?;

    let declaration_forms = extract_side_table_declaration_forms(
        SideTableLoweringInput {
            syntax: &typed_program.ast,
            dense_index: &typed_program.dense_index,
            resolved: &typed_program.resolved,
            typed: &typed_program.typed,
            prepared: &prepared,
            entry_specialization,
        },
        prepared_typed_trees_to_chi::SideTableTarget::default(),
    )
    .and_then(chi_to_lowered_program::lower_extracted_declaration_forms)
    .map_err(lowering_diagnostics)?;

    // Drop ALL frontend AST and Stages 02–04 side-tables at the translation cliff!
    drop(prepared);
    drop(typed_program);

    // Build live `ReceivingEnvironment` from authored declarations, admit external
    // Chi, and splice into ONE unified `ExtractedSideTableBodies`.
    let (environment, bindings) = build_receiving_environment_from_extracted(&extracted);
    let chi_input = provide_chi(&environment)?;
    let admitted = match chi_input {
        MixedChiInput::Admitted(admitted) => admitted,
        MixedChiInput::Module(module) => admit_external_chi(module.view(), &environment)
            .map_err(|error| vec![admission_error_diagnostic(error)])?,
        MixedChiInput::WireBytes(bytes) => {
            decode_and_admit_chi(&bytes, &ChiDecodeLimits::default(), &environment)
                .map_err(|error| vec![decode_and_admit_error_diagnostic(error)])?
        }
    };

    let spliced = splice_admitted_chi_into_extracted(
        &mut extracted,
        &admitted,
        &environment,
        &bindings,
        bound_stubs,
    )
    .map_err(|error| vec![lower_error_diagnostic(error)])?;

    let origin_table = spliced.origin_table;
    let entry_machine_id = extracted.entry;

    // Stage 05b: shared elaboration, SCC discovery, ranking, and storage convergence
    // over the unified authored + Chi `ExtractedSideTableBodies`.
    let lowered_bodies = chi_to_lowered_program::finish_extracted_side_table_bodies(
        extracted,
        chi_to_lowered_program::SideTableFinishExtractedOptions {
            sources: source_origin_map.as_ref(),
            prelude_ledger: None,
        },
    )
    .map_err(|refusal| attribute_chi_origins(lowering_diagnostics(refusal), &origin_table))?;

    let lowered = pipeline
        .stage05_finish_lowered(
            lowered_bodies,
            chi_to_lowered_program::SideTableFinishRequest {
                sources: source_origin_map.as_ref(),
                prelude_ledger: None,
            },
            stats.prepared.machine_count + spliced.machines.len() as u64,
            std::time::Duration::ZERO,
        )
        .map_err(|diagnostics| attribute_chi_origins(diagnostics, &origin_table))?;

    let mut elaboration = lowered.elaboration;
    if let Some(origin_map) = source_origin_map.as_ref() {
        chi_to_lowered_program::populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((&lowered.extra_roots, origin_map)),
        );
    } else {
        chi_to_lowered_program::populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            None,
        );
    }
    stats.record_lowered_elaboration(&elaboration);

    let compilation = TerminalCompilation::Prepared(PreparedCompilation {
        mathematics: lowered.mathematics,
        forms: declaration_forms,
        ..PreparedCompilation::new(RootPurpose::Execution, elaboration)
    });

    // Stage 06: THE SOLE SOUNDNESS CHECKER (`01_lowered-program-to-checked-program`).
    let (checked, _advisories) = judge_publication(
        compilation,
        PublicationJudgmentRequest {
            proof_session,
            ..PublicationJudgmentRequest::default()
        },
    )
    .map_err(|rejection| attribute_chi_origins(rejection.into_diagnostics(), &origin_table))?;

    // Stage 07: seal portable `PublishedPsi` and attach hosted export entries.
    let mut produced = publish_checked_program(
        checked.program(),
        TerminalPublication::Portable,
        &mut CompileTimings::default(),
    )
    .map_err(|diagnostics| attribute_chi_origins(diagnostics, &origin_table))?;

    const HOSTED_TARGETS: [&str; 6] = [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ];
    for target_name in HOSTED_TARGETS {
        produced = produced.with_exported_machine(target_name, "main", entry_machine_id);
        for (machine_name, machine_id) in spliced.machines.iter() {
            if *machine_id != entry_machine_id {
                produced = produced.with_exported_machine(target_name, machine_name, *machine_id);
            }
        }
    }

    let artifact = produced.into_portable_publication().map_err(|error| {
        vec![Diagnostic::error(format!(
            "failed to seal mixed PublishedPsi publication metadata: {error}"
        ))]
    })?;

    Ok(MixedCompiledProduct {
        psi: Arc::new(artifact),
        entry: entry_machine_id,
        chi_machines: spliced.machines,
        bound_stubs: spliced.bound_stubs,
        stats,
    })
}

fn attribute_chi_origins(
    diagnostics: Vec<Diagnostic>,
    origin_table: &ChiOriginTable,
) -> Vec<Diagnostic> {
    diagnostics
        .into_iter()
        .map(|mut diagnostic| {
            if let Some(entry) = origin_table.resolve_optional_span(diagnostic.source_span)
                && !matches!(entry.origin, ChiOrigin::None)
            {
                let location = entry.format_location();
                diagnostic.message = format!("[{location}] {}", diagnostic.message);
            }
            diagnostic
        })
        .collect()
}

fn lower_error_diagnostic(error: ExternalChiLowerError) -> Diagnostic {
    let message = match error.origin {
        Some(entry) if !matches!(entry.origin, ChiOrigin::None) => {
            format!("[{}] {}", entry.format_location(), error.message)
        }
        Some(_) | None => error.message.into_string(),
    };
    Diagnostic::error(message)
}

fn admission_error_diagnostic(error: chi_admission::ChiAdmissionError) -> Diagnostic {
    let message = format!(
        "external Chi admission refused ({:?}, subject={})",
        error.rule, error.subject_index
    );
    let formatted = match error.origin {
        ChiOrigin::GeneratorLocation {
            guest_pc, op_index, ..
        } => format!("[guest_pc=0x{guest_pc:x} op#{op_index}] {message}"),
        ChiOrigin::SourceSpan {
            file_id,
            start_byte,
            byte_len,
        } => format!("[source_file#{file_id}@{start_byte}+{byte_len}] {message}"),
        ChiOrigin::None => message,
    };
    Diagnostic::error(formatted)
}

fn decode_and_admit_error_diagnostic(error: ChiDecodeAndAdmitError) -> Diagnostic {
    match error {
        ChiDecodeAndAdmitError::Wire(wire_err) => {
            Diagnostic::error(format!("CHI wire decode failed: {wire_err}"))
        }
        ChiDecodeAndAdmitError::Admission(adm_err) => admission_error_diagnostic(adm_err),
    }
}
