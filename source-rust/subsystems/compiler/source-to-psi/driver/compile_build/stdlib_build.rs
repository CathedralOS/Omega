//! Explicit Format 332 Build `.psi` encoding and zero-copy `mmap` decoding for
//! bundled `omega::` stdlib packages (`stdlib/build/<pkg>.psi`).
//!
//! No source bytes are duplicated inside the companion: every `SourceFile` is
//! reconstructed directly from the live `CapturedLocalSource` trees after
//! whole-file BLAKE3, `compiler_binary_identity`, and live `source_digest`
//! verification succeed. Any mismatch fails closed cleanly (`None`).

use super::{ResolvedBuildProviderBacking, SideTableBuildInvocation, SideTableBuildJudgment};
use checked_program_to_psi::ProducedTerminalProgram;
use prepared_source::ConstantRead;
use source_admission::{SourceOrigin, SourceResolutionStratum};
use source_text::{SourceId, SourceSpan, Span};
use std::path::Path;
use std::sync::Arc;
use terminal_codec::{
    BuildTransfer, CanonicalTerminalArtifact, ClosedTerminalModule, InvocationTerminalCode,
    PsiOptimizationExecutionRecord, TerminalProgramProduct,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum StdlibBuildFileKind {
    Package,
    Core,
    BuildLibrary,
    BuildPrelude,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct StdlibBuildSourceEntry {
    pub kind: StdlibBuildFileKind,
    pub relative_path: String,
    pub expected_bytes: u64,
    pub origin: SourceOrigin,
    pub stratum: SourceResolutionStratum,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct StdlibBuildConstantRead {
    pub name: Box<str>,
    pub declaration: Option<(SourceId, Span, symbols::SymbolKind)>,
    pub value: Option<numeric_literals::EvaluatedConstant>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct StdlibBuildDependencyCall {
    pub machine: semantic_vocabulary::MachineId,
    pub site: semantic_vocabulary::InvocationSite,
    pub path: Box<str>,
    pub span: SourceSpan,
    pub origin: Option<(semantic_vocabulary::PackageKeyIdentity, Box<str>)>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct StdlibBuildCompanion {
    pub entry_name: Box<str>,
    pub entry_span: SourceSpan,
    pub invocation_local: Vec<terminal_psi::TerminalIdentityIndex>,
    pub source_files: Vec<StdlibBuildSourceEntry>,
    pub checkpoint_file_count: u32,
    pub build_scope_source_ids: Vec<SourceId>,
    pub product_roots: Vec<String>,
    pub bindings_calls: Vec<checked_program_to_psi::TerminalBuildBindingCall>,
    pub bindings_declarations:
        Vec<Arc<source_declarations::declaration_selection::ProductDeclarationRequest>>,
    pub bindings_queries: Vec<checked_program_to_psi::TerminalBuildQueryCall>,
    pub bindings_native_formations:
        Vec<source_declarations::declaration_selection::NativeBindingFormation>,
    pub build_requests: Vec<checked_program_to_psi::TerminalBuildRequestCall>,
    pub build_filesystem: Vec<checked_program_to_psi::TerminalBuildFilesystemCall>,
    pub provenance: psi_publication_records::TerminalMachineProvenance,
    pub build_record_names: Vec<(semantic_vocabulary::StructuralTypeId, Box<str>)>,
    pub call_site_spans: Vec<(semantic_vocabulary::MachineId, u8, u64, SourceSpan)>,
    pub dependency_calls: Vec<StdlibBuildDependencyCall>,
    pub evaluated_constants: Vec<StdlibBuildConstantRead>,
    pub folded_under_providers: bool,
    pub rejoinable_constants: Vec<(SourceId, Span, u64)>,
    pub resolved_provider_backings: Vec<ResolvedBuildProviderBacking>,
}

/// Inputs for emitting one explicit shipped Format 332 stdlib Build `.psi`.
pub struct StdlibBuildEmissionInputs<'a> {
    pub judgment: &'a SideTableBuildJudgment,
    pub ledger: terminal_codec::proof_ledger::ProofLedger,
    pub source_digest: [u8; 32],
    pub package_root: &'a Path,
    pub core_root: &'a Path,
    pub build_library_root: &'a Path,
    pub checkpoint_file_count: usize,
    pub build_scope_source_ids: &'a [SourceId],
    pub product_roots: &'a [String],
}

/// Reconstructed checked Build judgment plus live source layout decoded from a
/// verified shipped stdlib Build `.psi` artifact.
pub struct DecodedStdlibBuild {
    pub judgment: SideTableBuildJudgment,
    pub entry_span: SourceSpan,
    pub build_scope_source_ids: Vec<SourceId>,
}

fn normalize_relative_path(relative: &Path) -> Result<String, String> {
    let mut parts = Vec::new();
    for component in relative.components() {
        let std::path::Component::Normal(part) = component else {
            return Err(format!(
                "stdlib Build source path contains noncanonical component: {}",
                relative.display()
            ));
        };
        let text = part.to_str().ok_or_else(|| {
            format!(
                "stdlib Build source path is not valid UTF-8: {}",
                relative.display()
            )
        })?;
        parts.push(text);
    }
    Ok(parts.join("/"))
}

fn classify_source_file(
    file: &source_admission::SourceFile,
    package_root: &Path,
    core_root: &Path,
    build_library_root: &Path,
) -> Result<StdlibBuildSourceEntry, String> {
    let expected_bytes = u64::try_from(file.source.len())
        .map_err(|_| "stdlib Build source length overflowed u64".to_owned())?;
    let prelude_path = Path::new(source_admission::source_identity::BUILD_PRELUDE_ROOT);
    let (kind, relative_path) = if file.path.as_ref() == prelude_path {
        (StdlibBuildFileKind::BuildPrelude, String::new())
    } else if let Ok(relative) = file.path.strip_prefix(prelude_path) {
        (
            StdlibBuildFileKind::BuildPrelude,
            normalize_relative_path(relative)?,
        )
    } else if let Ok(relative) = file.path.strip_prefix(package_root) {
        (
            StdlibBuildFileKind::Package,
            normalize_relative_path(relative)?,
        )
    } else if let Ok(relative) = file.path.strip_prefix(core_root) {
        (
            StdlibBuildFileKind::Core,
            normalize_relative_path(relative)?,
        )
    } else if let Ok(relative) = file.path.strip_prefix(build_library_root) {
        (
            StdlibBuildFileKind::BuildLibrary,
            normalize_relative_path(relative)?,
        )
    } else {
        return Err(format!(
            "stdlib Build source {} escapes package, core, and build library roots",
            file.path.display()
        ));
    };
    Ok(StdlibBuildSourceEntry {
        kind,
        relative_path,
        expected_bytes,
        origin: file.origin,
        stratum: file.resolution_stratum,
    })
}

fn collect_call_site_spans(
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Vec<(semantic_vocabulary::MachineId, u8, u64, SourceSpan)> {
    let mut rows = Vec::new();
    for machine in &elaboration.module.machines {
        let Some(machine_sources) = elaboration.sources.get(machine.id) else {
            continue;
        };
        for (operation_id, origin) in machine_sources.operations.iter() {
            if let Some(span) = origin.span() {
                rows.push((machine.id, 0u8, operation_id.get(), span));
            }
        }
        for (edge_id, origin) in machine_sources.edges.iter() {
            if let Some(span) = origin.span() {
                rows.push((machine.id, 1u8, edge_id.get(), span));
            }
        }
    }
    rows.sort_unstable_by_key(|&(machine, kind, site, _)| (machine, kind, site));
    rows
}

fn collect_build_transfers_for_module(
    module: &terminal_psi::TerminalModule,
    build_requests: &[checked_program_to_psi::TerminalBuildRequestCall],
    bindings_calls: &[checked_program_to_psi::TerminalBuildBindingCall],
) -> Vec<BuildTransfer> {
    let mut transfers: Vec<BuildTransfer> = build_requests
        .iter()
        .filter(|call| {
            call.action == checked_program_to_psi::TerminalBuildRequestOperation::PrepareDependency
        })
        .map(|call| BuildTransfer::Wait(call.site))
        .chain(
            bindings_calls
                .iter()
                .filter(|call| {
                    call.action
                        == checked_program_to_psi::TerminalBuildBindingOperation::AwaitProvider
                })
                .map(|call| BuildTransfer::Wait(call.site)),
        )
        .collect();
    if transfers.is_empty()
        && let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry
        && module
            .machine(entry)
            .is_some_and(|body| body.published_may_suspend)
    {
        transfers.extend(
            build_requests
                .iter()
                .map(|call| BuildTransfer::Request(call.site)),
        );
    }
    transfers.sort_unstable_by_key(|transfer| {
        let site = transfer.site();
        (site.machine, site.operation, site.boundary)
    });
    transfers
}

/// Encodes a fully checked stdlib Build invocation as an explicit Format 332
/// `PSIART\0\0` + Section 6 `PSIALN\0\0` rev 3 `.psi` byte stream.
pub fn encode_stdlib_build_psi(inputs: StdlibBuildEmissionInputs<'_>) -> Result<Vec<u8>, String> {
    let StdlibBuildEmissionInputs {
        judgment,
        mut ledger,
        source_digest,
        package_root,
        core_root,
        build_library_root,
        checkpoint_file_count,
        build_scope_source_ids,
        product_roots,
    } = inputs;
    if source_digest == [0; 32] {
        return Err("stdlib Build emission requires a non-zero live source digest".to_owned());
    }
    let invocation = &judgment.invocation;
    if let Err(reason) = invocation.build_receiver_validation {
        return Err(format!("refusing to emit invalid Build entry: {reason}"));
    }
    let sources = invocation
        .accepted
        .source_map()
        .ok_or_else(|| "Build judgment lost its SourceMap".to_owned())?;
    let mut selected: Vec<&source_admission::SourceFile> = sources.selected_files().collect();
    selected.sort_unstable_by_key(|file| file.source_id.0);
    let mut source_files = Vec::with_capacity(selected.len());
    for (expected_index, file) in selected.iter().enumerate() {
        if file.source_id.0 != expected_index {
            return Err(format!(
                "stdlib Build SourceMap is not dense at index {expected_index} (found {})",
                file.source_id.0
            ));
        }
        if file.package_identity.is_some() {
            return Err(format!(
                "stdlib Build source {} unexpectedly carries a package identity",
                file.path.display()
            ));
        }
        if file.dependency_scope != source_provenance::DependencyScope::Build {
            return Err(format!(
                "stdlib Build source {} has non-Build scope",
                file.path.display()
            ));
        }
        source_files.push(classify_source_file(
            file,
            package_root,
            core_root,
            build_library_root,
        )?);
    }
    let checkpoint_file_count = u32::try_from(checkpoint_file_count)
        .map_err(|_| "checkpoint file count overflowed u32".to_owned())?;
    if (checkpoint_file_count as usize) > source_files.len() {
        return Err("checkpoint file count exceeds total stdlib Build source files".to_owned());
    }

    let view = invocation.produced.view();
    let module = view.module();
    let invocation_local = module.identities.invocation_local_entries().to_vec();
    let bindings_calls = invocation
        .produced
        .build_bindings()
        .calls_for(view)
        .ok_or_else(|| "Build bindings lost custody".to_owned())?
        .to_vec();
    let bindings_declarations = invocation
        .produced
        .build_bindings()
        .declarations_for(view)
        .ok_or_else(|| "Build declarations lost custody".to_owned())?
        .to_vec();
    let bindings_queries = invocation
        .produced
        .build_bindings()
        .queries_for(view)
        .ok_or_else(|| "Build queries lost custody".to_owned())?
        .to_vec();
    let bindings_native_formations = invocation
        .produced
        .build_bindings()
        .native_formations_for(view)
        .ok_or_else(|| "Build native formations lost custody".to_owned())?
        .to_vec();
    let build_requests = invocation
        .produced
        .build_requests()
        .calls_for(view)
        .ok_or_else(|| "Build requests lost custody".to_owned())?
        .to_vec();
    let build_filesystem = invocation
        .produced
        .build_filesystem()
        .calls_for(view)
        .ok_or_else(|| "Build filesystem calls lost custody".to_owned())?
        .to_vec();

    let mut evaluated_constants = Vec::with_capacity(invocation.evaluated_constants.len());
    for constant in &invocation.evaluated_constants {
        let declaration = match &constant.declaration {
            None => None,
            Some(retained) => {
                let source_id = sources
                    .rejoined_source_id(retained.source())
                    .ok_or_else(|| "evaluated constant lost its SourceMap file".to_owned())?;
                Some((source_id, retained.span(), retained.kind()))
            }
        };
        evaluated_constants.push(StdlibBuildConstantRead {
            name: constant.name.clone(),
            declaration,
            value: constant.value.clone(),
        });
    }
    let mut rejoinable_constants = Vec::with_capacity(invocation.rejoinable_constants.len());
    for (file, span, slot) in &invocation.rejoinable_constants {
        let source_id = sources
            .rejoined_source_id(file)
            .ok_or_else(|| "rejoinable constant lost its SourceMap file".to_owned())?;
        rejoinable_constants.push((source_id, *span, *slot));
    }

    let companion = StdlibBuildCompanion {
        entry_name: Box::from(invocation.entry_name.as_ref()),
        entry_span: invocation.entry_span,
        invocation_local,
        source_files,
        checkpoint_file_count,
        build_scope_source_ids: build_scope_source_ids.to_vec(),
        product_roots: product_roots.to_vec(),
        bindings_calls,
        bindings_declarations,
        bindings_queries,
        bindings_native_formations,
        build_requests,
        build_filesystem,
        provenance: invocation.produced.provenance().clone(),
        build_record_names: invocation.accepted.build_record_names().to_vec(),
        call_site_spans: collect_call_site_spans(invocation.accepted.closure().elaboration()),
        dependency_calls: invocation
            .accepted
            .raw_dependency_calls()
            .iter()
            .map(|row| StdlibBuildDependencyCall {
                machine: row.machine,
                site: row.site,
                path: row.path.clone(),
                span: row.span,
                origin: row
                    .origin
                    .as_ref()
                    .map(|origin| (origin.package, Box::from(origin.alias.as_ref()))),
            })
            .collect(),
        evaluated_constants,
        folded_under_providers: invocation.folded_under_providers,
        rejoinable_constants,
        resolved_provider_backings: invocation.resolved_provider_backings.clone(),
    };
    let companion_bytes = record_storage::encode(&companion, Default::default())
        .map_err(|error| format!("cannot encode stdlib Build companion: {error}"))?;
    if companion_bytes.is_empty() {
        return Err("stdlib Build companion encoded empty".to_owned());
    }

    let mut portable_module = module.clone();
    portable_module.identities = module.identities.strip_invocation_scope();
    let closed = ClosedTerminalModule::for_publication(portable_module)
        .map_err(|error| format!("cannot close portable stdlib Build module: {error}"))?;
    let optimization = PsiOptimizationExecutionRecord::new(
        Default::default(),
        closed.identity(),
        closed.identity(),
    )
    .map_err(|error| format!("cannot create identity optimization record: {error}"))?;
    let artifact = CanonicalTerminalArtifact::from_closed_parts(closed, optimization, None)
        .map_err(|error| format!("cannot wrap stdlib Build artifact: {error}"))?;
    ledger.index.source_digest = source_digest;
    ledger.clear_evidence();
    ledger.build_companion = Some(companion_bytes);
    let sealed = artifact.with_proof_ledger(ledger);
    Ok(sealed.to_bytes())
}

/// Decodes a verified shipped Format 332 stdlib Build `.psi` directly from a
/// memory-mapped byte slice and binds its reconstructed `SourceMap` to the
/// caller's live captured source trees. Fails closed (`None`) on any mismatch.
pub fn decode_stdlib_build_psi<F>(
    mapped_bytes: &[u8],
    expected_compiler: [u8; 32],
    expected_source_digest: [u8; 32],
    reconstruct_sources: F,
) -> Option<DecodedStdlibBuild>
where
    F: FnOnce(
        &[StdlibBuildSourceEntry],
        u32,
        &[String],
        SourceSpan,
    ) -> Option<Arc<crate::source_inputs::SourceMap>>,
{
    let (mut module, types, ledger) = CanonicalTerminalArtifact::decode_verified_stdlib_build(
        mapped_bytes,
        expected_compiler,
        expected_source_digest,
    )?;
    let companion_bytes = ledger.build_companion.as_deref()?;
    let companion: StdlibBuildCompanion =
        record_storage::decode(companion_bytes, Default::default()).ok()?;
    let StdlibBuildCompanion {
        entry_name,
        entry_span,
        invocation_local,
        source_files,
        checkpoint_file_count,
        build_scope_source_ids,
        product_roots,
        bindings_calls,
        bindings_declarations,
        bindings_queries,
        bindings_native_formations,
        build_requests,
        build_filesystem,
        provenance,
        build_record_names,
        call_site_spans,
        dependency_calls,
        evaluated_constants,
        folded_under_providers,
        rejoinable_constants,
        resolved_provider_backings,
    } = companion;

    let sources = reconstruct_sources(
        &source_files,
        checkpoint_file_count,
        &product_roots,
        entry_span,
    )?;

    module.identities = module
        .identities
        .with_fresh_invocation_scope(invocation_local)
        .ok()?;
    let mut closed = ClosedTerminalModule::from_verified_stdlib_build(module, types);
    let transfers =
        collect_build_transfers_for_module(closed.module(), &build_requests, &bindings_calls);
    if !transfers.is_empty() {
        closed.review_build_waits(&transfers).ok()?;
    }
    let module_arc = closed.module_arc();
    let invocation_code = InvocationTerminalCode::from_closed_module(closed).ok()?;
    let produced = ProducedTerminalProgram::from_verified_stdlib_build(
        TerminalProgramProduct::Invocation(invocation_code),
        bindings_calls,
        bindings_declarations,
        bindings_queries,
        bindings_native_formations,
        build_requests,
        build_filesystem,
        provenance,
    );
    let dependency_calls = dependency_calls
        .into_iter()
        .map(
            |row| lowered_source_publication::SourceDependencyCallSummary {
                machine: row.machine,
                site: row.site,
                path: row.path,
                span: row.span,
                origin: row.origin.map(|(package, alias)| {
                    semantic_vocabulary::dependency_reach::DependencyCallOrigin {
                        package,
                        alias: Arc::from(alias.as_ref()),
                    }
                }),
            },
        )
        .collect();
    let published_summary =
        checked_program_to_psi::AcceptedTerminalSummary::from_verified_stdlib_build(
            module_arc,
            build_record_names,
            call_site_spans,
            dependency_calls,
        );
    let accepted = Arc::new(
        crate::publication::AcceptedTerminalSummary::from_verified_stdlib_build(
            published_summary,
            Arc::clone(&sources),
        ),
    );

    let mut rebuilt_evaluated_constants = Vec::with_capacity(evaluated_constants.len());
    for constant in evaluated_constants {
        let declaration = match constant.declaration {
            None => None,
            Some((source_id, span, kind)) => {
                let file = sources.get(source_id)?.clone();
                Some(
                    source_admission::RetainedDeclaration::from_retained_parts(file, span, kind)
                        .ok()?,
                )
            }
        };
        rebuilt_evaluated_constants.push(ConstantRead {
            name: constant.name,
            declaration,
            value: constant.value,
        });
    }
    let mut rebuilt_rejoinable_constants = Vec::with_capacity(rejoinable_constants.len());
    for (source_id, span, slot) in rejoinable_constants {
        let file = sources.get(source_id)?.clone();
        rebuilt_rejoinable_constants.push((file, span, slot));
    }

    let receiver_symbol = symbol_resolved_trees::side_table::SymbolId::new(1)?;
    let judgment = SideTableBuildJudgment {
        invocation: SideTableBuildInvocation {
            accepted,
            produced,
            entry_name: Arc::from(entry_name.as_ref()),
            entry_span,
            build_receiver_validation: Ok(receiver_symbol),
            rejoinable_constants: rebuilt_rejoinable_constants,
            evaluated_constants: rebuilt_evaluated_constants,
            folded_under_providers,
            resolved_provider_backings,
        },
        declaration_usage: crate::DeclarationUsageAdvisories::default(),
        stats: crate::driver::frontend_stats::FrontendStageStats::default(),
    };
    Some(DecodedStdlibBuild {
        judgment,
        entry_span,
        build_scope_source_ids,
    })
}
