// Live `{omega}/compiler/compiler.omg` `CompilerInvocation` host implementation
// wired to Omega's real offline `chi-admission` / `chi-wire` / `chi-to-psi` /
// `psi-to-code` compilation pipeline.
//
// Security boundary:
// - Every `CHI\0` wire payload or in-memory `ChiModuleData` is untrusted and
//   MUST pass `chi-admission` + Stage 00 lowering + Stage 06 sole soundness
//   checking before any `PublishedPsi` or native image is produced.
// - Grants zero ambient host filesystem, network, process, or provider authority.
// - Contained untrusted saved `.psi` execution leaves `CompilerInvocation` unprovided.

#![deny(clippy::wildcard_enum_match_arm)]

use compiler::chi_to_psi::admission::{ReceivingEnvironment, admit_external_chi};
use compiler::chi_to_psi::chi::{
    ChiBuilder, ChiModule, ChiOrigin, ChiOverflowPolicy, ChiScalarType, ChiSecrecy, ChiStrId,
    ChiType, MachineSpec,
};
use compiler::chi_to_psi::wire::{ChiDecodeAndAdmitError, ChiDecodeLimits, decode_and_admit_chi};
use compiler::chi_to_psi::{ChiCompileDiagnostic, ChiCompiledProgram, compile_admitted_chi};
use compiler::{
    Artifact, CompileOptions, CompileRequest, NativeTarget, Program, TargetProviderInstallation,
    authorize_chi_program,
};
use component_description::inventory::{DerivedInventory, derive_component_inventory_for_artifact};
use component_description::records::{
    ComponentDescription, DescriptionFrontier, ExportSurface, InstallationObligation,
    ObligationKind,
};
use component_description::{COMPONENT_DESCRIPTION_SCHEMA, encode_component_description_checked};
use semantic_vocabulary::MachineId;
use std::cell::RefCell;
use target::{
    ForeignSharedLibraryExportRequest, ForeignSharedLibraryExportTarget,
    ForeignSharedLibraryRequest, NativeApplicationMetadata, TargetProfile,
};
use terminal_runtime::{
    CompilerChiInput, CompilerChiOrigin, CompilerDiagnosticRecord, CompilerDiagnosticSeverity,
    CompilerInMemoryChiExpr, CompilerInMemoryChiModule, CompilerInMemoryChiOverflowPolicy,
    CompilerInMemoryChiScalarType, CompilerInMemoryChiSecrecy, CompilerInMemoryChiStmt,
    CompilerInMemoryChiType, CompilerInvocationHost, CompilerInvocationOutcome,
    CompilerProviderOutcome, CompilerStatusCode, CompilerTargetArchitecture,
    CompilerTargetEnvironment, CompilerTargetOperatingSystem, native_provider_realization_identity,
};

#[derive(Default)]
pub struct ToolchainCompilerInvocationHost {
    sessions: RefCell<Vec<TargetProfile>>,
}

impl ToolchainCompilerInvocationHost {
    pub fn new() -> Self {
        Self::default()
    }

    fn resolve_target_profile(target: CompilerTargetEnvironment) -> Option<TargetProfile> {
        match (target.architecture, target.operating_system) {
            (CompilerTargetArchitecture::X86_64, CompilerTargetOperatingSystem::Linux) => {
                Some(TargetProfile::LinuxX64)
            }
            (CompilerTargetArchitecture::Arm64, CompilerTargetOperatingSystem::Linux) => {
                Some(TargetProfile::LinuxArm64)
            }
            (CompilerTargetArchitecture::Arm64, CompilerTargetOperatingSystem::MacOs) => {
                Some(TargetProfile::MacosArm64)
            }
            (CompilerTargetArchitecture::X86_64, CompilerTargetOperatingSystem::MacOs) => {
                Some(TargetProfile::MacosX64)
            }
            (CompilerTargetArchitecture::X86_64, CompilerTargetOperatingSystem::Windows) => {
                Some(TargetProfile::WindowsX64)
            }
            (CompilerTargetArchitecture::Arm64, CompilerTargetOperatingSystem::Windows) => {
                Some(TargetProfile::WindowsArm64)
            }
            (CompilerTargetArchitecture::Wasm32, CompilerTargetOperatingSystem::Wasi) => {
                Some(TargetProfile::Wasm32Wasi)
            }
            (CompilerTargetArchitecture::Wasm32, CompilerTargetOperatingSystem::Freestanding) => {
                Some(TargetProfile::Wasm32Freestanding)
            }
            (CompilerTargetArchitecture::Wasm64, CompilerTargetOperatingSystem::Wasi) => {
                Some(TargetProfile::Wasm64Wasi)
            }
            (CompilerTargetArchitecture::Wasm64, CompilerTargetOperatingSystem::Freestanding) => {
                Some(TargetProfile::Wasm64Freestanding)
            }
            (
                CompilerTargetArchitecture::X86_64 | CompilerTargetArchitecture::Arm64,
                CompilerTargetOperatingSystem::Wasi | CompilerTargetOperatingSystem::Freestanding,
            )
            | (
                CompilerTargetArchitecture::Wasm32 | CompilerTargetArchitecture::Wasm64,
                CompilerTargetOperatingSystem::Linux
                | CompilerTargetOperatingSystem::MacOs
                | CompilerTargetOperatingSystem::Windows,
            ) => None,
        }
    }

    fn lookup_session(
        &self,
        session_token: u64,
        expected_target: CompilerTargetEnvironment,
    ) -> Option<TargetProfile> {
        let index = usize::try_from(session_token.checked_sub(1)?).ok()?;
        let sessions = self.sessions.borrow();
        let stored = *sessions.get(index)?;
        let expected = Self::resolve_target_profile(expected_target)?;
        (stored == expected).then_some(stored)
    }
}

fn map_chi_origin(origin: ChiOrigin) -> CompilerChiOrigin {
    match origin {
        ChiOrigin::None => CompilerChiOrigin::None,
        ChiOrigin::SourceSpan {
            file_id,
            start_byte,
            byte_len,
        } => CompilerChiOrigin::SourceSpan {
            file_id,
            start_byte,
            byte_len,
        },
        ChiOrigin::GeneratorLocation {
            guest_pc,
            op_index,
            tag,
        } => CompilerChiOrigin::GeneratorLocation {
            guest_pc,
            operation_index: op_index,
            tag_index: tag.raw(),
        },
    }
}

fn map_guest_origin(origin: CompilerChiOrigin) -> ChiOrigin {
    match origin {
        CompilerChiOrigin::None => ChiOrigin::None,
        CompilerChiOrigin::SourceSpan {
            file_id,
            start_byte,
            byte_len,
        } => ChiOrigin::SourceSpan {
            file_id,
            start_byte,
            byte_len,
        },
        CompilerChiOrigin::GeneratorLocation {
            guest_pc,
            operation_index,
            tag_index,
        } => ChiOrigin::GeneratorLocation {
            guest_pc,
            op_index: operation_index,
            tag: ChiStrId(tag_index),
        },
    }
}

fn map_scalar_type(scalar: CompilerInMemoryChiScalarType) -> ChiScalarType {
    match scalar {
        CompilerInMemoryChiScalarType::Bool8 => ChiScalarType::Bool8,
        CompilerInMemoryChiScalarType::U8 => ChiScalarType::U8,
        CompilerInMemoryChiScalarType::U16 => ChiScalarType::U16,
        CompilerInMemoryChiScalarType::U32 => ChiScalarType::U32,
        CompilerInMemoryChiScalarType::U64 => ChiScalarType::U64,
        CompilerInMemoryChiScalarType::U128 => ChiScalarType::U128,
        CompilerInMemoryChiScalarType::I8 => ChiScalarType::I8,
        CompilerInMemoryChiScalarType::I16 => ChiScalarType::I16,
        CompilerInMemoryChiScalarType::I32 => ChiScalarType::I32,
        CompilerInMemoryChiScalarType::I64 => ChiScalarType::I64,
        CompilerInMemoryChiScalarType::I128 => ChiScalarType::I128,
        CompilerInMemoryChiScalarType::F32 => ChiScalarType::F32,
        CompilerInMemoryChiScalarType::F64 => ChiScalarType::F64,
        CompilerInMemoryChiScalarType::Usize => ChiScalarType::Usize,
        CompilerInMemoryChiScalarType::Isize => ChiScalarType::Isize,
        CompilerInMemoryChiScalarType::F16 => ChiScalarType::F16,
    }
}

fn map_secrecy(secrecy: CompilerInMemoryChiSecrecy) -> ChiSecrecy {
    match secrecy {
        CompilerInMemoryChiSecrecy::Public => ChiSecrecy::Public,
        CompilerInMemoryChiSecrecy::Secret => ChiSecrecy::Secret,
    }
}

fn map_overflow_policy(policy: CompilerInMemoryChiOverflowPolicy) -> ChiOverflowPolicy {
    match policy {
        CompilerInMemoryChiOverflowPolicy::Exact => ChiOverflowPolicy::Exact,
        CompilerInMemoryChiOverflowPolicy::Wrapping => ChiOverflowPolicy::Wrapping,
        CompilerInMemoryChiOverflowPolicy::Saturating => ChiOverflowPolicy::Saturating,
    }
}

fn diagnostic_from_decode_error(error: ChiDecodeAndAdmitError) -> CompilerDiagnosticRecord {
    match error {
        ChiDecodeAndAdmitError::Wire(wire_err) => CompilerDiagnosticRecord {
            severity: CompilerDiagnosticSeverity::Error,
            code: 1001,
            origin: CompilerChiOrigin::None,
            byte_offset: wire_err.offset as u64,
            message: format!("CHI wire decode failed: {wire_err}").into_boxed_str(),
        },
        ChiDecodeAndAdmitError::Admission(adm_err) => CompilerDiagnosticRecord {
            severity: CompilerDiagnosticSeverity::Error,
            code: 1002,
            origin: map_chi_origin(adm_err.origin),
            byte_offset: 0,
            message: adm_err.to_string().into_boxed_str(),
        },
    }
}

fn diagnostic_from_compile_diagnostic(
    diagnostic: &ChiCompileDiagnostic,
) -> CompilerDiagnosticRecord {
    CompilerDiagnosticRecord {
        severity: CompilerDiagnosticSeverity::Error,
        code: 2001,
        origin: diagnostic
            .origin
            .map_or(CompilerChiOrigin::None, map_chi_origin),
        byte_offset: 0,
        message: diagnostic.formatted.clone().into_boxed_str(),
    }
}

fn refused_outcome(
    status: CompilerStatusCode,
    diagnostics: Vec<CompilerDiagnosticRecord>,
) -> CompilerInvocationOutcome {
    CompilerInvocationOutcome {
        status,
        output_bytes: Box::new([]),
        artifact_digest: [0u8; 32],
        diagnostics: diagnostics.into_boxed_slice(),
    }
}

fn single_error_outcome(
    status: CompilerStatusCode,
    code: u32,
    message: String,
) -> CompilerInvocationOutcome {
    refused_outcome(
        status,
        vec![CompilerDiagnosticRecord {
            severity: CompilerDiagnosticSeverity::Error,
            code,
            origin: CompilerChiOrigin::None,
            byte_offset: 0,
            message: message.into_boxed_str(),
        }],
    )
}

fn build_chi_module_from_in_memory(
    module: &CompilerInMemoryChiModule,
) -> Result<ChiModule, CompilerDiagnosticRecord> {
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);

    let mut string_texts: Vec<&str> = Vec::with_capacity(module.string_spans.len());
    for &(start, count) in module.string_spans.iter() {
        let start_usize = usize::try_from(start).map_err(|_| CompilerDiagnosticRecord {
            severity: CompilerDiagnosticSeverity::Error,
            code: 1003,
            origin: CompilerChiOrigin::None,
            byte_offset: 0,
            message: "in-memory Chi string span start overflow".into(),
        })?;
        let count_usize = usize::try_from(count).map_err(|_| CompilerDiagnosticRecord {
            severity: CompilerDiagnosticSeverity::Error,
            code: 1003,
            origin: CompilerChiOrigin::None,
            byte_offset: 0,
            message: "in-memory Chi string span count overflow".into(),
        })?;
        let end_usize =
            start_usize
                .checked_add(count_usize)
                .ok_or_else(|| CompilerDiagnosticRecord {
                    severity: CompilerDiagnosticSeverity::Error,
                    code: 1003,
                    origin: CompilerChiOrigin::None,
                    byte_offset: 0,
                    message: "in-memory Chi string span end overflow".into(),
                })?;
        let slice = module
            .string_bytes
            .get(start_usize..end_usize)
            .ok_or_else(|| CompilerDiagnosticRecord {
                severity: CompilerDiagnosticSeverity::Error,
                code: 1003,
                origin: CompilerChiOrigin::None,
                byte_offset: 0,
                message: "in-memory Chi string span out of bounds".into(),
            })?;
        let text = std::str::from_utf8(slice).map_err(|_| CompilerDiagnosticRecord {
            severity: CompilerDiagnosticSeverity::Error,
            code: 1003,
            origin: CompilerChiOrigin::None,
            byte_offset: 0,
            message: "in-memory Chi string is not valid UTF-8".into(),
        })?;
        let _ = builder.intern(text);
        string_texts.push(text);
    }

    let mut type_ids = Vec::with_capacity(module.types.len());
    for &ty in module.types.iter() {
        let lowered = match ty {
            CompilerInMemoryChiType::Unit => ChiType::Unit,
            CompilerInMemoryChiType::Scalar {
                scalar,
                secrecy,
                policy,
            } => ChiType::Scalar {
                scalar: map_scalar_type(scalar),
                secrecy: map_secrecy(secrecy),
                policy: map_overflow_policy(policy),
            },
            CompilerInMemoryChiType::FixedArray {
                element_type,
                length,
            } => {
                let elem = element_type
                    .checked_sub(1)
                    .and_then(|idx| type_ids.get(idx as usize).copied())
                    .ok_or_else(|| CompilerDiagnosticRecord {
                        severity: CompilerDiagnosticSeverity::Error,
                        code: 1004,
                        origin: CompilerChiOrigin::None,
                        byte_offset: 0,
                        message: "in-memory Chi FixedArray references invalid element type".into(),
                    })?;
                ChiType::FixedArray {
                    element: elem,
                    length,
                }
            }
            CompilerInMemoryChiType::SharedSlice { element_type } => {
                let elem = element_type
                    .checked_sub(1)
                    .and_then(|idx| type_ids.get(idx as usize).copied())
                    .ok_or_else(|| CompilerDiagnosticRecord {
                        severity: CompilerDiagnosticSeverity::Error,
                        code: 1004,
                        origin: CompilerChiOrigin::None,
                        byte_offset: 0,
                        message: "in-memory Chi SharedSlice references invalid element type".into(),
                    })?;
                ChiType::SharedSlice { element: elem }
            }
            CompilerInMemoryChiType::MutableSlice { element_type } => {
                let elem = element_type
                    .checked_sub(1)
                    .and_then(|idx| type_ids.get(idx as usize).copied())
                    .ok_or_else(|| CompilerDiagnosticRecord {
                        severity: CompilerDiagnosticSeverity::Error,
                        code: 1004,
                        origin: CompilerChiOrigin::None,
                        byte_offset: 0,
                        message: "in-memory Chi MutableSlice references invalid element type"
                            .into(),
                    })?;
                ChiType::MutableSlice { element: elem }
            }
            CompilerInMemoryChiType::SharedRef { target_type } => {
                let target = target_type
                    .checked_sub(1)
                    .and_then(|idx| type_ids.get(idx as usize).copied())
                    .ok_or_else(|| CompilerDiagnosticRecord {
                        severity: CompilerDiagnosticSeverity::Error,
                        code: 1004,
                        origin: CompilerChiOrigin::None,
                        byte_offset: 0,
                        message: "in-memory Chi SharedRef references invalid target type".into(),
                    })?;
                ChiType::SharedRef { target }
            }
            CompilerInMemoryChiType::MutableRef { target_type } => {
                let target = target_type
                    .checked_sub(1)
                    .and_then(|idx| type_ids.get(idx as usize).copied())
                    .ok_or_else(|| CompilerDiagnosticRecord {
                        severity: CompilerDiagnosticSeverity::Error,
                        code: 1004,
                        origin: CompilerChiOrigin::None,
                        byte_offset: 0,
                        message: "in-memory Chi MutableRef references invalid target type".into(),
                    })?;
                ChiType::MutableRef { target }
            }
            CompilerInMemoryChiType::LocalNominal { decl_index } => {
                ChiType::LocalNominal { decl_index }
            }
            CompilerInMemoryChiType::ImportedNominal { import_index } => {
                ChiType::ImportedNominal { import_index }
            }
            CompilerInMemoryChiType::PackedVector {
                element,
                lanes,
                secrecy,
            } => ChiType::PackedVector {
                element: map_scalar_type(element),
                lanes,
                secrecy: map_secrecy(secrecy),
            },
        };
        type_ids.push(builder.add_type(lowered));
    }

    let mut expr_ids = Vec::with_capacity(module.exprs.len());
    for node in module.exprs.iter() {
        let origin = map_guest_origin(node.origin);
        let expr_id = match node.expression {
            CompilerInMemoryChiExpr::ConstBool(flag) => builder.expr_const_bool(flag, origin),
            CompilerInMemoryChiExpr::ConstInt {
                value,
                scalar,
                secrecy,
                policy,
            } => builder.expr_const_int(
                value,
                map_scalar_type(scalar),
                map_secrecy(secrecy),
                map_overflow_policy(policy),
                origin,
            ),
            CompilerInMemoryChiExpr::Param(param_index) => builder.expr_param(param_index, origin),
            CompilerInMemoryChiExpr::Local(local_index) => builder.expr_local(local_index, origin),
            CompilerInMemoryChiExpr::Unsupported => {
                return Err(CompilerDiagnosticRecord {
                    severity: CompilerDiagnosticSeverity::Error,
                    code: 1005,
                    origin: node.origin,
                    byte_offset: 0,
                    message: "in-memory Chi expression variant requires wire-encoded ChiArtifact"
                        .into(),
                });
            }
        };
        expr_ids.push(expr_id);
    }

    let mut stmt_ids = Vec::with_capacity(module.stmts.len());
    for node in module.stmts.iter() {
        let origin = map_guest_origin(node.origin);
        let stmt_id = match node.statement {
            CompilerInMemoryChiStmt::Return { value_expr } => {
                let value = if value_expr == 0 {
                    None
                } else {
                    Some(
                        value_expr
                            .checked_sub(1)
                            .and_then(|idx| expr_ids.get(idx as usize).copied())
                            .ok_or_else(|| CompilerDiagnosticRecord {
                                severity: CompilerDiagnosticSeverity::Error,
                                code: 1006,
                                origin: node.origin,
                                byte_offset: 0,
                                message: "in-memory Chi Return references invalid expression"
                                    .into(),
                            })?,
                    )
                };
                builder.stmt_return(value, origin)
            }
            CompilerInMemoryChiStmt::Unsupported => {
                return Err(CompilerDiagnosticRecord {
                    severity: CompilerDiagnosticSeverity::Error,
                    code: 1006,
                    origin: node.origin,
                    byte_offset: 0,
                    message: "in-memory Chi statement variant requires wire-encoded ChiArtifact"
                        .into(),
                });
            }
        };
        stmt_ids.push(stmt_id);
    }

    let mut machine_ids = Vec::with_capacity(module.machines.len());
    for machine in module.machines.iter() {
        if machine.parameters_count > 0
            || machine.requires_count > 0
            || machine.ensures_count > 0
            || machine.reaches_count > 0
            || machine.crashes_count > 0
        {
            return Err(CompilerDiagnosticRecord {
                severity: CompilerDiagnosticSeverity::Error,
                code: 1007,
                origin: machine.origin,
                byte_offset: 0,
                message:
                    "in-memory Chi machine with auxiliary ranges requires wire-encoded ChiArtifact"
                        .into(),
            });
        }
        let name_text = machine
            .name_str
            .checked_sub(1)
            .and_then(|idx| string_texts.get(idx as usize).copied())
            .ok_or_else(|| CompilerDiagnosticRecord {
                severity: CompilerDiagnosticSeverity::Error,
                code: 1007,
                origin: machine.origin,
                byte_offset: 0,
                message: "in-memory Chi machine has invalid name string id".into(),
            })?;
        let return_type = machine
            .return_type
            .checked_sub(1)
            .and_then(|idx| type_ids.get(idx as usize).copied())
            .ok_or_else(|| CompilerDiagnosticRecord {
                severity: CompilerDiagnosticSeverity::Error,
                code: 1007,
                origin: machine.origin,
                byte_offset: 0,
                message: "in-memory Chi machine has invalid return type id".into(),
            })?;
        let body_start = machine.body_stmts_start as usize;
        let body_end = body_start
            .checked_add(machine.body_stmts_count as usize)
            .ok_or_else(|| CompilerDiagnosticRecord {
                severity: CompilerDiagnosticSeverity::Error,
                code: 1007,
                origin: machine.origin,
                byte_offset: 0,
                message: "in-memory Chi machine body_stmts range overflow".into(),
            })?;
        let body_slice =
            stmt_ids
                .get(body_start..body_end)
                .ok_or_else(|| CompilerDiagnosticRecord {
                    severity: CompilerDiagnosticSeverity::Error,
                    code: 1007,
                    origin: machine.origin,
                    byte_offset: 0,
                    message: "in-memory Chi machine body_stmts range out of bounds".into(),
                })?;
        let parent_machine = if machine.parent_machine == 0 {
            None
        } else {
            Some(
                machine
                    .parent_machine
                    .checked_sub(1)
                    .and_then(|idx| machine_ids.get(idx as usize).copied())
                    .ok_or_else(|| CompilerDiagnosticRecord {
                        severity: CompilerDiagnosticSeverity::Error,
                        code: 1007,
                        origin: machine.origin,
                        byte_offset: 0,
                        message: "in-memory Chi machine references invalid parent machine".into(),
                    })?,
            )
        };
        let machine_id = builder.add_machine(MachineSpec {
            name: name_text,
            is_public: machine.is_public,
            parent_machine,
            parameters: &[],
            return_type,
            requires: &[],
            ensures: &[],
            reaches: &[],
            crashes: &[],
            ranking: compiler::chi_to_psi::chi::ChiRanking::None,
            body_stmts: body_slice,
            origin: map_guest_origin(machine.origin),
        });
        machine_ids.push(machine_id);
    }

    if module.entry_machine != 0 {
        let entry_id = module
            .entry_machine
            .checked_sub(1)
            .and_then(|idx| machine_ids.get(idx as usize).copied())
            .ok_or_else(|| CompilerDiagnosticRecord {
                severity: CompilerDiagnosticSeverity::Error,
                code: 1008,
                origin: CompilerChiOrigin::None,
                byte_offset: 0,
                message: "in-memory Chi entry_machine handle is out of bounds".into(),
            })?;
        builder.set_entry_machine(entry_id);
    }

    Ok(storage)
}

fn admit_chi_input(
    input: CompilerChiInput<'_>,
    environment: &ReceivingEnvironment,
) -> Result<compiler::chi_to_psi::chi::AdmittedChi, CompilerInvocationOutcome> {
    match input {
        CompilerChiInput::WireBytes(chi_bytes) => {
            decode_and_admit_chi(chi_bytes, &ChiDecodeLimits::default(), environment).map_err(
                |error| {
                    refused_outcome(
                        CompilerStatusCode::AdmissionRefused,
                        vec![diagnostic_from_decode_error(error)],
                    )
                },
            )
        }
        CompilerChiInput::InMemory(module_data) => {
            let module = build_chi_module_from_in_memory(&module_data).map_err(|diag| {
                refused_outcome(CompilerStatusCode::AdmissionRefused, vec![diag])
            })?;
            admit_external_chi(module.view(), environment).map_err(|adm_err| {
                refused_outcome(
                    CompilerStatusCode::AdmissionRefused,
                    vec![diagnostic_from_decode_error(
                        ChiDecodeAndAdmitError::Admission(adm_err),
                    )],
                )
            })
        }
    }
}

impl CompilerInvocationHost for ToolchainCompilerInvocationHost {
    fn open_session(&self, target: CompilerTargetEnvironment) -> u64 {
        let Some(profile) = Self::resolve_target_profile(target) else {
            return 0;
        };
        let mut sessions = self.sessions.borrow_mut();
        sessions.push(profile);
        sessions.len() as u64
    }

    fn admit_chi_bytes(
        &self,
        session_token: u64,
        target: CompilerTargetEnvironment,
        chi_bytes: &[u8],
    ) -> CompilerInvocationOutcome {
        if self.lookup_session(session_token, target).is_none() {
            return single_error_outcome(
                CompilerStatusCode::UnsupportedTarget,
                1000,
                "invalid or unknown CompilerSession token for target environment".to_owned(),
            );
        }
        let environment = ReceivingEnvironment::new();
        match decode_and_admit_chi(chi_bytes, &ChiDecodeLimits::default(), &environment) {
            Ok(_) => CompilerInvocationOutcome {
                status: CompilerStatusCode::Succeeded,
                output_bytes: Box::new([]),
                artifact_digest: [0u8; 32],
                diagnostics: Box::new([]),
            },
            Err(error) => refused_outcome(
                CompilerStatusCode::AdmissionRefused,
                vec![diagnostic_from_decode_error(error)],
            ),
        }
    }

    fn compile_chi_to_psi(
        &self,
        session_token: u64,
        target: CompilerTargetEnvironment,
        input: CompilerChiInput<'_>,
        _require_deterministic_output: bool,
    ) -> CompilerInvocationOutcome {
        if self.lookup_session(session_token, target).is_none() {
            return single_error_outcome(
                CompilerStatusCode::UnsupportedTarget,
                1000,
                "invalid or unknown CompilerSession token for target environment".to_owned(),
            );
        }
        let environment = ReceivingEnvironment::new();
        let admitted = match admit_chi_input(input, &environment) {
            Ok(admitted) => admitted,
            Err(refused) => return refused,
        };
        match run_on_compiler_budget(move || compile_admitted_chi(&admitted, &environment)) {
            Ok(compiled) => {
                let psi_bytes: Box<[u8]> = Box::from(compiled.psi().semantic_bytes());
                let artifact_digest = *compiled
                    .psi()
                    .view()
                    .identity()
                    .program_fingerprint
                    .as_bytes();
                CompilerInvocationOutcome {
                    status: CompilerStatusCode::Succeeded,
                    output_bytes: psi_bytes,
                    artifact_digest,
                    diagnostics: Box::new([]),
                }
            }
            Err(diagnostics) => refused_outcome(
                CompilerStatusCode::CheckRefused,
                diagnostics
                    .iter()
                    .map(diagnostic_from_compile_diagnostic)
                    .collect(),
            ),
        }
    }

    fn compile_chi_to_native(
        &self,
        session_token: u64,
        target: CompilerTargetEnvironment,
        input: CompilerChiInput<'_>,
        _require_deterministic_output: bool,
    ) -> CompilerInvocationOutcome {
        match self.compile_chi_native_package(session_token, target, input) {
            Ok((_profile, _compiled, _inventory, image_bytes, digest)) => {
                CompilerInvocationOutcome {
                    status: CompilerStatusCode::Succeeded,
                    output_bytes: image_bytes,
                    artifact_digest: digest,
                    diagnostics: Box::new([]),
                }
            }
            Err((status, diagnostics)) => refused_outcome(status, diagnostics),
        }
    }

    fn compile_chi_to_provider(
        &self,
        session_token: u64,
        target: CompilerTargetEnvironment,
        input: CompilerChiInput<'_>,
        _require_deterministic_output: bool,
    ) -> CompilerProviderOutcome {
        let (profile, compiled, inventory, image_bytes, digest) =
            match self.compile_chi_native_package(session_token, target, input) {
                Ok(result) => result,
                Err((status, diagnostics)) => {
                    return CompilerProviderOutcome {
                        status,
                        native_bytes: Box::new([]),
                        description_bytes: Box::new([]),
                        artifact_digest: [0u8; 32],
                        diagnostics: diagnostics.into_boxed_slice(),
                    };
                }
            };

        let description_bytes = match build_native_provider_component_description(
            compiled.psi(),
            inventory,
            profile,
            &image_bytes,
        ) {
            Ok(bytes) => bytes,
            Err(message) => {
                return CompilerProviderOutcome {
                    status: CompilerStatusCode::EmissionRefused,
                    native_bytes: Box::new([]),
                    description_bytes: Box::new([]),
                    artifact_digest: [0u8; 32],
                    diagnostics: Box::from([CompilerDiagnosticRecord {
                        severity: CompilerDiagnosticSeverity::Error,
                        code: 3005,
                        origin: CompilerChiOrigin::None,
                        byte_offset: 0,
                        message: message.into_boxed_str(),
                    }]),
                };
            }
        };

        CompilerProviderOutcome {
            status: CompilerStatusCode::Succeeded,
            native_bytes: image_bytes,
            description_bytes,
            artifact_digest: digest,
            diagnostics: Box::new([]),
        }
    }
}

impl ToolchainCompilerInvocationHost {
    fn compile_chi_native_package(
        &self,
        session_token: u64,
        target: CompilerTargetEnvironment,
        input: CompilerChiInput<'_>,
    ) -> Result<
        (
            TargetProfile,
            ChiCompiledProgram,
            DerivedInventory,
            Box<[u8]>,
            [u8; 32],
        ),
        (CompilerStatusCode, Vec<CompilerDiagnosticRecord>),
    > {
        let Some(profile) = self.lookup_session(session_token, target) else {
            return Err((
                CompilerStatusCode::UnsupportedTarget,
                vec![CompilerDiagnosticRecord {
                    severity: CompilerDiagnosticSeverity::Error,
                    code: 1000,
                    origin: CompilerChiOrigin::None,
                    byte_offset: 0,
                    message: "invalid or unknown CompilerSession token for target environment"
                        .into(),
                }],
            ));
        };
        let environment = ReceivingEnvironment::new();
        let admitted = admit_chi_input(input, &environment)
            .map_err(|refused| (refused.status, refused.diagnostics.into_vec()))?;
        run_on_compiler_budget(move || {
            let compiled =
                compile_admitted_chi(&admitted, &environment).map_err(|diagnostics| {
                    (
                        CompilerStatusCode::CheckRefused,
                        diagnostics
                            .iter()
                            .map(diagnostic_from_compile_diagnostic)
                            .collect(),
                    )
                })?;
            let authorized = authorize_chi_program(&compiled).map_err(|diagnostics| {
                let records = diagnostics
                    .into_iter()
                    .map(|diag| CompilerDiagnosticRecord {
                        severity: CompilerDiagnosticSeverity::Error,
                        code: 3001,
                        origin: CompilerChiOrigin::None,
                        byte_offset: 0,
                        message: diag.message.into_boxed_str(),
                    })
                    .collect();
                (CompilerStatusCode::EmissionRefused, records)
            })?;

            let inventory =
                derive_component_inventory_for_artifact(compiled.psi()).map_err(|error| {
                    (
                        CompilerStatusCode::EmissionRefused,
                        vec![CompilerDiagnosticRecord {
                            severity: CompilerDiagnosticSeverity::Error,
                            code: 3005,
                            origin: CompilerChiOrigin::None,
                            byte_offset: 0,
                            message: format!("failed to derive component inventory: {error}")
                                .into(),
                        }],
                    )
                })?;

            let entry_id = compiled.entry();
            let mut exported_machine_ids: Vec<MachineId> = Vec::new();
            for contract in &inventory.export_contracts {
                if let Some(raw_machine_id) =
                    contract.identity.strip_prefix("export:canonical:machine:")
                    && let Ok(parsed_id) = raw_machine_id.parse::<u64>()
                    && let Some(machine_id) = MachineId::new(parsed_id)
                    && !exported_machine_ids.contains(&machine_id)
                {
                    exported_machine_ids.push(machine_id);
                }
            }
            if exported_machine_ids.is_empty() {
                exported_machine_ids.push(entry_id);
            } else if let Some(entry_position) = exported_machine_ids
                .iter()
                .position(|&machine_id| machine_id == entry_id)
                && entry_position != 0
            {
                exported_machine_ids.remove(entry_position);
                exported_machine_ids.insert(0, entry_id);
            }

            let is_macos = matches!(profile, TargetProfile::MacosArm64 | TargetProfile::MacosX64);
            let is_windows = matches!(
                profile,
                TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
            );
            let is_wasm = profile.is_wasm();
            let file_name = if is_macos {
                "libchi_module.dylib".to_owned()
            } else if is_windows {
                "chi_module.dll".to_owned()
            } else if is_wasm {
                "chi_module.wasm".to_owned()
            } else {
                "libchi_module.so".to_owned()
            };

            let mut exports = Vec::with_capacity(exported_machine_ids.len());
            for machine_id in exported_machine_ids {
                let machine_name = compiled
                    .machines()
                    .iter()
                    .find_map(|(name, candidate_id)| {
                        (*candidate_id == machine_id).then_some(name.as_ref())
                    })
                    .unwrap_or("main");
                let export_name = if is_macos {
                    format!("_{machine_name}").into_bytes()
                } else {
                    machine_name.as_bytes().to_vec()
                };
                exports.push(ForeignSharedLibraryExportRequest {
                    declaration_path: machine_name.to_owned(),
                    target: ForeignSharedLibraryExportTarget::Function {
                        machine_id: machine_id.get(),
                    },
                    export_name,
                    ordinal: None,
                    section: Vec::new(),
                });
            }

            let application = NativeApplicationMetadata {
                foreign_shared_library: Some(ForeignSharedLibraryRequest {
                    library_name: b"chi_module".to_vec(),
                    file_name,
                    exports,
                }),
                ..Default::default()
            };
            let installation = TargetProviderInstallation::new(
                compiled.psi().manifest().identity(),
                profile,
                Default::default(),
            );
            let native_output = compiler::compile(
                CompileRequest::Native {
                    program: Program::Psi {
                        program: authorized,
                        target: NativeTarget {
                            profile,
                            installation,
                            requested_boundaries: Vec::new(),
                            application,
                            optimizations: &Default::default(),
                            behavior_exclusions: &[],
                            x86_features: target::X86FeatureSet::EMPTY,
                            x86_scalar_fma_provider: None,
                        },
                    },
                    entry_memory: &[],
                },
                CompileOptions::default(),
            );
            let native_product = match native_output {
                Ok(output) => match output.artifact {
                    Artifact::Native(product) => product,
                    Artifact::Psi(_) | Artifact::Runtime(_) => {
                        return Err((
                            CompilerStatusCode::EmissionRefused,
                            vec![CompilerDiagnosticRecord {
                                severity: CompilerDiagnosticSeverity::Error,
                                code: 3002,
                                origin: CompilerChiOrigin::None,
                                byte_offset: 0,
                                message:
                                    "native compilation did not produce a native image artifact"
                                        .into(),
                            }],
                        ));
                    }
                },
                Err(error) => {
                    let records = error
                        .into_diagnostics()
                        .into_iter()
                        .map(|diag| CompilerDiagnosticRecord {
                            severity: CompilerDiagnosticSeverity::Error,
                            code: 3003,
                            origin: CompilerChiOrigin::None,
                            byte_offset: 0,
                            message: diag.message.into_boxed_str(),
                        })
                        .collect();
                    return Err((CompilerStatusCode::EmissionRefused, records));
                }
            };

            let image_bytes: Box<[u8]> = if let Some(native) =
                native_product.retained_native_artifact()
            {
                Box::from(native.image().output().bytes.as_slice())
            } else if let Some(elf) = native_product.retained_dynamic_elf_artifact() {
                Box::from(elf.image().output().bytes.as_slice())
            } else if let Some(wasm) = native_product.retained_wasm_artifact() {
                Box::from(wasm.wasm_bytes())
            } else {
                return Err((
                    CompilerStatusCode::EmissionRefused,
                    vec![CompilerDiagnosticRecord {
                        severity: CompilerDiagnosticSeverity::Error,
                        code: 3004,
                        origin: CompilerChiOrigin::None,
                        byte_offset: 0,
                        message: "native compilation produced an unsupported container kind".into(),
                    }],
                ));
            };
            let digest: [u8; 32] = wire::crypto::blake3::hash(&image_bytes).into();
            Ok((profile, compiled, inventory, image_bytes, digest))
        })
    }
}

fn run_on_compiler_budget<Output: Send>(operation: impl FnOnce() -> Output + Send) -> Output {
    if worker_budget::on_budget_worker() {
        return operation();
    }
    static BUDGET: std::sync::OnceLock<Option<worker_budget::ExecutionBudget>> =
        std::sync::OnceLock::new();
    match BUDGET.get_or_init(|| worker_budget::ExecutionBudget::for_host().ok()) {
        Some(budget) => budget.run(operation),
        None => operation(),
    }
}

fn build_native_provider_component_description(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    inventory: DerivedInventory,
    profile: TargetProfile,
    image_bytes: &[u8],
) -> Result<Box<[u8]>, String> {
    let locator = native_provider_realization_identity(profile, image_bytes);
    let realized_bytes = encode_component_description_checked(&ComponentDescription {
        schema: COMPONENT_DESCRIPTION_SCHEMA,
        frontier: DescriptionFrontier::TerminalArtifactClosure,
        artifact_bytes: artifact.to_bytes(),
        imports: Vec::new(),
        exports: inventory
            .export_contracts
            .into_iter()
            .map(|contract| ExportSurface {
                identity: contract.identity,
            })
            .collect(),
        entries: inventory.entries,
        outgoing: Vec::new(),
        service_bounds: inventory.service_bounds,
        custody: inventory.custody,
        providers: Vec::new(),
        provider_closure_digest: [0u8; 32],
        obligations: vec![InstallationObligation {
            kind: ObligationKind::StackProvision,
            identity: "chi_provider_stack_provision".into(),
            detail: "measured_stack=4096".into(),
        }],
        assumptions: Vec::new(),
        realization_identity: Some(locator),
    })
    .map_err(|error| format!("failed to encode native realization description: {error}"))?;
    Ok(realized_bytes.into_boxed_slice())
}
