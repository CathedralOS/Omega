// Inversion-of-control host adapter for `{omega}/compiler/compiler.omg`
// `CompilerInvocation` boundary operations.
//
// Scope boundary: `terminal-runtime` MUST NOT depend on the compiler facade,
// `chi`, `chi-admission`, `chi-wire`, `chi-to-psi`, or `psi-to-code` root
// (Rule 22). This module defines pure compiler-independent DTOs and the
// `CompilerInvocationHost` trait; concrete toolchain implementations live in
// `omega` (`source-rust/application/`) and are injected via explicit
// `TerminalCompilerInvocationDelegation::Granted(&host)`. When `Unprovided`
// (the default), every `CompilerInvocation` boundary fails closed before any
// guest effect executes.

#![deny(clippy::wildcard_enum_match_arm)]

use semantic_vocabulary::{
    BoundaryMachineId, CanonicalStructuralPathSegment as PathSegment, IntegerSign, IntegerType,
    IntegerValue, StructuralCaseId, StructuralFieldId,
};
use std::sync::Arc;
use terminal_interpreter::{
    TerminalAggregateValue, TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer,
    TerminalBoundaryStorageValue, TerminalCallStorageRequirements, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue, TerminalStorageContents,
};
use terminal_psi::{BoundaryMachineDeclaration, StructuralAccess};
use terminal_semantics::{
    ChiArtifactShape, ChiExprNodeShape, ChiMachineShape, ChiModuleDataShape, ChiOriginShape,
    ChiOverflowPolicyShape, ChiScalarTypeShape, ChiSecrecyShape, ChiStmtNodeShape, ChiTypeShape,
    CompileChiRequestShape, CompileDiagnosticShape, CompileProviderResultShape, CompileResultShape,
    CompilerSessionShape, HostedCompilerInvocationShape, TargetEnvironmentShape,
};

use super::TerminalRuntimeError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerTargetArchitecture {
    X86_64,
    Arm64,
    Wasm32,
    Wasm64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerTargetOperatingSystem {
    Linux,
    MacOs,
    Windows,
    Wasi,
    Freestanding,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompilerTargetEnvironment {
    pub architecture: CompilerTargetArchitecture,
    pub operating_system: CompilerTargetOperatingSystem,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerDiagnosticSeverity {
    Error,
    Warning,
    Note,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerChiOrigin {
    None,
    SourceSpan {
        file_id: u32,
        start_byte: u32,
        byte_len: u32,
    },
    GeneratorLocation {
        guest_pc: u64,
        operation_index: u32,
        tag_index: u32,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompilerDiagnosticRecord {
    pub severity: CompilerDiagnosticSeverity,
    pub code: u32,
    pub origin: CompilerChiOrigin,
    pub byte_offset: u64,
    pub message: Box<str>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerStatusCode {
    Succeeded,
    AdmissionRefused,
    CheckRefused,
    EmissionRefused,
    OutputBufferTooSmall,
    UnsupportedTarget,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompilerInvocationOutcome {
    pub status: CompilerStatusCode,
    pub output_bytes: Box<[u8]>,
    pub artifact_digest: [u8; 32],
    pub diagnostics: Box<[CompilerDiagnosticRecord]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompilerProviderOutcome {
    pub status: CompilerStatusCode,
    pub native_bytes: Box<[u8]>,
    pub description_bytes: Box<[u8]>,
    pub artifact_digest: [u8; 32],
    pub diagnostics: Box<[CompilerDiagnosticRecord]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerInMemoryChiScalarType {
    Bool8,
    U8,
    U16,
    U32,
    U64,
    U128,
    I8,
    I16,
    I32,
    I64,
    I128,
    F32,
    F64,
    Usize,
    Isize,
    F16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerInMemoryChiSecrecy {
    Public,
    Secret,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerInMemoryChiOverflowPolicy {
    Exact,
    Wrapping,
    Saturating,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerInMemoryChiType {
    Unit,
    Scalar {
        scalar: CompilerInMemoryChiScalarType,
        secrecy: CompilerInMemoryChiSecrecy,
        policy: CompilerInMemoryChiOverflowPolicy,
    },
    FixedArray {
        element_type: u32,
        length: u64,
    },
    SharedSlice {
        element_type: u32,
    },
    MutableSlice {
        element_type: u32,
    },
    SharedRef {
        target_type: u32,
    },
    MutableRef {
        target_type: u32,
    },
    LocalNominal {
        decl_index: u32,
    },
    ImportedNominal {
        import_index: u32,
    },
    PackedVector {
        element: CompilerInMemoryChiScalarType,
        lanes: u16,
        secrecy: CompilerInMemoryChiSecrecy,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerInMemoryChiExpr {
    ConstBool(bool),
    ConstInt {
        value: i128,
        scalar: CompilerInMemoryChiScalarType,
        secrecy: CompilerInMemoryChiSecrecy,
        policy: CompilerInMemoryChiOverflowPolicy,
    },
    Param(u32),
    Local(u32),
    Unsupported,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompilerInMemoryChiExprNode {
    pub expression: CompilerInMemoryChiExpr,
    pub origin: CompilerChiOrigin,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerInMemoryChiStmt {
    Return { value_expr: u32 },
    Unsupported,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompilerInMemoryChiStmtNode {
    pub statement: CompilerInMemoryChiStmt,
    pub origin: CompilerChiOrigin,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompilerInMemoryChiMachine {
    pub name_str: u32,
    pub is_public: bool,
    pub parent_machine: u32,
    pub parameters_start: u32,
    pub parameters_count: u32,
    pub return_type: u32,
    pub requires_start: u32,
    pub requires_count: u32,
    pub ensures_start: u32,
    pub ensures_count: u32,
    pub reaches_start: u32,
    pub reaches_count: u32,
    pub crashes_start: u32,
    pub crashes_count: u32,
    pub body_stmts_start: u32,
    pub body_stmts_count: u32,
    pub origin: CompilerChiOrigin,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompilerInMemoryChiModule {
    pub string_bytes: Box<[u8]>,
    pub string_spans: Box<[(u32, u32)]>,
    pub types: Box<[CompilerInMemoryChiType]>,
    pub exprs: Box<[CompilerInMemoryChiExprNode]>,
    pub stmts: Box<[CompilerInMemoryChiStmtNode]>,
    pub machines: Box<[CompilerInMemoryChiMachine]>,
    pub entry_machine: u32,
}

pub enum CompilerChiInput<'input> {
    WireBytes(&'input [u8]),
    InMemory(CompilerInMemoryChiModule),
}

/// Host callback backing `{omega}/compiler/compiler.omg::CompilerInvocation`.
pub trait CompilerInvocationHost {
    fn open_session(&self, target: CompilerTargetEnvironment) -> u64;

    fn admit_chi_bytes(
        &self,
        session_token: u64,
        target: CompilerTargetEnvironment,
        chi_bytes: &[u8],
    ) -> CompilerInvocationOutcome;

    fn compile_chi_to_psi(
        &self,
        session_token: u64,
        target: CompilerTargetEnvironment,
        input: CompilerChiInput<'_>,
        require_deterministic_output: bool,
    ) -> CompilerInvocationOutcome;

    fn compile_chi_to_native(
        &self,
        session_token: u64,
        target: CompilerTargetEnvironment,
        input: CompilerChiInput<'_>,
        require_deterministic_output: bool,
    ) -> CompilerInvocationOutcome;

    fn compile_chi_to_provider(
        &self,
        session_token: u64,
        target: CompilerTargetEnvironment,
        input: CompilerChiInput<'_>,
        require_deterministic_output: bool,
    ) -> CompilerProviderOutcome;
}

/// Explicit delegation for `{omega}/compiler/compiler.omg::CompilerInvocation`.
/// Defaults to `Unprovided` (zero ambient compiler invocation authority).
#[derive(Clone, Copy, Default)]
pub enum TerminalCompilerInvocationDelegation<'host> {
    #[default]
    Unprovided,
    Granted(&'host dyn CompilerInvocationHost),
}

impl TerminalCompilerInvocationDelegation<'_> {
    pub const fn is_granted(self) -> bool {
        matches!(self, Self::Granted(_))
    }
}

fn unsigned_scalar(
    bits: u16,
    value: u64,
    label: &str,
) -> Result<TerminalScalarValue, TerminalEffectRejection> {
    let scalar_type = IntegerType::new(IntegerSign::Unsigned, bits).map_err(|_| {
        TerminalEffectRejection::new(format!("failed to construct {label} scalar type"))
    })?;
    Ok(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(u128::from(value)),
    })
}

fn u8_scalar(value: u8) -> Result<TerminalScalarValue, TerminalEffectRejection> {
    unsigned_scalar(8, u64::from(value), "u8")
}

fn u32_scalar(value: u32) -> Result<TerminalScalarValue, TerminalEffectRejection> {
    unsigned_scalar(32, u64::from(value), "u32")
}

fn u64_scalar(value: u64) -> Result<TerminalScalarValue, TerminalEffectRejection> {
    unsigned_scalar(64, value, "u64")
}

fn scalar_storage(
    path: Vec<PathSegment>,
    value: TerminalScalarValue,
) -> TerminalBoundaryStorageValue {
    let stored_scalar = value.scalar_type();
    TerminalBoundaryStorageValue {
        path,
        contents: TerminalStorageContents::Scalar {
            value,
            stored_scalar,
        },
    }
}

fn find_storage_value<'a>(
    values: &'a [TerminalBoundaryStorageValue],
    target_path: &[PathSegment],
) -> Option<&'a TerminalStorageContents> {
    values
        .binary_search_by(|entry| entry.path.as_slice().cmp(target_path))
        .ok()
        .map(|index| &values[index].contents)
}

fn read_case(
    values: &[TerminalBoundaryStorageValue],
    path: &[PathSegment],
) -> Result<StructuralCaseId, TerminalEffectRejection> {
    match find_storage_value(values, path) {
        Some(TerminalStorageContents::Case(case_id)) => Ok(*case_id),
        _ => Err(TerminalEffectRejection::new(
            "CompilerInvocation argument missing expected sum case",
        )),
    }
}

fn read_u64(
    values: &[TerminalBoundaryStorageValue],
    path: &[PathSegment],
) -> Result<u64, TerminalEffectRejection> {
    match find_storage_value(values, path) {
        Some(TerminalStorageContents::Scalar {
            value:
                TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(raw),
                    ..
                },
            ..
        }) => u64::try_from(*raw).map_err(|_| {
            TerminalEffectRejection::new("CompilerInvocation u64 argument out of range")
        }),
        _ => Err(TerminalEffectRejection::new(
            "CompilerInvocation argument missing expected u64 scalar",
        )),
    }
}

fn read_u32(
    values: &[TerminalBoundaryStorageValue],
    path: &[PathSegment],
) -> Result<u32, TerminalEffectRejection> {
    match find_storage_value(values, path) {
        Some(TerminalStorageContents::Scalar {
            value:
                TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(raw),
                    ..
                },
            ..
        }) => u32::try_from(*raw).map_err(|_| {
            TerminalEffectRejection::new("CompilerInvocation u32 argument out of range")
        }),
        _ => Err(TerminalEffectRejection::new(
            "CompilerInvocation argument missing expected u32 scalar",
        )),
    }
}

fn read_u16(
    values: &[TerminalBoundaryStorageValue],
    path: &[PathSegment],
) -> Result<u16, TerminalEffectRejection> {
    match find_storage_value(values, path) {
        Some(TerminalStorageContents::Scalar {
            value:
                TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(raw),
                    ..
                },
            ..
        }) => u16::try_from(*raw).map_err(|_| {
            TerminalEffectRejection::new("CompilerInvocation u16 argument out of range")
        }),
        _ => Err(TerminalEffectRejection::new(
            "CompilerInvocation argument missing expected u16 scalar",
        )),
    }
}

fn read_i128(
    values: &[TerminalBoundaryStorageValue],
    path: &[PathSegment],
) -> Result<i128, TerminalEffectRejection> {
    match find_storage_value(values, path) {
        Some(TerminalStorageContents::Scalar {
            value:
                TerminalScalarValue::Integer {
                    value: IntegerValue::Signed(raw),
                    ..
                },
            ..
        }) => Ok(*raw),
        _ => Err(TerminalEffectRejection::new(
            "CompilerInvocation argument missing expected i128 scalar",
        )),
    }
}

fn read_bool8(
    values: &[TerminalBoundaryStorageValue],
    path: &[PathSegment],
) -> Result<bool, TerminalEffectRejection> {
    match find_storage_value(values, path) {
        Some(TerminalStorageContents::Scalar {
            value: TerminalScalarValue::BooleanBits(flag, semantic_vocabulary::BooleanWidth::BYTE),
            ..
        }) => Ok(*flag),
        _ => Err(TerminalEffectRejection::new(
            "CompilerInvocation argument missing expected bool8 scalar",
        )),
    }
}

fn decode_target_environment(
    values: &[TerminalBoundaryStorageValue],
    prefix: &[PathSegment],
    shape: TargetEnvironmentShape,
) -> Result<CompilerTargetEnvironment, TerminalEffectRejection> {
    let mut arch_path = prefix.to_vec();
    arch_path.push(PathSegment::Field(shape.architecture_field));
    let arch_case = read_case(values, &arch_path)?;
    let architecture = if arch_case == shape.architecture_shape.x86_64 {
        CompilerTargetArchitecture::X86_64
    } else if arch_case == shape.architecture_shape.arm64 {
        CompilerTargetArchitecture::Arm64
    } else if arch_case == shape.architecture_shape.wasm32 {
        CompilerTargetArchitecture::Wasm32
    } else if arch_case == shape.architecture_shape.wasm64 {
        CompilerTargetArchitecture::Wasm64
    } else {
        return Err(TerminalEffectRejection::new(
            "CompilerInvocation TargetArchitecture case mismatch",
        ));
    };

    let mut os_path = prefix.to_vec();
    os_path.push(PathSegment::Field(shape.operating_system_field));
    let os_case = read_case(values, &os_path)?;
    let operating_system = if os_case == shape.operating_system_shape.linux {
        CompilerTargetOperatingSystem::Linux
    } else if os_case == shape.operating_system_shape.macos {
        CompilerTargetOperatingSystem::MacOs
    } else if os_case == shape.operating_system_shape.windows {
        CompilerTargetOperatingSystem::Windows
    } else if os_case == shape.operating_system_shape.wasi {
        CompilerTargetOperatingSystem::Wasi
    } else if os_case == shape.operating_system_shape.freestanding {
        CompilerTargetOperatingSystem::Freestanding
    } else {
        return Err(TerminalEffectRejection::new(
            "CompilerInvocation TargetOperatingSystem case mismatch",
        ));
    };

    Ok(CompilerTargetEnvironment {
        architecture,
        operating_system,
    })
}

fn decode_session(
    values: &[TerminalBoundaryStorageValue],
    prefix: &[PathSegment],
    shape: CompilerSessionShape,
) -> Result<(u64, CompilerTargetEnvironment), TerminalEffectRejection> {
    let mut token_path = prefix.to_vec();
    token_path.push(PathSegment::Field(shape.session_token_field));
    let session_token = read_u64(values, &token_path)?;

    let mut target_path = prefix.to_vec();
    target_path.push(PathSegment::Field(shape.target_field));
    let target = decode_target_environment(values, &target_path, shape.target_shape)?;
    Ok((session_token, target))
}

fn decode_chi_origin(
    values: &[TerminalBoundaryStorageValue],
    prefix: &[PathSegment],
    shape: ChiOriginShape,
) -> Result<CompilerChiOrigin, TerminalEffectRejection> {
    let case_id = read_case(values, prefix)?;
    if case_id == shape.none {
        return Ok(CompilerChiOrigin::None);
    }
    if case_id == shape.source_span {
        let mut file_path = prefix.to_vec();
        file_path.push(PathSegment::Case(shape.source_span));
        file_path.push(PathSegment::Field(shape.source_span_file_id));
        let file_id = read_u32(values, &file_path)?;

        let mut start_path = prefix.to_vec();
        start_path.push(PathSegment::Case(shape.source_span));
        start_path.push(PathSegment::Field(shape.source_span_start_byte));
        let start_byte = read_u32(values, &start_path)?;

        let mut len_path = prefix.to_vec();
        len_path.push(PathSegment::Case(shape.source_span));
        len_path.push(PathSegment::Field(shape.source_span_byte_len));
        let byte_len = read_u32(values, &len_path)?;

        return Ok(CompilerChiOrigin::SourceSpan {
            file_id,
            start_byte,
            byte_len,
        });
    }
    if case_id == shape.generator_location {
        let mut pc_path = prefix.to_vec();
        pc_path.push(PathSegment::Case(shape.generator_location));
        pc_path.push(PathSegment::Field(shape.generator_location_guest_pc));
        let guest_pc = read_u64(values, &pc_path)?;

        let mut op_path = prefix.to_vec();
        op_path.push(PathSegment::Case(shape.generator_location));
        op_path.push(PathSegment::Field(shape.generator_location_operation_index));
        let operation_index = read_u32(values, &op_path)?;

        let mut tag_path = prefix.to_vec();
        tag_path.push(PathSegment::Case(shape.generator_location));
        tag_path.push(PathSegment::Field(shape.generator_location_tag));
        tag_path.push(PathSegment::Field(shape.tag_shape.index_field));
        let tag_index = read_u32(values, &tag_path)?;

        return Ok(CompilerChiOrigin::GeneratorLocation {
            guest_pc,
            operation_index,
            tag_index,
        });
    }
    Err(TerminalEffectRejection::new(
        "CompilerInvocation ChiOrigin case mismatch",
    ))
}

fn decode_chi_scalar_type(
    case_id: StructuralCaseId,
    shape: ChiScalarTypeShape,
) -> Result<CompilerInMemoryChiScalarType, TerminalEffectRejection> {
    if case_id == shape.bool8 {
        Ok(CompilerInMemoryChiScalarType::Bool8)
    } else if case_id == shape.u8_case {
        Ok(CompilerInMemoryChiScalarType::U8)
    } else if case_id == shape.u16_case {
        Ok(CompilerInMemoryChiScalarType::U16)
    } else if case_id == shape.u32_case {
        Ok(CompilerInMemoryChiScalarType::U32)
    } else if case_id == shape.u64_case {
        Ok(CompilerInMemoryChiScalarType::U64)
    } else if case_id == shape.u128_case {
        Ok(CompilerInMemoryChiScalarType::U128)
    } else if case_id == shape.i8_case {
        Ok(CompilerInMemoryChiScalarType::I8)
    } else if case_id == shape.i16_case {
        Ok(CompilerInMemoryChiScalarType::I16)
    } else if case_id == shape.i32_case {
        Ok(CompilerInMemoryChiScalarType::I32)
    } else if case_id == shape.i64_case {
        Ok(CompilerInMemoryChiScalarType::I64)
    } else if case_id == shape.i128_case {
        Ok(CompilerInMemoryChiScalarType::I128)
    } else if case_id == shape.f32_case {
        Ok(CompilerInMemoryChiScalarType::F32)
    } else if case_id == shape.f64_case {
        Ok(CompilerInMemoryChiScalarType::F64)
    } else if case_id == shape.usize_case {
        Ok(CompilerInMemoryChiScalarType::Usize)
    } else if case_id == shape.isize_case {
        Ok(CompilerInMemoryChiScalarType::Isize)
    } else if case_id == shape.f16_case {
        Ok(CompilerInMemoryChiScalarType::F16)
    } else {
        Err(TerminalEffectRejection::new(
            "CompilerInvocation ChiScalarType case mismatch",
        ))
    }
}

fn decode_chi_secrecy(
    case_id: StructuralCaseId,
    shape: ChiSecrecyShape,
) -> Result<CompilerInMemoryChiSecrecy, TerminalEffectRejection> {
    if case_id == shape.public_case {
        Ok(CompilerInMemoryChiSecrecy::Public)
    } else if case_id == shape.secret_case {
        Ok(CompilerInMemoryChiSecrecy::Secret)
    } else {
        Err(TerminalEffectRejection::new(
            "CompilerInvocation ChiSecrecy case mismatch",
        ))
    }
}

fn decode_chi_overflow_policy(
    case_id: StructuralCaseId,
    shape: ChiOverflowPolicyShape,
) -> Result<CompilerInMemoryChiOverflowPolicy, TerminalEffectRejection> {
    if case_id == shape.exact {
        Ok(CompilerInMemoryChiOverflowPolicy::Exact)
    } else if case_id == shape.wrapping {
        Ok(CompilerInMemoryChiOverflowPolicy::Wrapping)
    } else if case_id == shape.saturating {
        Ok(CompilerInMemoryChiOverflowPolicy::Saturating)
    } else {
        Err(TerminalEffectRejection::new(
            "CompilerInvocation ChiOverflowPolicy case mismatch",
        ))
    }
}

fn decode_chi_type_element(
    values: &[TerminalBoundaryStorageValue],
    index: u64,
    shape: ChiTypeShape,
) -> Result<CompilerInMemoryChiType, TerminalEffectRejection> {
    let base = [PathSegment::FixedIndex(index)];
    let case_id = read_case(values, &base)?;
    if case_id == shape.unit {
        return Ok(CompilerInMemoryChiType::Unit);
    }
    if case_id == shape.scalar {
        let scalar_case = read_case(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.scalar),
                PathSegment::Field(shape.scalar_kind_field),
            ],
        )?;
        let secrecy_case = read_case(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.scalar),
                PathSegment::Field(shape.scalar_secrecy_field),
            ],
        )?;
        let policy_case = read_case(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.scalar),
                PathSegment::Field(shape.scalar_policy_field),
            ],
        )?;
        return Ok(CompilerInMemoryChiType::Scalar {
            scalar: decode_chi_scalar_type(scalar_case, shape.scalar_kind_shape)?,
            secrecy: decode_chi_secrecy(secrecy_case, shape.scalar_secrecy_shape)?,
            policy: decode_chi_overflow_policy(policy_case, shape.scalar_policy_shape)?,
        });
    }
    if case_id == shape.fixed_array {
        let element_type = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.fixed_array),
                PathSegment::Field(shape.fixed_array_element),
                PathSegment::Field(shape.type_id_shape.index_field),
            ],
        )?;
        let length = read_u64(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.fixed_array),
                PathSegment::Field(shape.fixed_array_length),
            ],
        )?;
        return Ok(CompilerInMemoryChiType::FixedArray {
            element_type,
            length,
        });
    }
    if case_id == shape.shared_slice {
        let element_type = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.shared_slice),
                PathSegment::Field(shape.shared_slice_element),
                PathSegment::Field(shape.type_id_shape.index_field),
            ],
        )?;
        return Ok(CompilerInMemoryChiType::SharedSlice { element_type });
    }
    if case_id == shape.mutable_slice {
        let element_type = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.mutable_slice),
                PathSegment::Field(shape.mutable_slice_element),
                PathSegment::Field(shape.type_id_shape.index_field),
            ],
        )?;
        return Ok(CompilerInMemoryChiType::MutableSlice { element_type });
    }
    if case_id == shape.shared_ref {
        let target_type = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.shared_ref),
                PathSegment::Field(shape.shared_ref_target),
                PathSegment::Field(shape.type_id_shape.index_field),
            ],
        )?;
        return Ok(CompilerInMemoryChiType::SharedRef { target_type });
    }
    if case_id == shape.mutable_ref {
        let target_type = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.mutable_ref),
                PathSegment::Field(shape.mutable_ref_target),
                PathSegment::Field(shape.type_id_shape.index_field),
            ],
        )?;
        return Ok(CompilerInMemoryChiType::MutableRef { target_type });
    }
    if case_id == shape.local_nominal {
        let decl_index = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.local_nominal),
                PathSegment::Field(shape.local_nominal_decl_index),
            ],
        )?;
        return Ok(CompilerInMemoryChiType::LocalNominal { decl_index });
    }
    if case_id == shape.imported_nominal {
        let import_index = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.imported_nominal),
                PathSegment::Field(shape.imported_nominal_import_index),
            ],
        )?;
        return Ok(CompilerInMemoryChiType::ImportedNominal { import_index });
    }
    if case_id == shape.packed_vector {
        let element_case = read_case(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.packed_vector),
                PathSegment::Field(shape.packed_vector_element),
            ],
        )?;
        let lanes = read_u16(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.packed_vector),
                PathSegment::Field(shape.packed_vector_lanes),
            ],
        )?;
        let secrecy_case = read_case(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Case(shape.packed_vector),
                PathSegment::Field(shape.packed_vector_secrecy),
            ],
        )?;
        return Ok(CompilerInMemoryChiType::PackedVector {
            element: decode_chi_scalar_type(element_case, shape.scalar_kind_shape)?,
            lanes,
            secrecy: decode_chi_secrecy(secrecy_case, shape.scalar_secrecy_shape)?,
        });
    }
    Err(TerminalEffectRejection::new(
        "CompilerInvocation ChiType case mismatch",
    ))
}

fn decode_chi_expr_node_element(
    values: &[TerminalBoundaryStorageValue],
    index: u64,
    shape: ChiExprNodeShape,
    type_shape: ChiTypeShape,
) -> Result<CompilerInMemoryChiExprNode, TerminalEffectRejection> {
    let expr_path = [
        PathSegment::FixedIndex(index),
        PathSegment::Field(shape.expression_field),
    ];
    let expr_case = read_case(values, &expr_path)?;
    let expression = if expr_case == shape.const_bool {
        let flag = read_bool8(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(shape.expression_field),
                PathSegment::Case(shape.const_bool),
                PathSegment::Field(shape.const_bool_value),
            ],
        )?;
        CompilerInMemoryChiExpr::ConstBool(flag)
    } else if expr_case == shape.const_int {
        let value = read_i128(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(shape.expression_field),
                PathSegment::Case(shape.const_int),
                PathSegment::Field(shape.const_int_value),
            ],
        )?;
        let scalar_case = read_case(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(shape.expression_field),
                PathSegment::Case(shape.const_int),
                PathSegment::Field(shape.const_int_scalar),
            ],
        )?;
        let secrecy_case = read_case(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(shape.expression_field),
                PathSegment::Case(shape.const_int),
                PathSegment::Field(shape.const_int_secrecy),
            ],
        )?;
        let policy_case = read_case(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(shape.expression_field),
                PathSegment::Case(shape.const_int),
                PathSegment::Field(shape.const_int_policy),
            ],
        )?;
        CompilerInMemoryChiExpr::ConstInt {
            value,
            scalar: decode_chi_scalar_type(scalar_case, type_shape.scalar_kind_shape)?,
            secrecy: decode_chi_secrecy(secrecy_case, type_shape.scalar_secrecy_shape)?,
            policy: decode_chi_overflow_policy(policy_case, type_shape.scalar_policy_shape)?,
        }
    } else if expr_case == shape.param {
        let parameter_index = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(shape.expression_field),
                PathSegment::Case(shape.param),
                PathSegment::Field(shape.param_index),
            ],
        )?;
        CompilerInMemoryChiExpr::Param(parameter_index)
    } else if expr_case == shape.local {
        let local_index = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(shape.expression_field),
                PathSegment::Case(shape.local),
                PathSegment::Field(shape.local_index),
            ],
        )?;
        CompilerInMemoryChiExpr::Local(local_index)
    } else {
        CompilerInMemoryChiExpr::Unsupported
    };
    let origin = decode_chi_origin(
        values,
        &[
            PathSegment::FixedIndex(index),
            PathSegment::Field(shape.origin_field),
        ],
        shape.origin_shape,
    )?;
    Ok(CompilerInMemoryChiExprNode { expression, origin })
}

fn decode_chi_stmt_node_element(
    values: &[TerminalBoundaryStorageValue],
    index: u64,
    shape: ChiStmtNodeShape,
) -> Result<CompilerInMemoryChiStmtNode, TerminalEffectRejection> {
    let stmt_case = read_case(
        values,
        &[
            PathSegment::FixedIndex(index),
            PathSegment::Field(shape.statement_field),
        ],
    )?;
    let statement = if stmt_case == shape.return_case {
        let value_expr = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(shape.statement_field),
                PathSegment::Case(shape.return_case),
                PathSegment::Field(shape.return_value),
                PathSegment::Field(shape.expr_id_shape.index_field),
            ],
        )?;
        CompilerInMemoryChiStmt::Return { value_expr }
    } else {
        CompilerInMemoryChiStmt::Unsupported
    };
    let origin = decode_chi_origin(
        values,
        &[
            PathSegment::FixedIndex(index),
            PathSegment::Field(shape.origin_field),
        ],
        shape.origin_shape,
    )?;
    Ok(CompilerInMemoryChiStmtNode { statement, origin })
}

fn decode_chi_machine_element(
    values: &[TerminalBoundaryStorageValue],
    index: u64,
    shape: ChiMachineShape,
) -> Result<CompilerInMemoryChiMachine, TerminalEffectRejection> {
    let read_range = |field: StructuralFieldId| -> Result<(u32, u32), TerminalEffectRejection> {
        let start = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(field),
                PathSegment::Field(shape.span_range_shape.start_field),
            ],
        )?;
        let count = read_u32(
            values,
            &[
                PathSegment::FixedIndex(index),
                PathSegment::Field(field),
                PathSegment::Field(shape.span_range_shape.count_field),
            ],
        )?;
        Ok((start, count))
    };
    let name_str = read_u32(
        values,
        &[
            PathSegment::FixedIndex(index),
            PathSegment::Field(shape.name_field),
            PathSegment::Field(shape.str_id_shape.index_field),
        ],
    )?;
    let is_public = read_bool8(
        values,
        &[
            PathSegment::FixedIndex(index),
            PathSegment::Field(shape.is_public_field),
        ],
    )?;
    let parent_machine = read_u32(
        values,
        &[
            PathSegment::FixedIndex(index),
            PathSegment::Field(shape.parent_machine_field),
            PathSegment::Field(shape.machine_id_shape.index_field),
        ],
    )?;
    let (parameters_start, parameters_count) = read_range(shape.parameters_field)?;
    let return_type = read_u32(
        values,
        &[
            PathSegment::FixedIndex(index),
            PathSegment::Field(shape.return_type_field),
            PathSegment::Field(shape.type_id_shape.index_field),
        ],
    )?;
    let (requires_start, requires_count) = read_range(shape.requires_props_field)?;
    let (ensures_start, ensures_count) = read_range(shape.ensures_props_field)?;
    let (reaches_start, reaches_count) = read_range(shape.reaches_services_field)?;
    let (crashes_start, crashes_count) = read_range(shape.crashes_causes_field)?;
    let (body_stmts_start, body_stmts_count) = read_range(shape.body_stmts_field)?;
    let origin = decode_chi_origin(
        values,
        &[
            PathSegment::FixedIndex(index),
            PathSegment::Field(shape.origin_field),
        ],
        shape.origin_shape,
    )?;
    Ok(CompilerInMemoryChiMachine {
        name_str,
        is_public,
        parent_machine,
        parameters_start,
        parameters_count,
        return_type,
        requires_start,
        requires_count,
        ensures_start,
        ensures_count,
        reaches_start,
        reaches_count,
        crashes_start,
        crashes_count,
        body_stmts_start,
        body_stmts_count,
        origin,
    })
}

fn decode_in_memory_chi_module(
    values: &[TerminalBoundaryStorageValue],
    prefix: &[PathSegment],
    shape: ChiModuleDataShape,
) -> Result<CompilerInMemoryChiModule, TerminalEffectRejection> {
    let field_path = |field: StructuralFieldId| {
        let mut path = prefix.to_vec();
        path.push(PathSegment::Field(field));
        path
    };
    let string_bytes: Box<[u8]> =
        match find_storage_value(values, &field_path(shape.string_bytes_field)) {
            Some(TerminalStorageContents::Bytes(bytes)) => Box::from(bytes.as_ref()),
            Some(
                TerminalStorageContents::Scalar { .. }
                | TerminalStorageContents::Case(_)
                | TerminalStorageContents::Elements { .. },
            )
            | None => {
                return Err(TerminalEffectRejection::new(
                    "CompilerInvocation ChiModuleData missing string_bytes view",
                ));
            }
        };

    let read_elements = |field: StructuralFieldId| -> Result<
        (usize, &[TerminalBoundaryStorageValue]),
        TerminalEffectRejection,
    > {
        match find_storage_value(values, &field_path(field)) {
            Some(TerminalStorageContents::Elements { length, values }) => {
                Ok((*length, values.as_ref()))
            }
            _ => Err(TerminalEffectRejection::new(
                "CompilerInvocation ChiModuleData missing element view snapshot",
            )),
        }
    };

    let (span_count, span_values) = read_elements(shape.string_spans_field)?;
    let mut string_spans = Vec::with_capacity(span_count);
    for index in 0..span_count {
        let idx = index as u64;
        let start = read_u32(
            span_values,
            &[
                PathSegment::FixedIndex(idx),
                PathSegment::Field(shape.string_spans_element.start_field),
            ],
        )?;
        let count = read_u32(
            span_values,
            &[
                PathSegment::FixedIndex(idx),
                PathSegment::Field(shape.string_spans_element.count_field),
            ],
        )?;
        string_spans.push((start, count));
    }

    let (type_count, type_values) = read_elements(shape.types_field)?;
    let mut types = Vec::with_capacity(type_count);
    for index in 0..type_count {
        types.push(decode_chi_type_element(
            type_values,
            index as u64,
            shape.types_element,
        )?);
    }

    let (expr_count, expr_values) = read_elements(shape.exprs_field)?;
    let mut exprs = Vec::with_capacity(expr_count);
    for index in 0..expr_count {
        exprs.push(decode_chi_expr_node_element(
            expr_values,
            index as u64,
            shape.exprs_element,
            shape.types_element,
        )?);
    }

    let (stmt_count, stmt_values) = read_elements(shape.stmts_field)?;
    let mut stmts = Vec::with_capacity(stmt_count);
    for index in 0..stmt_count {
        stmts.push(decode_chi_stmt_node_element(
            stmt_values,
            index as u64,
            shape.stmts_element,
        )?);
    }

    let (machine_count, machine_values) = read_elements(shape.machines_field)?;
    let mut machines = Vec::with_capacity(machine_count);
    for index in 0..machine_count {
        machines.push(decode_chi_machine_element(
            machine_values,
            index as u64,
            shape.machines_element,
        )?);
    }

    let mut entry_path = field_path(shape.entry_machine_field);
    entry_path.push(PathSegment::Field(shape.entry_machine_shape.index_field));
    let entry_machine = read_u32(values, &entry_path)?;

    Ok(CompilerInMemoryChiModule {
        string_bytes,
        string_spans: string_spans.into_boxed_slice(),
        types: types.into_boxed_slice(),
        exprs: exprs.into_boxed_slice(),
        stmts: stmts.into_boxed_slice(),
        machines: machines.into_boxed_slice(),
        entry_machine,
    })
}

fn decode_compile_chi_request<'a>(
    values: &'a [TerminalBoundaryStorageValue],
    shape: CompileChiRequestShape,
) -> Result<(u64, CompilerTargetEnvironment, CompilerChiInput<'a>, bool), TerminalEffectRejection> {
    let (session_token, target) = decode_session(
        values,
        &[PathSegment::Field(shape.session_field)],
        shape.session_shape,
    )?;
    let require_deterministic_output = read_bool8(
        values,
        &[PathSegment::Field(shape.require_deterministic_output_field)],
    )?;
    let artifact_path = [PathSegment::Field(shape.artifact_field)];
    let artifact_case = read_case(values, &artifact_path)?;
    let ChiArtifactShape {
        in_memory,
        in_memory_module_data,
        module_data_shape,
        wire_bytes,
        wire_bytes_bytes,
        ..
    } = shape.artifact_shape;
    let input = if artifact_case == wire_bytes {
        let bytes_path = [
            PathSegment::Field(shape.artifact_field),
            PathSegment::Case(wire_bytes),
            PathSegment::Field(wire_bytes_bytes),
        ];
        match find_storage_value(values, &bytes_path) {
            Some(TerminalStorageContents::Bytes(bytes)) => CompilerChiInput::WireBytes(bytes),
            Some(
                TerminalStorageContents::Scalar { .. }
                | TerminalStorageContents::Case(_)
                | TerminalStorageContents::Elements { .. },
            )
            | None => {
                return Err(TerminalEffectRejection::new(
                    "CompilerInvocation ChiArtifact::WireBytes missing byte payload",
                ));
            }
        }
    } else if artifact_case == in_memory {
        let module_data_path = [
            PathSegment::Field(shape.artifact_field),
            PathSegment::Case(in_memory),
            PathSegment::Field(in_memory_module_data),
        ];
        let module_data =
            decode_in_memory_chi_module(values, &module_data_path, module_data_shape)?;
        CompilerChiInput::InMemory(module_data)
    } else {
        return Err(TerminalEffectRejection::new(
            "CompilerInvocation ChiArtifact case mismatch",
        ));
    };
    Ok((session_token, target, input, require_deterministic_output))
}

fn encode_compiler_session(
    shape: CompilerSessionShape,
    session_token: u64,
    target: CompilerTargetEnvironment,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let arch_case = match target.architecture {
        CompilerTargetArchitecture::X86_64 => shape.target_shape.architecture_shape.x86_64,
        CompilerTargetArchitecture::Arm64 => shape.target_shape.architecture_shape.arm64,
        CompilerTargetArchitecture::Wasm32 => shape.target_shape.architecture_shape.wasm32,
        CompilerTargetArchitecture::Wasm64 => shape.target_shape.architecture_shape.wasm64,
    };
    let os_case = match target.operating_system {
        CompilerTargetOperatingSystem::Linux => shape.target_shape.operating_system_shape.linux,
        CompilerTargetOperatingSystem::MacOs => shape.target_shape.operating_system_shape.macos,
        CompilerTargetOperatingSystem::Windows => shape.target_shape.operating_system_shape.windows,
        CompilerTargetOperatingSystem::Wasi => shape.target_shape.operating_system_shape.wasi,
        CompilerTargetOperatingSystem::Freestanding => {
            shape.target_shape.operating_system_shape.freestanding
        }
    };
    let mut fields = vec![
        scalar_storage(
            vec![PathSegment::Field(shape.session_token_field)],
            u64_scalar(session_token)?,
        ),
        TerminalBoundaryStorageValue {
            path: vec![
                PathSegment::Field(shape.target_field),
                PathSegment::Field(shape.target_shape.architecture_field),
            ],
            contents: TerminalStorageContents::Case(arch_case),
        },
        TerminalBoundaryStorageValue {
            path: vec![
                PathSegment::Field(shape.target_field),
                PathSegment::Field(shape.target_shape.operating_system_field),
            ],
            contents: TerminalStorageContents::Case(os_case),
        },
    ];
    fields.sort_by(|left, right| left.path.cmp(&right.path));
    Ok(TerminalEffectResult::Aggregate(TerminalAggregateValue {
        structural_type: shape.structural_type,
        result_case: None,
        fields,
    }))
}

fn encode_compile_result(
    shape: CompileResultShape,
    status: CompilerStatusCode,
    output_bytes_written: u64,
    diagnostic_count: u64,
    artifact_digest: [u8; 32],
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let status_case = match status {
        CompilerStatusCode::Succeeded => shape.status_shape.succeeded,
        CompilerStatusCode::AdmissionRefused => shape.status_shape.admission_refused,
        CompilerStatusCode::CheckRefused => shape.status_shape.check_refused,
        CompilerStatusCode::EmissionRefused => shape.status_shape.emission_refused,
        CompilerStatusCode::OutputBufferTooSmall => shape.status_shape.output_buffer_too_small,
        CompilerStatusCode::UnsupportedTarget => shape.status_shape.unsupported_target,
    };
    let mut fields = Vec::with_capacity(35);
    fields.push(TerminalBoundaryStorageValue {
        path: vec![PathSegment::Field(shape.status_field)],
        contents: TerminalStorageContents::Case(status_case),
    });
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.output_bytes_written_field)],
        u64_scalar(output_bytes_written)?,
    ));
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.diagnostic_count_field)],
        u64_scalar(diagnostic_count)?,
    ));
    for (byte_index, byte_value) in artifact_digest.into_iter().enumerate() {
        fields.push(scalar_storage(
            vec![
                PathSegment::Field(shape.artifact_digest_field),
                PathSegment::Field(shape.artifact_digest_shape.bytes_field),
                PathSegment::FixedIndex(byte_index as u64),
            ],
            u8_scalar(byte_value)?,
        ));
    }
    fields.sort_by(|left, right| left.path.cmp(&right.path));
    Ok(TerminalEffectResult::Aggregate(TerminalAggregateValue {
        structural_type: shape.structural_type,
        result_case: None,
        fields,
    }))
}

fn encode_compile_provider_result(
    shape: CompileProviderResultShape,
    status: CompilerStatusCode,
    native_bytes_written: u64,
    description_bytes_written: u64,
    diagnostic_count: u64,
    artifact_digest: [u8; 32],
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let status_case = match status {
        CompilerStatusCode::Succeeded => shape.status_shape.succeeded,
        CompilerStatusCode::AdmissionRefused => shape.status_shape.admission_refused,
        CompilerStatusCode::CheckRefused => shape.status_shape.check_refused,
        CompilerStatusCode::EmissionRefused => shape.status_shape.emission_refused,
        CompilerStatusCode::OutputBufferTooSmall => shape.status_shape.output_buffer_too_small,
        CompilerStatusCode::UnsupportedTarget => shape.status_shape.unsupported_target,
    };
    let mut fields = Vec::with_capacity(36);
    fields.push(TerminalBoundaryStorageValue {
        path: vec![PathSegment::Field(shape.status_field)],
        contents: TerminalStorageContents::Case(status_case),
    });
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.native_bytes_written_field)],
        u64_scalar(native_bytes_written)?,
    ));
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.description_bytes_written_field)],
        u64_scalar(description_bytes_written)?,
    ));
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.diagnostic_count_field)],
        u64_scalar(diagnostic_count)?,
    ));
    for (byte_index, byte_value) in artifact_digest.into_iter().enumerate() {
        fields.push(scalar_storage(
            vec![
                PathSegment::Field(shape.artifact_digest_field),
                PathSegment::Field(shape.artifact_digest_shape.bytes_field),
                PathSegment::FixedIndex(byte_index as u64),
            ],
            u8_scalar(byte_value)?,
        ));
    }
    fields.sort_by(|left, right| left.path.cmp(&right.path));
    Ok(TerminalEffectResult::Aggregate(TerminalAggregateValue {
        structural_type: shape.structural_type,
        result_case: None,
        fields,
    }))
}

fn push_diagnostic_fields(
    out: &mut Vec<TerminalBoundaryStorageValue>,
    element_index: u64,
    shape: CompileDiagnosticShape,
    record: &CompilerDiagnosticRecord,
    message_start: u32,
    message_len: u32,
) -> Result<(), TerminalEffectRejection> {
    let severity_case = match record.severity {
        CompilerDiagnosticSeverity::Error => shape.severity_shape.error,
        CompilerDiagnosticSeverity::Warning => shape.severity_shape.warning,
        CompilerDiagnosticSeverity::Note => shape.severity_shape.note,
    };
    let mut entries = Vec::with_capacity(10);
    entries.push(TerminalBoundaryStorageValue {
        path: vec![
            PathSegment::FixedIndex(element_index),
            PathSegment::Field(shape.severity_field),
        ],
        contents: TerminalStorageContents::Case(severity_case),
    });
    entries.push(scalar_storage(
        vec![
            PathSegment::FixedIndex(element_index),
            PathSegment::Field(shape.code_field),
        ],
        u32_scalar(record.code)?,
    ));
    match record.origin {
        CompilerChiOrigin::None => {
            entries.push(TerminalBoundaryStorageValue {
                path: vec![
                    PathSegment::FixedIndex(element_index),
                    PathSegment::Field(shape.origin_field),
                ],
                contents: TerminalStorageContents::Case(shape.origin_shape.none),
            });
        }
        CompilerChiOrigin::SourceSpan {
            file_id,
            start_byte,
            byte_len,
        } => {
            entries.push(TerminalBoundaryStorageValue {
                path: vec![
                    PathSegment::FixedIndex(element_index),
                    PathSegment::Field(shape.origin_field),
                ],
                contents: TerminalStorageContents::Case(shape.origin_shape.source_span),
            });
            entries.push(scalar_storage(
                vec![
                    PathSegment::FixedIndex(element_index),
                    PathSegment::Field(shape.origin_field),
                    PathSegment::Case(shape.origin_shape.source_span),
                    PathSegment::Field(shape.origin_shape.source_span_file_id),
                ],
                u32_scalar(file_id)?,
            ));
            entries.push(scalar_storage(
                vec![
                    PathSegment::FixedIndex(element_index),
                    PathSegment::Field(shape.origin_field),
                    PathSegment::Case(shape.origin_shape.source_span),
                    PathSegment::Field(shape.origin_shape.source_span_start_byte),
                ],
                u32_scalar(start_byte)?,
            ));
            entries.push(scalar_storage(
                vec![
                    PathSegment::FixedIndex(element_index),
                    PathSegment::Field(shape.origin_field),
                    PathSegment::Case(shape.origin_shape.source_span),
                    PathSegment::Field(shape.origin_shape.source_span_byte_len),
                ],
                u32_scalar(byte_len)?,
            ));
        }
        CompilerChiOrigin::GeneratorLocation {
            guest_pc,
            operation_index,
            tag_index,
        } => {
            entries.push(TerminalBoundaryStorageValue {
                path: vec![
                    PathSegment::FixedIndex(element_index),
                    PathSegment::Field(shape.origin_field),
                ],
                contents: TerminalStorageContents::Case(shape.origin_shape.generator_location),
            });
            entries.push(scalar_storage(
                vec![
                    PathSegment::FixedIndex(element_index),
                    PathSegment::Field(shape.origin_field),
                    PathSegment::Case(shape.origin_shape.generator_location),
                    PathSegment::Field(shape.origin_shape.generator_location_guest_pc),
                ],
                u64_scalar(guest_pc)?,
            ));
            entries.push(scalar_storage(
                vec![
                    PathSegment::FixedIndex(element_index),
                    PathSegment::Field(shape.origin_field),
                    PathSegment::Case(shape.origin_shape.generator_location),
                    PathSegment::Field(shape.origin_shape.generator_location_operation_index),
                ],
                u32_scalar(operation_index)?,
            ));
            entries.push(scalar_storage(
                vec![
                    PathSegment::FixedIndex(element_index),
                    PathSegment::Field(shape.origin_field),
                    PathSegment::Case(shape.origin_shape.generator_location),
                    PathSegment::Field(shape.origin_shape.generator_location_tag),
                    PathSegment::Field(shape.origin_shape.tag_shape.index_field),
                ],
                u32_scalar(tag_index)?,
            ));
        }
    }
    entries.push(scalar_storage(
        vec![
            PathSegment::FixedIndex(element_index),
            PathSegment::Field(shape.byte_offset_field),
        ],
        u64_scalar(record.byte_offset)?,
    ));
    entries.push(scalar_storage(
        vec![
            PathSegment::FixedIndex(element_index),
            PathSegment::Field(shape.message_start_field),
        ],
        u32_scalar(message_start)?,
    ));
    entries.push(scalar_storage(
        vec![
            PathSegment::FixedIndex(element_index),
            PathSegment::Field(shape.message_len_field),
        ],
        u32_scalar(message_len)?,
    ));
    entries.sort_by(|left, right| left.path.cmp(&right.path));
    out.extend(entries);
    Ok(())
}

fn find_byte_buffer_mut(
    buffers: &mut [TerminalBoundaryByteBuffer],
    expected_argument_index: usize,
) -> Result<&mut TerminalBoundaryByteBuffer, TerminalEffectRejection> {
    buffers
        .iter_mut()
        .find(|buffer| buffer.argument_index() == expected_argument_index)
        .ok_or_else(|| {
            TerminalEffectRejection::new("CompilerInvocation missing mutable byte buffer argument")
        })
}

fn find_structural_buffer(
    buffers: &[TerminalBoundaryStorageBuffer],
    expected_argument_index: usize,
) -> Result<&terminal_interpreter::TerminalBoundaryStructuralBuffer, TerminalEffectRejection> {
    buffers
        .iter()
        .find_map(|buffer| match buffer {
            TerminalBoundaryStorageBuffer::Structural(structural)
                if structural.argument_index() == expected_argument_index =>
            {
                Some(structural)
            }
            TerminalBoundaryStorageBuffer::Structural(_)
            | TerminalBoundaryStorageBuffer::Scalar(_)
            | TerminalBoundaryStorageBuffer::ByteView(_) => None,
        })
        .ok_or_else(|| {
            TerminalEffectRejection::new("CompilerInvocation missing structural storage argument")
        })
}

fn find_structural_buffer_mut(
    buffers: &mut [TerminalBoundaryStorageBuffer],
    expected_argument_index: usize,
) -> Result<&mut terminal_interpreter::TerminalBoundaryStructuralBuffer, TerminalEffectRejection> {
    buffers
        .iter_mut()
        .find_map(|buffer| match buffer {
            TerminalBoundaryStorageBuffer::Structural(structural)
                if structural.argument_index() == expected_argument_index =>
            {
                Some(structural)
            }
            TerminalBoundaryStorageBuffer::Structural(_)
            | TerminalBoundaryStorageBuffer::Scalar(_)
            | TerminalBoundaryStorageBuffer::ByteView(_) => None,
        })
        .ok_or_else(|| {
            TerminalEffectRejection::new("CompilerInvocation missing mutable structural argument")
        })
}

fn write_diagnostics_to_guest(
    diagnostics: &[CompilerDiagnosticRecord],
    diagnostic_shape: CompileDiagnosticShape,
    storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    diagnostics_arg_index: usize,
    byte_buffers: &mut [TerminalBoundaryByteBuffer],
    diagnostic_text_arg_index: usize,
) -> Result<u64, TerminalEffectRejection> {
    let text_buffer = find_byte_buffer_mut(byte_buffers, diagnostic_text_arg_index)?;
    let text_dst = text_buffer.bytes_mut();
    let mut text_cursor = 0usize;
    let mut packed_spans: Vec<(u32, u32)> = Vec::with_capacity(diagnostics.len());
    for record in diagnostics {
        let message_bytes = record.message.as_bytes();
        let start = u32::try_from(text_cursor).unwrap_or(u32::MAX);
        let available = text_dst.len().saturating_sub(text_cursor);
        let write_len = message_bytes.len().min(available);
        if write_len > 0 {
            text_dst[text_cursor..text_cursor + write_len]
                .copy_from_slice(&message_bytes[..write_len]);
            text_cursor += write_len;
        }
        let len = u32::try_from(write_len).unwrap_or(u32::MAX);
        packed_spans.push((start, len));
    }

    let diag_buffer = find_structural_buffer_mut(storage_buffers, diagnostics_arg_index)?;
    if diag_buffer.access() != StructuralAccess::MutableBorrow {
        return Err(TerminalEffectRejection::new(
            "CompilerInvocation diagnostics_output requires mutable borrow access",
        ));
    }
    let (capacity, original_values) = match diag_buffer.values() {
        [outer] if outer.path.is_empty() => match &outer.contents {
            TerminalStorageContents::Elements { length, values } => (*length, Arc::clone(values)),
            TerminalStorageContents::Scalar { .. }
            | TerminalStorageContents::Case(_)
            | TerminalStorageContents::Bytes(_) => {
                return Err(TerminalEffectRejection::new(
                    "CompilerInvocation diagnostics_output has no element view backing",
                ));
            }
        },
        _ => {
            return Err(TerminalEffectRejection::new(
                "CompilerInvocation diagnostics_output has unexpected storage shape",
            ));
        }
    };

    let written_count = diagnostics.len().min(capacity);
    if written_count > 0 {
        let mut updated_values = Vec::with_capacity(original_values.len().max(written_count * 9));
        for index in 0..written_count {
            let (msg_start, msg_len) = packed_spans[index];
            push_diagnostic_fields(
                &mut updated_values,
                index as u64,
                diagnostic_shape,
                &diagnostics[index],
                msg_start,
                msg_len,
            )?;
        }
        let cutoff = written_count as u64;
        for entry in original_values.iter() {
            if let Some(PathSegment::FixedIndex(existing_index)) = entry.path.first()
                && *existing_index >= cutoff
            {
                updated_values.push(entry.clone());
            }
        }
        diag_buffer.replace(vec![TerminalBoundaryStorageValue {
            path: Vec::new(),
            contents: TerminalStorageContents::Elements {
                length: capacity,
                values: Arc::from(updated_values),
            },
        }])?;
    }

    Ok(diagnostics.len() as u64)
}

pub(super) struct CompilerInvocationImport<'host> {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    shape: HostedCompilerInvocationShape,
    host: &'host dyn CompilerInvocationHost,
}

impl<'host> CompilerInvocationImport<'host> {
    pub(super) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        delegation: TerminalCompilerInvocationDelegation<'host>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(shape) =
            terminal_semantics::hosted_compiler_invocation(program.module(), declaration)
        else {
            return Ok(None);
        };
        let TerminalCompilerInvocationDelegation::Granted(host) = delegation else {
            return Err(TerminalRuntimeError::missing(
                "runtime-compiler-invocation",
                "program reaches `CompilerInvocation`, which is unavailable in contained execution",
            ));
        };
        let signature = TerminalImportSignature::from(declaration);
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            shape,
            host,
        }))
    }
}

impl TerminalImportAdapter for CompilerInvocationImport<'_> {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }
}

impl TerminalEffectHandler for CompilerInvocationImport<'_> {
    fn storage_requirements(
        &self,
        boundary: BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> TerminalCallStorageRequirements<'_> {
        let arguments: &'static [usize] = if boundary != self.boundary {
            &[]
        } else {
            match self.shape {
                HostedCompilerInvocationShape::OpenSession { .. } => &[0],
                HostedCompilerInvocationShape::AdmitChiBytes { .. }
                | HostedCompilerInvocationShape::CompileChiToPsi { .. }
                | HostedCompilerInvocationShape::CompileChiToNative { .. } => &[0, 2],
                HostedCompilerInvocationShape::CompileChiToProvider { .. } => &[0, 3],
            }
        };
        TerminalCallStorageRequirements {
            original: false,
            arguments,
        }
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage_buffers) = memory.into_buffers()?;
        let invalid =
            super::refusal("CompilerInvocation arguments do not match its declared signature");
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !call.arguments.is_empty()
            || call.structural_arguments.len() != self.signature.structural_parameters.len()
            || call.byte_sequence_arguments.len() != call.structural_arguments.len()
        {
            return Err(invalid());
        }

        match self.shape {
            HostedCompilerInvocationShape::OpenSession { target, result } => {
                let target_buffer = find_structural_buffer(storage_buffers, 0)?;
                let target_env = decode_target_environment(target_buffer.values(), &[], target)?;
                let session_token = self.host.open_session(target_env);
                encode_compiler_session(result, session_token, target_env)
            }
            HostedCompilerInvocationShape::AdmitChiBytes {
                session,
                diagnostic,
                result,
            } => {
                let session_buffer = find_structural_buffer(storage_buffers, 0)?;
                let (session_token, target_env) =
                    decode_session(session_buffer.values(), &[], session)?;
                let Some(Some(chi_bytes)) = call.byte_sequence_arguments.get(1) else {
                    return Err(invalid());
                };
                let outcome = self
                    .host
                    .admit_chi_bytes(session_token, target_env, chi_bytes);
                let diagnostic_count = write_diagnostics_to_guest(
                    &outcome.diagnostics,
                    diagnostic,
                    storage_buffers,
                    2,
                    byte_buffers,
                    3,
                )?;
                encode_compile_result(
                    result,
                    outcome.status,
                    0,
                    diagnostic_count,
                    outcome.artifact_digest,
                )
            }
            HostedCompilerInvocationShape::CompileChiToPsi {
                request,
                diagnostic,
                result,
            }
            | HostedCompilerInvocationShape::CompileChiToNative {
                request,
                diagnostic,
                result,
            } => {
                let is_native = matches!(
                    self.shape,
                    HostedCompilerInvocationShape::CompileChiToNative { .. }
                );
                let outcome = {
                    let request_buffer = find_structural_buffer(storage_buffers, 0)?;
                    let (session_token, target_env, input, require_deterministic) =
                        decode_compile_chi_request(request_buffer.values(), request)?;
                    if is_native {
                        self.host.compile_chi_to_native(
                            session_token,
                            target_env,
                            input,
                            require_deterministic,
                        )
                    } else {
                        self.host.compile_chi_to_psi(
                            session_token,
                            target_env,
                            input,
                            require_deterministic,
                        )
                    }
                };

                let mut final_status = outcome.status;
                let mut bytes_written = 0u64;
                let mut artifact_digest = outcome.artifact_digest;
                if outcome.status == CompilerStatusCode::Succeeded {
                    let output_buffer = find_byte_buffer_mut(byte_buffers, 1)?;
                    let output_slice = output_buffer.bytes_mut();
                    if outcome.output_bytes.len() > output_slice.len() {
                        final_status = CompilerStatusCode::OutputBufferTooSmall;
                        bytes_written = 0;
                        artifact_digest = [0u8; 32];
                    } else {
                        let count = outcome.output_bytes.len();
                        output_slice[..count].copy_from_slice(&outcome.output_bytes);
                        bytes_written = count as u64;
                    }
                }
                let diagnostic_count = write_diagnostics_to_guest(
                    &outcome.diagnostics,
                    diagnostic,
                    storage_buffers,
                    2,
                    byte_buffers,
                    3,
                )?;
                encode_compile_result(
                    result,
                    final_status,
                    bytes_written,
                    diagnostic_count,
                    artifact_digest,
                )
            }
            HostedCompilerInvocationShape::CompileChiToProvider {
                request,
                diagnostic,
                result,
            } => {
                let outcome = {
                    let request_buffer = find_structural_buffer(storage_buffers, 0)?;
                    let (session_token, target_env, input, require_deterministic) =
                        decode_compile_chi_request(request_buffer.values(), request)?;
                    self.host.compile_chi_to_provider(
                        session_token,
                        target_env,
                        input,
                        require_deterministic,
                    )
                };

                let mut final_status = outcome.status;
                let mut native_bytes_written = 0u64;
                let mut description_bytes_written = 0u64;
                let mut artifact_digest = outcome.artifact_digest;
                if outcome.status == CompilerStatusCode::Succeeded {
                    let native_capacity = find_byte_buffer_mut(byte_buffers, 1)?.bytes().len();
                    let description_capacity = find_byte_buffer_mut(byte_buffers, 2)?.bytes().len();
                    if outcome.native_bytes.len() > native_capacity
                        || outcome.description_bytes.len() > description_capacity
                    {
                        final_status = CompilerStatusCode::OutputBufferTooSmall;
                        native_bytes_written = 0;
                        description_bytes_written = 0;
                        artifact_digest = [0u8; 32];
                    } else {
                        let native_count = outcome.native_bytes.len();
                        let native_slice = find_byte_buffer_mut(byte_buffers, 1)?.bytes_mut();
                        native_slice[..native_count].copy_from_slice(&outcome.native_bytes);
                        native_bytes_written = native_count as u64;

                        let description_count = outcome.description_bytes.len();
                        let description_slice = find_byte_buffer_mut(byte_buffers, 2)?.bytes_mut();
                        description_slice[..description_count]
                            .copy_from_slice(&outcome.description_bytes);
                        description_bytes_written = description_count as u64;
                    }
                }
                let diagnostic_count = write_diagnostics_to_guest(
                    &outcome.diagnostics,
                    diagnostic,
                    storage_buffers,
                    3,
                    byte_buffers,
                    4,
                )?;
                encode_compile_provider_result(
                    result,
                    final_status,
                    native_bytes_written,
                    description_bytes_written,
                    diagnostic_count,
                    artifact_digest,
                )
            }
        }
    }
}
