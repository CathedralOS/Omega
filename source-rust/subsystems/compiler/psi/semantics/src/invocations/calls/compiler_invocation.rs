// Recognizes portable `{omega}/compiler/compiler.omg` `CompilerInvocation`
// boundary operations (`open_session`, `admit_chi_bytes`, `compile_chi_to_psi`,
// `compile_chi_to_native`) for interpreted Psi runtime hosting by exact
// toolchain-owned `CompilerInvocation` service reach, declaration path,
// parameter contract, and structural type shapes.

#![deny(clippy::wildcard_enum_match_arm)]

use semantic_vocabulary::{
    BooleanWidth, BoundaryCompletion, BoundaryRequirementKind, IntegerSign, IntegerType,
    ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use std::sync::OnceLock;
use terminal_psi::{
    ArrayExtent, BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
    BoundaryParameterKind, ByteSequenceCarrier, CheckedBoundaryExecution, StructuralAccess,
    StructuralFieldType, StructuralMultiplicity, StructuralTypeShape, TerminalModule,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetArchitectureShape {
    pub structural_type: StructuralTypeId,
    pub x86_64: StructuralCaseId,
    pub arm64: StructuralCaseId,
    pub wasm32: StructuralCaseId,
    pub wasm64: StructuralCaseId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetOperatingSystemShape {
    pub structural_type: StructuralTypeId,
    pub linux: StructuralCaseId,
    pub macos: StructuralCaseId,
    pub windows: StructuralCaseId,
    pub wasi: StructuralCaseId,
    pub freestanding: StructuralCaseId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetEnvironmentShape {
    pub structural_type: StructuralTypeId,
    pub architecture_field: StructuralFieldId,
    pub architecture_shape: TargetArchitectureShape,
    pub operating_system_field: StructuralFieldId,
    pub operating_system_shape: TargetOperatingSystemShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompilerSessionShape {
    pub structural_type: StructuralTypeId,
    pub session_token_field: StructuralFieldId,
    pub target_field: StructuralFieldId,
    pub target_shape: TargetEnvironmentShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompileDiagnosticSeverityShape {
    pub structural_type: StructuralTypeId,
    pub error: StructuralCaseId,
    pub warning: StructuralCaseId,
    pub note: StructuralCaseId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiStrIdShape {
    pub structural_type: StructuralTypeId,
    pub index_field: StructuralFieldId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiOriginShape {
    pub structural_type: StructuralTypeId,
    pub none: StructuralCaseId,
    pub source_span: StructuralCaseId,
    pub source_span_file_id: StructuralFieldId,
    pub source_span_start_byte: StructuralFieldId,
    pub source_span_byte_len: StructuralFieldId,
    pub generator_location: StructuralCaseId,
    pub generator_location_guest_pc: StructuralFieldId,
    pub generator_location_operation_index: StructuralFieldId,
    pub generator_location_tag: StructuralFieldId,
    pub tag_shape: ChiStrIdShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompileDiagnosticShape {
    pub structural_type: StructuralTypeId,
    pub severity_field: StructuralFieldId,
    pub severity_shape: CompileDiagnosticSeverityShape,
    pub code_field: StructuralFieldId,
    pub origin_field: StructuralFieldId,
    pub origin_shape: ChiOriginShape,
    pub byte_offset_field: StructuralFieldId,
    pub message_start_field: StructuralFieldId,
    pub message_len_field: StructuralFieldId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompileStatusShape {
    pub structural_type: StructuralTypeId,
    pub succeeded: StructuralCaseId,
    pub admission_refused: StructuralCaseId,
    pub check_refused: StructuralCaseId,
    pub emission_refused: StructuralCaseId,
    pub output_buffer_too_small: StructuralCaseId,
    pub unsupported_target: StructuralCaseId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PsiCanonicalDigestShape {
    pub structural_type: StructuralTypeId,
    pub bytes_field: StructuralFieldId,
    pub bytes_array_type: StructuralTypeId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompileResultShape {
    pub structural_type: StructuralTypeId,
    pub status_field: StructuralFieldId,
    pub status_shape: CompileStatusShape,
    pub output_bytes_written_field: StructuralFieldId,
    pub diagnostic_count_field: StructuralFieldId,
    pub artifact_digest_field: StructuralFieldId,
    pub artifact_digest_shape: PsiCanonicalDigestShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompileProviderResultShape {
    pub structural_type: StructuralTypeId,
    pub status_field: StructuralFieldId,
    pub status_shape: CompileStatusShape,
    pub native_bytes_written_field: StructuralFieldId,
    pub description_bytes_written_field: StructuralFieldId,
    pub diagnostic_count_field: StructuralFieldId,
    pub artifact_digest_field: StructuralFieldId,
    pub artifact_digest_shape: PsiCanonicalDigestShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiSpanRangeShape {
    pub structural_type: StructuralTypeId,
    pub start_field: StructuralFieldId,
    pub count_field: StructuralFieldId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiHandleShape {
    pub structural_type: StructuralTypeId,
    pub index_field: StructuralFieldId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiScalarTypeShape {
    pub structural_type: StructuralTypeId,
    pub bool8: StructuralCaseId,
    pub u8_case: StructuralCaseId,
    pub u16_case: StructuralCaseId,
    pub u32_case: StructuralCaseId,
    pub u64_case: StructuralCaseId,
    pub u128_case: StructuralCaseId,
    pub i8_case: StructuralCaseId,
    pub i16_case: StructuralCaseId,
    pub i32_case: StructuralCaseId,
    pub i64_case: StructuralCaseId,
    pub i128_case: StructuralCaseId,
    pub f32_case: StructuralCaseId,
    pub f64_case: StructuralCaseId,
    pub usize_case: StructuralCaseId,
    pub isize_case: StructuralCaseId,
    pub f16_case: StructuralCaseId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiSecrecyShape {
    pub structural_type: StructuralTypeId,
    pub public_case: StructuralCaseId,
    pub secret_case: StructuralCaseId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiOverflowPolicyShape {
    pub structural_type: StructuralTypeId,
    pub exact: StructuralCaseId,
    pub wrapping: StructuralCaseId,
    pub saturating: StructuralCaseId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiTypeShape {
    pub structural_type: StructuralTypeId,
    pub unit: StructuralCaseId,
    pub scalar: StructuralCaseId,
    pub scalar_kind_field: StructuralFieldId,
    pub scalar_kind_shape: ChiScalarTypeShape,
    pub scalar_secrecy_field: StructuralFieldId,
    pub scalar_secrecy_shape: ChiSecrecyShape,
    pub scalar_policy_field: StructuralFieldId,
    pub scalar_policy_shape: ChiOverflowPolicyShape,
    pub fixed_array: StructuralCaseId,
    pub fixed_array_element: StructuralFieldId,
    pub fixed_array_length: StructuralFieldId,
    pub shared_slice: StructuralCaseId,
    pub shared_slice_element: StructuralFieldId,
    pub mutable_slice: StructuralCaseId,
    pub mutable_slice_element: StructuralFieldId,
    pub shared_ref: StructuralCaseId,
    pub shared_ref_target: StructuralFieldId,
    pub mutable_ref: StructuralCaseId,
    pub mutable_ref_target: StructuralFieldId,
    pub local_nominal: StructuralCaseId,
    pub local_nominal_decl_index: StructuralFieldId,
    pub imported_nominal: StructuralCaseId,
    pub imported_nominal_import_index: StructuralFieldId,
    pub packed_vector: StructuralCaseId,
    pub packed_vector_element: StructuralFieldId,
    pub packed_vector_lanes: StructuralFieldId,
    pub packed_vector_secrecy: StructuralFieldId,
    pub type_id_shape: ChiHandleShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiExprNodeShape {
    pub structural_type: StructuralTypeId,
    pub expression_field: StructuralFieldId,
    pub origin_field: StructuralFieldId,
    pub origin_shape: ChiOriginShape,
    pub expr_type: StructuralTypeId,
    pub const_bool: StructuralCaseId,
    pub const_bool_value: StructuralFieldId,
    pub const_int: StructuralCaseId,
    pub const_int_value: StructuralFieldId,
    pub const_int_scalar: StructuralFieldId,
    pub const_int_secrecy: StructuralFieldId,
    pub const_int_policy: StructuralFieldId,
    pub param: StructuralCaseId,
    pub param_index: StructuralFieldId,
    pub local: StructuralCaseId,
    pub local_index: StructuralFieldId,
    pub binary: StructuralCaseId,
    pub binary_operation: StructuralFieldId,
    pub binary_left: StructuralFieldId,
    pub binary_right: StructuralFieldId,
    pub expr_id_shape: ChiHandleShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiStmtNodeShape {
    pub structural_type: StructuralTypeId,
    pub statement_field: StructuralFieldId,
    pub origin_field: StructuralFieldId,
    pub origin_shape: ChiOriginShape,
    pub stmt_type: StructuralTypeId,
    pub return_case: StructuralCaseId,
    pub return_value: StructuralFieldId,
    pub crash_case: StructuralCaseId,
    pub crash_cause: StructuralFieldId,
    pub expr_id_shape: ChiHandleShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiRankingShape {
    pub structural_type: StructuralTypeId,
    pub none: StructuralCaseId,
    pub term: StructuralCaseId,
    pub term_measure: StructuralFieldId,
    pub lexicographic: StructuralCaseId,
    pub lexicographic_measures: StructuralFieldId,
    pub term_id_shape: ChiHandleShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiMachineShape {
    pub structural_type: StructuralTypeId,
    pub name_field: StructuralFieldId,
    pub is_public_field: StructuralFieldId,
    pub parent_machine_field: StructuralFieldId,
    pub parameters_field: StructuralFieldId,
    pub return_type_field: StructuralFieldId,
    pub requires_props_field: StructuralFieldId,
    pub ensures_props_field: StructuralFieldId,
    pub reaches_services_field: StructuralFieldId,
    pub crashes_causes_field: StructuralFieldId,
    pub ranking_field: StructuralFieldId,
    pub ranking_shape: ChiRankingShape,
    pub body_stmts_field: StructuralFieldId,
    pub origin_field: StructuralFieldId,
    pub origin_shape: ChiOriginShape,
    pub span_range_shape: ChiSpanRangeShape,
    pub str_id_shape: ChiStrIdShape,
    pub machine_id_shape: ChiHandleShape,
    pub type_id_shape: ChiHandleShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiModuleDataShape {
    pub structural_type: StructuralTypeId,
    pub string_bytes_field: StructuralFieldId,
    pub string_spans_field: StructuralFieldId,
    pub string_spans_element: ChiSpanRangeShape,
    pub types_field: StructuralFieldId,
    pub types_element: ChiTypeShape,
    pub local_nominals_field: StructuralFieldId,
    pub imported_nominals_field: StructuralFieldId,
    pub imported_machines_field: StructuralFieldId,
    pub terms_field: StructuralFieldId,
    pub props_field: StructuralFieldId,
    pub exprs_field: StructuralFieldId,
    pub exprs_element: ChiExprNodeShape,
    pub stmts_field: StructuralFieldId,
    pub stmts_element: ChiStmtNodeShape,
    pub machines_field: StructuralFieldId,
    pub machines_element: ChiMachineShape,
    pub entry_machine_field: StructuralFieldId,
    pub entry_machine_shape: ChiHandleShape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiArtifactShape {
    pub structural_type: StructuralTypeId,
    pub in_memory: StructuralCaseId,
    pub in_memory_module_data: StructuralFieldId,
    pub module_data_shape: ChiModuleDataShape,
    pub wire_bytes: StructuralCaseId,
    pub wire_bytes_bytes: StructuralFieldId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompileChiRequestShape {
    pub structural_type: StructuralTypeId,
    pub session_field: StructuralFieldId,
    pub session_shape: CompilerSessionShape,
    pub artifact_field: StructuralFieldId,
    pub artifact_shape: ChiArtifactShape,
    pub require_deterministic_output_field: StructuralFieldId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostedCompilerInvocationShape {
    OpenSession {
        target: TargetEnvironmentShape,
        result: CompilerSessionShape,
    },
    AdmitChiBytes {
        session: CompilerSessionShape,
        diagnostic: CompileDiagnosticShape,
        result: CompileResultShape,
    },
    CompileChiToPsi {
        request: CompileChiRequestShape,
        diagnostic: CompileDiagnosticShape,
        result: CompileResultShape,
    },
    CompileChiToNative {
        request: CompileChiRequestShape,
        diagnostic: CompileDiagnosticShape,
        result: CompileResultShape,
    },
    CompileChiToProvider {
        request: CompileChiRequestShape,
        diagnostic: CompileDiagnosticShape,
        result: CompileProviderResultShape,
    },
}

fn compiler_invocation_service_declaration() -> &'static str {
    use application_identity::type_identity::encoding::{CoordinateTag, atom, byte_atom, compound};
    use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
    use language_core::bundled_files::compiler_revision;

    static DECLARATION: OnceLock<String> = OnceLock::new();
    DECLARATION.get_or_init(|| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, &compiler_revision::COMPILER),
                atom(CoordinateTag::Path, "CompilerInvocation"),
            ],
        )
    })
}

fn compiler_invocation_service_application() -> &'static str {
    static APPLICATION: OnceLock<String> = OnceLock::new();
    APPLICATION.get_or_init(|| terminal_psi::core_marker_service_application("CompilerInvocation"))
}

fn is_unsigned_scalar(scalar: ScalarType, bits: u16) -> bool {
    IntegerType::new(IntegerSign::Unsigned, bits)
        .is_ok_and(|integer_type| scalar == ScalarType::Integer(integer_type))
}

fn is_signed_scalar(scalar: ScalarType, bits: u16) -> bool {
    IntegerType::new(IntegerSign::Signed, bits)
        .is_ok_and(|integer_type| scalar == ScalarType::Integer(integer_type))
}

fn is_bool8_scalar(scalar: ScalarType) -> bool {
    scalar == ScalarType::BooleanBits(BooleanWidth::BYTE)
}

fn is_shared_byte_view(module: &TerminalModule, type_id: StructuralTypeId) -> bool {
    matches!(
        module.structural_type(type_id).map(|decl| &decl.shape),
        Some(StructuralTypeShape::ByteSequence(carrier)) if carrier.is_shared_readable_view()
    )
}

fn is_shared_byte_field(module: &TerminalModule, field_type: &StructuralFieldType) -> bool {
    match field_type {
        StructuralFieldType::ByteSequence(carrier) => carrier.is_shared_readable_view(),
        StructuralFieldType::PredicateByteSequence { carrier, .. } => {
            carrier.is_shared_readable_view()
        }
        StructuralFieldType::Structural(type_id) => is_shared_byte_view(module, *type_id),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::Erased { .. } => false,
    }
}

fn is_mutable_byte_view(module: &TerminalModule, type_id: StructuralTypeId) -> bool {
    matches!(
        module.structural_type(type_id).map(|decl| &decl.shape),
        Some(StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BorrowedView {
                access: None | Some(StructuralAccess::MutableBorrow),
            }
        ))
    )
}

fn shared_element_view_element(
    module: &TerminalModule,
    type_id: StructuralTypeId,
) -> Option<StructuralTypeId> {
    let decl = module.structural_type(type_id)?;
    let StructuralTypeShape::ElementView { element, access } = decl.shape else {
        return None;
    };
    matches!(access, None | Some(StructuralAccess::SharedBorrow)).then_some(element)
}

fn mutable_element_view_element(
    module: &TerminalModule,
    type_id: StructuralTypeId,
) -> Option<StructuralTypeId> {
    let decl = module.structural_type(type_id)?;
    let StructuralTypeShape::ElementView { element, access } = decl.shape else {
        return None;
    };
    matches!(access, None | Some(StructuralAccess::MutableBorrow)).then_some(element)
}

fn match_u32_handle_record(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<ChiHandleShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    let [field] = fields.as_slice() else {
        return None;
    };
    if field.relevance.is_erased()
        || module.identities.text(field.identity) != Some("index")
        || !matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 32))
    {
        return None;
    }
    Some(ChiHandleShape {
        structural_type: id,
        index_field: field.id,
    })
}

fn match_chi_str_id(module: &TerminalModule, id: StructuralTypeId) -> Option<ChiStrIdShape> {
    let handle = match_u32_handle_record(module, id)?;
    Some(ChiStrIdShape {
        structural_type: handle.structural_type,
        index_field: handle.index_field,
    })
}

fn match_chi_span_range(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<ChiSpanRangeShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 2 {
        return None;
    }
    let mut start_field = None;
    let mut count_field = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        let is_u32 = matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 32));
        match module.identities.text(field.identity)? {
            "start" if start_field.is_none() && is_u32 => start_field = Some(field.id),
            "count" if count_field.is_none() && is_u32 => count_field = Some(field.id),
            _ => return None,
        }
    }
    Some(ChiSpanRangeShape {
        structural_type: id,
        start_field: start_field?,
        count_field: count_field?,
    })
}

fn match_target_architecture(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<TargetArchitectureShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 4 {
        return None;
    }
    let mut x86_64 = None;
    let mut arm64 = None;
    let mut wasm32 = None;
    let mut wasm64 = None;
    for case in cases {
        if !case.fields.is_empty() {
            return None;
        }
        match module.identities.text(case.identity)? {
            "X86_64" if x86_64.is_none() => x86_64 = Some(case.id),
            "Arm64" if arm64.is_none() => arm64 = Some(case.id),
            "Wasm32" if wasm32.is_none() => wasm32 = Some(case.id),
            "Wasm64" if wasm64.is_none() => wasm64 = Some(case.id),
            _ => return None,
        }
    }
    Some(TargetArchitectureShape {
        structural_type: id,
        x86_64: x86_64?,
        arm64: arm64?,
        wasm32: wasm32?,
        wasm64: wasm64?,
    })
}

fn match_target_operating_system(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<TargetOperatingSystemShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 5 {
        return None;
    }
    let mut linux = None;
    let mut macos = None;
    let mut windows = None;
    let mut wasi = None;
    let mut freestanding = None;
    for case in cases {
        if !case.fields.is_empty() {
            return None;
        }
        match module.identities.text(case.identity)? {
            "Linux" if linux.is_none() => linux = Some(case.id),
            "MacOs" if macos.is_none() => macos = Some(case.id),
            "Windows" if windows.is_none() => windows = Some(case.id),
            "Wasi" if wasi.is_none() => wasi = Some(case.id),
            "Freestanding" if freestanding.is_none() => freestanding = Some(case.id),
            _ => return None,
        }
    }
    Some(TargetOperatingSystemShape {
        structural_type: id,
        linux: linux?,
        macos: macos?,
        windows: windows?,
        wasi: wasi?,
        freestanding: freestanding?,
    })
}

fn match_target_environment(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<TargetEnvironmentShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 2 {
        return None;
    }
    let mut architecture = None;
    let mut operating_system = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        let StructuralFieldType::Structural(field_type_id) = field.field_type else {
            return None;
        };
        match module.identities.text(field.identity)? {
            "architecture" if architecture.is_none() => {
                architecture = Some((field.id, match_target_architecture(module, field_type_id)?));
            }
            "operating_system" if operating_system.is_none() => {
                operating_system = Some((
                    field.id,
                    match_target_operating_system(module, field_type_id)?,
                ));
            }
            _ => return None,
        }
    }
    let (architecture_field, architecture_shape) = architecture?;
    let (operating_system_field, operating_system_shape) = operating_system?;
    Some(TargetEnvironmentShape {
        structural_type: id,
        architecture_field,
        architecture_shape,
        operating_system_field,
        operating_system_shape,
    })
}

fn match_compiler_session(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<CompilerSessionShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 2 {
        return None;
    }
    let mut session_token_field = None;
    let mut target = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        match module.identities.text(field.identity)? {
            "session_token"
                if session_token_field.is_none()
                    && matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 64)) =>
            {
                session_token_field = Some(field.id);
            }
            "target" if target.is_none() => {
                let StructuralFieldType::Structural(target_type) = field.field_type else {
                    return None;
                };
                target = Some((field.id, match_target_environment(module, target_type)?));
            }
            _ => return None,
        }
    }
    let (target_field, target_shape) = target?;
    Some(CompilerSessionShape {
        structural_type: id,
        session_token_field: session_token_field?,
        target_field,
        target_shape,
    })
}

fn match_diagnostic_severity(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<CompileDiagnosticSeverityShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 3 {
        return None;
    }
    let mut error = None;
    let mut warning = None;
    let mut note = None;
    for case in cases {
        if !case.fields.is_empty() {
            return None;
        }
        match module.identities.text(case.identity)? {
            "Error" if error.is_none() => error = Some(case.id),
            "Warning" if warning.is_none() => warning = Some(case.id),
            "Note" if note.is_none() => note = Some(case.id),
            _ => return None,
        }
    }
    Some(CompileDiagnosticSeverityShape {
        structural_type: id,
        error: error?,
        warning: warning?,
        note: note?,
    })
}

fn match_chi_origin(module: &TerminalModule, id: StructuralTypeId) -> Option<ChiOriginShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 3 {
        return None;
    }
    let mut none_case = None;
    let mut source_span = None;
    let mut generator_location = None;
    for case in cases {
        match module.identities.text(case.identity)? {
            "None" if none_case.is_none() && case.fields.is_empty() => {
                none_case = Some(case.id);
            }
            "SourceSpan" if source_span.is_none() && case.fields.len() == 3 => {
                let mut file_id = None;
                let mut start_byte = None;
                let mut byte_len = None;
                for field in &case.fields {
                    if field.relevance.is_erased() {
                        return None;
                    }
                    let is_u32 = matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 32));
                    match module.identities.text(field.identity)? {
                        "file_id" if file_id.is_none() && is_u32 => file_id = Some(field.id),
                        "start_byte" if start_byte.is_none() && is_u32 => {
                            start_byte = Some(field.id);
                        }
                        "byte_len" if byte_len.is_none() && is_u32 => byte_len = Some(field.id),
                        _ => return None,
                    }
                }
                source_span = Some((case.id, file_id?, start_byte?, byte_len?));
            }
            "GeneratorLocation" if generator_location.is_none() && case.fields.len() == 3 => {
                let mut guest_pc = None;
                let mut operation_index = None;
                let mut tag = None;
                for field in &case.fields {
                    if field.relevance.is_erased() {
                        return None;
                    }
                    match module.identities.text(field.identity)? {
                        "guest_pc"
                            if guest_pc.is_none()
                                && matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 64)) =>
                        {
                            guest_pc = Some(field.id);
                        }
                        "operation_index"
                            if operation_index.is_none()
                                && matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 32)) =>
                        {
                            operation_index = Some(field.id);
                        }
                        "tag" if tag.is_none() => {
                            let StructuralFieldType::Structural(tag_type) = field.field_type else {
                                return None;
                            };
                            tag = Some((field.id, match_chi_str_id(module, tag_type)?));
                        }
                        _ => return None,
                    }
                }
                let (tag_field, tag_shape) = tag?;
                generator_location =
                    Some((case.id, guest_pc?, operation_index?, tag_field, tag_shape));
            }
            _ => return None,
        }
    }
    let (source_span, source_span_file_id, source_span_start_byte, source_span_byte_len) =
        source_span?;
    let (
        generator_location,
        generator_location_guest_pc,
        generator_location_operation_index,
        generator_location_tag,
        tag_shape,
    ) = generator_location?;
    Some(ChiOriginShape {
        structural_type: id,
        none: none_case?,
        source_span,
        source_span_file_id,
        source_span_start_byte,
        source_span_byte_len,
        generator_location,
        generator_location_guest_pc,
        generator_location_operation_index,
        generator_location_tag,
        tag_shape,
    })
}

fn match_compile_diagnostic(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<CompileDiagnosticShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 6 {
        return None;
    }
    let mut severity = None;
    let mut code_field = None;
    let mut origin = None;
    let mut byte_offset_field = None;
    let mut message_start_field = None;
    let mut message_len_field = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        let is_u32 = matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 32));
        let is_u64 = matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 64));
        match module.identities.text(field.identity)? {
            "severity" if severity.is_none() => {
                let StructuralFieldType::Structural(severity_type) = field.field_type else {
                    return None;
                };
                severity = Some((field.id, match_diagnostic_severity(module, severity_type)?));
            }
            "code" if code_field.is_none() && is_u32 => code_field = Some(field.id),
            "origin" if origin.is_none() => {
                let StructuralFieldType::Structural(origin_type) = field.field_type else {
                    return None;
                };
                origin = Some((field.id, match_chi_origin(module, origin_type)?));
            }
            "byte_offset" if byte_offset_field.is_none() && is_u64 => {
                byte_offset_field = Some(field.id);
            }
            "message_start" if message_start_field.is_none() && is_u32 => {
                message_start_field = Some(field.id);
            }
            "message_len" if message_len_field.is_none() && is_u32 => {
                message_len_field = Some(field.id);
            }
            _ => return None,
        }
    }
    let (severity_field, severity_shape) = severity?;
    let (origin_field, origin_shape) = origin?;
    Some(CompileDiagnosticShape {
        structural_type: id,
        severity_field,
        severity_shape,
        code_field: code_field?,
        origin_field,
        origin_shape,
        byte_offset_field: byte_offset_field?,
        message_start_field: message_start_field?,
        message_len_field: message_len_field?,
    })
}

fn match_compile_status(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<CompileStatusShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 6 {
        return None;
    }
    let mut succeeded = None;
    let mut admission_refused = None;
    let mut check_refused = None;
    let mut emission_refused = None;
    let mut output_buffer_too_small = None;
    let mut unsupported_target = None;
    for case in cases {
        if !case.fields.is_empty() {
            return None;
        }
        match module.identities.text(case.identity)? {
            "Succeeded" if succeeded.is_none() => succeeded = Some(case.id),
            "AdmissionRefused" if admission_refused.is_none() => admission_refused = Some(case.id),
            "CheckRefused" if check_refused.is_none() => check_refused = Some(case.id),
            "EmissionRefused" if emission_refused.is_none() => emission_refused = Some(case.id),
            "OutputBufferTooSmall" if output_buffer_too_small.is_none() => {
                output_buffer_too_small = Some(case.id);
            }
            "UnsupportedTarget" if unsupported_target.is_none() => {
                unsupported_target = Some(case.id);
            }
            _ => return None,
        }
    }
    Some(CompileStatusShape {
        structural_type: id,
        succeeded: succeeded?,
        admission_refused: admission_refused?,
        check_refused: check_refused?,
        emission_refused: emission_refused?,
        output_buffer_too_small: output_buffer_too_small?,
        unsupported_target: unsupported_target?,
    })
}

fn match_psi_canonical_digest(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<PsiCanonicalDigestShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    let [bytes_field] = fields.as_slice() else {
        return None;
    };
    if bytes_field.relevance.is_erased()
        || module.identities.text(bytes_field.identity) != Some("bytes")
    {
        return None;
    }
    let StructuralFieldType::Structural(bytes_array_type) = bytes_field.field_type else {
        return None;
    };
    let array_decl = module.structural_type(bytes_array_type)?;
    let StructuralTypeShape::FixedArray {
        element,
        length: ArrayExtent::Literal(32),
    } = array_decl.shape
    else {
        return None;
    };
    let element_decl = module.structural_type(element)?;
    let StructuralTypeShape::PrimitiveScalar(scalar) = element_decl.shape else {
        return None;
    };
    if !is_unsigned_scalar(scalar, 8) {
        return None;
    }
    Some(PsiCanonicalDigestShape {
        structural_type: id,
        bytes_field: bytes_field.id,
        bytes_array_type,
    })
}

fn match_compile_result(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<CompileResultShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 4 {
        return None;
    }
    let mut status = None;
    let mut output_bytes_written_field = None;
    let mut diagnostic_count_field = None;
    let mut artifact_digest = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        let is_u64 = matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 64));
        match module.identities.text(field.identity)? {
            "status" if status.is_none() => {
                let StructuralFieldType::Structural(status_type) = field.field_type else {
                    return None;
                };
                status = Some((field.id, match_compile_status(module, status_type)?));
            }
            "output_bytes_written" if output_bytes_written_field.is_none() && is_u64 => {
                output_bytes_written_field = Some(field.id);
            }
            "diagnostic_count" if diagnostic_count_field.is_none() && is_u64 => {
                diagnostic_count_field = Some(field.id);
            }
            "artifact_digest" if artifact_digest.is_none() => {
                let StructuralFieldType::Structural(digest_type) = field.field_type else {
                    return None;
                };
                artifact_digest =
                    Some((field.id, match_psi_canonical_digest(module, digest_type)?));
            }
            _ => return None,
        }
    }
    let (status_field, status_shape) = status?;
    let (artifact_digest_field, artifact_digest_shape) = artifact_digest?;
    Some(CompileResultShape {
        structural_type: id,
        status_field,
        status_shape,
        output_bytes_written_field: output_bytes_written_field?,
        diagnostic_count_field: diagnostic_count_field?,
        artifact_digest_field,
        artifact_digest_shape,
    })
}

fn match_compile_provider_result(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<CompileProviderResultShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 5 {
        return None;
    }
    let mut status = None;
    let mut native_bytes_written_field = None;
    let mut description_bytes_written_field = None;
    let mut diagnostic_count_field = None;
    let mut artifact_digest = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        let is_u64 = matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_unsigned_scalar(scalar, 64));
        match module.identities.text(field.identity)? {
            "status" if status.is_none() => {
                let StructuralFieldType::Structural(status_type) = field.field_type else {
                    return None;
                };
                status = Some((field.id, match_compile_status(module, status_type)?));
            }
            "native_bytes_written" if native_bytes_written_field.is_none() && is_u64 => {
                native_bytes_written_field = Some(field.id);
            }
            "description_bytes_written" if description_bytes_written_field.is_none() && is_u64 => {
                description_bytes_written_field = Some(field.id);
            }
            "diagnostic_count" if diagnostic_count_field.is_none() && is_u64 => {
                diagnostic_count_field = Some(field.id);
            }
            "artifact_digest" if artifact_digest.is_none() => {
                let StructuralFieldType::Structural(digest_type) = field.field_type else {
                    return None;
                };
                artifact_digest =
                    Some((field.id, match_psi_canonical_digest(module, digest_type)?));
            }
            _ => return None,
        }
    }
    let (status_field, status_shape) = status?;
    let (artifact_digest_field, artifact_digest_shape) = artifact_digest?;
    Some(CompileProviderResultShape {
        structural_type: id,
        status_field,
        status_shape,
        native_bytes_written_field: native_bytes_written_field?,
        description_bytes_written_field: description_bytes_written_field?,
        diagnostic_count_field: diagnostic_count_field?,
        artifact_digest_field,
        artifact_digest_shape,
    })
}

fn match_chi_scalar_type(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<ChiScalarTypeShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 16 {
        return None;
    }
    let mut bool8 = None;
    let mut u8_case = None;
    let mut u16_case = None;
    let mut u32_case = None;
    let mut u64_case = None;
    let mut u128_case = None;
    let mut i8_case = None;
    let mut i16_case = None;
    let mut i32_case = None;
    let mut i64_case = None;
    let mut i128_case = None;
    let mut f32_case = None;
    let mut f64_case = None;
    let mut usize_case = None;
    let mut isize_case = None;
    let mut f16_case = None;
    for case in cases {
        if !case.fields.is_empty() {
            return None;
        }
        match module.identities.text(case.identity)? {
            "Bool8" if bool8.is_none() => bool8 = Some(case.id),
            "U8" if u8_case.is_none() => u8_case = Some(case.id),
            "U16" if u16_case.is_none() => u16_case = Some(case.id),
            "U32" if u32_case.is_none() => u32_case = Some(case.id),
            "U64" if u64_case.is_none() => u64_case = Some(case.id),
            "U128" if u128_case.is_none() => u128_case = Some(case.id),
            "I8" if i8_case.is_none() => i8_case = Some(case.id),
            "I16" if i16_case.is_none() => i16_case = Some(case.id),
            "I32" if i32_case.is_none() => i32_case = Some(case.id),
            "I64" if i64_case.is_none() => i64_case = Some(case.id),
            "I128" if i128_case.is_none() => i128_case = Some(case.id),
            "F32" if f32_case.is_none() => f32_case = Some(case.id),
            "F64" if f64_case.is_none() => f64_case = Some(case.id),
            "Usize" if usize_case.is_none() => usize_case = Some(case.id),
            "Isize" if isize_case.is_none() => isize_case = Some(case.id),
            "F16" if f16_case.is_none() => f16_case = Some(case.id),
            _ => return None,
        }
    }
    Some(ChiScalarTypeShape {
        structural_type: id,
        bool8: bool8?,
        u8_case: u8_case?,
        u16_case: u16_case?,
        u32_case: u32_case?,
        u64_case: u64_case?,
        u128_case: u128_case?,
        i8_case: i8_case?,
        i16_case: i16_case?,
        i32_case: i32_case?,
        i64_case: i64_case?,
        i128_case: i128_case?,
        f32_case: f32_case?,
        f64_case: f64_case?,
        usize_case: usize_case?,
        isize_case: isize_case?,
        f16_case: f16_case?,
    })
}

fn match_chi_secrecy(module: &TerminalModule, id: StructuralTypeId) -> Option<ChiSecrecyShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 2 {
        return None;
    }
    let mut public_case = None;
    let mut secret_case = None;
    for case in cases {
        if !case.fields.is_empty() {
            return None;
        }
        match module.identities.text(case.identity)? {
            "Public" if public_case.is_none() => public_case = Some(case.id),
            "Secret" if secret_case.is_none() => secret_case = Some(case.id),
            _ => return None,
        }
    }
    Some(ChiSecrecyShape {
        structural_type: id,
        public_case: public_case?,
        secret_case: secret_case?,
    })
}

fn match_chi_overflow_policy(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<ChiOverflowPolicyShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 3 {
        return None;
    }
    let mut exact = None;
    let mut wrapping = None;
    let mut saturating = None;
    for case in cases {
        if !case.fields.is_empty() {
            return None;
        }
        match module.identities.text(case.identity)? {
            "Exact" if exact.is_none() => exact = Some(case.id),
            "Wrapping" if wrapping.is_none() => wrapping = Some(case.id),
            "Saturating" if saturating.is_none() => saturating = Some(case.id),
            _ => return None,
        }
    }
    Some(ChiOverflowPolicyShape {
        structural_type: id,
        exact: exact?,
        wrapping: wrapping?,
        saturating: saturating?,
    })
}

fn match_chi_type(module: &TerminalModule, id: StructuralTypeId) -> Option<ChiTypeShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 10 {
        return None;
    }
    let mut unit = None;
    let mut scalar = None;
    let mut fixed_array = None;
    let mut shared_slice = None;
    let mut mutable_slice = None;
    let mut shared_ref = None;
    let mut mutable_ref = None;
    let mut local_nominal = None;
    let mut imported_nominal = None;
    let mut packed_vector = None;
    let mut type_id_shape = None;
    for case in cases {
        match module.identities.text(case.identity)? {
            "Unit" if unit.is_none() && case.fields.is_empty() => unit = Some(case.id),
            "Scalar" if scalar.is_none() && case.fields.len() == 3 => {
                let mut kind = None;
                let mut secrecy = None;
                let mut policy = None;
                for field in &case.fields {
                    let StructuralFieldType::Structural(field_type) = field.field_type else {
                        return None;
                    };
                    match module.identities.text(field.identity)? {
                        "scalar" if kind.is_none() => {
                            kind = Some((field.id, match_chi_scalar_type(module, field_type)?));
                        }
                        "secrecy" if secrecy.is_none() => {
                            secrecy = Some((field.id, match_chi_secrecy(module, field_type)?));
                        }
                        "policy" if policy.is_none() => {
                            policy =
                                Some((field.id, match_chi_overflow_policy(module, field_type)?));
                        }
                        _ => return None,
                    }
                }
                let (kind_field, kind_shape) = kind?;
                let (secrecy_field, secrecy_shape) = secrecy?;
                let (policy_field, policy_shape) = policy?;
                scalar = Some((
                    case.id,
                    kind_field,
                    kind_shape,
                    secrecy_field,
                    secrecy_shape,
                    policy_field,
                    policy_shape,
                ));
            }
            "FixedArray" if fixed_array.is_none() && case.fields.len() == 2 => {
                let mut element = None;
                let mut length = None;
                for field in &case.fields {
                    match module.identities.text(field.identity)? {
                        "element" if element.is_none() => {
                            let StructuralFieldType::Structural(ty) = field.field_type else {
                                return None;
                            };
                            let handle = match_u32_handle_record(module, ty)?;
                            type_id_shape.get_or_insert(handle);
                            element = Some(field.id);
                        }
                        "length"
                            if length.is_none()
                                && matches!(field.field_type, StructuralFieldType::Scalar(s) if is_unsigned_scalar(s, 64)) =>
                        {
                            length = Some(field.id);
                        }
                        _ => return None,
                    }
                }
                fixed_array = Some((case.id, element?, length?));
            }
            "SharedSlice" if shared_slice.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("element") {
                    return None;
                }
                shared_slice = Some((case.id, field.id));
            }
            "MutableSlice" if mutable_slice.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("element") {
                    return None;
                }
                mutable_slice = Some((case.id, field.id));
            }
            "SharedRef" if shared_ref.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("target") {
                    return None;
                }
                shared_ref = Some((case.id, field.id));
            }
            "MutableRef" if mutable_ref.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("target") {
                    return None;
                }
                mutable_ref = Some((case.id, field.id));
            }
            "LocalNominal" if local_nominal.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("decl_index") {
                    return None;
                }
                local_nominal = Some((case.id, field.id));
            }
            "ImportedNominal" if imported_nominal.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("import_index") {
                    return None;
                }
                imported_nominal = Some((case.id, field.id));
            }
            "PackedVector" if packed_vector.is_none() && case.fields.len() == 3 => {
                let mut element = None;
                let mut lanes = None;
                let mut secrecy = None;
                for field in &case.fields {
                    match module.identities.text(field.identity)? {
                        "element" if element.is_none() => element = Some(field.id),
                        "lanes" if lanes.is_none() => lanes = Some(field.id),
                        "secrecy" if secrecy.is_none() => secrecy = Some(field.id),
                        _ => return None,
                    }
                }
                packed_vector = Some((case.id, element?, lanes?, secrecy?));
            }
            _ => return None,
        }
    }
    let (
        scalar,
        scalar_kind_field,
        scalar_kind_shape,
        scalar_secrecy_field,
        scalar_secrecy_shape,
        scalar_policy_field,
        scalar_policy_shape,
    ) = scalar?;
    let (fixed_array, fixed_array_element, fixed_array_length) = fixed_array?;
    let (shared_slice, shared_slice_element) = shared_slice?;
    let (mutable_slice, mutable_slice_element) = mutable_slice?;
    let (shared_ref, shared_ref_target) = shared_ref?;
    let (mutable_ref, mutable_ref_target) = mutable_ref?;
    let (local_nominal, local_nominal_decl_index) = local_nominal?;
    let (imported_nominal, imported_nominal_import_index) = imported_nominal?;
    let (packed_vector, packed_vector_element, packed_vector_lanes, packed_vector_secrecy) =
        packed_vector?;
    Some(ChiTypeShape {
        structural_type: id,
        unit: unit?,
        scalar,
        scalar_kind_field,
        scalar_kind_shape,
        scalar_secrecy_field,
        scalar_secrecy_shape,
        scalar_policy_field,
        scalar_policy_shape,
        fixed_array,
        fixed_array_element,
        fixed_array_length,
        shared_slice,
        shared_slice_element,
        mutable_slice,
        mutable_slice_element,
        shared_ref,
        shared_ref_target,
        mutable_ref,
        mutable_ref_target,
        local_nominal,
        local_nominal_decl_index,
        imported_nominal,
        imported_nominal_import_index,
        packed_vector,
        packed_vector_element,
        packed_vector_lanes,
        packed_vector_secrecy,
        type_id_shape: type_id_shape?,
    })
}

fn match_chi_expr_node(module: &TerminalModule, id: StructuralTypeId) -> Option<ChiExprNodeShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 2 {
        return None;
    }
    let mut expression_field = None;
    let mut origin = None;
    for field in fields {
        let StructuralFieldType::Structural(field_type) = field.field_type else {
            return None;
        };
        match module.identities.text(field.identity)? {
            "expression" if expression_field.is_none() => {
                expression_field = Some((field.id, field_type));
            }
            "origin" if origin.is_none() => {
                origin = Some((field.id, match_chi_origin(module, field_type)?));
            }
            _ => return None,
        }
    }
    let (expression_field, expr_type) = expression_field?;
    let (origin_field, origin_shape) = origin?;
    let expr_decl = module.structural_type(expr_type)?;
    let StructuralTypeShape::Sum { cases } = &expr_decl.shape else {
        return None;
    };
    if cases.len() != 22 {
        return None;
    }
    let mut const_bool = None;
    let mut const_int = None;
    let mut param = None;
    let mut local = None;
    let mut binary = None;
    let mut expr_id_shape = None;
    for case in cases {
        match module.identities.text(case.identity)? {
            "ConstBool" if const_bool.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("value") {
                    return None;
                }
                const_bool = Some((case.id, field.id));
            }
            "ConstInt" if const_int.is_none() && case.fields.len() == 4 => {
                let mut value = None;
                let mut scalar = None;
                let mut secrecy = None;
                let mut policy = None;
                for field in &case.fields {
                    match module.identities.text(field.identity)? {
                        "value"
                            if value.is_none()
                                && matches!(field.field_type, StructuralFieldType::Scalar(s) if is_signed_scalar(s, 128)) =>
                        {
                            value = Some(field.id);
                        }
                        "scalar" if scalar.is_none() => scalar = Some(field.id),
                        "secrecy" if secrecy.is_none() => secrecy = Some(field.id),
                        "policy" if policy.is_none() => policy = Some(field.id),
                        _ => return None,
                    }
                }
                const_int = Some((case.id, value?, scalar?, secrecy?, policy?));
            }
            "Param" if param.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("parameter_index") {
                    return None;
                }
                param = Some((case.id, field.id));
            }
            "Local" if local.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("local_index") {
                    return None;
                }
                local = Some((case.id, field.id));
            }
            "Binary" if binary.is_none() && case.fields.len() == 3 => {
                let mut operation = None;
                let mut left = None;
                let mut right = None;
                for field in &case.fields {
                    match module.identities.text(field.identity)? {
                        "operation" if operation.is_none() => operation = Some(field.id),
                        "left" if left.is_none() => {
                            let StructuralFieldType::Structural(ty) = field.field_type else {
                                return None;
                            };
                            expr_id_shape.get_or_insert(match_u32_handle_record(module, ty)?);
                            left = Some(field.id);
                        }
                        "right" if right.is_none() => right = Some(field.id),
                        _ => return None,
                    }
                }
                binary = Some((case.id, operation?, left?, right?));
            }
            _ => {}
        }
    }
    let (const_bool, const_bool_value) = const_bool?;
    let (const_int, const_int_value, const_int_scalar, const_int_secrecy, const_int_policy) =
        const_int?;
    let (param, param_index) = param?;
    let (local, local_index) = local?;
    let (binary, binary_operation, binary_left, binary_right) = binary?;
    Some(ChiExprNodeShape {
        structural_type: id,
        expression_field,
        origin_field,
        origin_shape,
        expr_type,
        const_bool,
        const_bool_value,
        const_int,
        const_int_value,
        const_int_scalar,
        const_int_secrecy,
        const_int_policy,
        param,
        param_index,
        local,
        local_index,
        binary,
        binary_operation,
        binary_left,
        binary_right,
        expr_id_shape: expr_id_shape?,
    })
}

fn match_chi_stmt_node(module: &TerminalModule, id: StructuralTypeId) -> Option<ChiStmtNodeShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 2 {
        return None;
    }
    let mut statement_field = None;
    let mut origin = None;
    for field in fields {
        let StructuralFieldType::Structural(field_type) = field.field_type else {
            return None;
        };
        match module.identities.text(field.identity)? {
            "statement" if statement_field.is_none() => {
                statement_field = Some((field.id, field_type));
            }
            "origin" if origin.is_none() => {
                origin = Some((field.id, match_chi_origin(module, field_type)?));
            }
            _ => return None,
        }
    }
    let (statement_field, stmt_type) = statement_field?;
    let (origin_field, origin_shape) = origin?;
    let stmt_decl = module.structural_type(stmt_type)?;
    let StructuralTypeShape::Sum { cases } = &stmt_decl.shape else {
        return None;
    };
    if cases.len() != 9 {
        return None;
    }
    let mut return_case = None;
    let mut crash_case = None;
    let mut expr_id_shape = None;
    for case in cases {
        match module.identities.text(case.identity)? {
            "Return" if return_case.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("value") {
                    return None;
                }
                let StructuralFieldType::Structural(ty) = field.field_type else {
                    return None;
                };
                expr_id_shape = Some(match_u32_handle_record(module, ty)?);
                return_case = Some((case.id, field.id));
            }
            "Crash" if crash_case.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("cause") {
                    return None;
                }
                crash_case = Some((case.id, field.id));
            }
            _ => {}
        }
    }
    let (return_case, return_value) = return_case?;
    let (crash_case, crash_cause) = crash_case?;
    Some(ChiStmtNodeShape {
        structural_type: id,
        statement_field,
        origin_field,
        origin_shape,
        stmt_type,
        return_case,
        return_value,
        crash_case,
        crash_cause,
        expr_id_shape: expr_id_shape?,
    })
}

fn match_chi_ranking(module: &TerminalModule, id: StructuralTypeId) -> Option<ChiRankingShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 3 {
        return None;
    }
    let mut none_case = None;
    let mut term = None;
    let mut lexicographic = None;
    for case in cases {
        match module.identities.text(case.identity)? {
            "None" if none_case.is_none() && case.fields.is_empty() => none_case = Some(case.id),
            "Term" if term.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("measure") {
                    return None;
                }
                let StructuralFieldType::Structural(ty) = field.field_type else {
                    return None;
                };
                term = Some((case.id, field.id, match_u32_handle_record(module, ty)?));
            }
            "Lexicographic" if lexicographic.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if module.identities.text(field.identity) != Some("measures") {
                    return None;
                }
                lexicographic = Some((case.id, field.id));
            }
            _ => return None,
        }
    }
    let (term, term_measure, term_id_shape) = term?;
    let (lexicographic, lexicographic_measures) = lexicographic?;
    Some(ChiRankingShape {
        structural_type: id,
        none: none_case?,
        term,
        term_measure,
        lexicographic,
        lexicographic_measures,
        term_id_shape,
    })
}

fn match_chi_machine(module: &TerminalModule, id: StructuralTypeId) -> Option<ChiMachineShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 12 {
        return None;
    }
    let mut name_field = None;
    let mut str_id_shape = None;
    let mut is_public_field = None;
    let mut parent_machine_field = None;
    let mut machine_id_shape = None;
    let mut parameters_field = None;
    let mut span_range_shape = None;
    let mut return_type_field = None;
    let mut type_id_shape = None;
    let mut requires_props_field = None;
    let mut ensures_props_field = None;
    let mut reaches_services_field = None;
    let mut crashes_causes_field = None;
    let mut ranking = None;
    let mut body_stmts_field = None;
    let mut origin = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        match module.identities.text(field.identity)? {
            "name" if name_field.is_none() => {
                let StructuralFieldType::Structural(ty) = field.field_type else {
                    return None;
                };
                str_id_shape = Some(match_chi_str_id(module, ty)?);
                name_field = Some(field.id);
            }
            "is_public"
                if is_public_field.is_none()
                    && matches!(field.field_type, StructuralFieldType::Scalar(s) if is_bool8_scalar(s)) =>
            {
                is_public_field = Some(field.id);
            }
            "parent_machine" if parent_machine_field.is_none() => {
                let StructuralFieldType::Structural(ty) = field.field_type else {
                    return None;
                };
                machine_id_shape = Some(match_u32_handle_record(module, ty)?);
                parent_machine_field = Some(field.id);
            }
            "parameters" if parameters_field.is_none() => {
                let StructuralFieldType::Structural(ty) = field.field_type else {
                    return None;
                };
                span_range_shape = Some(match_chi_span_range(module, ty)?);
                parameters_field = Some(field.id);
            }
            "return_type" if return_type_field.is_none() => {
                let StructuralFieldType::Structural(ty) = field.field_type else {
                    return None;
                };
                type_id_shape = Some(match_u32_handle_record(module, ty)?);
                return_type_field = Some(field.id);
            }
            "requires_props" if requires_props_field.is_none() => {
                requires_props_field = Some(field.id);
            }
            "ensures_props" if ensures_props_field.is_none() => {
                ensures_props_field = Some(field.id);
            }
            "reaches_services" if reaches_services_field.is_none() => {
                reaches_services_field = Some(field.id);
            }
            "crashes_causes" if crashes_causes_field.is_none() => {
                crashes_causes_field = Some(field.id);
            }
            "ranking" if ranking.is_none() => {
                let StructuralFieldType::Structural(ty) = field.field_type else {
                    return None;
                };
                ranking = Some((field.id, match_chi_ranking(module, ty)?));
            }
            "body_stmts" if body_stmts_field.is_none() => {
                body_stmts_field = Some(field.id);
            }
            "origin" if origin.is_none() => {
                let StructuralFieldType::Structural(ty) = field.field_type else {
                    return None;
                };
                origin = Some((field.id, match_chi_origin(module, ty)?));
            }
            _ => return None,
        }
    }
    let (ranking_field, ranking_shape) = ranking?;
    let (origin_field, origin_shape) = origin?;
    Some(ChiMachineShape {
        structural_type: id,
        name_field: name_field?,
        is_public_field: is_public_field?,
        parent_machine_field: parent_machine_field?,
        parameters_field: parameters_field?,
        return_type_field: return_type_field?,
        requires_props_field: requires_props_field?,
        ensures_props_field: ensures_props_field?,
        reaches_services_field: reaches_services_field?,
        crashes_causes_field: crashes_causes_field?,
        ranking_field,
        ranking_shape,
        body_stmts_field: body_stmts_field?,
        origin_field,
        origin_shape,
        span_range_shape: span_range_shape?,
        str_id_shape: str_id_shape?,
        machine_id_shape: machine_id_shape?,
        type_id_shape: type_id_shape?,
    })
}

fn match_chi_module_data(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<ChiModuleDataShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 12 {
        return None;
    }
    let mut string_bytes_field = None;
    let mut string_spans = None;
    let mut types = None;
    let mut local_nominals_field = None;
    let mut imported_nominals_field = None;
    let mut imported_machines_field = None;
    let mut terms_field = None;
    let mut props_field = None;
    let mut exprs = None;
    let mut stmts = None;
    let mut machines = None;
    let mut entry_machine = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        match module.identities.text(field.identity)? {
            "string_bytes"
                if string_bytes_field.is_none()
                    && is_shared_byte_field(module, &field.field_type) =>
            {
                string_bytes_field = Some(field.id);
            }
            "string_spans" if string_spans.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let element = shared_element_view_element(module, field_type)?;
                string_spans = Some((field.id, match_chi_span_range(module, element)?));
            }
            "types" if types.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let element = shared_element_view_element(module, field_type)?;
                types = Some((field.id, match_chi_type(module, element)?));
            }
            "local_nominals" if local_nominals_field.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let _ = shared_element_view_element(module, field_type)?;
                local_nominals_field = Some(field.id);
            }
            "imported_nominals" if imported_nominals_field.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let _ = shared_element_view_element(module, field_type)?;
                imported_nominals_field = Some(field.id);
            }
            "imported_machines" if imported_machines_field.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let _ = shared_element_view_element(module, field_type)?;
                imported_machines_field = Some(field.id);
            }
            "terms" if terms_field.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let _ = shared_element_view_element(module, field_type)?;
                terms_field = Some(field.id);
            }
            "props" if props_field.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let _ = shared_element_view_element(module, field_type)?;
                props_field = Some(field.id);
            }
            "exprs" if exprs.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let element = shared_element_view_element(module, field_type)?;
                exprs = Some((field.id, match_chi_expr_node(module, element)?));
            }
            "stmts" if stmts.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let element = shared_element_view_element(module, field_type)?;
                stmts = Some((field.id, match_chi_stmt_node(module, element)?));
            }
            "machines" if machines.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                let element = shared_element_view_element(module, field_type)?;
                machines = Some((field.id, match_chi_machine(module, element)?));
            }
            "entry_machine" if entry_machine.is_none() => {
                let StructuralFieldType::Structural(field_type) = field.field_type else {
                    return None;
                };
                entry_machine = Some((field.id, match_u32_handle_record(module, field_type)?));
            }
            _ => return None,
        }
    }
    let (string_spans_field, string_spans_element) = string_spans?;
    let (types_field, types_element) = types?;
    let (exprs_field, exprs_element) = exprs?;
    let (stmts_field, stmts_element) = stmts?;
    let (machines_field, machines_element) = machines?;
    let (entry_machine_field, entry_machine_shape) = entry_machine?;
    Some(ChiModuleDataShape {
        structural_type: id,
        string_bytes_field: string_bytes_field?,
        string_spans_field,
        string_spans_element,
        types_field,
        types_element,
        local_nominals_field: local_nominals_field?,
        imported_nominals_field: imported_nominals_field?,
        imported_machines_field: imported_machines_field?,
        terms_field: terms_field?,
        props_field: props_field?,
        exprs_field,
        exprs_element,
        stmts_field,
        stmts_element,
        machines_field,
        machines_element,
        entry_machine_field,
        entry_machine_shape,
    })
}

fn match_chi_artifact(module: &TerminalModule, id: StructuralTypeId) -> Option<ChiArtifactShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 2 {
        return None;
    }
    let mut in_memory = None;
    let mut wire_bytes = None;
    for case in cases {
        match module.identities.text(case.identity)? {
            "InMemory" if in_memory.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if field.relevance.is_erased()
                    || module.identities.text(field.identity) != Some("module_data")
                {
                    return None;
                }
                let StructuralFieldType::Structural(module_data_type) = field.field_type else {
                    return None;
                };
                in_memory = Some((
                    case.id,
                    field.id,
                    match_chi_module_data(module, module_data_type)?,
                ));
            }
            "WireBytes" if wire_bytes.is_none() && case.fields.len() == 1 => {
                let field = &case.fields[0];
                if field.relevance.is_erased()
                    || module.identities.text(field.identity) != Some("bytes")
                {
                    return None;
                }
                if !is_shared_byte_field(module, &field.field_type) {
                    return None;
                }
                wire_bytes = Some((case.id, field.id));
            }
            _ => return None,
        }
    }
    let (in_memory, in_memory_module_data, module_data_shape) = in_memory?;
    let (wire_bytes, wire_bytes_bytes) = wire_bytes?;
    Some(ChiArtifactShape {
        structural_type: id,
        in_memory,
        in_memory_module_data,
        module_data_shape,
        wire_bytes,
        wire_bytes_bytes,
    })
}

fn match_compile_chi_request(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<CompileChiRequestShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 3 {
        return None;
    }
    let mut session = None;
    let mut artifact = None;
    let mut require_deterministic_output_field = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        match module.identities.text(field.identity)? {
            "session" if session.is_none() => {
                let StructuralFieldType::Structural(session_type) = field.field_type else {
                    return None;
                };
                session = Some((field.id, match_compiler_session(module, session_type)?));
            }
            "artifact" if artifact.is_none() => {
                let StructuralFieldType::Structural(artifact_type) = field.field_type else {
                    return None;
                };
                artifact = Some((field.id, match_chi_artifact(module, artifact_type)?));
            }
            "require_deterministic_output"
                if require_deterministic_output_field.is_none()
                    && matches!(field.field_type, StructuralFieldType::Scalar(s) if is_bool8_scalar(s)) =>
            {
                require_deterministic_output_field = Some(field.id);
            }
            _ => return None,
        }
    }
    let (session_field, session_shape) = session?;
    let (artifact_field, artifact_shape) = artifact?;
    Some(CompileChiRequestShape {
        structural_type: id,
        session_field,
        session_shape,
        artifact_field,
        artifact_shape,
        require_deterministic_output_field: require_deterministic_output_field?,
    })
}

fn has_exact_compiler_invocation_service(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
) -> bool {
    let [service_id] = boundary.fixed_service_reach.as_slice() else {
        return false;
    };
    let Some(service) = module.service(*service_id) else {
        return false;
    };
    if !service.parents.is_empty()
        || module.identities.text(service.identity)
            != Some(compiler_invocation_service_application())
    {
        return false;
    }
    let mut schemas = module
        .interfaces
        .service_schemas
        .iter()
        .filter(|row| row.application == service.identity);
    let (Some(schema), None) = (schemas.next(), schemas.next()) else {
        return false;
    };
    if module.identities.text(schema.declaration) != Some(compiler_invocation_service_declaration())
    {
        return false;
    }
    let Ok(validated) = module.service_schema(schema.declaration, schema.application) else {
        return false;
    };
    let surface = &validated.surface;
    surface.trait_package_identity.is_none()
        && surface.methods.is_empty()
        && surface.receiver_applications.len() == 1
        && surface.receiver_applications.iter().all(|row| {
            row.trait_package_identity.is_none()
                && row.argument_identities.is_empty()
                && row.lifetime_argument_identities.is_empty()
                && row.requirement_identities.is_empty()
        })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CompilerInvocationOperation {
    OpenSession,
    AdmitChiBytes,
    CompileChiToPsi,
    CompileChiToNative,
    CompileChiToProvider,
}

fn compiler_invocation_operation(path: &str) -> Option<CompilerInvocationOperation> {
    match path {
        "CompilerInvocation::open_session" => Some(CompilerInvocationOperation::OpenSession),
        "CompilerInvocation::admit_chi_bytes" => Some(CompilerInvocationOperation::AdmitChiBytes),
        "CompilerInvocation::compile_chi_to_psi" => {
            Some(CompilerInvocationOperation::CompileChiToPsi)
        }
        "CompilerInvocation::compile_chi_to_native" => {
            Some(CompilerInvocationOperation::CompileChiToNative)
        }
        "CompilerInvocation::compile_chi_to_provider" => {
            Some(CompilerInvocationOperation::CompileChiToProvider)
        }
        _ => None,
    }
}

/// Match `{omega}/compiler/compiler.omg::CompilerInvocation` boundary operations
/// by exact toolchain-authenticated service reach, declaration path, parameter
/// contract, and structural argument/result shapes.
///
/// A user-authored `boundary trait CompilerInvocation` in any user package never
/// carries the pinned `OwnerForm::ToolchainSource(&compiler_revision::COMPILER)`
/// service declaration identity and is therefore never matched.
pub fn hosted_compiler_invocation(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
) -> Option<HostedCompilerInvocationShape> {
    if boundary.role != BoundaryDeclarationRole::Callable
        || boundary.kind != BoundaryRequirementKind::Trait
        || boundary.completion != BoundaryCompletion::NormalReturn
        || boundary.service_reach_is_installation_bound
        || boundary.fixed_service_reach.len() != 1
        || !boundary.crash_routes.is_empty()
        || !boundary.normal_qualifications.is_empty()
        || !boundary.content_guarantees.is_empty()
        || !boundary.program_local_root_introductions.is_empty()
        || !boundary.scalar_parameters.is_empty()
    {
        return None;
    }
    let checked = boundary.declaration.as_ref()?;
    if checked.execution != CheckedBoundaryExecution::Provider {
        return None;
    }
    let BoundaryMachineResult::Structural(result_decl) = &boundary.result else {
        return None;
    };
    if result_decl.multiplicity != StructuralMultiplicity::Unrestricted
        || !result_decl.qualifications.is_empty()
        || !result_decl.projected_qualifications.is_empty()
    {
        return None;
    }
    if checked.source.callable != boundary.identity
        || checked.source.machine != boundary.owner
        || checked.source.specialization.is_some()
        || !checked.method_arguments.is_empty()
    {
        return None;
    }
    let callable = module.identities.text(checked.source.callable)?;
    let operation = if checked.source.machine.identity() == checked.source.callable {
        compiler_invocation_operation(callable)?
    } else {
        let nominal = module.identities.text(checked.source.machine.identity())?;
        let path = application_identity::type_identity::declared_callable_path(callable, nominal)?;
        compiler_invocation_operation(&path)?
    };
    if !has_exact_compiler_invocation_service(module, boundary) {
        return None;
    }
    let plain_param = |param: &terminal_psi::StructuralParameterDeclaration,
                       expected_access: StructuralAccess| {
        param.access == expected_access
            && param.multiplicity == StructuralMultiplicity::Unrestricted
            && param.qualifications.is_empty()
            && param.projected_qualifications.is_empty()
            && param.additional_input_qualifications.is_empty()
    };
    match operation {
        CompilerInvocationOperation::OpenSession => {
            if boundary.parameter_order != [BoundaryParameterKind::Structural] {
                return None;
            }
            let [target_param] = boundary.structural_parameters.as_slice() else {
                return None;
            };
            if !plain_param(target_param, StructuralAccess::Owned) {
                return None;
            }
            let target = match_target_environment(module, target_param.structural_type)?;
            let result = match_compiler_session(module, result_decl.structural_type)?;
            Some(HostedCompilerInvocationShape::OpenSession { target, result })
        }
        CompilerInvocationOperation::AdmitChiBytes => {
            if boundary.parameter_order
                != [
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                ]
            {
                return None;
            }
            let [
                session_param,
                chi_bytes_param,
                diagnostics_param,
                diagnostic_text_param,
            ] = boundary.structural_parameters.as_slice()
            else {
                return None;
            };
            if !plain_param(session_param, StructuralAccess::Owned)
                || !plain_param(chi_bytes_param, StructuralAccess::SharedBorrow)
                || !plain_param(diagnostics_param, StructuralAccess::MutableBorrow)
                || !plain_param(diagnostic_text_param, StructuralAccess::MutableBorrow)
                || !is_shared_byte_view(module, chi_bytes_param.structural_type)
                || !is_mutable_byte_view(module, diagnostic_text_param.structural_type)
            {
                return None;
            }
            let session = match_compiler_session(module, session_param.structural_type)?;
            let diag_element =
                mutable_element_view_element(module, diagnostics_param.structural_type)?;
            let diagnostic = match_compile_diagnostic(module, diag_element)?;
            let result = match_compile_result(module, result_decl.structural_type)?;
            Some(HostedCompilerInvocationShape::AdmitChiBytes {
                session,
                diagnostic,
                result,
            })
        }
        CompilerInvocationOperation::CompileChiToPsi
        | CompilerInvocationOperation::CompileChiToNative => {
            if boundary.parameter_order
                != [
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                ]
            {
                return None;
            }
            let [
                request_param,
                output_param,
                diagnostics_param,
                diagnostic_text_param,
            ] = boundary.structural_parameters.as_slice()
            else {
                return None;
            };
            let owned_request_param = request_param.access == StructuralAccess::Owned
                && matches!(
                    request_param.multiplicity,
                    StructuralMultiplicity::Affine | StructuralMultiplicity::Unrestricted
                )
                && request_param.qualifications.is_empty()
                && request_param.projected_qualifications.is_empty()
                && request_param.additional_input_qualifications.is_empty();
            if !owned_request_param
                || !plain_param(output_param, StructuralAccess::MutableBorrow)
                || !plain_param(diagnostics_param, StructuralAccess::MutableBorrow)
                || !plain_param(diagnostic_text_param, StructuralAccess::MutableBorrow)
                || !is_mutable_byte_view(module, output_param.structural_type)
                || !is_mutable_byte_view(module, diagnostic_text_param.structural_type)
            {
                return None;
            }
            let request = match_compile_chi_request(module, request_param.structural_type)?;
            let diag_element =
                mutable_element_view_element(module, diagnostics_param.structural_type)?;
            let diagnostic = match_compile_diagnostic(module, diag_element)?;
            let result = match_compile_result(module, result_decl.structural_type)?;
            match operation {
                CompilerInvocationOperation::CompileChiToPsi => {
                    Some(HostedCompilerInvocationShape::CompileChiToPsi {
                        request,
                        diagnostic,
                        result,
                    })
                }
                CompilerInvocationOperation::CompileChiToNative => {
                    Some(HostedCompilerInvocationShape::CompileChiToNative {
                        request,
                        diagnostic,
                        result,
                    })
                }
                CompilerInvocationOperation::OpenSession
                | CompilerInvocationOperation::AdmitChiBytes
                | CompilerInvocationOperation::CompileChiToProvider => unreachable!(),
            }
        }
        CompilerInvocationOperation::CompileChiToProvider => {
            if boundary.parameter_order
                != [
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                ]
            {
                return None;
            }
            let [
                request_param,
                native_output_param,
                description_output_param,
                diagnostics_param,
                diagnostic_text_param,
            ] = boundary.structural_parameters.as_slice()
            else {
                return None;
            };
            let owned_request_param = request_param.access == StructuralAccess::Owned
                && matches!(
                    request_param.multiplicity,
                    StructuralMultiplicity::Affine | StructuralMultiplicity::Unrestricted
                )
                && request_param.qualifications.is_empty()
                && request_param.projected_qualifications.is_empty()
                && request_param.additional_input_qualifications.is_empty();
            if !owned_request_param
                || !plain_param(native_output_param, StructuralAccess::MutableBorrow)
                || !plain_param(description_output_param, StructuralAccess::MutableBorrow)
                || !plain_param(diagnostics_param, StructuralAccess::MutableBorrow)
                || !plain_param(diagnostic_text_param, StructuralAccess::MutableBorrow)
                || !is_mutable_byte_view(module, native_output_param.structural_type)
                || !is_mutable_byte_view(module, description_output_param.structural_type)
                || !is_mutable_byte_view(module, diagnostic_text_param.structural_type)
            {
                return None;
            }
            let request = match_compile_chi_request(module, request_param.structural_type)?;
            let diag_element =
                mutable_element_view_element(module, diagnostics_param.structural_type)?;
            let diagnostic = match_compile_diagnostic(module, diag_element)?;
            let result = match_compile_provider_result(module, result_decl.structural_type)?;
            Some(HostedCompilerInvocationShape::CompileChiToProvider {
                request,
                diagnostic,
                result,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn operation_matching_requires_exact_compiler_invocation_paths() {
        assert_eq!(
            compiler_invocation_operation("CompilerInvocation::open_session"),
            Some(CompilerInvocationOperation::OpenSession)
        );
        assert_eq!(
            compiler_invocation_operation("CompilerInvocation::admit_chi_bytes"),
            Some(CompilerInvocationOperation::AdmitChiBytes)
        );
        assert_eq!(
            compiler_invocation_operation("CompilerInvocation::compile_chi_to_psi"),
            Some(CompilerInvocationOperation::CompileChiToPsi)
        );
        assert_eq!(
            compiler_invocation_operation("CompilerInvocation::compile_chi_to_native"),
            Some(CompilerInvocationOperation::CompileChiToNative)
        );
        assert_eq!(
            compiler_invocation_operation("CompilerInvocation::compile_chi_to_provider"),
            Some(CompilerInvocationOperation::CompileChiToProvider)
        );
        assert_eq!(
            compiler_invocation_operation("Fake::CompilerInvocation::open_session"),
            None
        );
        assert_eq!(
            compiler_invocation_operation("CompilerInvocation::unknown"),
            None
        );
    }

    #[test]
    fn compiler_service_declaration_uses_pinned_compiler_revision() {
        let decl = compiler_invocation_service_declaration();
        assert!(decl.contains("CompilerInvocation"));
        assert!(!decl.is_empty());
    }
}
