// Recognizes portable `ProgramLauncher` boundary operations (`launch_program` / `launch_captured`) for interpreted Psi runtime hosting by exact `ProgramLaunch` service reach, declaration path, parameter contract, and `RunResult` / `CapturedRunResult` shapes.

use semantic_vocabulary::{
    BoundaryCompletion, BoundaryRequirementKind, IntegerSign, IntegerType, ScalarType,
    StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use std::sync::OnceLock;
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, ByteSequenceCarrier,
    CheckedBoundaryExecution, StructuralAccess, StructuralFieldType, StructuralMultiplicity,
    StructuralTypeShape, TerminalModule,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunResultShape {
    pub structural_type: StructuralTypeId,
    pub not_run: StructuralCaseId,
    pub exited: StructuralCaseId,
    pub exited_status: StructuralFieldId,
    pub start_failed: StructuralCaseId,
    pub abnormal_exit: StructuralCaseId,
    pub timed_out: StructuralCaseId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CapturedRunResultShape {
    pub structural_type: StructuralTypeId,
    pub outcome_field: StructuralFieldId,
    pub outcome_shape: RunResultShape,
    pub stdout_len: StructuralFieldId,
    pub stderr_len: StructuralFieldId,
    pub stdout_truncated: StructuralFieldId,
    pub stderr_truncated: StructuralFieldId,
    pub elapsed_ns: StructuralFieldId,
    pub cpu_ns: StructuralFieldId,
    pub peak_rss_bytes: StructuralFieldId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostedProgramLauncherShape {
    LaunchProgram(RunResultShape),
    LaunchCaptured(CapturedRunResultShape),
    LaunchCapturedWithEnv(CapturedRunResultShape),
}

fn core_program_launch_service_declaration() -> &'static str {
    use application_identity::type_identity::encoding::{CoordinateTag, atom, byte_atom, compound};
    use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
    use language_core::bundled_files::core_revision;

    static DECLARATION: OnceLock<String> = OnceLock::new();
    DECLARATION.get_or_init(|| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, &core_revision::PROGRAM_LAUNCH),
                atom(CoordinateTag::Path, "ProgramLaunch"),
            ],
        )
    })
}

fn core_program_launch_service_application() -> &'static str {
    static APPLICATION: OnceLock<String> = OnceLock::new();
    APPLICATION.get_or_init(|| terminal_psi::core_marker_service_application("ProgramLaunch"))
}

fn is_u64_scalar(scalar: ScalarType) -> bool {
    IntegerType::new(IntegerSign::Unsigned, 64)
        .is_ok_and(|u64_ty| scalar == ScalarType::Integer(u64_ty))
}

fn is_u32_scalar(scalar: ScalarType) -> bool {
    IntegerType::new(IntegerSign::Unsigned, 32)
        .is_ok_and(|u32_ty| scalar == ScalarType::Integer(u32_ty))
}

fn is_shared_byte_view(module: &TerminalModule, type_id: StructuralTypeId) -> bool {
    matches!(
        module.structural_type(type_id).map(|decl| &decl.shape),
        Some(StructuralTypeShape::ByteSequence(carrier)) if carrier.is_shared_readable_view()
    )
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

fn is_byte_view_slice(module: &TerminalModule, type_id: StructuralTypeId) -> bool {
    let Some(decl) = module.structural_type(type_id) else {
        return false;
    };
    let StructuralTypeShape::ElementView { element, access } = decl.shape else {
        return false;
    };
    matches!(access, None | Some(StructuralAccess::SharedBorrow))
        && is_shared_byte_view(module, element)
}

fn match_run_result(module: &TerminalModule, id: StructuralTypeId) -> Option<RunResultShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    if cases.len() != 5 {
        return None;
    }
    let mut not_run = None;
    let mut exited = None;
    let mut start_failed = None;
    let mut abnormal_exit = None;
    let mut timed_out = None;
    for case in cases {
        match module.identities.text(case.identity)? {
            "NotRun" if not_run.is_none() && case.fields.is_empty() => not_run = Some(case.id),
            "Exited" if exited.is_none() => {
                let [status] = case.fields.as_slice() else {
                    return None;
                };
                if status.relevance.is_erased()
                    || module.identities.text(status.identity) != Some("status")
                    || !matches!(status.field_type, StructuralFieldType::Scalar(scalar) if is_u32_scalar(scalar))
                {
                    return None;
                }
                exited = Some((case.id, status.id));
            }
            "StartFailed" if start_failed.is_none() && case.fields.is_empty() => {
                start_failed = Some(case.id);
            }
            "AbnormalExit" if abnormal_exit.is_none() && case.fields.is_empty() => {
                abnormal_exit = Some(case.id);
            }
            "TimedOut" if timed_out.is_none() && case.fields.is_empty() => {
                timed_out = Some(case.id);
            }
            _ => return None,
        }
    }
    let (exited, exited_status) = exited?;
    Some(RunResultShape {
        structural_type: id,
        not_run: not_run?,
        exited,
        exited_status,
        start_failed: start_failed?,
        abnormal_exit: abnormal_exit?,
        timed_out: timed_out?,
    })
}

fn match_captured_run_result(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<CapturedRunResultShape> {
    let declaration = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return None;
    };
    if fields.len() != 8 {
        return None;
    }
    let mut outcome = None;
    let mut stdout_len = None;
    let mut stderr_len = None;
    let mut stdout_truncated = None;
    let mut stderr_truncated = None;
    let mut elapsed_ns = None;
    let mut cpu_ns = None;
    let mut peak_rss_bytes = None;
    for field in fields {
        if field.relevance.is_erased() {
            return None;
        }
        let is_u64 = matches!(field.field_type, StructuralFieldType::Scalar(scalar) if is_u64_scalar(scalar));
        let is_bool = matches!(
            field.field_type,
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        );
        match module.identities.text(field.identity)? {
            "outcome" if outcome.is_none() => {
                let StructuralFieldType::Structural(outcome_type) = field.field_type else {
                    return None;
                };
                outcome = Some((field.id, match_run_result(module, outcome_type)?));
            }
            "stdout_len" if stdout_len.is_none() && is_u64 => stdout_len = Some(field.id),
            "stderr_len" if stderr_len.is_none() && is_u64 => stderr_len = Some(field.id),
            "stdout_truncated" if stdout_truncated.is_none() && is_bool => {
                stdout_truncated = Some(field.id);
            }
            "stderr_truncated" if stderr_truncated.is_none() && is_bool => {
                stderr_truncated = Some(field.id);
            }
            "elapsed_ns" if elapsed_ns.is_none() && is_u64 => elapsed_ns = Some(field.id),
            "cpu_ns" if cpu_ns.is_none() && is_u64 => cpu_ns = Some(field.id),
            "peak_rss_bytes" if peak_rss_bytes.is_none() && is_u64 => {
                peak_rss_bytes = Some(field.id);
            }
            _ => return None,
        }
    }
    let (outcome_field, outcome_shape) = outcome?;
    Some(CapturedRunResultShape {
        structural_type: id,
        outcome_field,
        outcome_shape,
        stdout_len: stdout_len?,
        stderr_len: stderr_len?,
        stdout_truncated: stdout_truncated?,
        stderr_truncated: stderr_truncated?,
        elapsed_ns: elapsed_ns?,
        cpu_ns: cpu_ns?,
        peak_rss_bytes: peak_rss_bytes?,
    })
}

fn has_exact_program_launch_service(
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
            != Some(core_program_launch_service_application())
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
    if module.identities.text(schema.declaration) != Some(core_program_launch_service_declaration())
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

#[derive(Debug, PartialEq, Eq)]
enum LaunchOperation {
    Program,
    Captured,
    CapturedWithEnv,
}

fn launch_operation(path: &str) -> Option<LaunchOperation> {
    match path {
        "ProgramLauncher::launch_program" => Some(LaunchOperation::Program),
        "ProgramLauncher::launch_captured" => Some(LaunchOperation::Captured),
        "ProgramLauncher::launch_captured_with_env" => Some(LaunchOperation::CapturedWithEnv),
        _ => None,
    }
}

#[test]
fn launch_requires_the_complete_trait_path() {
    assert_eq!(
        launch_operation("ProgramLauncher::launch_program"),
        Some(LaunchOperation::Program)
    );
    assert_eq!(
        launch_operation("ProgramLauncher::launch_captured"),
        Some(LaunchOperation::Captured)
    );
    assert_eq!(
        launch_operation("ProgramLauncher::launch_captured_with_env"),
        Some(LaunchOperation::CapturedWithEnv)
    );
    assert_eq!(
        launch_operation("Other::ProgramLauncher::launch_program"),
        None
    );
    assert_eq!(
        launch_operation("Other::ProgramLauncher::launch_captured"),
        None
    );
    assert_eq!(
        launch_operation("Other::ProgramLauncher::launch_captured_with_env"),
        None
    );
}

#[test]
fn byte_view_checks_enforce_shared_and_mutable_access() {
    use semantic_vocabulary::MachineId;
    use terminal_psi::{StructuralTypeDeclaration, TerminalIdentityIndex};

    let make_view = |id: u64, access: Option<StructuralAccess>| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: StructuralTypeId::new(id).unwrap(),
        identity: TerminalIdentityIndex(id as u32),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }),
        scalar_restriction: None,
    };

    let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    module.types.structural_types = vec![
        make_view(1, None),
        make_view(2, Some(StructuralAccess::SharedBorrow)),
        make_view(3, Some(StructuralAccess::MutableBorrow)),
        make_view(4, Some(StructuralAccess::WriteOnlyBorrow)),
    ];
    let canon = StructuralTypeId::new(1).unwrap();
    let shared = StructuralTypeId::new(2).unwrap();
    let mutable = StructuralTypeId::new(3).unwrap();
    let write_only = StructuralTypeId::new(4).unwrap();

    assert!(is_shared_byte_view(&module, canon));
    assert!(is_shared_byte_view(&module, shared));
    assert!(!is_shared_byte_view(&module, mutable));
    assert!(!is_shared_byte_view(&module, write_only));

    assert!(is_mutable_byte_view(&module, canon));
    assert!(!is_mutable_byte_view(&module, shared));
    assert!(is_mutable_byte_view(&module, mutable));
    assert!(!is_mutable_byte_view(&module, write_only));
}

/// Match `ProgramLauncher::launch_program` or `ProgramLauncher::launch_captured`
/// by exact `core/program_launch.omg::ProgramLaunch` service reach, declaration
/// path, parameter contract, and `RunResult` / `CapturedRunResult` result shape.
pub fn hosted_program_launcher(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
) -> Option<HostedProgramLauncherShape> {
    if boundary.role != terminal_psi::BoundaryDeclarationRole::Callable
        || boundary.kind != BoundaryRequirementKind::Trait
        || boundary.completion != BoundaryCompletion::NormalReturn
        || boundary.service_reach_is_installation_bound
        || boundary.fixed_service_reach.len() != 1
        || !boundary.crash_routes.is_empty()
        || !boundary.normal_qualifications.is_empty()
        || !boundary.content_guarantees.is_empty()
        || !boundary.program_local_root_introductions.is_empty()
    {
        return None;
    }
    let checked = boundary.declaration.as_ref()?;
    if checked.execution != CheckedBoundaryExecution::Provider {
        return None;
    }
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).ok()?);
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
        launch_operation(callable)?
    } else {
        let nominal = module.identities.text(checked.source.machine.identity())?;
        let path = application_identity::type_identity::declared_callable_path(callable, nominal)?;
        launch_operation(&path)?
    };
    if !has_exact_program_launch_service(module, boundary) {
        return None;
    }
    let valid_shared_bytes = |param: &terminal_psi::StructuralParameterDeclaration| {
        param.access == StructuralAccess::SharedBorrow
            && param.multiplicity == StructuralMultiplicity::Unrestricted
            && param.qualifications.is_empty()
            && param.projected_qualifications.is_empty()
            && param.additional_input_qualifications.is_empty()
            && is_shared_byte_view(module, param.structural_type)
    };
    let valid_byte_view_slice = |param: &terminal_psi::StructuralParameterDeclaration| {
        param.access == StructuralAccess::SharedBorrow
            && param.multiplicity == StructuralMultiplicity::Unrestricted
            && param.qualifications.is_empty()
            && param.projected_qualifications.is_empty()
            && param.additional_input_qualifications.is_empty()
            && is_byte_view_slice(module, param.structural_type)
    };
    let valid_mutable_bytes = |param: &terminal_psi::StructuralParameterDeclaration| {
        param.access == StructuralAccess::MutableBorrow
            && param.multiplicity == StructuralMultiplicity::Unrestricted
            && param.qualifications.is_empty()
            && param.projected_qualifications.is_empty()
            && param.additional_input_qualifications.is_empty()
            && is_mutable_byte_view(module, param.structural_type)
    };
    match operation {
        LaunchOperation::Program => {
            if boundary.scalar_parameters != [u64_scalar]
                || boundary.parameter_order
                    != [
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Scalar,
                    ]
            {
                return None;
            }
            let [path_param, args_param] = boundary.structural_parameters.as_slice() else {
                return None;
            };
            if !valid_shared_bytes(path_param) || !valid_byte_view_slice(args_param) {
                return None;
            }
            let shape = match_run_result(module, result_decl.structural_type)?;
            Some(HostedProgramLauncherShape::LaunchProgram(shape))
        }
        LaunchOperation::Captured => {
            if boundary.scalar_parameters != [u64_scalar]
                || boundary.parameter_order
                    != [
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Scalar,
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Structural,
                    ]
            {
                return None;
            }
            let [path_param, args_param, stdout_param, stderr_param] =
                boundary.structural_parameters.as_slice()
            else {
                return None;
            };
            if !valid_shared_bytes(path_param)
                || !valid_byte_view_slice(args_param)
                || !valid_mutable_bytes(stdout_param)
                || !valid_mutable_bytes(stderr_param)
            {
                return None;
            }
            let shape = match_captured_run_result(module, result_decl.structural_type)?;
            Some(HostedProgramLauncherShape::LaunchCaptured(shape))
        }
        LaunchOperation::CapturedWithEnv => {
            let [clear_env_scalar, timeout_scalar] = boundary.scalar_parameters.as_slice() else {
                return None;
            };
            if *clear_env_scalar != ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                || *timeout_scalar != u64_scalar
                || boundary.parameter_order
                    != [
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Scalar,
                        BoundaryParameterKind::Scalar,
                        BoundaryParameterKind::Structural,
                        BoundaryParameterKind::Structural,
                    ]
            {
                return None;
            }
            let [
                path_param,
                args_param,
                env_param,
                cwd_param,
                stdout_param,
                stderr_param,
            ] = boundary.structural_parameters.as_slice()
            else {
                return None;
            };
            if !valid_shared_bytes(path_param)
                || !valid_byte_view_slice(args_param)
                || !valid_byte_view_slice(env_param)
                || !valid_shared_bytes(cwd_param)
                || !valid_mutable_bytes(stdout_param)
                || !valid_mutable_bytes(stderr_param)
            {
                return None;
            }
            let shape = match_captured_run_result(module, result_decl.structural_type)?;
            Some(HostedProgramLauncherShape::LaunchCapturedWithEnv(shape))
        }
    }
}
