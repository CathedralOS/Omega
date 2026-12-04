//! Recognize the portable `ProgramLauncher` boundary trait operations from
//! `source/library/system/program_launch.omg` for Psi runtime hosting.
//!
//! Only interpreted Psi execution (`omega run`) hosts `ProgramLauncher`; native
//! compilation continues to refuse it until a native provider is selected.
//! Recognition checks exact `core/program_launch.omg::ProgramLaunch` service
//! reach, declaration path, parameter order/access/carriers, and exact
//! `RunResult` / `CapturedRunResult` structural shapes.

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

fn is_byte_view(module: &TerminalModule, ty: StructuralTypeId) -> bool {
    matches!(
        module.structural_type(ty).map(|decl| &decl.shape),
        Some(StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BorrowedView { .. }
        ))
    )
}

fn is_byte_view_slice(module: &TerminalModule, ty: StructuralTypeId) -> bool {
    let Some(decl) = module.structural_type(ty) else {
        return false;
    };
    let StructuralTypeShape::ElementView { element, access } = decl.shape else {
        return false;
    };
    matches!(access, None | Some(StructuralAccess::SharedBorrow)) && is_byte_view(module, element)
}

fn match_run_result(module: &TerminalModule, id: StructuralTypeId) -> Option<RunResultShape> {
    let decl = module.structural_type(id)?;
    let StructuralTypeShape::Sum { cases } = &decl.shape else {
        return None;
    };
    if cases.len() != 5 {
        return None;
    }
    let find_case = |name: &str| {
        cases
            .iter()
            .find(|case| module.identities.text(case.identity) == Some(name))
    };
    let not_run = find_case("NotRun")?;
    let exited = find_case("Exited")?;
    let start_failed = find_case("StartFailed")?;
    let abnormal_exit = find_case("AbnormalExit")?;
    let timed_out = find_case("TimedOut")?;
    if !not_run.fields.is_empty()
        || !start_failed.fields.is_empty()
        || !abnormal_exit.fields.is_empty()
        || !timed_out.fields.is_empty()
    {
        return None;
    }
    let [status] = exited.fields.as_slice() else {
        return None;
    };
    if module.identities.text(status.identity) != Some("status")
        || !matches!(status.field_type, StructuralFieldType::Scalar(s) if is_u32_scalar(s))
    {
        return None;
    }
    Some(RunResultShape {
        structural_type: id,
        not_run: not_run.id,
        exited: exited.id,
        exited_status: status.id,
        start_failed: start_failed.id,
        abnormal_exit: abnormal_exit.id,
        timed_out: timed_out.id,
    })
}

fn match_captured_run_result(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<CapturedRunResultShape> {
    let decl = module.structural_type(id)?;
    let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
        return None;
    };
    if fields.len() != 8 {
        return None;
    }
    let find_field = |name: &str| {
        fields
            .iter()
            .find(|field| module.identities.text(field.identity) == Some(name))
    };
    let outcome = find_field("outcome")?;
    let StructuralFieldType::Structural(outcome_type) = outcome.field_type else {
        return None;
    };
    let outcome_shape = match_run_result(module, outcome_type)?;
    let u64_field = |name: &str| {
        let field = find_field(name)?;
        matches!(field.field_type, StructuralFieldType::Scalar(s) if is_u64_scalar(s))
            .then_some(field.id)
    };
    let bool_field = |name: &str| {
        let field = find_field(name)?;
        matches!(
            field.field_type,
            StructuralFieldType::Scalar(ScalarType::Boolean)
        )
        .then_some(field.id)
    };
    Some(CapturedRunResultShape {
        structural_type: id,
        outcome_field: outcome.id,
        outcome_shape,
        stdout_len: u64_field("stdout_len")?,
        stderr_len: u64_field("stderr_len")?,
        stdout_truncated: bool_field("stdout_truncated")?,
        stderr_truncated: bool_field("stderr_truncated")?,
        elapsed_ns: u64_field("elapsed_ns")?,
        cpu_ns: u64_field("cpu_ns")?,
        peak_rss_bytes: u64_field("peak_rss_bytes")?,
    })
}

fn has_exact_program_launch_service(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
) -> bool {
    let [service_id] = boundary.fixed_service_reach.as_slice() else {
        return false;
    };
    let Some(service) = module
        .interfaces
        .services
        .iter()
        .find(|service| service.id == *service_id)
    else {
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
        || !boundary.crash_routes.is_empty()
        || !boundary.normal_qualifications.is_empty()
        || !boundary.content_guarantees.is_empty()
        || !boundary.program_local_root_introductions.is_empty()
        || !has_exact_program_launch_service(module, boundary)
    {
        return None;
    }
    let checked = boundary.declaration.as_ref()?;
    if checked.execution != CheckedBoundaryExecution::Provider {
        return None;
    }
    let display = application_identity::type_identity::callable_display_path(
        module.identities.text(boundary.identity)?,
    );
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).ok()?);
    if boundary.scalar_parameters != [u64_scalar] {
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
    let valid_common_params =
        |p0: &terminal_psi::StructuralParameterDeclaration,
         p1: &terminal_psi::StructuralParameterDeclaration| {
            p0.access == StructuralAccess::SharedBorrow
                && p0.multiplicity == StructuralMultiplicity::Unrestricted
                && p0.qualifications.is_empty()
                && p0.projected_qualifications.is_empty()
                && is_byte_view(module, p0.structural_type)
                && p1.access == StructuralAccess::SharedBorrow
                && p1.multiplicity == StructuralMultiplicity::Unrestricted
                && p1.qualifications.is_empty()
                && p1.projected_qualifications.is_empty()
                && is_byte_view_slice(module, p1.structural_type)
        };
    let is_launch_program = display.as_ref() == "ProgramLauncher::launch_program"
        || display
            .as_ref()
            .ends_with("::ProgramLauncher::launch_program");
    if is_launch_program {
        if boundary.parameter_order
            != [
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Scalar,
            ]
        {
            return None;
        }
        let [p0, p1] = boundary.structural_parameters.as_slice() else {
            return None;
        };
        if !valid_common_params(p0, p1) {
            return None;
        }
        let shape = match_run_result(module, result_decl.structural_type)?;
        return Some(HostedProgramLauncherShape::LaunchProgram(shape));
    }
    let is_launch_captured = display.as_ref() == "ProgramLauncher::launch_captured"
        || display
            .as_ref()
            .ends_with("::ProgramLauncher::launch_captured");
    if is_launch_captured {
        if boundary.parameter_order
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
        let [p0, p1, p2, p3] = boundary.structural_parameters.as_slice() else {
            return None;
        };
        if !valid_common_params(p0, p1) {
            return None;
        }
        for mutable_buf in [p2, p3] {
            if mutable_buf.access != StructuralAccess::MutableBorrow
                || mutable_buf.multiplicity != StructuralMultiplicity::Unrestricted
                || !mutable_buf.qualifications.is_empty()
                || !mutable_buf.projected_qualifications.is_empty()
                || !is_byte_view(module, mutable_buf.structural_type)
            {
                return None;
            }
        }
        let shape = match_captured_run_result(module, result_decl.structural_type)?;
        return Some(HostedProgramLauncherShape::LaunchCaptured(shape));
    }
    None
}
