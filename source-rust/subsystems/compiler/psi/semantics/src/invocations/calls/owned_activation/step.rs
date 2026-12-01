//! A step invokes only the worker that issued this ready owner. The result
//! returns its backing on completion or a suspended owner of that same worker.
use application_identity::conformance_identity::{
    MachineOperandSelectionIdentity as Operand, requirement_application_commitment,
};
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{
    BoundaryMachineId, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, ClosedReachArgument,
    StructuralAccess, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralTypeShape, TerminalActivationStorage, TerminalMachineResult, TerminalModule,
    TerminalPreparedActivationEntry,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StepShape {
    pub selected: TerminalPreparedActivationEntry,
    pub ready_owner: StructuralTypeId,
    pub result: StructuralTypeId,
    pub returned: StructuralCaseId,
    pub value: StructuralFieldId,
    pub retained: StructuralFieldId,
    pub parked: StructuralCaseId,
    pub owner: StructuralFieldId,
    pub suspended_owner: StructuralTypeId,
}

/// `preparation` comes from the execution owner, not from a search for
/// workers with compatible signatures. This query supplies no storage.
pub fn step_shape(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    preparation: BoundaryMachineId,
) -> Result<StepShape, &'static str> {
    let prepare = module
        .boundary_machine(preparation)
        .ok_or("step's preparation is absent")?;
    let prepared = super::prepare_shape(module, prepare)?;
    let selected = prepared.selected;
    let checked = boundary
        .declaration
        .as_ref()
        .ok_or("step needs a checked declaration")?;
    let source = &checked.source;
    let closed = source
        .specialization
        .as_ref()
        .ok_or("step needs a closed worker")?;
    let text = |id| {
        module
            .identities
            .text(id)
            .filter(|s| !s.is_empty())
            .ok_or("step has an absent identity")
    };
    let (expected_owner, expected_entry, requires_progress, expected_storage) = match checked
        .execution
    {
        terminal_psi::CheckedBoundaryExecution::OwnedActivation(ActivationOperation::StepFixed) => {
            (
                "step_fixed",
                "step_fixed::entry",
                false,
                TerminalActivationStorage::Fixed,
            )
        }
        terminal_psi::CheckedBoundaryExecution::OwnedActivation(
            ActivationOperation::StepFixedProgress,
        ) => (
            "step_fixed_progress",
            "step_fixed_progress::entry",
            true,
            TerminalActivationStorage::Fixed,
        ),
        terminal_psi::CheckedBoundaryExecution::OwnedActivation(ActivationOperation::StepSplit) => {
            (
                "step_split",
                "step_split::entry",
                false,
                TerminalActivationStorage::Split,
            )
        }
        _ => return Err("step differs from its sealed core declaration"),
    };
    if selected.storage != expected_storage {
        return Err("step operation cannot consume another storage plan");
    }
    if boundary.kind != terminal_psi::BoundaryRequirementKind::Machine
        || boundary.completion != terminal_psi::BoundaryCompletion::NormalReturn
        || boundary.owning_service.is_some()
        || boundary.service_reach_is_installation_bound
        || boundary.attachment.is_some()
        || boundary.numeric_intrinsic.is_some()
        || !super::only_declared_inputs(boundary)
        || text(closed.template.identity())? != super::source_owner(expected_owner)
        || text(closed.template_entry.identity())? != super::source_owner(expected_entry)
        || closed.capture.is_some()
        || source.machine != boundary.owner
        || source.callable != boundary.identity
        || checked.service_declaration != source.contract
        || source.published_may_suspend
        || !source.published_may_block
        || boundary.unconditional_termination != requires_progress
    {
        return Err("step differs from its sealed core declaration");
    }
    let [
        ClosedReachArgument::Type(args),
        ClosedReachArgument::Type(out),
        worker @ ClosedReachArgument::Machine { identity, .. },
    ] = checked.method_arguments.as_slice()
    else {
        return Err("step needs the exact argument, result and worker binders");
    };
    let operands = [
        Operand::Type(text(*args)?.into()),
        Operand::Type(text(*out)?.into()),
        Operand::Machine(text(*identity)?.into()),
    ];
    if requirement_application_commitment(text(closed.template_callable)?, &operands)?
        != closed.commitment
        || prepare
            .declaration
            .as_ref()
            .and_then(|d| d.method_arguments.get(..3))
            != Some(checked.method_arguments.as_slice())
    {
        return Err("step and preparation selected different applications");
    }
    let owner = match (expected_storage, source.parameter_types.as_slice()) {
        (TerminalActivationStorage::Fixed, [owner]) => *owner,
        (TerminalActivationStorage::Split, [owner, _]) => *owner,
        _ => return Err("step needs the declared ready owner"),
    };
    if !super::declares_worker(
        module,
        prepared.selected,
        owner,
        "ReadyActivation",
        1,
        None,
    )? || !super::declares_worker(
        module,
        prepared.selected,
        source.result_type,
        "ActivationStep",
        1,
        None,
    )? {
        return Err("step changed the declared worker or storage of its input or result");
    }
    let body = worker
        .checked_body(module, selected.entry_machine)
        .ok_or("step selected a different worker body")?;
    if !effects_covered(boundary, &body.contract) {
        return Err("step does not cover the worker's published effects");
    }
    if requires_progress {
        super::verify_per_step_progress(module, selected.entry_machine)?;
    }
    let input = match (expected_storage, boundary.structural_parameters.as_slice()) {
        (TerminalActivationStorage::Fixed, [input])
            if boundary.parameter_order == [BoundaryParameterKind::Structural] =>
        {
            input
        }
        (TerminalActivationStorage::Split, [input, execution])
            if boundary.parameter_order
                == [
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                ] =>
        {
            if execution.position != 1
                || execution.access != StructuralAccess::MutableBorrow
                || !execution.qualifications.is_empty()
                || !execution.projected_qualifications.is_empty()
                || !execution.additional_input_qualifications.is_empty()
                || !is_mutable_byte_slice(module, execution.structural_type)
            {
                return Err("step_split requires a mutable byte slice for execution backing");
            }
            input
        }
        _ => return Err("step consumes one ready owner"),
    };
    if !boundary.scalar_parameters.is_empty()
        || input.position != 0
        || input.access != StructuralAccess::Owned
        || input.multiplicity != StructuralMultiplicity::Linear
        || input.structural_type != prepared.owner_type
        || !input.qualifications.is_empty()
        || !input.projected_qualifications.is_empty()
        || !input.additional_input_qualifications.is_empty()
    {
        return Err("step must consume this preparation's exact ready owner");
    }
    let BoundaryMachineResult::Structural(output) = &boundary.result else {
        return Err("step must return its outcome");
    };
    let result = module
        .structural_type(output.structural_type)
        .ok_or("step's result type is absent")?;
    let StructuralTypeShape::Sum { cases } = &result.shape else {
        return Err("step must return its declared cases");
    };
    if text(result.declaration_identity)? != "toolchain::ActivationStep"
        || cases.len() != 2
        || output.multiplicity != result.multiplicity
        || !output.qualifications.is_empty()
        || !output.projected_qualifications.is_empty()
    {
        return Err("step has a foreign or incomplete result");
    }
    let case = |name| {
        cases
            .iter()
            .find(|case| text(case.declaration_identity) == Ok(name))
            .ok_or("step is missing a declared case")
    };
    let returned = case("toolchain::ActivationStep::Returned")?;
    let parked = case("toolchain::ActivationStep::Parked")?;
    if returned.fields.len() != 2 || parked.fields.len() != 1 {
        return Err("step changed a case's fields");
    }
    let field = |fields: &[StructuralFieldDeclaration], name| {
        fields
            .iter()
            .position(|f| text(f.declaration_identity) == Ok(name) && f.storage.is_none())
            .ok_or("step is missing a declared runtime field")
    };
    let value = &returned.fields[field(
        &returned.fields,
        "toolchain::ActivationStep::Returned::value",
    )?];
    let retained = &returned.fields[field(
        &returned.fields,
        "toolchain::ActivationStep::Returned::retained",
    )?];
    let owner = &parked.fields[field(&parked.fields, "toolchain::ActivationStep::Parked::owner")?];
    let original = module
        .structural_type(prepared.result)
        .and_then(|ty| {
            ty.shape.fields_with_case().find(|(case, f)| {
                case.is_some_and(|c| c.id == prepared.rejected) && f.id == prepared.retained
            })
        })
        .map(|(_, f)| f)
        .ok_or("preparation's retained field is absent")?;
    if retained.relevance.is_erased()
        || owner.relevance.is_erased()
        || retained.field_type != original.field_type
        || retained.inline_carrier != original.inline_carrier
    {
        return Err("step changed the retained backing carrier");
    }
    let value_matches = match &body.result {
        TerminalMachineResult::Scalar(s) => {
            !value.relevance.is_erased()
                && value.field_type.canonical_leaf_shape()
                    == Some(StructuralTypeShape::PrimitiveScalar(s.scalar_type))
        }
        TerminalMachineResult::Structural(s) => {
            super::field_matches_carrier(module, value, s.structural_type)
        }
        TerminalMachineResult::Unit => {
            let unit = application_identity::type_identity::encoding::bare(
                application_identity::type_identity::vocabulary::TypeForm::Unit,
            );
            let id = match value.field_type {
                StructuralFieldType::Erased { type_identity, scalar: None } => Some(type_identity),
                StructuralFieldType::Structural(id) => module.structural_type(id).filter(|t| matches!(&t.shape, StructuralTypeShape::Record { fields, .. } if fields.is_empty())).map(|t| t.identity),
                _ => None,
            };
            id.is_some_and(|id| text(id) == Ok(unit.as_str()))
        }
    };
    if !value_matches {
        return Err("step's returned value differs from the worker result");
    }
    let token = owner
        .field_type
        .as_structural()
        .and_then(|id| module.structural_type(id))
        .ok_or("parked owner is absent")?;
    if text(token.declaration_identity)? != "toolchain::SuspendedActivation"
        || !token.owns_linear_claim
        || token.multiplicity != StructuralMultiplicity::Linear
    {
        return Err("a parked step must retain the core linear suspended owner");
    }
    let ready = module
        .structural_type(input.structural_type)
        .ok_or("ready owner is absent")?;
    if ready.shape != token.shape {
        return Err("parking changed the execution owner's private carrier");
    }
    let arguments = |id, family| {
        application_identity::type_identity::named_application_arguments(
            text(id)?,
            &super::toolchain_name(family),
        )
        .map_err(|_| "step has a malformed owner application")?
        .ok_or("step has a foreign owner application")
    };
    let ready_arguments = arguments(ready.identity, "ReadyActivation")?;
    if ready_arguments != arguments(token.identity, "SuspendedActivation")?
        || !super::result_carries_owner(
            module,
            result,
            "ActivationStep",
            token,
            "SuspendedActivation",
            1,
        )?
    {
        return Err("step changed the owner's storage, worker or type arguments");
    }
    Ok(StepShape {
        selected,
        ready_owner: prepared.owner_type,
        result: result.id,
        returned: returned.id,
        value: value.id,
        retained: retained.id,
        parked: parked.id,
        owner: owner.id,
        suspended_owner: token.id,
    })
}

fn effects_covered(
    boundary: &BoundaryMachineDeclaration,
    worker: &terminal_psi::MachineContract,
) -> bool {
    worker.published_service_ceiling.iter().all(|id| {
        boundary.fixed_service_reach.contains(id) && boundary.published_service_ceiling.contains(id)
    }) && worker
        .published_synchronous_entries
        .iter()
        .all(|id| boundary.published_synchronous_entries.contains(id))
        && worker.crash_routes.iter().all(|route| {
            boundary.crash_routes.iter().any(|allowed| {
                route.cause == allowed.cause
                    && allowed
                        .alternatives
                        .contains(&terminal_psi::CrashRouteGuard::Truth)
            })
        })
}

fn is_mutable_byte_slice(module: &TerminalModule, ty_id: StructuralTypeId) -> bool {
    let Some(ty) = module.structural_type(ty_id) else {
        return false;
    };
    match &ty.shape {
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access,
        }) => access.is_none_or(|a| a == StructuralAccess::MutableBorrow),
        StructuralTypeShape::ElementView { element, access } => {
            access.is_none_or(|a| a == StructuralAccess::MutableBorrow)
                && module.structural_type(*element).is_some_and(|el| {
                    matches!(
                        el.shape,
                        StructuralTypeShape::PrimitiveScalar(
                            semantic_vocabulary::ScalarType::Integer(i)
                        ) if !i.is_address()
                            && i.bits() == Some(8)
                            && i.sign() == semantic_vocabulary::IntegerSign::Unsigned
                    )
                })
        }
        _ => false,
    }
}
