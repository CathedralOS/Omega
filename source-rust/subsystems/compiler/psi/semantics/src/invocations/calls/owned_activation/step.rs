// Validates `step_fixed`, `step_split`, and their `_progress` variants against their originating preparation, worker effects, and `ActivationStep` / `SplitActivationStep` layouts.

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
    pub ready_owner: StructuralTypeId, // Consumed linear `ReadyActivation` carrier.
    pub result: StructuralTypeId, // `ActivationStep` (fixed) or `SplitActivationStep` (split) sum type.
    pub returned: StructuralCaseId,
    pub value: StructuralFieldId, // `Returned::value` carrying the worker's result.
    pub retained: StructuralFieldId, // `Returned::retained` returning the exclusive backing slice.
    pub parked: StructuralCaseId,
    pub owner: StructuralFieldId, // `Parked::owner` holding the linear `SuspendedActivation`.
    pub suspended_owner: StructuralTypeId, // Artifact-local `SuspendedActivation` carrier.
    pub rejected: Option<(StructuralCaseId, StructuralFieldId)>, // `Some((Rejected, owner))` only for split-storage steps.
    pub execution_carrier: Option<StructuralTypeId>, // `Some` exclusive byte-slice carrier only for split-storage steps.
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
            .filter(|text| !text.is_empty())
            .ok_or("step has an absent identity")
    };
    let (expected_storage, expected_owner, expected_entry, requires_progress) =
        match checked.execution {
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                ActivationOperation::StepFixed,
            ) => (
                TerminalActivationStorage::Fixed,
                "step_fixed",
                "step_fixed::entry",
                false,
            ),
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                ActivationOperation::StepFixedProgress,
            ) => (
                TerminalActivationStorage::Fixed,
                "step_fixed_progress",
                "step_fixed_progress::entry",
                true,
            ),
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                ActivationOperation::StepSplit,
            ) => (
                TerminalActivationStorage::Split,
                "step_split",
                "step_split::entry",
                false,
            ),
            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                ActivationOperation::StepSplitProgress,
            ) => (
                TerminalActivationStorage::Split,
                "step_split_progress",
                "step_split_progress::entry",
                true,
            ),
            _ => return Err("step differs from its sealed core declaration"),
        };
    if selected.storage != expected_storage {
        return Err("step cannot consume another storage plan");
    }
    let is_split = expected_storage == TerminalActivationStorage::Split;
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
        || (requires_progress && !boundary.unconditional_termination)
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
            .and_then(|declaration| declaration.method_arguments.get(..3))
            != Some(checked.method_arguments.as_slice())
    {
        return Err("step and preparation selected different applications");
    }
    let owner = match (is_split, source.parameter_types.as_slice()) {
        (false, [owner]) => *owner,
        (true, [owner, _execution]) => *owner,
        _ => return Err("step needs the declared ready owner"),
    };
    let expected_step_family = if is_split {
        "SplitActivationStep"
    } else {
        "ActivationStep"
    };
    let first_argument_region = if is_split { 2 } else { 1 };
    if !super::declares_worker(
        module,
        prepared.selected,
        owner,
        "ReadyActivation",
        first_argument_region,
        None,
    )? || !super::declares_worker(
        module,
        prepared.selected,
        source.result_type,
        expected_step_family,
        first_argument_region,
        None,
    )? {
        return Err("step changed the declared worker or storage of its input or result");
    }
    let body = worker
        .checked_body(module, selected.entry_machine)
        .ok_or("step selected a different worker body")?;
    if body.contract.published_may_block && !source.published_may_block {
        return Err("step does not cover the worker's blocking effect");
    }
    if !requires_progress
        && boundary.unconditional_termination
        && body.contract.termination != semantic_vocabulary::Termination::Terminates
    {
        return Err("step cannot promise termination for a worker that may diverge");
    }
    if !effects_covered(boundary, &body.contract) {
        return Err("step does not cover the worker's published effects");
    }
    if requires_progress {
        super::verify_per_step_progress(module, selected.entry_machine)?;
    }
    let (input, execution_carrier) = if is_split {
        let [input, execution] = boundary.structural_parameters.as_slice() else {
            return Err("step_split consumes a ready owner and execution backing");
        };
        if !boundary.scalar_parameters.is_empty()
            || boundary.parameter_order
                != [
                    BoundaryParameterKind::Structural,
                    BoundaryParameterKind::Structural,
                ]
            || execution.position != 1
            || !execution.qualifications.is_empty()
            || !execution.projected_qualifications.is_empty()
            || !execution.additional_input_qualifications.is_empty()
        {
            return Err("step_split must take a ready owner and exclusive execution byte slice");
        }
        let carrier = execution_backing_carrier(module, execution)
            .ok_or("step_split execution backing must be an exclusive byte slice")?;
        (input, Some(carrier))
    } else {
        let [input] = boundary.structural_parameters.as_slice() else {
            return Err("step consumes one ready owner");
        };
        if !boundary.scalar_parameters.is_empty()
            || boundary.parameter_order != [BoundaryParameterKind::Structural]
        {
            return Err("step must consume this preparation's exact ready owner");
        }
        (input, None)
    };
    if input.position != 0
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
    let (
        expected_result_name,
        expected_cases,
        returned_case_name,
        parked_case_name,
        returned_value_name,
        returned_retained_name,
        parked_owner_name,
    ) = if is_split {
        (
            "toolchain::SplitActivationStep",
            3,
            "toolchain::SplitActivationStep::Returned",
            "toolchain::SplitActivationStep::Parked",
            "toolchain::SplitActivationStep::Returned::value",
            "toolchain::SplitActivationStep::Returned::retained",
            "toolchain::SplitActivationStep::Parked::owner",
        )
    } else {
        (
            "toolchain::ActivationStep",
            2,
            "toolchain::ActivationStep::Returned",
            "toolchain::ActivationStep::Parked",
            "toolchain::ActivationStep::Returned::value",
            "toolchain::ActivationStep::Returned::retained",
            "toolchain::ActivationStep::Parked::owner",
        )
    };
    if text(result.declaration_identity)? != expected_result_name
        || cases.len() != expected_cases
        || output.multiplicity != result.multiplicity
        || !output.qualifications.is_empty()
        || !output.projected_qualifications.is_empty()
    {
        return Err("step has a foreign or incomplete result");
    }
    let (mut returned, mut parked, mut rejected_case) = (None, None, None);
    for case in cases {
        let Ok(case_name) = text(case.declaration_identity) else {
            continue;
        };
        if case_name == returned_case_name && returned.is_none() {
            returned = Some(case);
        } else if case_name == parked_case_name && parked.is_none() {
            parked = Some(case);
        } else if is_split
            && case_name == "toolchain::SplitActivationStep::Rejected"
            && rejected_case.is_none()
        {
            rejected_case = Some(case);
        }
    }
    let (Some(returned), Some(parked)) = (returned, parked) else {
        return Err("step is missing a declared case");
    };
    if is_split && rejected_case.is_none() {
        return Err("step is missing a declared case");
    }
    if returned.fields.len() != 2
        || parked.fields.len() != 1
        || rejected_case.is_some_and(|variant| variant.fields.len() != 1)
    {
        return Err("step changed a case's fields");
    }
    let (mut value, mut retained) = (None, None);
    for field_declaration in &returned.fields {
        if field_declaration.storage.is_some() {
            continue;
        }
        let Ok(field_name) = text(field_declaration.declaration_identity) else {
            continue;
        };
        if field_name == returned_value_name && value.is_none() {
            value = Some(field_declaration);
        } else if field_name == returned_retained_name && retained.is_none() {
            retained = Some(field_declaration);
        }
    }
    let (Some(value), Some(retained)) = (value, retained) else {
        return Err("step is missing a declared runtime field");
    };
    let field = |fields: &[StructuralFieldDeclaration], name: &str| {
        fields
            .iter()
            .position(|field_declaration| {
                text(field_declaration.declaration_identity) == Ok(name)
                    && field_declaration.storage.is_none()
            })
            .ok_or("step is missing a declared runtime field")
    };
    let owner = &parked.fields[field(&parked.fields, parked_owner_name)?];
    let rejected = if let Some(rejected_case) = rejected_case {
        let rejected_owner = &rejected_case.fields[field(
            &rejected_case.fields,
            "toolchain::SplitActivationStep::Rejected::owner",
        )?];
        if rejected_owner.relevance.is_erased()
            || !super::field_matches_carrier(module, rejected_owner, prepared.owner_type)
        {
            return Err("step_split rejection must return the exact ready owner");
        }
        Some((rejected_case.id, rejected_owner.id))
    } else {
        None
    };
    let original = module
        .structural_type(prepared.result)
        .and_then(|ty| {
            ty.shape
                .fields_with_case()
                .find(|(case, field_declaration)| {
                    case.is_some_and(|variant| variant.id == prepared.rejected)
                        && field_declaration.id == prepared.retained
                })
        })
        .map(|(_, field_declaration)| field_declaration)
        .ok_or("preparation's retained field is absent")?;
    if retained.relevance.is_erased()
        || owner.relevance.is_erased()
        || retained.field_type != original.field_type
        || retained.inline_carrier != original.inline_carrier
    {
        return Err("step changed the retained backing carrier");
    }
    let value_matches = match &body.result {
        TerminalMachineResult::Scalar(scalar) => {
            !value.relevance.is_erased()
                && value.field_type.canonical_leaf_shape()
                    == Some(StructuralTypeShape::PrimitiveScalar(scalar.scalar_type))
        }
        TerminalMachineResult::Structural(structural) => {
            super::field_matches_carrier(module, value, structural.structural_type)
        }
        TerminalMachineResult::Unit => {
            let unit = application_identity::type_identity::encoding::bare(
                application_identity::type_identity::vocabulary::TypeForm::Unit,
            );
            let id = match value.field_type {
                StructuralFieldType::Erased { type_identity, scalar: None } => Some(type_identity),
                StructuralFieldType::Structural(id) => module.structural_type(id).filter(|ty| matches!(&ty.shape, StructuralTypeShape::Record { fields, .. } if fields.is_empty())).map(|ty| ty.identity),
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
            expected_step_family,
            token,
            "SuspendedActivation",
            1,
        )?
        || (is_split
            && !super::result_carries_owner(
                module,
                result,
                "SplitActivationStep",
                ready,
                "ReadyActivation",
                1,
            )?)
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
        rejected,
        execution_carrier,
    })
}

fn execution_backing_carrier(
    module: &TerminalModule,
    backing: &terminal_psi::StructuralParameterDeclaration,
) -> Option<StructuralTypeId> {
    use terminal_psi::ByteSequenceCarrier;
    let input = module.structural_type(backing.structural_type)?;
    let declared_access = match &input.shape {
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => *access,
        StructuralTypeShape::ElementView { element, access }
            if module.structural_type(*element).is_some_and(|ty| {
                matches!(
                    ty.shape,
                    StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(
                        integer,
                    )) if !integer.is_address()
                        && integer.bits() == Some(8)
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                )
            }) =>
        {
            *access
        }
        _ => return None,
    };
    match backing.access {
        StructuralAccess::Owned => {
            let access = crate::descriptors::descriptor_results::descriptor_value_access(
                std::iter::once(input),
                input.id,
                input.multiplicity,
            );
            (access == Some(StructuralAccess::MutableBorrow)).then_some(input.id)
        }
        StructuralAccess::MutableBorrow
            if !declared_access.is_some_and(|access| access != StructuralAccess::MutableBorrow) =>
        {
            Some(input.id)
        }
        _ => None,
    }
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
