// Derives a canonical `ObservationProfile` from a validated `TerminalModule` by walking every machine, operation, and terminator.

use std::cell::OnceCell;

use psi_declaration_encoding::crash_routes::{
    crash_routes_are_canonical, validate_crash_route_predicates,
};
use psi_declaration_encoding::wire::strictly_increasing;
use semantic_vocabulary::{
    BoundaryCompletion, ExternalCompletionKind, IntegerSign, IntegerType, ScalarType,
    StructuralDomainId, StructuralTypeId,
};
use terminal_psi::{
    BoundaryMachineResult, BoundaryParameterKind, CrashCause, StructuralAccess,
    StructuralMultiplicity, StructuralParameterDeclaration, StructuralPathQualification,
    TargetMachineCallable, TerminalIdentityIndex, TerminalMachine, TerminalMachineResult,
    TerminalModule, TerminalPsiIdentity, Terminator,
};
use terminal_semantics::{SortedValueTypes, ValueTypes};

use super::classification::{OperationObservation, classify_operation};
use super::model::{
    ObservationBoundaryCrashSite, ObservationComparisonRule, ObservationCrashSite,
    ObservationEdgeSite, ObservationExternalEventKind, ObservationExternalEventSite,
    ObservationInputSchema, ObservationOperationCrashSite, ObservationOperationSite,
    ObservationProfile, ObservationProfileError, ObservationResultSchema, ObservationRootRow,
    ObservationScalarSchema, ObservationStructuralSchema, ObservationTerminalExternalSite,
    ObservationTrapDenotation,
};
use super::wire::cause_tag;
use crate::{decode_module, encode_module, terminal_psi_identity};

/// Validate a Psi module through the canonical wire decoder and derive its static
/// `TerminalTraceV1` observation profile.
pub fn derive_observation_profile(
    module: &TerminalModule,
) -> Result<ObservationProfile, ObservationProfileError> {
    let bytes = encode_module(module)?;
    let validated = decode_module(&bytes)?;
    let identity = terminal_psi_identity(&validated)?;
    derive_observation_profile_for_validated_module(&validated, identity)
}

/// Derive the static `TerminalTraceV1` observation profile from a module whose
/// canonical encoding and structural foundation have already been validated.
pub fn derive_observation_profile_for_validated_module(
    module: &TerminalModule,
    identity: TerminalPsiIdentity,
) -> Result<ObservationProfile, ObservationProfileError> {
    if module.identities.invocation_scope().is_some() {
        return Err(ObservationProfileError::UnsupportedModule(
            "observation profile requires a portable Psi module",
        ));
    }
    if identity.program_fingerprint.as_bytes() == &[0; 32] {
        return Err(ObservationProfileError::ZeroModuleCommitment);
    }
    let Some(TargetMachineCallable::Machine(entry_id)) = module.entry else {
        return Err(ObservationProfileError::UnsupportedModule(
            "observation profile requires an executable entry",
        ));
    };
    let entry = module.machine(entry_id).ok_or_else(|| {
        ObservationProfileError::MalformedModule("observation profile entry is absent".into())
    })?;

    let root = derive_root(entry)?;
    let mut crash_sites = Vec::new();
    let mut boundary_crash_sites = Vec::new();
    let mut operation_crash_sites = Vec::new();
    let mut external_event_sites = Vec::new();
    let mut terminal_external_sites = Vec::new();

    for (slot, machine) in module.machines.iter().enumerate() {
        let body = module.machine_body(slot);
        // Build the sorted scalar type index lazily per machine so machines without
        // trapping operations or external completions never allocate or sort it.
        let types = OnceCell::new();
        let value_types = || {
            types
                .get_or_init(|| {
                    if let Some((slab, span)) = body {
                        let mut values = Vec::new();
                        values.extend(
                            machine
                                .parameters
                                .iter()
                                .map(|value| (value.id, value.scalar_type)),
                        );
                        for (position, row) in slab.blocks(span).iter().enumerate() {
                            let fields = slab.block_fields(span, position);
                            values.extend(
                                fields
                                    .parameters
                                    .iter()
                                    .map(|value| (value.id, value.scalar_type)),
                            );
                            for operation in slab.block_ops(row) {
                                if let terminal_psi::machines::body_slab::ResultFields::Scalar(
                                    result,
                                ) = operation.header(slab).result
                                {
                                    values.push((result.id, result.scalar_type));
                                }
                            }
                        }
                        SortedValueTypes::new(values)
                    } else {
                        SortedValueTypes::new(
                            machine
                                .scalar_values()
                                .map(|value| (value.id, value.scalar_type))
                                .collect(),
                        )
                    }
                })
                .as_ref()
                .ok_or_else(|| {
                    ObservationProfileError::MalformedModule(
                        "duplicate scalar declaration in observed machine".into(),
                    )
                })
        };

        let mut observe_operation = |block_id: semantic_vocabulary::BlockId,
                                     operation: &terminal_psi::Operation|
         -> Result<(), ObservationProfileError> {
            let site = ObservationOperationSite {
                machine: machine.id,
                block: block_id,
                operation: operation.id,
            };
            match classify_operation(&operation.kind) {
                OperationObservation::Internal => {}
                OperationObservation::Unsupported(kind) => {
                    return Err(ObservationProfileError::UnsupportedOperation {
                        kind,
                        machine: site.machine,
                        block: site.block,
                        operation: site.operation,
                    });
                }
                OperationObservation::Boundary(id) => {
                    let boundary = module.boundary_machine(id).ok_or_else(|| {
                        ObservationProfileError::MalformedModule("missing observed boundary".into())
                    })?;
                    if boundary.completion != BoundaryCompletion::NormalReturn {
                        return Err(ObservationProfileError::MalformedModule(
                            "ordinary event calls an externally terminating boundary".into(),
                        ));
                    }
                    if !crash_routes_are_canonical(&boundary.crash_routes)
                        || validate_crash_route_predicates(&boundary.crash_routes).is_err()
                    {
                        return Err(ObservationProfileError::NonCanonicalCrashRoute);
                    }
                    let identity = public_identity(module, boundary.identity, "boundary")?;
                    let arguments = derive_arguments(
                        &boundary.parameter_order,
                        boundary.scalar_parameters.iter().copied(),
                        &boundary.structural_parameters,
                    )?;
                    let result = derive_boundary_result(&boundary.result)?;
                    for route in &boundary.crash_routes {
                        boundary_crash_sites.push(ObservationBoundaryCrashSite {
                            site,
                            boundary: boundary.id,
                            identity: identity.clone(),
                            route: route.clone(),
                        });
                    }
                    external_event_sites.push(ObservationExternalEventSite {
                        site,
                        kind: ObservationExternalEventKind::BoundaryCall {
                            boundary: boundary.id,
                            identity,
                        },
                        arguments,
                        result,
                    });
                }
                OperationObservation::PortWrite(id) => {
                    let service = module.service(id).ok_or_else(|| {
                        ObservationProfileError::MalformedModule(
                            "missing observed port service".into(),
                        )
                    })?;
                    let identity = public_identity(module, service.identity, "port service")?;
                    external_event_sites.push(ObservationExternalEventSite {
                        site,
                        kind: ObservationExternalEventKind::PortWrite {
                            service: service.id,
                            identity,
                        },
                        arguments: port_write_arguments(),
                        result: ObservationResultSchema::Unit,
                    });
                }
                OperationObservation::TrappingInteger(primitive) => {
                    let values = value_types()?;
                    let semantics =
                        terminal_semantics::trapping_integer_semantics(operation, values)
                            .map_err(|error| {
                                ObservationProfileError::MalformedModule(
                                    format!(
                                        "invalid trapping integer at operation {}: {error:?}",
                                        operation.id.get()
                                    )
                                    .into(),
                                )
                            })?
                            .ok_or_else(|| {
                                ObservationProfileError::MalformedModule(
                                    "missing trapping integer semantics".into(),
                                )
                            })?;
                    let (result, operand) = semantics.failure_carriers();
                    require_fixed_integer(result)?;
                    require_fixed_integer(operand)?;
                    operation_crash_sites.push(ObservationOperationCrashSite {
                        site,
                        cause: CrashCause::Trap,
                        denotation: ObservationTrapDenotation::Integer {
                            primitive: primitive.primitive(),
                            result,
                            operand,
                        },
                    });
                }
                OperationObservation::TrappingNonFiniteFloat(raw) => {
                    let values = value_types()?;
                    let Some(ScalarType::IeeeFloat(format)) = values.value_type(raw) else {
                        return Err(ObservationProfileError::MalformedModule(
                            "trapping float has no IEEE operand format".into(),
                        ));
                    };
                    if operation.result.scalar().map(|value| value.scalar_type)
                        != Some(ScalarType::IeeeFloat(format))
                    {
                        return Err(ObservationProfileError::MalformedModule(
                            "trapping float result and operand formats disagree".into(),
                        ));
                    }
                    operation_crash_sites.push(ObservationOperationCrashSite {
                        site,
                        cause: CrashCause::Trap,
                        denotation: ObservationTrapDenotation::NonFiniteFloat(format),
                    });
                }
            }
            Ok(())
        };

        let mut observe_terminator = |block_id: semantic_vocabulary::BlockId,
                                      terminator: &Terminator|
         -> Result<(), ObservationProfileError> {
            match terminator {
                Terminator::Crash { edge, cause, .. } => {
                    crash_sites.push(ObservationCrashSite {
                        site: ObservationEdgeSite {
                            machine: machine.id,
                            block: block_id,
                            edge: *edge,
                        },
                        cause: *cause,
                    });
                }
                Terminator::ExternalCompletion {
                    edge,
                    boundary,
                    kind,
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    let boundary = module.boundary_machine(*boundary).ok_or_else(|| {
                        ObservationProfileError::MalformedModule(
                            "missing external completion boundary".into(),
                        )
                    })?;
                    let status = external_completion_status_type(*kind);
                    let values = value_types()?;
                    if boundary.completion != BoundaryCompletion::External(*kind)
                        || !matches!(arguments.as_slice(), [arg] if values.value_type(*arg) == Some(status))
                        || boundary.parameter_order != [BoundaryParameterKind::Scalar]
                        || boundary.scalar_parameters != [status]
                        || !structural_arguments.is_empty()
                        || !boundary.structural_parameters.is_empty()
                    {
                        return Err(ObservationProfileError::MalformedModule(
                            "invalid external completion signature".into(),
                        ));
                    }
                    let requirement = module
                        .boundary_machine(boundary.external_completion_requirement())
                        .ok_or_else(|| {
                            ObservationProfileError::MalformedModule(
                                "missing public external completion requirement".into(),
                            )
                        })?;
                    if requirement.completion != boundary.completion
                        || requirement.parameter_order != [BoundaryParameterKind::Scalar]
                        || requirement.scalar_parameters != [status]
                        || !requirement.structural_parameters.is_empty()
                    {
                        return Err(ObservationProfileError::MalformedModule(
                            "external completion differs from its public requirement".into(),
                        ));
                    }
                    let identity =
                        public_identity(module, requirement.identity, "external completion")?;
                    let arguments = derive_arguments(
                        &requirement.parameter_order,
                        requirement.scalar_parameters.iter().copied(),
                        &requirement.structural_parameters,
                    )?;
                    terminal_external_sites.push(ObservationTerminalExternalSite {
                        site: ObservationEdgeSite {
                            machine: machine.id,
                            block: block_id,
                            edge: *edge,
                        },
                        requirement: requirement.id,
                        identity,
                        completion: *kind,
                        arguments,
                    });
                }
                Terminator::PrivilegeExit { .. } => {
                    return Err(ObservationProfileError::MalformedModule(
                        "privilege-exit terminator has no portable observation profile".into(),
                    ));
                }
                Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::EliminateEmpty { .. } => {}
            }
            Ok(())
        };

        if let Some((slab, span)) = body {
            for (position, row) in slab.blocks(span).iter().enumerate() {
                let block_id = slab.block_fields(span, position).id;
                for op in slab.block_ops(row) {
                    let operation = op.decode_operation(slab);
                    observe_operation(block_id, &operation)?;
                }
                let terminator = slab.terminator(row).decode_terminator(slab);
                observe_terminator(block_id, &terminator)?;
            }
        } else {
            for block in &machine.blocks {
                for operation in &block.operations {
                    observe_operation(block.id, operation)?;
                }
                observe_terminator(block.id, &block.terminator)?;
            }
        }
    }

    sort_and_require_unique(&mut crash_sites, |row| row.site, "crash edges")?;
    sort_and_require_unique(
        &mut boundary_crash_sites,
        |row| (row.site, cause_tag(row.route.cause)),
        "boundary crash sites",
    )?;
    sort_and_require_unique(
        &mut operation_crash_sites,
        |row| row.site,
        "trapping operation sites",
    )?;
    sort_and_require_unique(
        &mut external_event_sites,
        |row| row.site,
        "ordinary external-event sites",
    )?;
    sort_and_require_unique(
        &mut terminal_external_sites,
        |row| row.site,
        "terminal-external sites",
    )?;

    Ok(ObservationProfile {
        identity,
        root,
        crash_sites,
        boundary_crash_sites,
        operation_crash_sites,
        external_event_sites,
        terminal_external_sites,
    })
}

pub(super) fn port_write_arguments() -> Vec<ObservationInputSchema> {
    [16, 8]
        .into_iter()
        .map(|width| {
            ObservationInputSchema::Scalar(ObservationScalarSchema {
                comparison: ObservationComparisonRule::Exact,
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, width).unwrap(),
                ),
            })
        })
        .collect()
}

pub(super) fn is_port_write_arguments(arguments: &[ObservationInputSchema]) -> bool {
    matches!(
        arguments,
        [
            ObservationInputSchema::Scalar(ObservationScalarSchema {
                comparison: ObservationComparisonRule::Exact,
                scalar_type: ScalarType::Integer(first),
            }),
            ObservationInputSchema::Scalar(ObservationScalarSchema {
                comparison: ObservationComparisonRule::Exact,
                scalar_type: ScalarType::Integer(second),
            }),
        ] if *first == IntegerType::new(IntegerSign::Unsigned, 16).unwrap()
            && *second == IntegerType::new(IntegerSign::Unsigned, 8).unwrap()
    )
}

pub(super) fn external_completion_status_type(kind: ExternalCompletionKind) -> ScalarType {
    match kind {
        ExternalCompletionKind::ProcessExit => {
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap())
        }
    }
}

pub(super) fn require_fixed_integer(
    value_type: IntegerType,
) -> Result<(), ObservationProfileError> {
    if value_type.is_address() || value_type.bits().is_none() {
        return Err(ObservationProfileError::InvalidScalarSchema(
            "integer observations require a closed fixed-width carrier",
        ));
    }
    Ok(())
}

pub(super) fn validate_scalar_type(value_type: ScalarType) -> Result<(), ObservationProfileError> {
    match value_type {
        ScalarType::Integer(integer) => require_fixed_integer(integer),
        ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) => Ok(()),
        ScalarType::UnsizedBoolean => Err(ObservationProfileError::InvalidScalarSchema(
            "unsized Boolean values have no scalar observation schema",
        )),
        ScalarType::Callable(_) => Err(ObservationProfileError::InvalidScalarSchema(
            "callable values have no scalar observation schema",
        )),
    }
}

fn derive_root(entry: &TerminalMachine) -> Result<ObservationRootRow, ObservationProfileError> {
    let inputs = derive_arguments(
        &entry.parameter_order,
        entry
            .parameters
            .iter()
            .map(|parameter| parameter.scalar_type),
        &entry.structural_parameters,
    )?;
    let result = match &entry.result {
        TerminalMachineResult::Unit => ObservationResultSchema::Unit,
        TerminalMachineResult::Scalar(result) => {
            ObservationResultSchema::Scalar(derive_scalar(result.scalar_type)?)
        }
        TerminalMachineResult::Structural(result) => {
            ObservationResultSchema::Structural(derive_structural(
                result.structural_type,
                result.multiplicity,
                StructuralAccess::Owned,
                &result.qualifications,
                &result.projected_qualifications,
            )?)
        }
    };
    Ok(ObservationRootRow {
        entry: entry.id,
        inputs,
        result,
    })
}

fn derive_arguments(
    order: &[BoundaryParameterKind],
    mut scalars: impl Iterator<Item = ScalarType>,
    structures: &[StructuralParameterDeclaration],
) -> Result<Vec<ObservationInputSchema>, ObservationProfileError> {
    const MISMATCH: &str = "observation parameter order differs from its declared inputs";
    let mut structures = structures.iter();
    let mut inputs = Vec::with_capacity(order.len());
    for kind in order {
        match kind {
            BoundaryParameterKind::Scalar => {
                let scalar_type = scalars
                    .next()
                    .ok_or_else(|| ObservationProfileError::MalformedModule(MISMATCH.into()))?;
                inputs.push(ObservationInputSchema::Scalar(derive_scalar(scalar_type)?));
            }
            BoundaryParameterKind::Structural => {
                let parameter = structures
                    .next()
                    .ok_or_else(|| ObservationProfileError::MalformedModule(MISMATCH.into()))?;
                if !parameter.additional_input_qualifications.is_empty() {
                    return Err(ObservationProfileError::InvalidStructuralSchema(
                        "observation of additional input qualifications is unsupported",
                    ));
                }
                inputs.push(ObservationInputSchema::Structural(derive_structural(
                    parameter.structural_type,
                    parameter.multiplicity,
                    parameter.access,
                    &parameter.qualifications,
                    &parameter.projected_qualifications,
                )?));
            }
        }
    }
    if scalars.next().is_some() || structures.next().is_some() {
        return Err(ObservationProfileError::MalformedModule(MISMATCH.into()));
    }
    Ok(inputs)
}

fn derive_boundary_result(
    result: &BoundaryMachineResult,
) -> Result<ObservationResultSchema, ObservationProfileError> {
    match result {
        BoundaryMachineResult::Unit => Ok(ObservationResultSchema::Unit),
        BoundaryMachineResult::Scalar(result) => Ok(ObservationResultSchema::Scalar(
            derive_scalar(result.scalar_type)?,
        )),
        BoundaryMachineResult::Structural(result) => {
            Ok(ObservationResultSchema::Structural(derive_structural(
                result.structural_type,
                result.multiplicity,
                StructuralAccess::Owned,
                &result.qualifications,
                &result.projected_qualifications,
            )?))
        }
    }
}

fn derive_scalar(
    scalar_type: ScalarType,
) -> Result<ObservationScalarSchema, ObservationProfileError> {
    validate_scalar_type(scalar_type)?;
    Ok(ObservationScalarSchema {
        comparison: ObservationComparisonRule::Exact,
        scalar_type,
    })
}

fn derive_structural(
    structural_type: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    access: StructuralAccess,
    qualifications: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
) -> Result<ObservationStructuralSchema, ObservationProfileError> {
    if !projected.is_empty() {
        return Err(ObservationProfileError::InvalidStructuralSchema(
            "observation of projected structural qualifications is unsupported",
        ));
    }
    if !strictly_increasing(qualifications.iter().copied()) {
        return Err(ObservationProfileError::InvalidStructuralSchema(
            "structural observation qualifications must be in canonical order",
        ));
    }
    Ok(ObservationStructuralSchema {
        comparison: ObservationComparisonRule::Exact,
        structural_type,
        multiplicity,
        access,
        qualifications: qualifications.to_vec(),
    })
}

fn public_identity(
    module: &TerminalModule,
    index: TerminalIdentityIndex,
    label: &'static str,
) -> Result<std::sync::Arc<str>, ObservationProfileError> {
    module
        .identities
        .text(index)
        .filter(|text| !text.is_empty())
        .map(std::sync::Arc::from)
        .ok_or(ObservationProfileError::EmptyPublicIdentity(label))
}

fn sort_and_require_unique<T, K: Ord>(
    rows: &mut [T],
    key: impl Fn(&T) -> K,
    group: &'static str,
) -> Result<(), ObservationProfileError> {
    if rows.len() <= 1 {
        return Ok(());
    }
    rows.sort_unstable_by_key(&key);
    for pair in rows.windows(2) {
        if key(&pair[0]) == key(&pair[1]) {
            return Err(ObservationProfileError::DuplicateSite(group));
        }
    }
    Ok(())
}
