// Lowers block-ending `AbstractOperation`s into `TargetControlTerminator` rows
// (`lower_terminator`) and validates affine home/view/reference cleanup actions
// (`plain_home_cleanup`).
//
// `lower_terminator` dispatches every control-flow exit:
// - `ExternalCompletion`: verifies the declared logical result is proved uninhabited
//   and binds either a checked selected call or an admitted boundary settlement.
// - `ReturnStructural`: separates two-word shared view descriptors (16-byte ABI
//   placement), owned parameters, and live structural homes.
// - `Return`, `ReturnUnit`, `Crash`, `EliminateEmpty`, `PrivilegeExit`, and
//   `StructuralCase` (delegated to `structural_case::lower`).
// - `Jump` and `Conditional`: re-homes bound references and validates edge cleanups,
//   isolating non-trivial conditional branches via `live.with_edge_scope` and merging
//   them with `finish_reference_edges`.
//
// Provenance: external-completion logical-result tests live in
// `external_completion_tests.rs`.

use super::LiveDefinitions;
use super::structural_case;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractFunctionResult, AbstractOperation, AbstractParameter};
use calling_conventions::{CallingPolicy, evaluate_call_plan};
use semantic_vocabulary::BoundaryMachineId;
use semantic_vocabulary::{PlaceId, ScalarType, StructuralTypeId};
use target_operations::{BoundarySettlementBinding, TargetStructuralReturnSource};
use target_operations::{TargetBooleanExpression, TargetScalarExpression};
use target_operations::{TargetControlSuccessor, TargetControlTerminator};
use terminal_psi::BoundaryMachineDeclaration;
use terminal_psi::{StructuralAccess, StructuralMultiplicity, TerminalAffineCleanupAction};

fn disposable_view_carrier(
    live: &LiveDefinitions<'_>,
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    place: PlaceId,
) -> Option<StructuralMultiplicity> {
    let (structural_type, multiplicity) = if live.views.contains_key(&place) {
        let (structural_type, multiplicity, result) = live
            .element_view_backings()
            .view_declaration(function, place)
            .ok()?;
        if !matches!(
            multiplicity,
            StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
        ) || result.is_some_and(|result| {
            !result.claims.is_empty()
                || !terminal_semantics::view_descriptor_projected_qualifications(
                    types.declarations(),
                    structural_type,
                    &result.projected_qualifications,
                )
        }) {
            return None;
        }
        (structural_type, multiplicity)
    } else {
        if !live.block_views.contains(place) {
            return None;
        }
        let parameter = function.arrival_parameter(place)?;
        if !structural_storage_queries::address_joins::is_descriptor_join(parameter, |identity| {
            types.get(identity).copied()
        }) {
            return None;
        }
        (parameter.structural_type, parameter.multiplicity)
    };
    types
        .get(structural_type)
        .is_some_and(|declaration| declaration.shape.is_view_descriptor())
        .then_some(multiplicity)
}

fn retirable_reference_arrival(
    live: &LiveDefinitions<'_>,
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    place: PlaceId,
) -> bool {
    let Some(parameter) = function.arrival_parameter(place) else {
        return false;
    };
    if parameter.access == StructuralAccess::Owned
        || parameter.multiplicity != StructuralMultiplicity::Unrestricted
        || !parameter.qualifications.is_empty()
        || !parameter.projected_qualifications.is_empty()
        || function
            .entry_claim_declarations
            .iter()
            .any(|claim| claim.input == place)
    {
        return false;
    }
    let Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) =
        types.get(parameter.structural_type).map(|ty| &ty.shape)
    else {
        return false;
    };
    live.references
        .get(&(place, Vec::new()))
        .is_some_and(|descriptor| {
            descriptor.carrier_type == parameter.structural_type && descriptor.referent == *referent
        })
}

fn owned_root_type(
    live: &LiveDefinitions<'_>,
    function: &optimization_unit::PsiOptimizationFunction,
    place: PlaceId,
) -> Option<StructuralTypeId> {
    if let Some((_, structural_type)) = live.trivial_affine_locals.get(&place) {
        return Some(*structural_type);
    }
    if let Some(home) = live.structural_homes.get(&place) {
        return (home.access() == StructuralAccess::Owned).then_some(home.structural_type());
    }
    if let Some(parameter) = function
        .arrival_parameter(place)
        .filter(|parameter| parameter.access == StructuralAccess::Owned)
    {
        return Some(parameter.structural_type);
    }
    None
}

fn live_home_or_arrival(
    live: &LiveDefinitions<'_>,
    function: &optimization_unit::PsiOptimizationFunction,
    place: PlaceId,
) -> bool {
    owned_root_type(live, function, place).is_some()
}

fn residual_cleanup(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    structural_types: &StructuralTypeLookup<'_>,
    discard: &terminal_psi::StructuralAffineDiscard,
) -> bool {
    owned_root_type(live, function, discard.place).is_some_and(|root| {
        structural_types.subtree(root, &discard.path) == Some(discard.structural_type)
    })
}

pub(crate) fn plain_home_cleanup(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &mut LiveDefinitions<'_>,
    structural_types: &StructuralTypeLookup<'_>,
    actions: &[TerminalAffineCleanupAction],
) -> Result<(), LoweringError> {
    for action in actions {
        match action {
            TerminalAffineCleanupAction::RetireHome(place) => {
                if owned_root_type(live, function, *place).is_none()
                    && !live.retired_reference_roots.contains(place)
                    && disposable_view_carrier(live, function, structural_types, *place).is_none()
                    && !retirable_reference_arrival(live, function, structural_types, *place)
                {
                    if std::env::var_os("OMEGA_COMPILER_CHECK_SITES").is_some() {
                        eprintln!(
                            "CHECKSITE descriptor-home-retirement machine={:?} place={place:?} references={:?} home={:?} arrival={:?} view={:?} block_view={} retired={}",
                            function.machine,
                            live.references
                                .keys()
                                .filter(|(root, _)| root == place)
                                .collect::<Vec<_>>(),
                            live.structural_homes.get(place),
                            function.arrival_parameter(*place),
                            live.views.get(place),
                            live.block_views.contains(*place),
                            live.retired_reference_roots.contains(place)
                        );
                    }
                    return Err(LoweringError::InvalidStructuralValueInput {
                        machine: function.machine,
                        place: *place,
                        reason: "home retirement has no owned home or materialized view carrier",
                    });
                }
                if !live.references.is_empty() {
                    live.references.retain_for_first_key(place, |path, _| {
                        path.contains(&terminal_psi::StructuralPathSegment::Referent)
                    });
                }
            }
            TerminalAffineCleanupAction::DiscardRoot(place) => {
                if live.views.contains_key(place) || live.block_views.contains(*place) {
                    let carrier = disposable_view_carrier(live, function, structural_types, *place);
                    if carrier != Some(StructuralMultiplicity::Affine) {
                        if std::env::var_os("OMEGA_COMPILER_CHECK_SITES").is_some() {
                            eprintln!(
                                "descriptor-discard refusal machine={:?} action={action:?} helper={carrier:?} view={:?} result={:?} arrival={:?} block_view={} retired={} home={:?}",
                                function.machine,
                                live.views.get(place),
                                live.view_result(function, *place),
                                function.arrival_parameter(*place),
                                live.block_views.contains(*place),
                                live.retired_reference_roots.contains(place),
                                live.structural_homes.get(place).map(|home| (
                                    home.structural_type(),
                                    home.access(),
                                    home.multiplicity(),
                                    home.qualifications(),
                                    home.projected_qualifications(),
                                )),
                            );
                        }
                        return Err(LoweringError::InvalidStructuralValueInput {
                            machine: function.machine,
                            place: *place,
                            reason: "view discard has no affine descriptor carrier",
                        });
                    }
                    continue;
                }
                if live
                    .references
                    .keys()
                    .any(|(carrier, _)| *carrier == *place)
                    || live.retired_reference_roots.contains(place)
                {
                    super::references::discard_owned(function, structural_types, live, *place)?;
                    continue;
                }
                if !live_home_or_arrival(live, function, *place) {
                    return Err(LoweringError::InvalidStructuralValueInput {
                        machine: function.machine,
                        place: *place,
                        reason: "root discard has no live home or arrival",
                    });
                }
                super::references::discard_owned(function, structural_types, live, *place)?;
            }
            TerminalAffineCleanupAction::DiscardResidual(discard) => {
                if !residual_cleanup(function, live, structural_types, discard) {
                    return Err(LoweringError::InvalidStructuralValueInput {
                        machine: function.machine,
                        place: discard.place,
                        reason: "residual discard does not match the owned storage subtree",
                    });
                }
                super::references::discard_subtree(
                    function,
                    structural_types,
                    live,
                    discard.place,
                    &discard.path,
                )?;
            }
            TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
                if owned_root_type(live, function, cleanup.subject.place)
                    .and_then(|root| structural_types.subtree(root, &cleanup.subject.path))
                    != Some(cleanup.structural_type)
                {
                    return Err(LoweringError::InvalidStructuralValueInput {
                        machine: function.machine,
                        place: cleanup.subject.place,
                        reason: "owned cleanup subject differs from the current storage subtree",
                    });
                }
                super::references::discard_subtree(
                    function,
                    structural_types,
                    live,
                    cleanup.subject.place,
                    &cleanup.subject.path,
                )?;
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_external_completion_result(
    boundary: BoundaryMachineId,
    completion: semantic_vocabulary::BoundaryCompletion,
    kind: semantic_vocabulary::ExternalCompletionKind,
    result: &terminal_psi::BoundaryMachineResult,
    types: &[terminal_psi::StructuralTypeDeclaration],
) -> Result<(), LoweringError> {
    if completion != semantic_vocabulary::BoundaryCompletion::External(kind) {
        return Err(LoweringError::boundary_realization(
            boundary,
            "the terminal event differs from the declared completion contract",
        ));
    }
    // The declaration retains Never (or another proved-empty type).
    // Only its physical result lane is absent.
    match terminal_semantics::inhabitation::external_result_is_erased(
        completion,
        result.structural(),
        types,
    ) {
        Ok(true) => Ok(()),
        Ok(false) => Err(LoweringError::boundary_realization(
            boundary,
            "the declaration still has a normal return",
        )),
        Err(reason) => Err(LoweringError::boundary_realization(boundary, reason)),
    }
}

pub(crate) fn lower_terminator(
    operation: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &mut LiveDefinitions<'_>,
    structural_types: &StructuralTypeLookup<'_>,
    target: target::NativeTarget,
    boundary_machines: &DenseIdMap<BoundaryMachineId, &BoundaryMachineDeclaration>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
    selected_calls: &crate::target_lowering::selected_boundary_calls::SelectedCallsByCall,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
) -> Result<TargetControlTerminator, LoweringError> {
    let cleanup = |live: &mut LiveDefinitions<'_>,
                   actions: &[TerminalAffineCleanupAction]|
     -> Result<Vec<TerminalAffineCleanupAction>, LoweringError> {
        plain_home_cleanup(function, live, structural_types, actions)?;
        Ok(actions.to_vec())
    };
    let successor = |live: &mut LiveDefinitions<'_>,
                     edge: &abstract_operations::AbstractSuccessor|
     -> Result<TargetControlSuccessor, LoweringError> {
        let structural_indices = super::binding_indices(
            &edge.structural_bindings,
            function,
            structural_types,
            prepared,
            live,
        )?;
        let destination = function
            .block(edge.target)
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        super::transfers::re_home_bound_references(
            function,
            structural_types,
            &edge.structural_bindings,
            &destination.structural_parameters,
            live,
        )?;
        Ok(TargetControlSuccessor {
            psi_edge: edge.psi_edge,
            target: edge.target,
            bindings: std::sync::Arc::from(edge.bindings.as_slice()),
            structural_bindings: std::sync::Arc::from(edge.structural_bindings.as_slice()),
            structural_indices,
            work: std::sync::Arc::from([]),
            cleanup_actions: cleanup(live, &edge.cleanup_actions)?.into(),
        })
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    match operation {
        AbstractOperation::ExternalCompletion {
            psi_edge,
            boundary,
            kind,
            arguments,
            structural_arguments,
            requirement_obligations,
            frontier_lower_bound,
        } => {
            let declaration = boundary_machines
                .get(boundary)
                .copied()
                .ok_or(LoweringError::UnknownBoundarySettlement(*boundary))?;
            validate_external_completion_result(
                *boundary,
                declaration.completion,
                *kind,
                &declaration.result,
                structural_types.catalog().as_slice(),
            )?;
            if declaration.scalar_parameters.len() != arguments.len() {
                return Err(LoweringError::boundary_realization(
                    *boundary,
                    "the scalar argument count differs from the declaration",
                ));
            }
            if declaration.structural_parameters.len() != structural_arguments.len() {
                return Err(LoweringError::boundary_realization(
                    *boundary,
                    "the structural argument count differs from the declaration",
                ));
            }
            let shapes = declaration
                .scalar_parameters
                .iter()
                .map(|scalar_type| {
                    crate::target_lowering::scalar_abi::fixed_native_scalar_shape(*scalar_type)
                        .ok_or_else(|| {
                            LoweringError::boundary_realization(
                                *boundary,
                                "a scalar parameter has no fixed native representation",
                            )
                        })
                })
                .collect::<Result<Vec<_>, _>>()?;
            let signature = calling_conventions::CallSignature {
                parameters: shapes,
                result: None,
            };
            let native_plan = || {
                evaluate_call_plan(CallingPolicy::native_for_target(target), &signature)
                    .map_err(LoweringError::AbiPlan)
            };
            let key = (
                function.machine,
                semantic_vocabulary::InvocationSite::ExternalCompletion(*psi_edge),
                *boundary,
            );
            let (binding, call_plan) = if let Some(selected) = selected_calls.get(&key) {
                let call_plan = native_plan()?;
                (
                    target_operations::ExternalCompletionBinding::Checked {
                        callee: selected.callee,
                        origin: selected.origin.clone().into(),
                        call_plan: call_plan.clone(),
                    },
                    call_plan,
                )
            } else {
                let binding = settlements
                    .get(boundary)
                    .cloned()
                    .ok_or(LoweringError::MissingBoundarySettlement(*boundary))?;
                let call_plan = match &binding.realization {
                    target_operations::BoundarySettlementRealization::NormalizedForeignCall(
                        foreign,
                    ) => calling_conventions::validate_boundary_entry_plan(
                        foreign.boundary_entry_plan.clone(),
                        &signature,
                    )
                    .map_err(|reason| LoweringError::boundary_realization(*boundary, format!("the selected calling plan differs from the declared signature: {reason}")))?
                    .plan()
                    .call
                    .clone(),
                    _ => native_plan()?,
                };
                (
                    target_operations::ExternalCompletionBinding::Boundary(binding.into()),
                    call_plan,
                )
            };
            let arguments = arguments
                .iter()
                .zip(&call_plan.parameters)
                .zip(&declaration.scalar_parameters)
                .enumerate()
                .map(|(position, ((source, placement), expected))| {
                    let source = super::scalar_sources::source(*source, function, live)?;
                    if source.scalar_type() != *expected {
                        return Err(LoweringError::boundary_realization(
                            *boundary,
                            "a scalar argument differs from its declared type",
                        ));
                    }
                    Ok(target_operations::TargetUnitScalarCallArgument {
                        parameter_index: u32::try_from(position).map_err(|_| {
                            LoweringError::boundary_realization(
                                *boundary,
                                "a scalar argument position exceeds the native parameter range",
                            )
                        })?,
                        source,
                        placement: placement.clone(),
                    })
                })
                .collect::<Result<Vec<_>, LoweringError>>()?;
            provenance.edges.push(*psi_edge);
            Ok(TargetControlTerminator::ExternalCompletion {
                psi_edge: *psi_edge,
                boundary: *boundary,
                kind: *kind,
                binding,
                arguments: arguments.into(),
                structural_arguments: std::sync::Arc::from(structural_arguments.as_slice()),
                requirement_obligations: std::sync::Arc::from(requirement_obligations.as_slice()),
                frontier_lower_bound: std::sync::Arc::from(frontier_lower_bound.as_slice()),
            })
        }
        AbstractOperation::EliminateEmpty {
            psi_edge,
            source,
            path,
        } => Ok(TargetControlTerminator::EliminateEmpty {
            psi_edge: *psi_edge,
            source: *source,
            path: std::sync::Arc::from(path.as_slice()),
        }),
        AbstractOperation::Crash {
            psi_edge,
            cause,
            site_guard,
            frontier_lower_bound,
        } => {
            provenance.edges.push(*psi_edge);
            Ok(TargetControlTerminator::Crash {
                psi_edge: *psi_edge,
                cause: *cause,
                site_guard: std::sync::Arc::from(site_guard.as_slice()),
                frontier_lower_bound: std::sync::Arc::from(frontier_lower_bound.as_slice()),
            })
        }
        AbstractOperation::PrivilegeExit {
            psi_edge,
            machine_control,
            interrupt_control,
            kind,
            operands,
            restored_registers,
        } => {
            let operands = operands
                .iter()
                .map(|value| super::scalar_sources::source(*value, function, live))
                .collect::<Result<Vec<_>, _>>()?;
            let restored_registers = match restored_registers {
                Some(source) => Some(target_operations::TargetPrivilegeExitRegisters {
                    source: source.clone(),
                    indices: super::scalar_sources::projection_indices(
                        function,
                        structural_types,
                        live,
                        source,
                    )?
                    .into(),
                }),
                None => None,
            };
            provenance.edges.push(*psi_edge);
            Ok(TargetControlTerminator::PrivilegeExit {
                psi_edge: *psi_edge,
                machine_control: *machine_control,
                interrupt_control: *interrupt_control,
                kind: *kind,
                operands: operands.into(),
                restored_registers,
            })
        }
        AbstractOperation::ReturnStructural {
            psi_edge,
            source,
            returned_claims,
            trivial_affine_locals,
            cleanup_actions,
        } => {
            let result = function
                .result
                .structural()
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            plain_home_cleanup(function, live, structural_types, cleanup_actions)?;
            let cleanup_actions = cleanup_actions.clone();
            if structural_types
                .get(result.structural_type)
                .is_some_and(|declaration| {
                    calling_conventions::terminal_layout::is_native_view_descriptor(
                        &declaration.shape,
                    )
                })
            {
                let source_type = live
                    .structural_homes
                    .get(source)
                    .filter(|home| {
                        home.multiplicity() == result.multiplicity
                            && terminal_semantics::view_descriptor_projected_qualifications(
                                structural_types.declarations(),
                                home.structural_type(),
                                home.projected_qualifications(),
                            )
                    })
                    .map(|home| home.structural_type())
                    .or_else(|| {
                        live.views
                            .get(source)
                            .filter(|_| {
                                result.multiplicity == StructuralMultiplicity::Unrestricted
                                    || disposable_view_carrier(
                                        live,
                                        function,
                                        structural_types,
                                        *source,
                                    ) == Some(StructuralMultiplicity::Affine)
                            })
                            .map(|(_, identity)| *identity)
                    })
                    .or_else(|| {
                        function
                            .arrival_parameter(*source)
                            .filter(|parameter| {
                                (function
                                    .structural_parameters
                                    .iter()
                                    .any(|entry| entry.place == *source)
                                    || live.block_views.contains(*source))
                                    && matches!(
                                        parameter.access,
                                        StructuralAccess::Owned
                                            | StructuralAccess::SharedBorrow
                                            | StructuralAccess::MutableBorrow
                                    )
                                    && (result.multiplicity != StructuralMultiplicity::Affine
                                        || parameter.access != StructuralAccess::SharedBorrow)
                                    && (parameter.multiplicity == result.multiplicity
                                        || result.multiplicity == StructuralMultiplicity::Affine
                                            && parameter.access == StructuralAccess::MutableBorrow
                                            && parameter.multiplicity
                                                == StructuralMultiplicity::Unrestricted)
                                    && terminal_semantics::view_descriptor_projected_qualifications(
                                        structural_types.declarations(),
                                        parameter.structural_type,
                                        &parameter.projected_qualifications,
                                    )
                            })
                            .map(|parameter| parameter.structural_type)
                    });
                let invalid = |reason| LoweringError::InvalidStructuralValueInput {
                    machine: function.machine,
                    place: *source,
                    reason,
                };
                if source_type != Some(result.structural_type) {
                    return Err(invalid(
                        "descriptor return source has no matching live carrier",
                    ));
                }
                if !matches!(
                    result.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                ) {
                    return Err(invalid("descriptor return requires nonlinear custody"));
                }
                if !terminal_semantics::view_descriptor_projected_qualifications(
                    structural_types.declarations(),
                    result.structural_type,
                    &result.projected_qualifications,
                ) {
                    return Err(invalid(
                        "descriptor return has non-descriptor child memberships",
                    ));
                }
                if !returned_claims.is_empty() {
                    return Err(invalid("descriptor return has unlowered returned claims"));
                }
                if !trivial_affine_locals.is_empty() {
                    return Err(invalid("descriptor return has unlowered local cleanup"));
                }
                if prepared.call_plan.result.as_ref().is_none_or(|placement| {
                    placement.shape != calling_conventions::ValueShape::integer(16, 8)
                }) {
                    return Err(invalid("descriptor return has no two-word ABI placement"));
                }
                provenance.edges.push(*psi_edge);
                return Ok(TargetControlTerminator::ReturnStructural {
                    psi_edge: *psi_edge,
                    source: target_operations::TargetStructuralReturnSource::SharedDescriptor {
                        place: *source,
                    },
                    cleanup_actions: cleanup_actions.into(),
                });
            }
            let matches_result = |structural_type, multiplicity| {
                structural_types.get(structural_type).is_some_and(|source| {
                    terminal_semantics::normal_completion::structural_return_carrier_matches(
                        result,
                        source,
                        multiplicity,
                    )
                })
            };
            if let Some(parameter) = function.structural_parameter(*source) {
                let actual = prepared
                    .parameter(*source)
                    .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
                let placement = prepared
                    .call_plan
                    .result
                    .as_ref()
                    .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
                if parameter.access != StructuralAccess::Owned
                    || !matches_result(parameter.structural_type, parameter.multiplicity)
                    || !trivial_affine_locals.is_empty()
                    || actual.shape != placement.shape
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                provenance.edges.push(*psi_edge);
                return Ok(TargetControlTerminator::ReturnStructural {
                    psi_edge: *psi_edge,
                    source: TargetStructuralReturnSource::Parameter(actual.clone()),
                    cleanup_actions: cleanup_actions.into(),
                });
            }
            let home = live
                .structural_homes
                .get(source)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            let expected_result_shape = structural_types.internal_owned_value_shape(
                home.structural_type(),
                prepared.call_plan.policy,
                home.shape,
            );
            if !matches_result(home.structural_type(), home.multiplicity())
                || prepared
                    .call_plan
                    .result
                    .as_ref()
                    .is_none_or(|placement| placement.shape != expected_result_shape)
                || !trivial_affine_locals.is_empty()
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            provenance.edges.push(*psi_edge);
            Ok(TargetControlTerminator::ReturnStructural {
                psi_edge: *psi_edge,
                source: target_operations::TargetStructuralReturnSource::Home(
                    home.to_requirement(structural_types)?,
                ),
                cleanup_actions: cleanup_actions.into(),
            })
        }
        AbstractOperation::Return {
            psi_edge,
            result,
            value,
            scalar_type,
            cleanup_actions,
        } => {
            let expected = function
                .result
                .scalar()
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            if *result != expected.value || *scalar_type != expected.scalar_type {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            plain_home_cleanup(function, live, structural_types, cleanup_actions)?;
            let expression = TargetScalarExpression::Source(super::scalar_sources::source(
                *value, function, live,
            )?);
            if expression.scalar_type() != *scalar_type {
                return Err(LoweringError::ValueTypeMismatch(*value));
            }
            provenance.edges.push(*psi_edge);
            Ok(TargetControlTerminator::ReturnScalar {
                psi_edge: *psi_edge,
                source_value: *value,
                expression,
                cleanup_actions: std::sync::Arc::from(cleanup_actions.as_slice()),
            })
        }
        AbstractOperation::StructuralCase { .. } => structural_case::lower(
            operation,
            function,
            prepared,
            live,
            structural_types,
            provenance,
        ),
        AbstractOperation::ReturnUnit {
            psi_edge,
            cleanup_actions,
        } => {
            if function.result != AbstractFunctionResult::Unit {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            plain_home_cleanup(function, live, structural_types, cleanup_actions)?;
            provenance.edges.push(*psi_edge);
            Ok(TargetControlTerminator::Return {
                psi_edge: *psi_edge,
                cleanup_actions: std::sync::Arc::from(cleanup_actions.as_slice()),
            })
        }
        AbstractOperation::Jump {
            psi_edge,
            target,
            bindings,
            structural_bindings,
            cleanup_actions,
        } => {
            // Reject jumps that discard a residual path overlapping a place/path
            // simultaneously being forwarded to the successor block.
            if cleanup_actions.iter().any(|action| {
                let TerminalAffineCleanupAction::DiscardResidual(discard) = action else {
                    return false;
                };
                structural_bindings.iter().any(|binding| {
                    binding.argument.place == discard.place
                        && (binding.argument.path.starts_with(&discard.path)
                            || discard.path.starts_with(&binding.argument.path))
                })
            }) {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let structural_indices = super::binding_indices(
                structural_bindings,
                function,
                structural_types,
                prepared,
                live,
            )?;
            let destination = function
                .block(*target)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            super::transfers::re_home_bound_references(
                function,
                structural_types,
                structural_bindings,
                &destination.structural_parameters,
                live,
            )?;
            let cleanup_actions = cleanup(live, cleanup_actions)?;
            provenance.edges.push(*psi_edge);
            Ok(TargetControlTerminator::Jump {
                successor: TargetControlSuccessor {
                    psi_edge: *psi_edge,
                    target: *target,
                    bindings: std::sync::Arc::from(bindings.as_slice()),
                    structural_bindings: std::sync::Arc::from(structural_bindings.as_slice()),
                    structural_indices,
                    work: std::sync::Arc::from([]),
                    cleanup_actions: cleanup_actions.into(),
                },
            })
        }
        AbstractOperation::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            let expression = if let Some((position, parameter)) = prepared
                .scalar_parameters
                .iter()
                .enumerate()
                .find(|(_, parameter)| {
                    parameter.value == *condition
                        && matches!(parameter.scalar_type, ScalarType::BooleanBits(_))
                }) {
                TargetBooleanExpression::Parameter {
                    source_value: *condition,
                    parameter_index: position,
                    location: crate::target_lowering::scalar::scalar_parameter_location(
                        &AbstractParameter {
                            value: *condition,
                            scalar_type: parameter.scalar_type,
                        },
                        &parameter.placement,
                        structural_types,
                    )?,
                }
            } else if let Some((_, value, _)) = live.booleans.get(condition) {
                TargetBooleanExpression::Immediate {
                    source_value: *condition,
                    value: *value,
                }
            } else if let Some(home) = live.scalar_homes.get(condition)
                && matches!(home.scalar_type, ScalarType::BooleanBits(_))
            {
                TargetBooleanExpression::ScalarHome(*home)
            } else if let Some(parameter) = live.scalar_block_parameters.get(condition)
                && matches!(parameter.scalar_type, ScalarType::BooleanBits(_))
            {
                TargetBooleanExpression::BlockParameter(*parameter)
            } else {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            };
            provenance
                .edges
                .extend([when_true.psi_edge, when_false.psi_edge]);
            let true_is_trivial =
                when_true.structural_bindings.is_empty() && when_true.cleanup_actions.is_empty();
            let false_is_trivial =
                when_false.structural_bindings.is_empty() && when_false.cleanup_actions.is_empty();
            let trivial_successor = |edge: &abstract_operations::AbstractSuccessor| {
                let destination = function
                    .block(edge.target)
                    .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
                if !destination.structural_parameters.is_empty() {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                Ok(TargetControlSuccessor {
                    psi_edge: edge.psi_edge,
                    target: edge.target,
                    bindings: std::sync::Arc::from(edge.bindings.as_slice()),
                    structural_bindings: std::sync::Arc::from([]),
                    structural_indices: std::sync::Arc::from([]),
                    work: std::sync::Arc::from([]),
                    cleanup_actions: std::sync::Arc::from([]),
                })
            };
            let (lowered_true, lowered_false) = if true_is_trivial && false_is_trivial {
                (
                    trivial_successor(when_true)?,
                    trivial_successor(when_false)?,
                )
            } else {
                let (lowered_true, true_edge_exit) = if true_is_trivial {
                    (
                        trivial_successor(when_true)?,
                        live.reference_edge_exit(when_true.target),
                    )
                } else {
                    live.with_edge_scope(when_true.target, |edge_live| {
                        successor(edge_live, when_true)
                    })?
                };
                let (lowered_false, false_edge_exit) = if false_is_trivial {
                    (
                        trivial_successor(when_false)?,
                        live.reference_edge_exit(when_false.target),
                    )
                } else {
                    live.with_edge_scope(when_false.target, |edge_live| {
                        successor(edge_live, when_false)
                    })?
                };
                live.finish_reference_edges(vec![true_edge_exit, false_edge_exit]);
                (lowered_true, lowered_false)
            };
            Ok(TargetControlTerminator::Conditional {
                condition_source: *condition,
                condition: expression,
                when_true: lowered_true,
                when_false: lowered_false,
            })
        }
        _ => Err(LoweringError::unsupported_control_flow(function.machine)),
    }
}

#[cfg(test)]
mod external_completion_tests;
