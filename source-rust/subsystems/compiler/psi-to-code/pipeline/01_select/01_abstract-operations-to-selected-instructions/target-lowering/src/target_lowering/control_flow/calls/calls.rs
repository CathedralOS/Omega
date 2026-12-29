// Lowers `Call`, `CallStructural`, `InvokeNoNormal`, and affine `CleanupCall`
// sites by matching callee ABI contracts, dispatching structural argument
// lowering, and landing call results.

use super::primitive_storage::retain_result;
use super::{LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::control_flow::PendingInstructions;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::function_signature::{
    PreparedFunctionSignature, prepare_function_signature,
};
use crate::target_lowering::scalar::byte_views::is_byte_parameter;
use crate::target_lowering::scalar::element_views::is_element_view_parameter;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use crate::target_lowering::unit::roster_arguments::lower_structural_argument;
use abstract_operations::{
    AbstractCallSignature, AbstractCallTarget, AbstractFunction, AbstractFunctionResult,
    AbstractOperation, AbstractResult, AbstractStructuralCallResult, StructuralCallFormal,
};
use calling_conventions::ValueLocation;
use semantic_vocabulary::{MachineId, ObligationId, OperationId, PlaceId, ValueId};
use target::NativeTarget;
use target_operations::TargetStructuralResultContract;
use target_operations::{
    ScalarFunctionAbi, TargetCallResult, TargetStructuralArgument, TargetStructuralHomeRequirement,
    TargetStructuralParameter, TargetUnitOperation, TargetUnitScalarCallArgument,
};
use terminal_psi::{
    ClaimTransfer, CrashRouteBucket, StructuralAccess, StructuralArgument,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralTypeShape,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallContract {
    PublishedScalar, // Legacy pure-scalar `Call` that must match a published `ScalarFunctionAbi`.
    Ordinary,        // General `CallStructural` supporting unit, scalar, or structural results.
}

pub(crate) fn lower_no_normal(
    operation: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    target: NativeTarget,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    scalar_abis: &DenseIdMap<MachineId, ScalarFunctionAbi>,
    types: &StructuralTypeLookup<'_>,
    prepared: &PreparedFunctionSignature,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
    live: &LiveDefinitions<'_>,
    operations: &PendingInstructions,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
) -> Result<target_operations::TargetControlTerminator, LoweringError> {
    let AbstractOperation::InvokeNoNormal {
        psi_edge,
        callee,
        arguments: scalar_values,
        structural_arguments,
        claim_transfers,
        requirement_obligations,
        crash_continuations,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let declaration = functions
        .get(callee)
        .copied()
        .ok_or(LoweringError::UnknownCallTarget(*callee))?;
    if scalar_values.len() != declaration.parameters.len() {
        return Err(LoweringError::CallArgumentCountMismatch {
            callee: *callee,
            expected: declaration.parameters.len(),
            actual: scalar_values.len(),
        });
    }
    if structural_arguments.len() != declaration.structural_parameters.len() {
        return Err(LoweringError::StructuralCallArgumentCountMismatch {
            callee: *callee,
            expected: declaration.structural_parameters.len(),
            actual: structural_arguments.len(),
        });
    }
    let signature = super::call_signature::prepare(
        function.machine,
        AbstractCallSignature::Machine(declaration),
        scalar_abis.get(callee),
        target,
        types,
    )?;
    let scalar_arguments = scalar_values
        .iter()
        .zip(&signature.scalar_parameters)
        .enumerate()
        .map(|(position, (value, parameter))| {
            scalar_argument(*callee, position, *value, parameter, function, live)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let arguments = structural_arguments
        .iter()
        .zip(declaration.structural_parameters.iter())
        .zip(&signature.parameters)
        .map(|((argument, formal), destination)| {
            structural_argument(
                argument,
                &StructuralCallFormal::from(formal),
                destination,
                *callee,
                function,
                types,
                prepared,
                parameters_by_place,
                live,
                operations,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let access_bindings = super::references::access_call_custody(
        function,
        declaration,
        semantic_vocabulary::InvocationSite::InvokeNoNormal(*psi_edge),
        structural_arguments,
        types,
        live,
    )?;
    let declared_result = declaration.result.clone();
    provenance.edges.push(*psi_edge);
    Ok(target_operations::TargetControlTerminator::InvokeNoNormal {
        psi_edge: *psi_edge,
        callee: *callee,
        call_plan: signature.call_plan.into_call_plan(),
        scalar_arguments: scalar_arguments.into(),
        arguments: arguments.into(),
        access_bindings: access_bindings.into(),
        claim_transfers: std::sync::Arc::from(claim_transfers.as_slice()),
        requirement_obligations: std::sync::Arc::from(requirement_obligations.as_slice()),
        crash_continuations: std::sync::Arc::from(crash_continuations.as_slice()),
        declared_result,
    })
}

struct Invocation<'a> {
    psi_operation: OperationId,
    suspension_crossing: Option<semantic_vocabulary::SuspensionCrossingId>,
    target: AbstractCallTarget,
    diagnostic_owner: MachineId, // Callee machine when static, or caller machine for indirect callables.
    scalar_arguments: &'a [ValueId],
    structural_arguments: &'a [StructuralArgument],
    opened_arguments: &'a [(usize, semantic_vocabulary::StructuralTypeId)], // (position, stored_type) for opened package fields.
    claim_transfers: &'a [ClaimTransfer],
    requirement_obligations: &'a [ObligationId],
    crash_continuations: &'a [CrashRouteBucket],
    result: &'a AbstractStructuralCallResult,
}

pub(crate) fn lower_call<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    target: NativeTarget,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    callables: &terminal_psi::TerminalCallableCatalog,
    scalar_abis: &DenseIdMap<MachineId, ScalarFunctionAbi>,
    prepared: &PreparedFunctionSignature,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
) -> Result<(), LoweringError> {
    let borrowed = if let AbstractOperation::CallStructural {
        result: AbstractStructuralCallResult::Structural { result, .. },
        ..
    } = operation
    {
        Some(result)
    } else {
        None
    };
    lower_call_inner(
        operation,
        borrowed,
        site,
        target,
        functions,
        callables,
        scalar_abis,
        prepared,
        parameters_by_place,
    )
}

pub(crate) fn lower_call_owned<'a>(
    operation: &AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    target: NativeTarget,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    callables: &terminal_psi::TerminalCallableCatalog,
    scalar_abis: &DenseIdMap<MachineId, ScalarFunctionAbi>,
    prepared: &PreparedFunctionSignature,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
) -> Result<(), LoweringError> {
    lower_call_inner(
        operation,
        None,
        site,
        target,
        functions,
        callables,
        scalar_abis,
        prepared,
        parameters_by_place,
    )
}

fn lower_call_inner<'a>(
    operation: &AbstractOperation,
    borrowed_result: Option<&'a terminal_psi::StructuralOperationResult>,
    site: &mut RowSite<'_, 'a>,
    target: NativeTarget,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    callables: &terminal_psi::TerminalCallableCatalog,
    scalar_abis: &DenseIdMap<MachineId, ScalarFunctionAbi>,
    prepared: &PreparedFunctionSignature,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
) -> Result<(), LoweringError> {
    let inlined_origins = site.inlined_origins;
    let (function, types, live, operations, provenance) = site.parts();
    let published_result;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    let (call, contract) = match operation {
        AbstractOperation::CallStructural {
            psi_operation,
            suspension_crossing,
            callee,
            arguments,
            structural_arguments,
            opening,
            claim_transfers,
            result,
            requirement_obligations,
            crash_continuations,
        } => {
            let call = Invocation {
                psi_operation: *psi_operation,
                suspension_crossing: *suspension_crossing,
                target: *callee,
                diagnostic_owner: callee.machine().unwrap_or(function.machine),
                scalar_arguments: arguments,
                structural_arguments,
                opened_arguments: opening
                    .as_ref()
                    .map_or(&[], |call| call.stored_arguments.as_slice()),
                claim_transfers,
                requirement_obligations,
                crash_continuations,
                result,
            };
            (call, CallContract::Ordinary)
        }
        AbstractOperation::Call {
            psi_operation,
            suspension_crossing,
            result,
            scalar_type,
            callee,
            arguments,
            requirement_obligations,
            crash_continuations,
        } => {
            published_result = AbstractStructuralCallResult::Scalar(AbstractResult {
                value: *result,
                scalar_type: *scalar_type,
            });
            let call = Invocation {
                psi_operation: *psi_operation,
                suspension_crossing: *suspension_crossing,
                target: AbstractCallTarget::Machine(*callee),
                diagnostic_owner: *callee,
                scalar_arguments: arguments,
                structural_arguments: &[],
                opened_arguments: &[],
                claim_transfers: &[],
                requirement_obligations,
                crash_continuations,
                result: &published_result,
            };
            (call, CallContract::PublishedScalar)
        }
        _ => return Err(LoweringError::unsupported_control_flow(function.machine)),
    };
    let (declaration, callee_function) = match call.target {
        AbstractCallTarget::Machine(machine) => {
            let callee = functions
                .get(&machine)
                .copied()
                .ok_or(LoweringError::UnknownCallTarget(machine))?;
            (AbstractCallSignature::Machine(callee), Some(callee))
        }
        AbstractCallTarget::Callable { callee, contract } => {
            let contract = callables
                .contract(contract)
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            let operand = super::scalar_sources::source(callee, function, live)?;
            if operand.scalar_type() != semantic_vocabulary::ScalarType::Callable(contract.id) {
                return Err(LoweringError::ValueTypeMismatch(callee));
            }
            (AbstractCallSignature::Callable(contract), None)
        }
    };
    if callee_function.is_none()
        && !types.catalog().access_views().is_empty()
        && (0..declaration.structural_parameter_count()).any(|position| {
            declaration
                .structural_parameter(position)
                .is_some_and(|formal| {
                    types
                        .catalog()
                        .access_views()
                        .iter()
                        .any(|plan| plan.carrier == formal.structural_type)
                })
        })
    {
        return Err(LoweringError::AccessDynamicCallRequiresBinding {
            caller: function.machine,
            operation: call.psi_operation,
        });
    }
    let access_bindings = if let Some(callee) = callee_function {
        super::references::access_call_custody(
            function,
            callee,
            call.psi_operation.into(),
            call.structural_arguments,
            types,
            live,
        )?
    } else {
        Vec::new()
    };
    let (signature, structural_home) = match contract {
        CallContract::PublishedScalar => {
            let callee =
                callee_function.ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            let prepared = if let Some(existing) = types.published_scalar_signature(callee.machine)
            {
                let AbstractStructuralCallResult::Scalar(result) = call.result else {
                    return Err(LoweringError::UnitScalarCallTargetShapeUnsupported(
                        callee.machine,
                    ));
                };
                let Some(callee_result) = callee.result.scalar() else {
                    return Err(LoweringError::UnitScalarCallTargetShapeUnsupported(
                        callee.machine,
                    ));
                };
                if result.scalar_type != callee_result.scalar_type {
                    return Err(LoweringError::UnitScalarCallResultTypeMismatch {
                        callee: callee.machine,
                        result: result.value,
                    });
                }
                if call.scalar_arguments.len() != callee.parameters.len()
                    || call.scalar_arguments.len() != existing.call_plan.parameters.len()
                {
                    return Err(LoweringError::CallArgumentCountMismatch {
                        callee: callee.machine,
                        expected: callee.parameters.len(),
                        actual: call.scalar_arguments.len(),
                    });
                }
                existing
            } else {
                let prepared: std::rc::Rc<super::call_signature::PreparedCallSignature> =
                    std::rc::Rc::new(
                        published_scalar_contract(&call, callee, target, types, scalar_abis)?
                            .into(),
                    );
                types.record_published_scalar_signature(
                    callee.machine,
                    std::rc::Rc::clone(&prepared),
                );
                prepared
            };
            (prepared, None)
        }
        CallContract::Ordinary => ordinary_contract(
            &call,
            declaration,
            callee_function.and_then(|callee| scalar_abis.get(&callee.machine)),
            function,
            target,
            types,
        )?,
    };
    let moved = if call.structural_arguments.is_empty() {
        super::references::ReferenceStorageMap::new()
    } else {
        super::references::moved_argument_leaves(live, call.structural_arguments)
    };
    let stored = super::references::stage_stored_effects(
        function,
        call.psi_operation,
        callee_function,
        types,
        live,
        call.structural_arguments,
    )?;
    let scalar_arguments = if call.scalar_arguments.is_empty() {
        Vec::new()
    } else {
        call.scalar_arguments
            .iter()
            .zip(&signature.scalar_parameters)
            .enumerate()
            .map(|(position, (value, parameter))| {
                scalar_argument(
                    call.diagnostic_owner,
                    position,
                    *value,
                    parameter,
                    function,
                    live,
                )
            })
            .collect::<Result<Vec<_>, _>>()?
    };
    let arguments = if call.structural_arguments.is_empty() {
        Vec::new()
    } else {
        call.structural_arguments
            .iter()
            .zip(
                (0..declaration.structural_parameter_count())
                    .map(|position| declaration.structural_parameter(position)),
            )
            .zip(&signature.parameters)
            .enumerate()
            .map(|(position, ((argument, declaration), destination))| {
                let mut declaration =
                    declaration.ok_or(LoweringError::unsupported_control_flow(function.machine))?;
                let opened = if call.opened_arguments.is_empty() {
                    None
                } else {
                    call.opened_arguments
                        .iter()
                        .find(|(arg_index, _)| *arg_index == position)
                };
                let opened_referent = opened
                    .filter(|_| {
                        declaration.access != StructuralAccess::Owned
                            && matches!(
                                argument.path.last(),
                                Some(terminal_psi::StructuralPathSegment::Referent)
                            )
                    })
                    .map(|_| declaration.structural_type);
                if let Some((_, stored)) = opened {
                    if declaration.access == StructuralAccess::Owned
                        && declaration.structural_type != *stored
                    {
                        return Err(LoweringError::unsupported_control_flow(function.machine));
                    }
                    // An owned carrier keeps its normal move. Only a borrowed
                    // field needs a separate opened referent in the target ABI.
                    declaration.structural_type = *stored;
                }
                let mut target = structural_argument(
                    argument,
                    &declaration,
                    destination,
                    call.diagnostic_owner,
                    function,
                    types,
                    prepared,
                    parameters_by_place,
                    live,
                    operations,
                )?;
                target.opened_referent = opened_referent;
                Ok(target)
            })
            .collect::<Result<Vec<_>, LoweringError>>()?
    };
    let result = land_result(
        contract,
        &call,
        borrowed_result,
        declaration,
        structural_home,
        &moved,
        function,
        inlined_origins,
        types,
        live,
    )?;
    if !moved.is_empty() {
        super::references::commit_argument_moves(live, &moved);
    }
    super::references::commit_stored_effects(live, stored);
    operations.push(TargetUnitOperation::Call {
        origin: target_operations::NativeCallOrigin::Authored,
        psi_operation: call.psi_operation,
        suspension_crossing: call.suspension_crossing,
        target: match call.target {
            AbstractCallTarget::Machine(machine) => {
                target_operations::NativeCallTarget::Machine(machine)
            }
            AbstractCallTarget::Callable { callee, contract } => {
                target_operations::NativeCallTarget::Callable { callee, contract }
            }
        },
        call_plan: signature.call_plan.clone().into_call_plan(),
        result,
        scalar_arguments: scalar_arguments.into(),
        arguments: arguments.into(),
        access_bindings: access_bindings.into(),
        claim_transfers: std::sync::Arc::from(call.claim_transfers),
        requirement_obligations: std::sync::Arc::from(call.requirement_obligations),
        crash_continuations: std::sync::Arc::from(call.crash_continuations),
    });
    provenance.operations.push(call.psi_operation);
    Ok(())
}

fn land_result<'a>(
    contract: CallContract,
    call: &Invocation<'_>,
    borrowed_result: Option<&'a terminal_psi::StructuralOperationResult>,
    declaration: AbstractCallSignature<'_>,
    structural_home: Option<TargetStructuralHomeRequirement>,
    moved: &super::references::ReferenceStorageMap,
    function: &optimization_unit::PsiOptimizationFunction,
    inlined_origins: &abstract_operations::InlinedProvenanceOrigins,
    types: &StructuralTypeLookup<'_>,
    live: &mut LiveDefinitions<'a>,
) -> Result<TargetCallResult, LoweringError> {
    Ok(match call.result {
        AbstractStructuralCallResult::Unit => TargetCallResult::Unit,
        AbstractStructuralCallResult::Scalar(result) => {
            if contract == CallContract::PublishedScalar
                && super::scalar_sources::source(result.value, function, live).is_ok()
            {
                return Err(LoweringError::DuplicateValue(result.value));
            }
            TargetCallResult::Scalar(retain_result(call.psi_operation, *result, live)?)
        }
        AbstractStructuralCallResult::Structural { result, .. } => {
            let result_home =
                structural_home.ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            let reference_results = super::references::call_results(
                function,
                declaration,
                types,
                result,
                call.structural_arguments,
                live,
                moved,
            )?;
            let callee_result = match declaration {
                AbstractCallSignature::Machine(callee) => {
                    let result_declaration = callee
                        .result
                        .structural()
                        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
                    TargetStructuralResultContract::Machine(result_declaration.clone())
                }
                AbstractCallSignature::Callable(contract) => {
                    let terminal_psi::BoundaryMachineResult::Structural(result_declaration) =
                        &contract.result
                    else {
                        return Err(LoweringError::unsupported_control_flow(function.machine));
                    };
                    TargetStructuralResultContract::Callable(result_declaration.clone())
                }
            };
            if live
                .structural_homes
                .insert(
                    result.place,
                    match borrowed_result {
                        Some(borrowed) => super::LiveStructuralHome::operation(
                            call.psi_operation,
                            borrowed,
                            result_home.layout.shape(),
                        ),
                        None => super::LiveStructuralHome::operation_owned(
                            call.psi_operation,
                            std::sync::Arc::new(result.clone()),
                            result_home.layout.shape(),
                        ),
                    },
                )
                .is_some()
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            if types
                .get(result.structural_type)
                .is_some_and(|declaration| {
                    declaration.shape.is_bounded_owned_byte_sequence()
                        || declaration.shape.is_view_descriptor()
                })
                && live
                    .views
                    .insert(result.place, (call.psi_operation, result.structural_type))
                    .is_some()
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            TargetCallResult::Structural(std::sync::Arc::new(
                target_operations::TargetStructuralCallResult {
                    result: result.clone(),
                    callee_result,
                    result_home: Some(result_home),
                    reference_results: reference_results.into_boxed_slice(),
                    descriptor_origins: types
                        .call_origins(
                            function.machine,
                            call.psi_operation,
                            result.place,
                            inlined_origins,
                        )?
                        .into_boxed_slice(),
                },
            ))
        }
    })
}

fn published_scalar_contract(
    call: &Invocation<'_>,
    callee_function: &AbstractFunction,
    target: NativeTarget,
    types: &StructuralTypeLookup<'_>,
    scalar_abis: &DenseIdMap<MachineId, ScalarFunctionAbi>,
) -> Result<PreparedFunctionSignature, LoweringError> {
    let callee = call.diagnostic_owner;
    let unsupported = || LoweringError::UnitScalarCallTargetShapeUnsupported(callee);
    let AbstractStructuralCallResult::Scalar(result) = call.result else {
        return Err(unsupported());
    };
    if !callee_function.structural_parameters.is_empty() || !callee_function.entry_claims.is_empty()
    {
        return Err(unsupported());
    }
    let callee_result = callee_function.result.scalar().ok_or_else(unsupported)?;
    let result_shape = calling_conventions::ValueShape::for_internal_scalar(result.scalar_type)
        .ok_or(LoweringError::UnitScalarCallIntegerTypeUnsupported(
            result.value,
        ))?;
    if result.scalar_type != callee_result.scalar_type {
        return Err(LoweringError::UnitScalarCallResultTypeMismatch {
            callee,
            result: result.value,
        });
    }
    let target_abi = scalar_abis
        .get(&callee)
        .ok_or(LoweringError::UnitScalarCallTargetAbiMismatch(callee))?;
    let parameter_shapes = callee_function
        .parameters
        .iter()
        .map(|parameter| {
            calling_conventions::ValueShape::for_internal_scalar(parameter.scalar_type)
                .ok_or_else(unsupported)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let call_plan = crate::target_lowering::structural_signature::StructuralCallSignature::derive(
        &parameter_shapes,
        [],
        Some(result_shape),
        &calling_conventions::terminal_layout::StructuralLayouts::default(),
        calling_conventions::CallingPolicy::for_machine(
            target,
            types.permits_extended_arguments(callee),
        ),
    )?
    .bind_scalar_plan(&target_abi.call_plan)
    .ok_or(LoweringError::UnitScalarCallTargetAbiMismatch(callee))?;
    if call.scalar_arguments.len() != callee_function.parameters.len()
        || call.scalar_arguments.len() != call_plan.parameters.len()
    {
        return Err(LoweringError::CallArgumentCountMismatch {
            callee,
            expected: callee_function.parameters.len(),
            actual: call.scalar_arguments.len(),
        });
    }
    let placement_unsupported = || LoweringError::UnitScalarCallResultPlacementUnsupported {
        callee,
        result: result.value,
    };
    let result_placement = call_plan
        .result
        .as_ref()
        .ok_or_else(placement_unsupported)?;
    let wide_result = result_shape.byte_size > 8 && result_shape.byte_size.is_multiple_of(8);
    let supported = if wide_result {
        result_placement.shape == result_shape
            && (matches!(
                result_placement.locations.as_slice(),
                [ValueLocation::Indirect { byte_size, .. }] if *byte_size == result_shape.byte_size
            ) || (!result_placement.locations.is_empty()
                && result_placement
                    .locations
                    .iter()
                    .all(|loc| matches!(loc, ValueLocation::Register { .. }))))
    } else {
        matches!(
            result_placement.locations.as_slice(),
            [ValueLocation::Register {
                value_byte_offset: 0,
                byte_size,
                ..
            }] if *byte_size == result_shape.byte_size
        )
    };
    if !supported {
        return Err(placement_unsupported());
    }
    let parameters_match = target_abi.parameters.len() == callee_function.parameters.len()
        && target_abi.parameters.len() == call_plan.parameters.len()
        && target_abi
            .parameters
            .iter()
            .zip(callee_function.parameters.iter().zip(&call_plan.parameters))
            .all(|(actual, (parameter, placement))| {
                actual.value == parameter.value
                    && actual.scalar_type == parameter.scalar_type
                    && actual.placement == *placement
            });
    let result_matches = target_abi.result.as_ref().is_some_and(|actual| {
        actual.value == callee_result.value
            && actual.scalar_type == callee_result.scalar_type
            && actual.placement == *result_placement
    });
    if !parameters_match || !result_matches || target_abi.call_plan != *call_plan {
        return Err(LoweringError::UnitScalarCallTargetAbiMismatch(callee));
    }
    Ok(PreparedFunctionSignature {
        call_plan,
        scalar_parameters: target_abi.parameters.clone(),
        parameters: Vec::new(),
    })
}

fn ordinary_contract(
    call: &Invocation<'_>,
    declaration: AbstractCallSignature<'_>,
    abi: Option<&ScalarFunctionAbi>,
    function: &optimization_unit::PsiOptimizationFunction,
    target: NativeTarget,
    types: &StructuralTypeLookup<'_>,
) -> Result<
    (
        std::rc::Rc<super::call_signature::PreparedCallSignature>,
        Option<TargetStructuralHomeRequirement>,
    ),
    LoweringError,
> {
    if call.scalar_arguments.len() != declaration.scalar_parameter_count() {
        return Err(LoweringError::CallArgumentCountMismatch {
            callee: call.diagnostic_owner,
            expected: declaration.scalar_parameter_count(),
            actual: call.scalar_arguments.len(),
        });
    }
    if call.structural_arguments.len() != declaration.structural_parameter_count() {
        return Err(LoweringError::StructuralCallArgumentCountMismatch {
            callee: call.diagnostic_owner,
            expected: declaration.structural_parameter_count(),
            actual: call.structural_arguments.len(),
        });
    }
    let home = match call.result {
        AbstractStructuralCallResult::Unit => {
            if !declaration.is_unit_result() {
                return Err(LoweringError::UnitCallTargetKindMismatch(
                    call.diagnostic_owner,
                ));
            }
            None
        }
        AbstractStructuralCallResult::Scalar(result) => {
            if declaration.scalar_result() != Some(result.scalar_type) {
                return Err(LoweringError::UnitScalarCallResultTypeMismatch {
                    callee: call.diagnostic_owner,
                    result: result.value,
                });
            }
            None
        }
        AbstractStructuralCallResult::Structural { .. } => {
            Some(structural_result_home(call, declaration, function, types)?)
        }
    };
    let signature = match declaration {
        AbstractCallSignature::Machine(callee) => {
            if let Some(prepared) = types.machine_signature(callee.machine) {
                prepared
            } else {
                let prepared = std::rc::Rc::new(super::call_signature::prepare(
                    function.machine,
                    declaration,
                    abi,
                    target,
                    types,
                )?);
                types.record_machine_signature(callee.machine, std::rc::Rc::clone(&prepared));
                prepared
            }
        }
        AbstractCallSignature::Callable(_) => std::rc::Rc::new(super::call_signature::prepare(
            function.machine,
            declaration,
            abi,
            target,
            types,
        )?),
    };
    Ok((signature, home))
}

fn structural_result_home(
    call: &Invocation<'_>,
    declaration: AbstractCallSignature<'_>,
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralHomeRequirement, LoweringError> {
    let AbstractStructuralCallResult::Structural { result, .. } = call.result else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let callee_result = declaration
        .structural_result()
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let result_home = super::aggregate_results::home(call.psi_operation, result, types)?;
    if callee_result.structural_type != result.structural_type
        || callee_result.multiplicity != result.multiplicity
        || !result_qualifications_match(callee_result.qualifications, result)
        || !projected_qualifications_include(
            &result.projected_qualifications,
            callee_result.projected_qualifications,
        )
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    Ok(result_home)
}

fn projected_qualifications_include(
    actual: &[terminal_psi::StructuralPathQualification],
    required: &[terminal_psi::StructuralPathQualification],
) -> bool {
    if required.is_empty() {
        return true;
    }
    if required.len() > actual.len() {
        return false;
    }
    if required == actual {
        return true;
    }
    if actual.len() <= 16 {
        return required.iter().all(|row| actual.contains(row));
    }
    if actual.is_sorted() {
        return required.iter().all(|row| actual.binary_search(row).is_ok());
    }
    let mut sorted_refs: Vec<&terminal_psi::StructuralPathQualification> = actual.iter().collect();
    sorted_refs.sort_unstable();
    required
        .iter()
        .all(|row| sorted_refs.binary_search(&row).is_ok())
}

// Fast-path avoids heap allocation and sorting when the call mints no new
// qualifications and the callee/result slices are already strictly sorted.
fn result_qualifications_match(
    qualifications: &[semantic_vocabulary::StructuralDomainId],
    result: &terminal_psi::StructuralOperationResult,
) -> bool {
    if result.qualification_establishments.is_empty() {
        if qualifications.is_empty() {
            return result.qualifications.is_empty();
        }
        if qualifications == result.qualifications.as_slice()
            && result
                .qualifications
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            return true;
        }
    }
    let minted = result
        .qualification_establishments
        .iter()
        .map(|establishment| establishment.domain);
    let mut expected =
        Vec::with_capacity(qualifications.len() + result.qualification_establishments.len());
    expected.extend_from_slice(qualifications);
    expected.extend(minted);
    if !expected.is_sorted() {
        expected.sort_unstable();
    }
    expected.dedup();
    let mut actual: Vec<_> = result.qualifications.to_vec();
    if !actual.is_sorted() {
        actual.sort_unstable();
    }
    actual.dedup();
    actual.len() == result.qualifications.len() && actual == expected
}

fn scalar_argument(
    callee: MachineId,
    position: usize,
    value: ValueId,
    parameter: &super::call_signature::PreparedScalarCallFormal,
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
) -> Result<TargetUnitScalarCallArgument, LoweringError> {
    let source = super::scalar_sources::source(value, function, live)?;
    if source.scalar_type() != parameter.scalar_type {
        return Err(LoweringError::CallArgumentTypeMismatch {
            callee,
            argument: value,
        });
    }
    Ok(TargetUnitScalarCallArgument {
        parameter_index: u32::try_from(position)
            .map_err(|_| LoweringError::unsupported_control_flow(function.machine))?,
        source,
        placement: parameter.placement.clone(),
    })
}

pub(crate) fn structural_argument(
    argument: &StructuralArgument,
    formal: &StructuralCallFormal<'_>,
    placement: &super::call_signature::PreparedStructuralCallFormal,
    callee: MachineId,
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    prepared: &PreparedFunctionSignature,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
    live: &LiveDefinitions<'_>,
    operations: &PendingInstructions,
) -> Result<TargetStructuralArgument, LoweringError> {
    let formal_has_qualifications = !formal.qualifications.is_empty();
    let formal_has_projected_qualifications = !formal.projected_qualifications.is_empty();
    let declaration = &StructuralParameterDeclaration {
        place: argument.place,
        position: formal.position,
        structural_type: formal.structural_type,
        multiplicity: formal.multiplicity,
        access: formal.access,
        qualifications: terminal_psi::ThinList::new(),
        projected_qualifications: terminal_psi::ThinList::new(),
        additional_input_qualifications: terminal_psi::ThinList::new(),
    };
    let destination = &TargetStructuralParameter {
        place: argument.place,
        structural_type: formal.structural_type,
        multiplicity: formal.multiplicity,
        access: formal.access,
        projected_qualifications: Vec::new().into(),
        shape: placement.shape,
        placement: placement.placement.clone(),
    };
    let formal_type = types.get(declaration.structural_type);
    let source_parameter = parameters_by_place.get(&argument.place).copied();
    let has_structural_home = live.structural_homes.contains_key(&argument.place);
    let is_block_view = live.block_views.contains(argument.place);
    let is_address_join = live.address_joins.contains(argument.place);
    // Only view formals can receive an array window. Resolving an argument's
    // backing asks for its byte extent, which opaque loans need never reveal.
    if formal_type.is_some_and(|ty| ty.shape.is_view_descriptor())
        && (source_parameter.is_some() || has_structural_home || is_block_view || is_address_join)
    {
        let root = crate::target_lowering::unit::argument_roots::resolve(
            argument.place,
            function,
            prepared.parameters.iter(),
            live,
            types,
        )?;
        if let Some(presentation) =
            crate::target_lowering::unit::roster_arguments::fixed_array_view_argument(
                argument,
                declaration,
                destination.shape,
                &destination.placement,
                callee,
                &root.declaration,
                root.backing_shape.byte_size,
                root.source,
                types,
            )?
        {
            return Ok(presentation);
        }
    }
    if let Some(argument) = super::byte_arguments::shared_owner_view(
        argument,
        declaration,
        formal_has_projected_qualifications,
        destination,
        function,
        prepared,
        live,
        types,
    )? {
        return Ok(argument);
    }
    if argument.path.contains(&StructuralPathSegment::Referent) {
        return super::references::reference_call_argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    if super::aggregate_borrows::is_reference(declaration, types) {
        return super::borrowed_calls::storage_argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    if super::owned_arguments::is_owned_parameter(declaration, types) {
        return super::owned_arguments::argument(
            placement.policy,
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    if super::primitive_storage::is_primitive_reference(declaration, types)
        && (argument.path.is_empty() || has_structural_home || source_parameter.is_some())
    {
        return super::borrowed_calls::argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    let view =
        is_byte_parameter(declaration, types) || is_element_view_parameter(declaration, types);
    let invocation_projection = !argument.path.is_empty()
        && !formal_type.is_some_and(|ty| matches!(ty.shape, StructuralTypeShape::ByteSequence(_)))
        && (source_parameter.is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
            || is_block_view);
    // A projection through an incoming borrow uses its occurrence's storage
    // geometry even when the selected field is itself a typed view.
    if (invocation_projection || !view && is_address_join)
        && argument.access != StructuralAccess::Owned
    {
        return super::borrowed_calls::storage_argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    if is_address_join {
        return super::borrowed_calls::address_join_window_argument(
            argument,
            declaration,
            destination,
            function,
            live,
            types,
        );
    }
    if is_block_view || (view && (live.views.contains_key(&argument.place) || has_structural_home))
    {
        return super::borrowed_calls::byte_argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    if argument.path.is_empty()
        && declaration.access == argument.access
        && let Some(source) = source_parameter
        && declaration.access.admits_referent(source.access)
        && source.structural_type == declaration.structural_type
        && let Some(pointer) = formal_type.and_then(|ty| {
            calling_conventions::terminal_layout::opaque_borrow_transport(
                &ty.shape,
                argument.access,
            )
        })
        && source.shape == pointer
        && destination.shape == pointer
    {
        return super::borrowed_calls::direct_referent(
            argument,
            declaration,
            destination,
            source.structural_type,
            source.placement.clone().into(),
            types,
        )
        .ok_or(LoweringError::UnknownStructuralType(source.structural_type));
    }
    if has_structural_home {
        return super::borrowed_calls::argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    lower_structural_argument(
        argument,
        declaration,
        formal_has_qualifications,
        formal_has_projected_qualifications,
        destination.shape,
        &destination.placement,
        callee,
        function,
        types,
        parameters_by_place,
        &live.structural_homes,
        &live.views,
        operations,
        &super::scalar_sources::ScalarSources::from(live),
    )
}

pub(crate) fn lower_cleanup_calls(
    terminator: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    target: NativeTarget,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    types: &StructuralTypeLookup<'_>,
    prepared: &PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    operations: &mut PendingInstructions,
) -> Result<(), LoweringError> {
    for (edge, actions) in terminator.cleanup_rosters() {
        for (ordinal, action) in actions.iter().enumerate() {
            let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action else {
                continue;
            };
            let callee = functions
                .get(&cleanup.cleanup_machine)
                .copied()
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            let declaration = types
                .get(cleanup.structural_type)
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
            let [parameter] = callee.structural_parameters.as_ref() else {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            };
            if declaration
                .nominal_cleanup
                .as_ref()
                .is_none_or(|selection| {
                    selection.cleanup_machine != Some(cleanup.cleanup_machine)
                        || selection.declaration.identity() != declaration.identity
                })
                || cleanup.subject.access != StructuralAccess::Owned
                || callee.result != AbstractFunctionResult::Unit
                || !callee.parameters.is_empty()
                || parameter.position != 0
                || parameter.structural_type != cleanup.structural_type
                || parameter.access != StructuralAccess::Owned
                || parameter.multiplicity != declaration.multiplicity
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let signature = prepare_function_signature(callee, target, types, None)?;
            let mut arguments = Vec::with_capacity(callee.structural_parameters.len());
            for (parameter, destination) in callee
                .structural_parameters
                .iter()
                .zip(&signature.parameters)
            {
                arguments.push(super::owned_arguments::argument(
                    signature.call_plan.policy,
                    &cleanup.subject,
                    parameter,
                    destination,
                    function,
                    prepared,
                    live,
                    types,
                )?);
            }
            if !signature.scalar_parameters.is_empty()
                || signature.parameters.len() != callee.structural_parameters.len()
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            operations.push(TargetUnitOperation::CleanupCall {
                owner: target_operations::CallSiteOwner::CleanupAction {
                    edge,
                    action_ordinal: ordinal
                        .try_into()
                        .map_err(|_| LoweringError::unsupported_control_flow(function.machine))?,
                },
                callee: cleanup.cleanup_machine,
                call_plan: signature.call_plan.into_call_plan(),
                arguments: arguments.into(),
                claim_transfers: std::sync::Arc::from(cleanup.claim_transfers.as_slice()),
                requirement_obligations: std::sync::Arc::from(
                    cleanup.requirement_obligations.as_slice(),
                ),
            });
        }
    }
    Ok(())
}
