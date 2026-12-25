// We lower `AbstractOperation::BoundaryCall` into either a `NormalizedForeignCall`
// or a built-in `BoundarySettlement` operation. Every call looks up its admitted
// `BoundarySettlementBinding` and `BoundaryMachineDeclaration` by `BoundaryMachineId`:
// normalized foreign calls delegate result, structural-argument, and scalar-argument
// placement to the sibling `normalized_foreign` submodule, verify callback cohorts,
// and build a `descriptor_input` guard over closed scalar and borrowed layouts;
// built-in realizations (`MetadataOnlyPort`, `ClaimCompletionOnly`, `LinuxWriteLine`,
// `HostedWriteByteI32`, `DirectPortReadU8`) validate target/signature constraints
// directly and emit `TargetUnitOperation::BoundarySettlement`.

// We refuse any built-in realization that is handled by an earlier or separate
// lowering path (such as `HostedExitProcessI32`, `WasmIntrinsic`, or run/access
// lifecycle settlements) rather than silently falling through. Result-bearing
// built-in calls are restricted to `DirectPortReadU8` on x86-64 returning in `rax`;
// all other result-bearing boundary calls must arrive through a normalized foreign
// realization.

use super::super::boundary_settlements::claim_completion_only_boundary_is_exact;
use super::super::control_flow::scalar_sources::ScalarSources;
use super::super::scalar_abi::fixed_native_integer_shape;
use super::known_integers::{KnownUnitInteger, insert_known_unit_integer, insert_scalar_home};
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractOperation;
use calling_conventions::{
    CallSignature, CallingPolicy, ValueLocation, ValueShape, evaluate_call_plan,
};
use semantic_vocabulary::{
    BoundaryMachineId, IntegerSign, IntegerType, OperationId, PlaceId, ScalarType, ValueId,
};
use target::{Architecture, NativeTarget, ObjectFormat};
use target_operations::{
    BoundaryByteSequenceArgument, BoundaryRealization, BoundarySettlementBinding,
    TargetStructuralParameter, TargetUnitOperation, TargetUnitScalarCallArgument,
    TargetUnitScalarHomeRequirement, TerminalPsiProvenance,
};
use terminal_psi::{BoundaryMachineResult, StructuralTypeDeclaration};

mod normalized_foreign;

use normalized_foreign::{
    lower_normalized_foreign_result, lower_normalized_foreign_scalar_arguments_with_result,
};

pub(crate) fn lower_boundary_call(
    operation: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    target: NativeTarget,
    structural_types: &StructuralTypeLookup<'_>,
    boundary_machines: &DenseIdMap<BoundaryMachineId, &terminal_psi::BoundaryMachineDeclaration>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
    native_callbacks: &crate::target_lowering::coordination::native_callbacks::NativeCallbacksByOperation,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &mut crate::target_lowering::control_flow::LiveDefinitions,
    established_byte_sequences: &DenseIdMap<
        PlaceId,
        (OperationId, StructuralTypeDeclaration, Vec<u8>),
    >,
    operations: &mut Vec<TargetUnitOperation>,
    provenance: &mut TerminalPsiProvenance,
) -> Result<(), LoweringError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    match operation {
        AbstractOperation::BoundaryCall {
            psi_operation,
            suspension_crossing,
            result,
            boundary,
            arguments,
            structural_arguments,
            completion_claim_sources,
            completion_receipts,
        } => {
            let native_callbacks_slice = native_callbacks
                .get(&(function.machine, *psi_operation))
                .map_or(&[][..], Vec::as_slice);
            let binding = settlements
                .get(boundary)
                .ok_or(LoweringError::MissingBoundarySettlement(*boundary))?;
            let declaration = boundary_machines
                .get(boundary)
                .copied()
                .ok_or(LoweringError::UnknownBoundarySettlement(*boundary))?;
            if let target_operations::BoundarySettlementRealization::NormalizedForeignCall(
                foreign,
            ) = &binding.realization
            {
                let target_result = lower_normalized_foreign_result(
                    *boundary,
                    declaration,
                    *psi_operation,
                    result,
                    &foreign.boundary_entry_plan,
                    structural_types,
                )?;
                let structural_arguments =
                    normalized_foreign::lower_normalized_foreign_structural_arguments(
                        *boundary,
                        function,
                        live,
                        prepared,
                        target,
                        declaration,
                        structural_arguments,
                        foreign,
                        structural_types,
                        native_callbacks_slice,
                    )?;
                let structural_parameter_shapes = structural_arguments
                    .iter()
                    .map(|argument| argument.destination.shape)
                    .collect::<Vec<_>>();
                let scalar_arguments = lower_normalized_foreign_scalar_arguments_with_result(
                    *boundary,
                    declaration,
                    function,
                    arguments,
                    foreign,
                    &ScalarSources::from(&*live),
                    foreign
                        .boundary_entry_plan
                        .call
                        .result
                        .as_ref()
                        .map(|result| result.shape),
                    native_callbacks_slice,
                    &structural_parameter_shapes,
                )?;
                if arguments.len() != declaration.scalar_parameters.len()
                    || !foreign.has_valid_entry_mechanism()
                    || foreign.native_target() != Some(target)
                    || native_callbacks_slice.iter().any(|callback| {
                        callback.registrar_machine != function.machine
                            || callback.terminal_operation != *psi_operation
                            || callback.registrar_boundary_entry_plan != foreign.boundary_entry_plan
                    })
                {
                    return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                }
                let Some(provider_execution) = foreign.external_execution(binding.execution) else {
                    return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                };
                if let Some(home) = target_result.scalar_home().copied() {
                    insert_scalar_home(&mut live.integers, &mut live.scalar_homes, home)?;
                }
                let catalog = structural_types.catalog();
                let descriptor_input =
                    crate::descriptor_input::descriptor_input_guard_for_call_with_closed_scalars(
                        foreign,
                        catalog,
                        &scalar_arguments,
                        &structural_arguments,
                        &target_result,
                        |buffer| structural_types.borrowed_layout(buffer),
                        |scalar| structural_types.closed_scalar(scalar),
                    )
                    .map_err(|reason| LoweringError::DescriptorInputGuard {
                        machine: function.machine,
                        operation: *psi_operation,
                        boundary: *boundary,
                        reason,
                    })?;
                operations.push(TargetUnitOperation::NormalizedForeignCall {
                    psi_operation: *psi_operation,
                    suspension_crossing: *suspension_crossing,
                    boundary: *boundary,
                    provider_execution,
                    binding: foreign.clone(),
                    scalar_arguments,
                    structural_arguments,
                    result: target_result,
                    descriptor_input,
                });
                provenance.operations.push(*psi_operation);
                return Ok(());
            }
            let target_operations::BoundarySettlementRealization::Builtin(realization) =
                binding.realization
            else {
                return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
            };
            let target_result = match result {
                abstract_operations::AbstractBoundaryResult::Unit => {
                    if !declaration.result.is_unit() {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    target_operations::TargetBoundaryResult::Unit
                }
                abstract_operations::AbstractBoundaryResult::Structural(_) => {
                    return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                }
                abstract_operations::AbstractBoundaryResult::Scalar(result) => {
                    let (expected_type, expected_shape) = match realization {
                        BoundaryRealization::DirectPortReadU8(_) => (
                            IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is a valid type"),
                            ValueShape::integer(1, 1),
                        ),
                        BoundaryRealization::AlphaConsoleReadByte => (
                            IntegerType::new(IntegerSign::Signed, 32).expect("i32 is a valid type"),
                            ValueShape::integer(4, 4),
                        ),
                        BoundaryRealization::AlphaHeapAllocate => (
                            IntegerType::new(IntegerSign::Unsigned, 64)
                                .expect("u64 is a valid type"),
                            ValueShape::integer(8, 8),
                        ),
                        BoundaryRealization::CoreResident(_)
                        | BoundaryRealization::CoreResidentPinnedFieldMut { .. }
                        | BoundaryRealization::CoreEach(_)
                        | BoundaryRealization::StaticInterrupt { .. }
                        | BoundaryRealization::AccessLifecycle { .. }
                        | BoundaryRealization::ProgramImageRetainedSuffixStart
                        | BoundaryRealization::WasmIntrinsic
                        | BoundaryRealization::AlphaConsoleWriteByte
                        | BoundaryRealization::AccessorScalarAccess(_)
                        | BoundaryRealization::MetadataOnlyPort(_)
                        | BoundaryRealization::LinuxWriteLine(_)
                        | BoundaryRealization::HostedExitProcessI32(_)
                        | BoundaryRealization::HostedWriteByteI32(_)
                        | BoundaryRealization::ClaimCompletionOnly(_)
                        | BoundaryRealization::NearestIeeeFloatArithmetic(_) => {
                            return Err(
                                LoweringError::ResultBearingBoundarySettlementRequiresNativeRealization {
                                    machine: function.machine,
                                    operation: *psi_operation,
                                    boundary: *boundary,
                                },
                            );
                        }
                    };
                    if result.scalar_type != ScalarType::Integer(expected_type)
                        || declaration.result
                            != BoundaryMachineResult::Scalar(
                                ScalarType::Integer(expected_type).into(),
                            )
                    {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    target_operations::TargetBoundaryResult::Scalar(
                        TargetUnitScalarHomeRequirement {
                            defining_operation: *psi_operation,
                            source_value: result.value,
                            scalar_type: ScalarType::Integer(expected_type),
                            shape: expected_shape,
                        },
                    )
                }
            };
            let scalar_arguments = Vec::new();
            let mut runtime_scalar_arguments = Vec::new();
            let mut byte_sequence_arguments = Vec::new();
            if !matches!(
                (realization, &target_result),
                (
                    BoundaryRealization::DirectPortReadU8(_)
                        | BoundaryRealization::AlphaConsoleReadByte
                        | BoundaryRealization::AlphaHeapAllocate,
                    target_operations::TargetBoundaryResult::Scalar(_)
                )
            ) && !matches!(
                &target_result,
                target_operations::TargetBoundaryResult::Unit
            ) {
                return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
            }
            match realization {
                BoundaryRealization::MetadataOnlyPort(realization) => {
                    if !arguments.is_empty()
                        || !matches!(
                            operations.last(),
                            Some(TargetUnitOperation::PortWrite {
                                psi_operation,
                                service,
                                port,
                                value,
                            }) if *psi_operation == realization.effect_operation
                                && *service == realization.service
                                && *port == realization.port
                                && *value == realization.value
                        )
                    {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    for argument in structural_arguments {
                        if !parameters_by_place.contains_key(&argument.place) {
                            return Err(LoweringError::UnknownStructuralArgumentPlace {
                                machine: function.machine,
                                place: argument.place,
                            });
                        }
                    }
                }
                BoundaryRealization::ClaimCompletionOnly(_) => {
                    if !claim_completion_only_boundary_is_exact(
                        function,
                        declaration,
                        arguments,
                        structural_arguments,
                        completion_claim_sources,
                        completion_receipts,
                        parameters_by_place,
                    ) {
                        return Err(LoweringError::InvalidClaimCompletionOnlyShape {
                            machine: function.machine,
                            operation: *psi_operation,
                            boundary: *boundary,
                        });
                    }
                }
                BoundaryRealization::LinuxWriteLine(_) => {
                    if target.object_format != ObjectFormat::Elf
                        || !matches!(
                            target.architecture,
                            Architecture::X86_64 | Architecture::Aarch64
                        )
                        || !arguments.is_empty()
                        || !declaration.result.is_unit()
                        || !declaration.scalar_parameters.is_empty()
                        || structural_arguments.len() != 1
                        || declaration.structural_parameters.len() != 1
                    {
                        return Err(LoweringError::LinuxWriteLineUnsupportedOrInvalid {
                            machine: function.machine,
                            boundary: *boundary,
                            target,
                        });
                    }
                    let argument = &structural_arguments[0];
                    let parameter = &declaration.structural_parameters[0];
                    let Some((literal_operation, structural_type, bytes)) =
                        established_byte_sequences.get(&argument.place)
                    else {
                        return Err(LoweringError::LinuxWriteLineUnsupportedOrInvalid {
                            machine: function.machine,
                            boundary: *boundary,
                            target,
                        });
                    };
                    if !argument.path.is_empty()
                        || parameter.position != 0
                        || parameter.structural_type != structural_type.id
                        || parameter.multiplicity
                            != terminal_psi::StructuralMultiplicity::Unrestricted
                        || !parameter.qualifications.is_empty()
                    {
                        return Err(LoweringError::LinuxWriteLineUnsupportedOrInvalid {
                            machine: function.machine,
                            boundary: *boundary,
                            target,
                        });
                    }
                    byte_sequence_arguments.push(BoundaryByteSequenceArgument {
                        argument: argument.clone(),
                        literal_operation: *literal_operation,
                        structural_type: structural_type.clone(),
                        bytes: bytes.clone(),
                    });
                }
                BoundaryRealization::HostedWriteByteI32(_) => {
                    let i32_type = IntegerType::new(IntegerSign::Signed, 32).expect("i32 is valid");
                    let [source_value] = arguments.as_slice() else {
                        return Err(LoweringError::InvalidHostedExitProcessShape(
                            function.machine,
                        ));
                    };
                    let Some(known) = live.integers.get(source_value).copied() else {
                        return Err(LoweringError::UnknownValue(*source_value));
                    };
                    let shape = fixed_native_integer_shape(i32_type).ok_or(
                        LoweringError::InvalidHostedExitProcessShape(function.machine),
                    )?;
                    let supports_target =
                        target_operations::HostedWriteByteI32Realization::supports_target(target);
                    if !supports_target
                        || declaration.scalar_parameters.as_slice()
                            != [ScalarType::Integer(i32_type)]
                        || !declaration.structural_parameters.is_empty()
                        || !declaration.result.is_unit()
                        || known.scalar_type() != i32_type
                        || !structural_arguments.is_empty()
                    {
                        return Err(LoweringError::InvalidHostedExitProcessShape(
                            function.machine,
                        ));
                    }
                    let mut call_plan = evaluate_call_plan(
                        CallingPolicy::native_for_target(target),
                        &CallSignature {
                            parameters: vec![shape],
                            result: None,
                        },
                    )
                    .map_err(LoweringError::AbiPlan)?;
                    if call_plan.parameters.len() != 1 || call_plan.parameters[0].shape != shape {
                        return Err(LoweringError::InvalidHostedExitProcessShape(
                            function.machine,
                        ));
                    }
                    let placement = call_plan
                        .parameters
                        .pop()
                        .expect("single parameter checked");
                    runtime_scalar_arguments.push(TargetUnitScalarCallArgument {
                        parameter_index: 0,
                        source: known.into_target_source(*source_value),
                        placement,
                    });
                }
                BoundaryRealization::HostedExitProcessI32(_) => {
                    return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                }
                BoundaryRealization::AlphaConsoleReadByte => {
                    let i32_type = IntegerType::new(IntegerSign::Signed, 32).expect("i32 is valid");
                    if target.architecture != Architecture::Alpha
                        || !arguments.is_empty()
                        || !declaration.scalar_parameters.is_empty()
                        || !declaration.structural_parameters.is_empty()
                        || !structural_arguments.is_empty()
                        || !completion_claim_sources.is_empty()
                        || !completion_receipts.is_empty()
                    {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    let target_operations::TargetBoundaryResult::Scalar(home) = &target_result
                    else {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    };
                    if home.scalar_type != ScalarType::Integer(i32_type) {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    insert_known_unit_integer(
                        &mut live.integers,
                        home.source_value,
                        KnownUnitInteger::Home(*home),
                    )?;
                }
                BoundaryRealization::AlphaConsoleWriteByte => {
                    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid");
                    let [source_value] = arguments.as_slice() else {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    };
                    let Some(known) = live.integers.get(source_value).copied() else {
                        return Err(LoweringError::UnknownValue(*source_value));
                    };
                    let shape = fixed_native_integer_shape(u8_type)
                        .ok_or(LoweringError::BoundaryRealizationMismatch(*boundary))?;
                    if target.architecture != Architecture::Alpha
                        || declaration.scalar_parameters.as_slice()
                            != [ScalarType::Integer(u8_type)]
                        || !declaration.structural_parameters.is_empty()
                        || !declaration.result.is_unit()
                        || known.scalar_type() != u8_type
                        || !structural_arguments.is_empty()
                    {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    let mut call_plan = evaluate_call_plan(
                        CallingPolicy::native_for_target(target),
                        &CallSignature {
                            parameters: vec![shape],
                            result: None,
                        },
                    )
                    .map_err(LoweringError::AbiPlan)?;
                    if call_plan.parameters.len() != 1 || call_plan.parameters[0].shape != shape {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    let placement = call_plan
                        .parameters
                        .pop()
                        .expect("single parameter checked");
                    runtime_scalar_arguments.push(TargetUnitScalarCallArgument {
                        parameter_index: 0,
                        source: known.into_target_source(*source_value),
                        placement,
                    });
                }
                BoundaryRealization::AlphaHeapAllocate => {
                    let u64_type =
                        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
                    let [byte_count_value] = arguments.as_slice() else {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    };
                    let Some(known) = live.integers.get(byte_count_value).copied() else {
                        return Err(LoweringError::UnknownValue(*byte_count_value));
                    };
                    let shape = fixed_native_integer_shape(u64_type)
                        .ok_or(LoweringError::BoundaryRealizationMismatch(*boundary))?;
                    if target.architecture != Architecture::Alpha
                        || declaration.scalar_parameters.as_slice()
                            != [ScalarType::Integer(u64_type)]
                        || !declaration.structural_parameters.is_empty()
                        || known.scalar_type() != u64_type
                        || !structural_arguments.is_empty()
                        || !completion_claim_sources.is_empty()
                        || !completion_receipts.is_empty()
                    {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    let target_operations::TargetBoundaryResult::Scalar(home) = &target_result
                    else {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    };
                    if home.scalar_type != ScalarType::Integer(u64_type) {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    let mut call_plan = evaluate_call_plan(
                        CallingPolicy::native_for_target(target),
                        &CallSignature {
                            parameters: vec![shape],
                            result: Some(shape),
                        },
                    )
                    .map_err(LoweringError::AbiPlan)?;
                    if call_plan.parameters.len() != 1 || call_plan.parameters[0].shape != shape {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    let placement = call_plan
                        .parameters
                        .pop()
                        .expect("single parameter checked");
                    runtime_scalar_arguments.push(TargetUnitScalarCallArgument {
                        parameter_index: 0,
                        source: known.into_target_source(*byte_count_value),
                        placement,
                    });
                    insert_known_unit_integer(
                        &mut live.integers,
                        home.source_value,
                        KnownUnitInteger::Home(*home),
                    )?;
                }
                BoundaryRealization::ProgramImageRetainedSuffixStart
                | BoundaryRealization::WasmIntrinsic
                | BoundaryRealization::NearestIeeeFloatArithmetic(_)
                | BoundaryRealization::AccessorScalarAccess(_)
                | BoundaryRealization::CoreResident(_)
                | BoundaryRealization::CoreResidentPinnedFieldMut { .. }
                | BoundaryRealization::CoreEach(_)
                | BoundaryRealization::StaticInterrupt { .. }
                | BoundaryRealization::AccessLifecycle { .. } => {
                    return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                }
                BoundaryRealization::DirectPortReadU8(_) => {
                    if target.architecture != Architecture::X86_64
                        || !arguments.is_empty()
                        || !declaration.scalar_parameters.is_empty()
                        || !completion_claim_sources.is_empty()
                        || !completion_receipts.is_empty()
                        || !structural_arguments.iter().all(|argument| {
                            argument.path.is_empty()
                                && parameters_by_place.contains_key(&argument.place)
                        })
                    {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    let call_plan = evaluate_call_plan(
                        CallingPolicy::native_for_target(target),
                        &CallSignature {
                            parameters: Vec::new(),
                            result: Some(ValueShape::integer(1, 1)),
                        },
                    )
                    .map_err(LoweringError::AbiPlan)?;
                    let valid_result = call_plan.result.as_ref().is_some_and(|placement| {
                        placement.shape == ValueShape::integer(1, 1)
                            && matches!(
                                placement.locations.as_slice(),
                                [ValueLocation::Register {
                                    register: calling_conventions::MachineRegister::X86Rax,
                                    value_byte_offset: 0,
                                    byte_size: 1,
                                }]
                            )
                    });
                    if !valid_result {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    }
                    let target_operations::TargetBoundaryResult::Scalar(home) = &target_result
                    else {
                        return Err(LoweringError::BoundaryRealizationMismatch(*boundary));
                    };
                    insert_known_unit_integer(
                        &mut live.integers,
                        home.source_value,
                        KnownUnitInteger::Home(*home),
                    )?;
                }
            }
            operations.push(TargetUnitOperation::BoundarySettlement {
                psi_operation: *psi_operation,
                boundary: *boundary,
                result: target_result,
                execution: binding.execution,
                realization,
                scalar_arguments,
                runtime_scalar_arguments,
                arguments: structural_arguments.clone(),
                byte_sequence_arguments,
                completion_claim_sources: completion_claim_sources.clone(),
                completion_receipts: completion_receipts.clone(),
            });
            provenance.operations.push(*psi_operation);
        }
        _ => unreachable!("boundary-call routing admits only boundary calls"),
    }
    Ok(())
}
