// Dispatches each non-terminator `AbstractOperation` in a basic block to its
// scalar, structural, call, reference, or boundary-builtin lowering owner
// while updating `LiveDefinitions<'_>` and recording Psi provenance.

use super::RowSite;
use super::observations;
use super::selected_boundary_calls::retain_origin;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::unit::known_integers::insert_scalar_home;
use abstract_operations::{AbstractFunction, AbstractOperation};
use calling_conventions::ValueShape;
use semantic_vocabulary::{BoundaryMachineId, MachineId, PlaceId, ScalarType};
use semantic_vocabulary::{IntegerSign, IntegerType};
use target::NativeTarget;
use target_operations::{
    BoundaryRealization, BoundarySettlementBinding, BoundarySettlementRealization,
    ScalarFunctionAbi, TargetStructuralParameter, TargetUnitOperation,
    TargetUnitScalarHomeRequirement,
};
use terminal_psi::StructuralTypeShape;
use terminal_semantics::ScalarRepresentationViewPair;

pub(crate) fn lower_operation<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    target: NativeTarget,
    profile: Option<target::TargetProfile>,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    callables: &terminal_psi::TerminalCallableCatalog,
    boundary_machines: &DenseIdMap<BoundaryMachineId, &terminal_psi::BoundaryMachineDeclaration>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
    selected_calls: &crate::target_lowering::selected_boundary_calls::SelectedCallsByCall,
    scalar_abis: &DenseIdMap<MachineId, ScalarFunctionAbi>,
    native_callbacks: &crate::target_lowering::coordination::native_callbacks::NativeCallbacksByOperation,
    installed_interrupts: Option<&provider_admission::AdmittedInstalledInterruptCohort>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
) -> Result<(), LoweringError> {
    let (function, structural_types) = (site.function, site.types);
    // Rewrite boundary calls with an installed provider selection into ordinary
    // calls before dispatching so they reuse the normal call-lowering path;
    // after lowering, `retain_origin` stamps the selected `NativeCallOrigin`
    // onto the emitted call starting at `first_output`.
    let selected = if let AbstractOperation::BoundaryCall {
        psi_operation,
        boundary,
        ..
    } = operation
    {
        selected_calls.get(&(function.machine, (*psi_operation).into(), *boundary))
    } else {
        None
    };
    let resolved = selected
        .map(|selected| {
            super::selected_boundary_calls::resolve(
                operation,
                selected,
                functions.get(&selected.callee).copied(),
            )
        })
        .transpose()?;
    if let (Some(selected), Some((resolved_operation, origin))) = (selected, resolved) {
        let first_output = site.operations.len();
        super::calls::lower_call_owned(
            &resolved_operation,
            site,
            target,
            functions,
            callables,
            scalar_abis,
            prepared,
            parameters_by_place,
        )?;
        retain_origin(&mut site.operations.rows[first_output..], selected, origin)?;
        return Ok(());
    }
    let first_output = site.operations.len();
    match operation {
        AbstractOperation::EstablishActivationClaim {
            psi_operation,
            result,
            bound,
            committed,
            backing_type,
            established_case,
            rejected_case,
        } => {
            let committed = super::scalar_sources::source(*committed, function, site.live)?;
            if committed.scalar_type()
                != ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| {
                        LoweringError::unsupported_control_flow(function.machine)
                    })?,
                )
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::EstablishActivationClaim {
                    psi_operation: *psi_operation,
                    result_home,
                    bound: *bound,
                    committed,
                    backing_type: *backing_type,
                    established_case: *established_case,
                    rejected_case: *rejected_case,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::ReleaseActivationClaim {
            psi_operation,
            source,
            claim,
        } => {
            site.operations
                .push(TargetUnitOperation::ReleaseActivationClaim {
                    psi_operation: *psi_operation,
                    source: source.clone(),
                    claim: *claim,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::SplitActivationClaim {
            psi_operation,
            result,
            source,
            claim,
            bound_at,
            committed_at,
            covered_case,
            rejected_case,
        } => {
            let committed = super::scalar_sources::source(*committed_at, function, site.live)?;
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::SplitActivationClaim {
                    psi_operation: *psi_operation,
                    result_home,
                    source: source.clone(),
                    claim: *claim,
                    bound_at: *bound_at,
                    committed,
                    covered_case: *covered_case,
                    rejected_case: *rejected_case,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::MergeActivationClaim {
            psi_operation,
            result,
            lower,
            upper,
            lower_claim,
            upper_claim,
            covered_case,
            rejected_case,
        } => {
            let result_home = site.establish_home(*psi_operation, result)?;
            site.operations
                .push(TargetUnitOperation::MergeActivationClaim {
                    psi_operation: *psi_operation,
                    result_home,
                    lower: lower.clone(),
                    upper: upper.clone(),
                    lower_claim: *lower_claim,
                    upper_claim: *upper_claim,
                    covered_case: *covered_case,
                    rejected_case: *rejected_case,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::ActivateTaskRegister {
            psi_operation,
            service,
            result,
            entries,
            gdt,
            task_state,
            selector,
            scratch,
        } => {
            let selector = super::scalar_sources::source(*selector, function, site.live)?;
            let result_home =
                super::primitive_storage::retain_result(*psi_operation, *result, site.live)?;
            site.operations
                .push(TargetUnitOperation::ActivateTaskRegister {
                    psi_operation: *psi_operation,
                    service: *service,
                    entries: *entries,
                    gdt: gdt.clone(),
                    task_state: task_state.clone(),
                    selector,
                    scratch: scratch.clone(),
                    indices: super::scalar_sources::argument_indices(
                        function,
                        site.types,
                        site.live,
                        [gdt, task_state, scratch],
                    )?,
                    result_home,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::ReadTaskRegister {
            psi_operation,
            service,
            result,
        } => {
            let result_home =
                super::primitive_storage::retain_result(*psi_operation, *result, site.live)?;
            site.operations.push(TargetUnitOperation::ReadTaskRegister {
                psi_operation: *psi_operation,
                service: *service,
                result_home,
            });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::ReloadSegmentDescriptors {
            psi_operation,
            service,
            result,
            entries,
            gdt,
            kind,
            selector,
            scratch,
        } => {
            let selector = super::scalar_sources::source(*selector, function, site.live)?;
            let result_home =
                super::primitive_storage::retain_result(*psi_operation, *result, site.live)?;
            site.operations
                .push(TargetUnitOperation::ReloadSegmentDescriptors {
                    psi_operation: *psi_operation,
                    service: *service,
                    entries: *entries,
                    gdt: gdt.clone(),
                    kind: *kind,
                    selector,
                    scratch: scratch.clone(),
                    indices: super::scalar_sources::argument_indices(
                        function,
                        site.types,
                        site.live,
                        [gdt, scratch],
                    )?,
                    result_home,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::ReadSegmentSelector {
            register,
            psi_operation,
            service,
            result,
        } => {
            let result_home =
                super::primitive_storage::retain_result(*psi_operation, *result, site.live)?;
            site.operations
                .push(TargetUnitOperation::ReadSegmentSelector {
                    register: *register,
                    psi_operation: *psi_operation,
                    service: *service,
                    result_home,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::GlobalDescriptorTable {
            psi_operation,
            service,
            operation,
            source,
        } => {
            site.operations
                .push(TargetUnitOperation::GlobalDescriptorTable {
                    psi_operation: *psi_operation,
                    service: *service,
                    operation: *operation,
                    source: source.clone(),
                    indices: super::scalar_sources::projection_indices(
                        function, site.types, site.live, source,
                    )?
                    .into(),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::FxState {
            psi_operation,
            operation,
            source,
        } => {
            site.operations.push(TargetUnitOperation::FxState {
                psi_operation: *psi_operation,
                operation: *operation,
                source: source.clone(),
                indices: super::scalar_sources::projection_indices(
                    function, site.types, site.live, source,
                )?
                .into(),
            });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::RegisterAccess {
            psi_operation,
            service,
            event,
            result,
        } => {
            let event = event.try_map_inputs(|value| {
                super::scalar_sources::source(*value, function, site.live)
            })?;
            let result_home = result
                .map(|result| {
                    super::primitive_storage::retain_result(*psi_operation, result, site.live)
                })
                .transpose()?;
            site.operations.push(TargetUnitOperation::RegisterAccess {
                psi_operation: *psi_operation,
                service: *service,
                event,
                result_home,
            });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::PortWrite {
            psi_operation,
            service,
            port,
            value,
        } => {
            site.operations.push(TargetUnitOperation::PortWrite {
                psi_operation: *psi_operation,
                service: *service,
                port: *port,
                value: *value,
            });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::AtomicEvent {
            psi_operation,
            event,
            ..
        } => super::atomic_access::lower(*psi_operation, event, site, prepared),
        AbstractOperation::FloatResultPolicy {
            psi_operation,
            result,
            format,
            policy,
        } => {
            let source = |value| super::scalar_sources::source(value, function, site.live);
            let policy = match policy {
                terminal_psi::FloatResultPolicy::Trapping { raw_result } => {
                    target_operations::TargetFloatResultPolicy::Trapping {
                        raw_result: source(*raw_result)?,
                    }
                }
                terminal_psi::FloatResultPolicy::Saturating {
                    raw_result,
                    eligible,
                } => target_operations::TargetFloatResultPolicy::Saturating {
                    eligible: source(*eligible)?,
                    raw_result: source(*raw_result)?,
                },
            };
            let scalar_type = ScalarType::IeeeFloat(*format);
            if !policy
                .semantic_policy()
                .accepts_operand_types(*format, |value| {
                    policy
                        .operands()
                        .find(|operand| operand.source_value() == value)
                        .map(|operand| operand.scalar_type())
                })
            {
                return Err(LoweringError::ValueTypeMismatch(*result));
            }
            let result_home = TargetUnitScalarHomeRequirement {
                defining_operation: *psi_operation,
                source_value: *result,
                scalar_type,
                shape: crate::target_lowering::scalar_abi::fixed_native_scalar_shape(scalar_type)
                    .ok_or(LoweringError::ValueTypeMismatch(*result))?,
            };
            if site.live.scalar_homes.insert(*result, result_home).is_some() {
                return Err(LoweringError::DuplicateValue(*result));
            }
            site.provenance.operations.push(*psi_operation);
            site.operations
                .push(TargetUnitOperation::FloatResultPolicy {
                    psi_operation: *psi_operation,
                    result_home,
                    format: *format,
                    policy,
                });
            Ok(())
        }
        AbstractOperation::IeeeFloatCompare {
            result_type,
            psi_operation,
            result,
            comparison,
            format,
            left,
            right,
        } => {
            let left = super::scalar_sources::source(*left, function, site.live)?;
            let right = super::scalar_sources::source(*right, function, site.live)?;
            if left.scalar_type() != ScalarType::IeeeFloat(*format)
                || right.scalar_type() != ScalarType::IeeeFloat(*format)
            {
                return Err(LoweringError::ValueTypeMismatch(*result));
            }
            let result_home = TargetUnitScalarHomeRequirement {
                defining_operation: *psi_operation,
                source_value: *result,
                scalar_type: *result_type,
                shape: ValueShape::for_internal_scalar(*result_type).ok_or(LoweringError::ValueTypeMismatch(*result))?,
            };
            site.live.scalar_homes.insert(*result, result_home);
            site.provenance.operations.push(*psi_operation);
            site.operations.push(TargetUnitOperation::IeeeFloatCompare {
                result_home,
                comparison: *comparison,
                format: *format,
                left,
                right,
            });
            Ok(())
        }
        AbstractOperation::ScalarRepresentationView {
            psi_operation,
            result,
            source_type,
            target_type,
            operand,
        } => {
            let operand = super::scalar_sources::source(*operand, function, site.live)?;
            if operand.scalar_type() != *source_type
                || ScalarRepresentationViewPair::classify(*source_type, *target_type).is_none()
            {
                return Err(LoweringError::ValueTypeMismatch(*result));
            }
            let result_home = TargetUnitScalarHomeRequirement {
                defining_operation: *psi_operation,
                source_value: *result,
                scalar_type: *target_type,
                shape: crate::target_lowering::scalar_abi::fixed_native_scalar_shape(*target_type)
                    .ok_or(LoweringError::ValueTypeMismatch(*result))?,
            };
            insert_scalar_home(
                &mut site.live.integers,
                &mut site.live.scalar_homes,
                result_home,
            )?;
            site.provenance.operations.push(*psi_operation);
            site.operations
                .push(TargetUnitOperation::ScalarRepresentationView {
                    result_home,
                    operand,
                });
            Ok(())
        }
        AbstractOperation::ScalarSelect {
            psi_operation,
            result,
            condition,
            when_true,
            when_false,
        } => {
            let condition = super::scalar_sources::source(*condition, function, site.live)?;
            let when_true = super::scalar_sources::source(*when_true, function, site.live)?;
            let when_false = super::scalar_sources::source(*when_false, function, site.live)?;
            if !condition.scalar_type().is_boolean()
                || when_true.scalar_type() != result.scalar_type
                || when_false.scalar_type() != result.scalar_type
            {
                return Err(LoweringError::ValueTypeMismatch(result.value));
            }
            let result_home = TargetUnitScalarHomeRequirement {
                defining_operation: *psi_operation,
                source_value: result.value,
                scalar_type: result.scalar_type,
                shape: crate::target_lowering::scalar_abi::fixed_native_scalar_shape(
                    result.scalar_type,
                )
                .ok_or(LoweringError::ValueTypeMismatch(result.value))?,
            };
            insert_scalar_home(
                &mut site.live.integers,
                &mut site.live.scalar_homes,
                result_home,
            )?;
            site.provenance.operations.push(*psi_operation);
            site.operations.push(TargetUnitOperation::ScalarSelect {
                result_home,
                condition,
                when_true,
                when_false,
            });
            Ok(())
        }
        AbstractOperation::ScalarClassify {
            psi_operation,
            result,
            value,
        } => {
            let value = super::scalar_sources::source(*value, function, site.live)?;
            if value.scalar_type() != result.scalar_type {
                return Err(LoweringError::ValueTypeMismatch(result.value));
            }
            let result_home = TargetUnitScalarHomeRequirement {
                defining_operation: *psi_operation,
                source_value: result.value,
                scalar_type: result.scalar_type,
                shape: crate::target_lowering::scalar_abi::fixed_native_scalar_shape(
                    result.scalar_type,
                )
                .ok_or(LoweringError::ValueTypeMismatch(result.value))?,
            };
            insert_scalar_home(
                &mut site.live.integers,
                &mut site.live.scalar_homes,
                result_home,
            )?;
            site.provenance.operations.push(*psi_operation);
            site.operations.push(TargetUnitOperation::ScalarClassify {
                result_home,
                value,
            });
            Ok(())
        }
        AbstractOperation::ScalarDeclassify {
            psi_operation,
            result,
            value,
        } => {
            let value = super::scalar_sources::source(*value, function, site.live)?;
            if value.scalar_type() != result.scalar_type {
                return Err(LoweringError::ValueTypeMismatch(result.value));
            }
            let result_home = TargetUnitScalarHomeRequirement {
                defining_operation: *psi_operation,
                source_value: result.value,
                scalar_type: result.scalar_type,
                shape: crate::target_lowering::scalar_abi::fixed_native_scalar_shape(
                    result.scalar_type,
                )
                .ok_or(LoweringError::ValueTypeMismatch(result.value))?,
            };
            insert_scalar_home(
                &mut site.live.integers,
                &mut site.live.scalar_homes,
                result_home,
            )?;
            site.provenance.operations.push(*psi_operation);
            site.operations.push(TargetUnitOperation::ScalarDeclassify {
                result_home,
                value,
            });
            Ok(())
        }
        AbstractOperation::PackedIntegerUnary { psi_operation, result, operation, source } => {
            let (function, types, live, operations, provenance) = site.parts();
            let invalid = || LoweringError::UnsupportedStructuralArray(result.structural_type);
            terminal_semantics::packed_integer_unary_array_type(
                types.declarations(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedArrayRole::Result,
            ).ok_or_else(invalid)?;
            let root = live.structural_observation_type(function, source.place).ok_or_else(invalid)?;
            let selected_id = (!source
                .path
                .iter()
                .any(|segment| matches!(segment, terminal_psi::StructuralPathSegment::RuntimeIndex { .. })))
                .then(|| {
                    terminal_semantics::runtime_structural_copy_type(
                        types.declarations(),
                        root,
                        &source.path,
                        None,
                    )
                })
                .flatten()
                .ok_or_else(invalid)?;
            if source.access != terminal_psi::StructuralAccess::SharedBorrow
                || source.place == result.place
                || terminal_semantics::packed_integer_unary_array_type(
                    types.declarations(),
                    selected_id,
                    *operation,
                    terminal_semantics::PackedArrayRole::Input,
                ).is_none()
            {
                return Err(invalid());
            }
            let result_home = super::aggregate_results::established_home(live, *psi_operation, result, types, function.machine)?;
            operations.push(TargetUnitOperation::PackedIntegerUnary {
                psi_operation: *psi_operation, result_home, operation: *operation,
                source: source.clone(),
            });
            provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::PackedIntegerBinary { psi_operation, result, operation, left, right } => {
            let (function, types, live, operations, provenance) = site.parts();
            let invalid = || LoweringError::UnsupportedStructuralArray(result.structural_type);
            terminal_semantics::packed_integer_array_type(
                types.declarations(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedArrayRole::Result,
            ).ok_or_else(invalid)?;
            for (index, source) in [left, right].into_iter().enumerate() {
                let root = live.structural_observation_type(function, source.place).ok_or_else(invalid)?;
                let selected_id = (!source
                    .path
                    .iter()
                    .any(|segment| matches!(segment, terminal_psi::StructuralPathSegment::RuntimeIndex { .. })))
                    .then(|| {
                        terminal_semantics::runtime_structural_copy_type(
                            types.declarations(),
                            root,
                            &source.path,
                            None,
                        )
                    })
                    .flatten()
                    .ok_or_else(invalid)?;
                let role = if index == 1 {
                    terminal_semantics::PackedArrayRole::RightInput
                } else {
                    terminal_semantics::PackedArrayRole::Input
                };
                if source.access != terminal_psi::StructuralAccess::SharedBorrow
                    || source.place == result.place
                    || terminal_semantics::packed_integer_array_type(
                        types.declarations(),
                        selected_id,
                        *operation,
                        role,
                    )
                    .is_none()
                {
                    return Err(invalid());
                }
            }
            let result_home = super::aggregate_results::established_home(live, *psi_operation, result, types, function.machine)?;
            operations.push(TargetUnitOperation::PackedIntegerBinary {
                psi_operation: *psi_operation, result_home, operation: *operation,
                left: left.clone(), right: right.clone(),
            });
            provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::PackedFloatUnary { psi_operation, result, operation, source } => {
            use terminal_semantics::PackedFloatRole;
            let (function, types, live, operations, provenance) = site.parts();
            let invalid = || LoweringError::UnsupportedStructuralArray(result.structural_type);
            terminal_semantics::packed_float_unary_operand_type(
                types.declarations(),
                result.structural_type,
                *operation,
                PackedFloatRole::Result,
            ).ok_or_else(invalid)?;
            let root = live.structural_observation_type(function, source.place).ok_or_else(invalid)?;
            let selected_id = (!source
                .path
                .iter()
                .any(|segment| matches!(segment, terminal_psi::StructuralPathSegment::RuntimeIndex { .. })))
                .then(|| {
                    terminal_semantics::runtime_structural_copy_type(
                        types.declarations(),
                        root,
                        &source.path,
                        None,
                    )
                })
                .flatten()
                .ok_or_else(invalid)?;
            if source.access != terminal_psi::StructuralAccess::SharedBorrow
                || source.place == result.place
                || terminal_semantics::packed_float_unary_operand_type(
                    types.declarations(),
                    selected_id,
                    *operation,
                    PackedFloatRole::FirstInput,
                )
                .is_none()
            {
                return Err(invalid());
            }
            let result_home = super::aggregate_results::established_home(live, *psi_operation, result, types, function.machine)?;
            operations.push(TargetUnitOperation::PackedFloatUnary {
                psi_operation: *psi_operation, result_home, operation: *operation,
                source: source.clone(),
            });
            provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::PackedFloatBinary { psi_operation, result, operation, left, right } => {
            use terminal_semantics::PackedFloatRole;
            let (function, types, live, operations, provenance) = site.parts();
            let invalid = || LoweringError::UnsupportedStructuralArray(result.structural_type);
            terminal_semantics::packed_float_binary_operand_type(
                types.declarations(),
                result.structural_type,
                *operation,
                PackedFloatRole::Result,
            ).ok_or_else(invalid)?;
            for (source, role) in [
                (left, PackedFloatRole::FirstInput),
                (right, PackedFloatRole::SecondInput),
            ] {
                let root = live.structural_observation_type(function, source.place).ok_or_else(invalid)?;
                let selected_id = (!source
                    .path
                    .iter()
                    .any(|segment| matches!(segment, terminal_psi::StructuralPathSegment::RuntimeIndex { .. })))
                    .then(|| {
                        terminal_semantics::runtime_structural_copy_type(
                            types.declarations(),
                            root,
                            &source.path,
                            None,
                        )
                    })
                    .flatten()
                    .ok_or_else(invalid)?;
                if source.access != terminal_psi::StructuralAccess::SharedBorrow
                    || source.place == result.place
                    || terminal_semantics::packed_float_binary_operand_type(
                        types.declarations(),
                        selected_id,
                        *operation,
                        role,
                    )
                    .is_none()
                {
                    return Err(invalid());
                }
            }
            let result_home = super::aggregate_results::established_home(live, *psi_operation, result, types, function.machine)?;
            operations.push(TargetUnitOperation::PackedFloatBinary {
                psi_operation: *psi_operation, result_home, operation: *operation,
                left: left.clone(), right: right.clone(),
            });
            provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::PackedIntegerTernary { psi_operation, result, operation, a: first_operand, b: second_operand, c: third_operand } => {
            use terminal_semantics::PackedArrayRole;
            let (function, types, live, operations, provenance) = site.parts();
            let invalid = || LoweringError::UnsupportedStructuralArray(result.structural_type);
            terminal_semantics::packed_integer_ternary_array_type(
                types.declarations(),
                result.structural_type,
                *operation,
                PackedArrayRole::Result,
            ).ok_or_else(invalid)?;
            for (source, role) in [
                (first_operand, PackedArrayRole::Input),
                (second_operand, PackedArrayRole::RightInput),
                (third_operand, PackedArrayRole::ThirdInput),
            ] {
                let root = live.structural_observation_type(function, source.place).ok_or_else(invalid)?;
                let selected_id = (!source
                    .path
                    .iter()
                    .any(|segment| matches!(segment, terminal_psi::StructuralPathSegment::RuntimeIndex { .. })))
                    .then(|| {
                        terminal_semantics::runtime_structural_copy_type(
                            types.declarations(),
                            root,
                            &source.path,
                            None,
                        )
                    })
                    .flatten()
                    .ok_or_else(invalid)?;
                if source.access != terminal_psi::StructuralAccess::SharedBorrow
                    || source.place == result.place
                    || terminal_semantics::packed_integer_ternary_array_type(
                        types.declarations(),
                        selected_id,
                        *operation,
                        role,
                    )
                    .is_none()
                {
                    return Err(invalid());
                }
            }
            let result_home = super::aggregate_results::established_home(live, *psi_operation, result, types, function.machine)?;
            operations.push(TargetUnitOperation::PackedIntegerTernary {
                psi_operation: *psi_operation, result_home, operation: *operation,
                a: first_operand.clone(), b: second_operand.clone(), c: third_operand.clone(),
            });
            provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::PackedFloatTernary { psi_operation, result, operation, a: first_operand, b: second_operand, c: third_operand } => {
            use terminal_semantics::PackedFloatRole;
            let (function, types, live, operations, provenance) = site.parts();
            let invalid = || LoweringError::UnsupportedStructuralArray(result.structural_type);
            terminal_semantics::packed_float_ternary_operand_type(
                types.declarations(),
                result.structural_type,
                *operation,
                PackedFloatRole::Result,
            ).ok_or_else(invalid)?;
            for (source, role) in [
                (first_operand, PackedFloatRole::FirstInput),
                (second_operand, PackedFloatRole::SecondInput),
                (third_operand, PackedFloatRole::ThirdInput),
            ] {
                let root = live.structural_observation_type(function, source.place).ok_or_else(invalid)?;
                let selected_id = (!source
                    .path
                    .iter()
                    .any(|segment| matches!(segment, terminal_psi::StructuralPathSegment::RuntimeIndex { .. })))
                    .then(|| {
                        terminal_semantics::runtime_structural_copy_type(
                            types.declarations(),
                            root,
                            &source.path,
                            None,
                        )
                    })
                    .flatten()
                    .ok_or_else(invalid)?;
                if source.access != terminal_psi::StructuralAccess::SharedBorrow
                    || source.place == result.place
                    || terminal_semantics::packed_float_ternary_operand_type(
                        types.declarations(),
                        selected_id,
                        *operation,
                        role,
                    )
                    .is_none()
                {
                    return Err(invalid());
                }
            }
            let result_home = super::aggregate_results::established_home(live, *psi_operation, result, types, function.machine)?;
            operations.push(TargetUnitOperation::PackedFloatTernary {
                psi_operation: *psi_operation, result_home, operation: *operation,
                a: first_operand.clone(), b: second_operand.clone(), c: third_operand.clone(),
            });
            provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::EstablishScalarArray { .. } => {
            super::scalar_arrays::establish(operation, site)
        }
        AbstractOperation::EstablishNativeCodeLayout {
            psi_operation,
            result,
            machine,
        } => {
            let result_home =
                super::aggregate_results::home(*psi_operation, result, structural_types)?;
            site.live.structural_homes.insert(
                result.place,
                super::LiveStructuralHome::operation(
                    *psi_operation,
                    result,
                    result_home.layout.shape(),
                ),
            );
            site.operations
                .push(TargetUnitOperation::EstablishNativeCodeLayout {
                    psi_operation: *psi_operation,
                    result_home,
                    machine: *machine,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::EstablishRecord { .. }
        | abstract_operations::structural_array_or_case_pattern!(..) => {
            super::records::establish(operation, site)
        }
        AbstractOperation::EstablishAccessReference { .. } => {
            super::references::establish_access(operation, site)
        }
        AbstractOperation::BorrowAt { .. } | AbstractOperation::UpgradeMutability { .. } => {
            super::references::establish_trusted(operation, site)
        }
        AbstractOperation::EstablishReference { .. } => {
            super::references::establish(operation, site)
        }
        AbstractOperation::ReleaseReference { .. } => {
            super::references::release(operation, site)
        }
        AbstractOperation::ElementViewFixedArray { .. } => {
            super::references::establish_fixed_array_view(operation, site)
        }
        AbstractOperation::MachineAddress {
            psi_operation,
            result,
            machine,
        } => {
            if !matches!(
                result.scalar_type,
                semantic_vocabulary::ScalarType::Integer(ty) if ty.is_address()
            ) {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let result_home =
                super::primitive_storage::retain_result(*psi_operation, *result, site.live)?;
            site.provenance.operations.push(*psi_operation);
            site.operations.push(TargetUnitOperation::MachineAddress {
                psi_operation: *psi_operation,
                machine: *machine,
                result_home,
            });
            Ok(())
        }
        AbstractOperation::SelectMachine {
            psi_operation,
            result,
            descriptor,
        } => {
            let selected = callables
                .descriptor(*descriptor)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            if result.scalar_type
                != semantic_vocabulary::ScalarType::Callable(selected.contract)
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let result_home =
                super::primitive_storage::retain_result(*psi_operation, *result, site.live)?;
            site.provenance.operations.push(*psi_operation);
            site.operations.push(TargetUnitOperation::SelectMachine {
                result_home,
                descriptor: *descriptor,
            });
            Ok(())
        }
        AbstractOperation::CallStructural { .. } => super::calls::lower_call(
            operation,
            site,
            target,
            functions,
            callables,
            scalar_abis,
            prepared,
            parameters_by_place,
        ),
        AbstractOperation::StructuralCaseMembership { .. } => {
            super::structural_case::observe(operation, site)
        }
        AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::TransformContent { .. } => {
            super::leaf_copy::transport(operation, site)
        }
        AbstractOperation::MoveStructuralField { .. } => {
            super::borrowed_windows::move_field(operation, site, prepared)
        }
        AbstractOperation::DecomposeStructuralValue {
            psi_operation,
            subject,
        } => {
            // Keep one row per source operation so the checked partition,
            // its exact subject and its annotations survive without bytes.
            site.operations
                .push(TargetUnitOperation::DecomposeStructuralValue {
                    psi_operation: *psi_operation,
                    subject: subject.clone(),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::StoreStructuralField { .. } => {
            super::borrowed_windows::store_field(operation, site, prepared)
        }
        AbstractOperation::EstablishZeroedStructural { .. } => {
            super::records::establish_zeroed_structural(operation, site)
        }
        AbstractOperation::EstablishStructuralLocal { .. } => {
            super::records::establish_structural_local(operation, site)
        }
        AbstractOperation::EstablishTrivialAffineLocal { .. } => {
            super::records::establish_trivial_affine_local(operation, site)
        }
        AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | abstract_operations::byte_len_or_field_read_pattern!(..)
        | AbstractOperation::StructuralScalarFieldRead { .. } => {
            super::primitive_storage::lower(operation, site, prepared)
        }
        AbstractOperation::StructuralByteSequenceFieldByteStore { .. } => {
            super::byte_write::replace_byte(operation, site, prepared)
        }
        AbstractOperation::StructuralByteViewFieldStore { .. } => {
            super::byte_write::replace_view_descriptor(operation, site, prepared)
        }
        abstract_operations::byte_sequence_store_pair_pattern!(..) => {
            super::byte_write::replace(operation, site, prepared)
        }
        AbstractOperation::ByteSequenceWrite { .. } => {
            super::byte_write::lower(operation, site, prepared)
        }
        AbstractOperation::ElementViewWrite { .. } => {
            super::element_view_write::lower(operation, site, prepared)
        }
        AbstractOperation::EstablishByteSequenceConcatenation { .. } => {
            super::byte_concatenation::lower(operation, site, prepared)
        }
        AbstractOperation::EstablishByteSequenceLiteral {
            psi_operation,
            place,
            structural_type,
            bytes,
            qualifications,
        } => {
            if !matches!(
                place.kind,
                semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                    structural_type: declared,
                    ..
                } if declared == structural_type.id
            ) || !matches!(
                structural_type.shape,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                )
            ) || structural_types.get(structural_type.id).copied() != Some(structural_type)
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            if site
                .live
                .views
                .insert(place.id, (*psi_operation, structural_type.id))
                .is_some()
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            site.operations
                .push(TargetUnitOperation::EstablishByteSequenceLiteral {
                    psi_operation: *psi_operation,
                    place: *place,
                    structural_type: structural_type.clone(),
                    bytes: std::sync::Arc::from(bytes.as_slice()),
                    qualifications: std::sync::Arc::from(qualifications.as_slice()),
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::EstablishElementView {
            psi_operation,
            result,
            destination,
            ..
        } => {
            let values = observations::scalar_values(
                site.live,
                &prepared.scalar_parameters,
                structural_types,
            )?;
            let (view, _, _) = crate::target_lowering::scalar::element_views::resolve_element_view(
                function,
                structural_types,
                &prepared.parameters,
                site.live.element_view_backings(),
                &values,
                &site.live.lengths,
                *destination,
                &mut Vec::new(),
            )?;
            if site
                .live
                .views
                .insert(*destination, (*psi_operation, result.structural_type))
                .is_some()
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let home_shape =
                super::aggregate_results::lookup_home_layout(result.structural_type, structural_types)?
                    .shape();
            if site
                .live
                .structural_homes
                .insert(
                    *destination,
                    super::LiveStructuralHome::operation(*psi_operation, result, home_shape),
                )
                .is_some()
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            site.operations
                .push(TargetUnitOperation::EstablishElementView {
                    result: result.clone(),
                    view,
                });
            site.provenance.operations.push(*psi_operation);
            Ok(())
        }
        AbstractOperation::StructuralScalarFieldStore { .. } => {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 100+ variant operation catalog"
            )]
            let reference_destination = match operation {
                AbstractOperation::StructuralScalarFieldStore {
                    destination, path, ..
                } => super::references::referent_projection(
                    function,
                    site.live,
                    structural_types,
                    destination.place(),
                    path,
                    terminal_psi::StructuralAccess::WriteOnlyBorrow,
                ),
                _ => None,
            };
            crate::target_lowering::unit::lower_field_store(
                operation,
                function,
                structural_types,
                parameters_by_place,
                &site.live.structural_homes,
                reference_destination,
                &super::scalar_sources::ScalarSources::from(&*site.live),
                site.operations,
                site.provenance,
            )
        }
        AbstractOperation::WriteOnlyPrimitiveStore { value, .. } => {
            crate::target_lowering::unit::write_only_primitive_store::lower_write_only_primitive_store(
                operation,
                function,
                structural_types,
                parameters_by_place,
                &site.live.structural_homes,
                &site.live.integers,
                &site.live.booleans,
                &site.live.ieee_float_constants,
                &site.live.scalar_homes,
                site.live.scalar_block_parameters.get(&value.value).copied(),
                &super::scalar_sources::ScalarSources::from(&*site.live),
                site.operations,
                site.provenance,
            )
        }
        AbstractOperation::BoundaryCall {
            boundary,
            structural_arguments,
            ..
        } => {
            let Some(settlement) = settlements.get(boundary) else {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            };
            let moved = super::references::moved_argument_leaves(site.live, structural_arguments);
            // The checked worker takes the argument by value. Its stack adapter
            // copies the reference fields into the worker or the returned value.
            if !moved.is_empty()
                && !matches!(
                    settlement.execution,
                    target_operations::BoundaryExecutionBinding::CompilerBuiltin(
                        target_operations::CompilerBuiltinExecution::FixedActivation(_)
                            | target_operations::CompilerBuiltinExecution::AccessLifecycle { .. }
                            | target_operations::CompilerBuiltinExecution::CoreResident(_)
                    )
                )
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            match &settlement.realization {
                BoundarySettlementRealization::Builtin(
                    BoundaryRealization::CoreResident(resident_op),
                ) => {
                    let declaration = boundary_machines
                        .get(boundary)
                        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
                    super::core_resident::lower(
                        operation,
                        site,
                        declaration,
                        settlement,
                        *resident_op,
                    )
                }
                BoundarySettlementRealization::Builtin(
                    BoundaryRealization::CoreResidentPinnedFieldMut { owner, field },
                ) => super::core_resident::lower_pinned_field_mut(
                    operation,
                    site,
                    settlement,
                    *owner,
                    *field,
                ),
                BoundarySettlementRealization::Builtin(BoundaryRealization::CoreEach(each_op)) => {
                    super::core_each::lower(operation, site, settlement, *each_op)
                }
                BoundarySettlementRealization::Builtin(
                    BoundaryRealization::StaticInterrupt {
                        operation:
                            language_core::static_interrupts::StaticInterruptOperation::Install,
                        ..
                    },
                ) => {
                    let operation_id = operation.psi_operation().ok_or_else(|| {
                        LoweringError::unsupported_control_flow(function.machine)
                    })?;
                    let invalid = |reason| LoweringError::InvalidInstalledInterrupt {
                        machine: function.machine,
                        operation: operation_id,
                        reason,
                    };
                    let scope = super::interrupt_installation::scope(
                        (function.machine, operation_id),
                        installed_interrupts,
                    )
                    .map_err(|reason| {
                        LoweringError::InvalidInstalledInterrupt {
                            machine: function.machine,
                            operation: operation_id,
                            reason,
                        }
                    })?;
                    let mut calls = Vec::with_capacity(2);
                    let work_positions: &[(usize, terminal_psi::StructuralAccess)] =
                        if scope.arguments().len() == 7 {
                            &[
                                (5, terminal_psi::StructuralAccess::SharedBorrow),
                                (6, terminal_psi::StructuralAccess::MutableBorrow),
                            ]
                        } else {
                            &[(5, terminal_psi::StructuralAccess::SharedBorrow)]
                        };
                    let helper_specs: [(
                        target_operations::InstallationCallRole,
                        semantic_vocabulary::MachineId,
                        &[(usize, terminal_psi::StructuralAccess)],
                    ); 2] = [
                        (
                            target_operations::InstallationCallRole::Validate,
                            scope.validator(),
                            &[(0, terminal_psi::StructuralAccess::SharedBorrow)],
                        ),
                        (
                            target_operations::InstallationCallRole::Work,
                            scope.work(),
                            work_positions,
                        ),
                    ];
                    for (role, machine, expected_arguments) in helper_specs {
                        let callee = functions.get(&machine).copied().ok_or_else(|| {
                            invalid(
                                "installation helper body is absent from the executable closure",
                            )
                        })?;
                        if !callee.parameters.is_empty()
                            || callee.structural_parameters.len() != expected_arguments.len()
                            || callee
                                .structural_parameters
                                .iter()
                                .zip(expected_arguments)
                                .any(|(formal, &(_, access))| formal.access != access)
                        {
                            return Err(invalid(
                                "installation helper structural formals disagree with admitted scope",
                            ));
                        }
                        let signature = super::call_signature::prepare(
                            site.function.machine,
                            abstract_operations::AbstractCallSignature::Machine(callee),
                            None,
                            target,
                            site.types,
                        )?;
                        if signature.parameters.len() != expected_arguments.len() {
                            return Err(invalid(
                                "installation helper calling plan disagrees with argument count",
                            ));
                        }
                        let mut lowered_arguments = Vec::with_capacity(expected_arguments.len());
                        for ((&(actual_position, access), formal), placement) in expected_arguments
                            .iter()
                            .zip(callee.structural_parameters.iter())
                            .zip(&signature.parameters)
                        {
                            let mut actual = scope.arguments()[actual_position].clone();
                            actual.access = access;
                            lowered_arguments.push(super::calls::structural_argument(
                                &actual,
                                &abstract_operations::StructuralCallFormal::from(formal),
                                placement,
                                machine,
                                site.function,
                                site.types,
                                prepared,
                                parameters_by_place,
                                site.live,
                                site.operations,
                            )?);
                        }
                        calls.push(target_operations::TargetInstallationCall {
                            role,
                            callee: machine,
                            call_plan: signature.call_plan.into_call_plan(),
                            arguments: lowered_arguments,
                        });
                    }
                    let calls = calls.try_into().map_err(|_| {
                        invalid("installation requires ordered Validate and Work calls")
                    })?;
                    super::interrupt_installation::lower(
                        operation,
                        site,
                        scope,
                        calls,
                        boundary_machines.get(boundary).copied().ok_or_else(|| {
                            invalid("installation boundary declaration is absent")
                        })?,
                        settlements.get(boundary).ok_or_else(|| {
                            invalid("installation boundary settlement is absent")
                        })?,
                    )
                }
                BoundarySettlementRealization::Builtin(
                    BoundaryRealization::StaticInterrupt { .. },
                ) => super::static_interrupts::lower(
                    operation,
                    site,
                    boundary_machines.get(boundary).copied().ok_or_else(|| {
                        LoweringError::unsupported_control_flow(function.machine)
                    })?,
                    settlements.get(boundary).ok_or_else(|| {
                        LoweringError::unsupported_control_flow(function.machine)
                    })?,
                ),
                BoundarySettlementRealization::Builtin(
                    BoundaryRealization::AccessLifecycle { .. },
                ) => super::access_lifecycles::lower(
                    operation,
                    site,
                    boundary_machines,
                    settlements,
                ),
                BoundarySettlementRealization::Builtin(
                    BoundaryRealization::AccessorScalarAccess(_),
                ) => super::accessor_scalar_access::lower(operation, site, settlements),
                BoundarySettlementRealization::Builtin(
                    BoundaryRealization::ProgramImageRetainedSuffixStart
                    | BoundaryRealization::WasmIntrinsic,
                ) => super::program_image::lower(
                    operation,
                    profile,
                    boundary_machines,
                    settlements,
                    site,
                ),
                BoundarySettlementRealization::Builtin(
                    BoundaryRealization::NearestIeeeFloatArithmetic(_),
                ) => super::ieee_float_arithmetic::lower(
                    operation,
                    site,
                    target,
                    boundary_machines,
                    settlements,
                ),
                BoundarySettlementRealization::Builtin(
                    BoundaryRealization::HostedWriteByteI32(_)
                    | BoundaryRealization::HostedExitProcessI32(_)
                    | BoundaryRealization::AlphaConsoleReadByte
                    | BoundaryRealization::AlphaConsoleWriteByte,
                )
                | BoundarySettlementRealization::NormalizedForeignCall(_) => {
                    crate::target_lowering::unit::boundary_call::lower_boundary_call(
                        operation,
                        function,
                        target,
                        structural_types,
                        boundary_machines,
                        settlements,
                        native_callbacks,
                        parameters_by_place,
                        prepared,
                        site.live,
                        &DenseIdMap::new(),
                        site.operations,
                        site.provenance,
                    )?;
                    if let Some(
                        TargetUnitOperation::BoundarySettlement { result, .. }
                        | TargetUnitOperation::NormalizedForeignCall { result, .. },
                    ) = site.operations.last()
                        && let Some(home) = result.structural_home()
                    {
                        if site
                            .live
                            .structural_homes
                                                        .insert(
                                home.place(),
                                {
                                    let (operation_id, result_info) = home.operation_result().ok_or_else(|| {
                                        LoweringError::unsupported_control_flow(function.machine)
                                    })?;
                                    super::LiveStructuralHome::operation_owned(
                                        operation_id,
                                        std::sync::Arc::new(result_info.clone()),
                                        home.layout.shape(),
                                    )
                                },
                            )
                            .is_some()
                        {
                            return Err(LoweringError::unsupported_control_flow(
                                function.machine,
                            ));
                        }
                        let (_, result) = home.operation_result().ok_or_else(|| {
                            LoweringError::unsupported_control_flow(function.machine)
                        })?;
                        super::references::boundary_result_references(
                            function,
                            structural_types,
                            result,
                            site.live,
                        )?;
                    }
                    Ok(())
                }
                _ => Err(LoweringError::unsupported_control_flow(function.machine)),
            }?;
            super::references::commit_argument_moves(site.live, &moved);
            Ok(())
        }
        AbstractOperation::ByteSequenceLength { .. }
        | abstract_operations::byte_read_predicate_equal_pattern!(..)
        | abstract_operations::element_view_or_byte_subslice_pattern!(..)
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::ElementViewRead { .. }
        | abstract_operations::integer_equal_less_pair_pattern!(..)
        | AbstractOperation::IntegerLessOrEqual { .. }
        | abstract_operations::boolean_not_or_equal_pair_pattern!(..)
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::IntegerBitwiseAnd { .. }
        | abstract_operations::bitwise_or_xor_pair_pattern!(..)
        | AbstractOperation::IntegerBitwiseNot { .. }
        | AbstractOperation::IntegerBitOp { .. }
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerExactCast { .. } => {
            observations::lower(operation, site, prepared)
        }
        AbstractOperation::IntegerConstant {
            psi_operation,
            result,
            scalar_type: ScalarType::Integer(scalar_type),
            value,
            ..
        } => crate::target_lowering::unit::scalar_definitions::lower_integer_constant(
            function.machine,
            *psi_operation,
            *result,
            *scalar_type,
            *value,
            false,
            &mut DenseIdMap::new(),
            &mut site.live.integers,
            site.operations,
            site.provenance,
        ),
        AbstractOperation::WideIntegerConstant {
            psi_operation,
            result,
            scalar_type: ScalarType::Integer(scalar_type),
            limbs,
        } => crate::target_lowering::unit::scalar_definitions::lower_wide_integer_constant(
            function.machine,
            *psi_operation,
            *result,
            *scalar_type,
            std::sync::Arc::clone(limbs),
            false,
            &mut site.live.integers,
            site.operations,
            site.provenance,
            structural_types,
        ),
        AbstractOperation::BooleanConstant {
            result_type,
            psi_operation,
            result,
            value,
        } => crate::target_lowering::unit::scalar_definitions::lower_boolean_constant(
            function.machine,
            *psi_operation,
            *result,
            *result_type,
            *value,
            false,
            &mut site.live.booleans,
            site.operations,
            site.provenance,
        ),
        AbstractOperation::IeeeFloatConstant {
            psi_operation,
            result,
            value,
        } => crate::target_lowering::unit::scalar_definitions::lower_ieee_float_constant(
            *psi_operation,
            *result,
            *value,
            false,
            &mut site.live.ieee_float_constants,
            site.operations,
            site.provenance,
        ),
        AbstractOperation::IntegerWiden { .. } => {
            crate::target_lowering::unit::scalar_definitions::lower_integer_widen(
                operation,
                function.machine,
                &prepared.scalar_parameters,
                false,
                &mut site.live.integers,
                site.operations,
                site.provenance,
                structural_types,
            )
        }
        abstract_operations::AbstractOperation::IntegerConstant {
            scalar_type:
                semantic_vocabulary::ScalarType::UnsizedBoolean
                | semantic_vocabulary::ScalarType::BooleanBits(_)
                | semantic_vocabulary::ScalarType::IeeeFloat(_)
                | semantic_vocabulary::ScalarType::Callable(_),
            ..
        }
        | abstract_operations::AbstractOperation::WideIntegerConstant {
            scalar_type:
                semantic_vocabulary::ScalarType::UnsizedBoolean
                | semantic_vocabulary::ScalarType::BooleanBits(_)
                | semantic_vocabulary::ScalarType::IeeeFloat(_)
                | semantic_vocabulary::ScalarType::Callable(_),
            ..
        }
        | abstract_operations::AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | abstract_operations::AbstractOperation::Jump { .. }
        | abstract_operations::AbstractOperation::Conditional { .. }
        | abstract_operations::AbstractOperation::StructuralCase { .. }
        | abstract_operations::AbstractOperation::Return { .. }
        | abstract_operations::AbstractOperation::ReturnUnit { .. }
        | abstract_operations::AbstractOperation::ReturnStructural { .. }
        | abstract_operations::AbstractOperation::EliminateEmpty { .. }
        | abstract_operations::AbstractOperation::InvokeNoNormal { .. }
        | abstract_operations::AbstractOperation::ExternalCompletion { .. }
        | abstract_operations::AbstractOperation::Crash { .. }
        | abstract_operations::AbstractOperation::PrivilegeExit { .. } => {
            Err(LoweringError::unsupported_control_flow(function.machine))
        }
    }?;
    let _ = (selected, first_output);
    Ok(())
}
