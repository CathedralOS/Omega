// Projects a single retained `TargetInstruction` into a
// `LegalizedScalarInstruction` by resolving its closed scalar types, runtime
// indices, and admitted obligation facts without reopening its producer body.

use crate::preparation::LegalizationError as Error;
use crate::preparation::legalization::runtime_indices::retained_operands;
use crate::preparation::legalization::source::scalar_graph::instruction::{
    call_instructions, project_fixed_array, project_reference, storage_instructions as storage,
};
use legalized_operations::LegalizedScalarInstructionKind as Kind;
use semantic_vocabulary::{MachineId, OperationId, ScalarType, ValueId};
use target_operations::{
    TargetBooleanExpression as Boolean, TargetIntegerExpression as Integer,
    TargetScalarExpression as Scalar, TargetUnitOperation as Operation,
};

pub(crate) fn project<'a>(
    machine: MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'a>>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    native: &target_operations::TargetOperationPlan,
    geometry: &crate::preparation::native_geometry::NativeGeometry<'_>,
    instruction: &target_operations::TargetInstruction,
) -> Result<legalized_operations::LegalizedScalarInstruction, Error> {
    let source = instruction.source.as_ref().ok_or_else(|| {
        Error::instruction_metadata("ordinary target instruction has no retained source metadata")
    })?;
    let kind = project_kind(
        machine,
        facts,
        types,
        native,
        geometry,
        source.operation,
        source.result.as_ref(),
        &instruction.kind,
    )?;
    crate::preparation::legalization::source::scalar_graph::instruction::with_metadata(
        source, kind, types,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn project_kind<'a>(
    machine: MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'a>>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    native: &target_operations::TargetOperationPlan,
    geometry: &crate::preparation::native_geometry::NativeGeometry<'_>,
    operation: OperationId,
    declared_result: Option<&operation_evidence::provenance::ValueDefinition>,
    row: &Operation,
) -> Result<Kind, Error> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let empty_indices =
        || -> std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]> {
            thread_local! {
                static EMPTY: std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]> =
                    std::sync::Arc::from([]);
            }
            EMPTY.with(std::sync::Arc::clone)
        };
    let indices = |rows: &[target_operations::TargetStructuralRuntimeIndex]| -> Result<
        std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]>,
        Error,
    > {
        if rows.is_empty() {
            Ok(empty_indices())
        } else {
            Ok(retained_operands(facts, machine, operation, rows)?.into())
        }
    };
    let fact = |obligation| {
        crate::preparation::legalization::obligations::retained_fact(
            facts, machine, operation, obligation,
        )
    };
    let kind = match row {
        Operation::StructuralByteSequenceFieldLength { .. } => {
            storage::project_sequence_length(machine, facts, operation, row)?
        }
        Operation::EstablishElementView { .. } => {
            storage::project_established_view(machine, facts, row)?
        }
        Operation::ByteSequenceSubslice { .. } | Operation::ElementViewSubslice { .. } => {
            storage::project_subslice(machine, facts, row)?
        }
        Operation::EstablishReference { .. }
        | Operation::EstablishAccessReference { .. }
        | Operation::BorrowAt { .. }
        | Operation::UpgradeMutability { .. } => project_reference(machine, facts, row)?,
        Operation::ElementViewFixedArray { .. } => project_fixed_array(machine, facts, row)?,
        Operation::PrimitiveScalarRead { .. } => {
            storage::project_primitive_scalar_read(machine, facts, row)?
        }
        Operation::WriteOnlyPrimitiveStore { .. } => {
            storage::project_write_only_primitive_store(machine, facts, row)?
        }
        Operation::StructuralScalarFieldStore { .. } => {
            storage::project_structural_scalar_field_store(machine, facts, row)?
        }
        Operation::Call { .. } => call_instructions::project_call(machine, facts, row)?,
        Operation::StructuralLeafCopy { .. } => {
            storage::project_structural_leaf_copy(machine, facts, row)?
        }
        Operation::StoreStructuralField { .. } => {
            storage::project_structural_field_store(machine, facts, geometry, row)?
        }
        Operation::StructuralCaseMembership { .. } => {
            storage::project_structural_case_membership(machine, facts, row)?
        }
        Operation::ByteSequenceWrite { .. } => {
            storage::project_byte_access(machine, facts, operation, row)?
        }
        Operation::StructuralByteSequenceFieldRead { .. } => {
            storage::project_structural_byte_sequence_field_read(machine, facts, row)?
        }
        Operation::StructuralByteViewFieldStore { .. } => {
            storage::project_byte_view_store(machine, facts, row)?
        }
        Operation::ScalarDefinition {
            result_home,
            expression,
        } => {
            if let Some(read) = storage::project_element_view_read(machine, facts, operation, row)?
            {
                read
            } else {
                scalar(
                    machine,
                    facts,
                    types,
                    operation,
                    result_home.scalar_type,
                    expression,
                    row,
                )?
            }
        }
        Operation::InstallStaticInterrupt {
            boundary,
            arguments,
            indices: selectors,
            calls,
            ..
        } => {
            if !matches!(arguments.len(), 6 | 7) || selectors.len() != arguments.len() {
                return Err(Error::instruction_metadata(
                    "installation arguments or runtime index selectors disagree with admitted arity",
                ));
            }
            let mut indices = Vec::with_capacity(selectors.len());
            for selector in selectors.iter() {
                indices.push(retained_operands(facts, machine, operation, selector)?.into());
            }
            let call = |position: usize| {
                let call = &calls[position];
                let semantic_specs: &[(usize, terminal_psi::StructuralAccess)] = if position == 0 {
                    &[(0, terminal_psi::StructuralAccess::SharedBorrow)]
                } else if arguments.len() == 7 {
                    &[
                        (5, terminal_psi::StructuralAccess::SharedBorrow),
                        (6, terminal_psi::StructuralAccess::MutableBorrow),
                    ]
                } else {
                    &[(5, terminal_psi::StructuralAccess::SharedBorrow)]
                };
                if call.arguments.len() != semantic_specs.len() {
                    return Err(Error::instruction_metadata(
                        "installation helper call arguments disagree with scope operands",
                    ));
                }
                let mut call_arguments = Vec::with_capacity(semantic_specs.len());
                for (&(arg_index, access), target_arg) in semantic_specs.iter().zip(&call.arguments)
                {
                    let mut semantic = arguments[arg_index].clone();
                    semantic.access = access;
                    if target_arg.access != access
                        || (target_arg.opened_referent.is_none()
                            && (target_arg.place != semantic.place
                                || target_arg.path.as_ref() != semantic.path.as_slice()))
                    {
                        return Err(Error::instruction_metadata(
                            "installation helper call argument disagrees with scope operand",
                        ));
                    }
                    call_arguments.push(
                        legalized_operations::LegalizedScalarArgument::Structural {
                            semantic,
                            target: target_arg.clone(),
                            indices: retained_operands(
                                facts,
                                machine,
                                operation,
                                &target_arg.indices,
                            )?
                            .into(),
                        },
                    );
                }
                Ok::<_, Error>(legalized_operations::LegalizedScalarCall {
                    suspension_crossing: None,
                    source: target_operations::NativeCallOrigin::Authored,
                    target: target_operations::AbstractCallTarget::Machine(call.callee),
                    call_plan: call.call_plan.clone(),
                    arguments: call_arguments.into(),
                    result_placement: call.call_plan.result.clone(),
                    structural_result: None,
                    descriptor_origins: std::sync::Arc::from([]),
                    access_bindings: std::sync::Arc::from([]),
                    claim_transfers: std::sync::Arc::from([]),
                    requirement_obligations: std::sync::Arc::from([]),
                    crash_continuations: std::sync::Arc::from([]),
                })
            };
            let calls = std::sync::Arc::new([call(0)?, call(1)?]);
            Kind::InstallStaticInterrupt {
                boundary: *boundary,
                arguments: std::sync::Arc::clone(arguments),
                indices: indices.into(),
                calls,
            }
        }
        Operation::StaticInterrupt {
            boundary,
            operation,
            token,
            result_home,
            indices: selectors,
            ..
        } => Kind::StaticInterrupt {
            boundary: *boundary,
            operation: *operation,
            token: token.clone(),
            indices: indices(selectors)?,
            result: result_home.as_ref().map(result).transpose()?,
        },
        Operation::AccessLifecycle {
            boundary,
            operands,
            indices: selectors,
            result_home,
            ..
        } => Kind::AccessLifecycle {
            boundary: *boundary,
            operands: operands.clone(),
            indices: indices(selectors)?,
            result: result(result_home)?,
        },
        Operation::ProgramImageAddress { boundary, .. } => Kind::ProgramImageAddress {
            boundary: *boundary,
        },
        Operation::MachineAddress { machine, .. } => Kind::MachineAddress { machine: *machine },
        Operation::AccessorScalarAccess {
            boundary,
            realization,
            location,
            transfer,
            indices: selectors,
            ..
        } => Kind::AccessorScalarAccess {
            boundary: *boundary,
            realization: std::sync::Arc::clone(realization),
            location: location.clone(),
            indices: indices(selectors)?,
            transfer: match transfer {
                target_operations::storage::AccessorTransfer::Scalar { replacement } => {
                    target_operations::storage::AccessorTransfer::Scalar {
                        replacement: replacement.map(|source| source.source_value()),
                    }
                }
                target_operations::storage::AccessorTransfer::Structural {
                    replacement,
                    displaced,
                    shape,
                } => target_operations::storage::AccessorTransfer::Structural {
                    replacement: replacement
                        .as_ref()
                        .map(|(argument, selectors)| {
                            Ok::<_, Error>((
                                argument.clone(),
                                retained_operands(facts, machine, operation, selectors)?,
                            ))
                        })
                        .transpose()?,
                    displaced: displaced.as_ref().map(result).transpose()?,
                    shape: *shape,
                },
            },
        },
        Operation::RegisterAccess { service, event, .. } => Kind::RegisterAccess {
            service: *service,
            event: event.try_map_inputs(|operand| Ok::<_, Error>(operand.source_value()))?,
        },
        Operation::PortWrite {
            service,
            port,
            value,
            ..
        } => Kind::PortWrite {
            service: *service,
            port: *port,
            value: *value,
        },
        Operation::SelectMachine {
            result_home,
            descriptor,
        } => {
            let declared = declared_result.ok_or_else(Error::custody)?;
            if result_home.defining_operation != operation
                || result_home.source_value != declared.value
                || result_home.scalar_type != declared.scalar_type
                || !matches!(result_home.scalar_type, ScalarType::Callable(_))
                || Some(result_home.shape)
                    != crate::preparation::legalization::scalar_graph::scalar_shape(
                        result_home.scalar_type,
                    )
            {
                return Err(Error::custody());
            }
            Kind::SelectMachine {
                descriptor: *descriptor,
            }
        }
        Operation::AtomicFence { ordering, .. } => Kind::AtomicFence {
            ordering: *ordering,
        },
        Operation::AtomicAccess {
            location,
            indices: selectors,
            scalar_type,
            field_byte_offset,
            event,
            outcome_home,
            ..
        } => Kind::AtomicAccess {
            location: location.clone(),
            indices: indices(selectors)?,
            scalar_type: *scalar_type,
            field_byte_offset: *field_byte_offset,
            event: *event,
            outcome: outcome_home
                .as_ref()
                .map(|home| Ok((result(home)?, sum(home)?)))
                .transpose()?,
        },
        Operation::StructuralScalarFieldRead {
            source,
            case,
            field,
            ..
        } => Kind::StructuralScalarFieldRead {
            source: source.clone(),
            case: *case,
            field: *field,
        },
        Operation::FloatResultPolicy { format, policy, .. } => Kind::FloatResultPolicy {
            format: *format,
            policy: policy.semantic_policy(),
        },
        Operation::ScalarRepresentationView { operand, .. } => Kind::ScalarRepresentationView {
            operand: operand.source_value(),
            source_type: types
                .scalar(operand.scalar_type())
                .ok_or_else(Error::custody)?,
        },
        Operation::ScalarSelect {
            condition,
            when_true,
            when_false,
            ..
        } => Kind::ScalarSelect {
            condition: condition.source_value(),
            when_true: when_true.source_value(),
            when_false: when_false.source_value(),
        },
        Operation::ScalarClassify { value, .. } => Kind::ScalarClassify {
            value: value.source_value(),
        },
        Operation::ScalarDeclassify { value, .. } => Kind::ScalarDeclassify {
            value: value.source_value(),
        },
        Operation::IeeeFloatCompare {
            comparison,
            format,
            left,
            right,
            ..
        } => Kind::IeeeFloatCompare {
            comparison: *comparison,
            format: *format,
            left: left.source_value(),
            right: right.source_value(),
        },
        Operation::ReleaseReference { source, path, .. } => Kind::ReleaseReference {
            source: *source,
            path: std::sync::Arc::clone(path),
        },
        Operation::EstablishZeroedStructural { result_home, .. } => {
            Kind::EstablishZeroedStructural {
                result: result(result_home)?,
                shape: result_home.layout.shape(),
            }
        }
        Operation::EstablishStructuralLocal { result_home, .. } => Kind::EstablishStructuralLocal {
            result: result(result_home)?,
            shape: result_home.layout.shape(),
        },
        Operation::PackedIntegerUnary {
            result_home,
            operation,
            source,
            ..
        } => Kind::PackedIntegerUnary {
            result: result(result_home)?,
            operation: *operation,
            source: source.clone(),
        },
        Operation::PackedIntegerBinary {
            result_home,
            operation,
            left,
            right,
            ..
        } => Kind::PackedIntegerBinary {
            result: result(result_home)?,
            operation: *operation,
            left: left.clone(),
            right: right.clone(),
        },
        Operation::PackedFloatUnary {
            result_home,
            operation,
            source,
            ..
        } => Kind::PackedFloatUnary {
            result: result(result_home)?,
            operation: *operation,
            source: source.clone(),
        },
        Operation::PackedFloatBinary {
            result_home,
            operation,
            left,
            right,
            ..
        } => Kind::PackedFloatBinary {
            result: result(result_home)?,
            operation: *operation,
            left: left.clone(),
            right: right.clone(),
        },
        Operation::PackedIntegerTernary {
            result_home,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } => Kind::PackedIntegerTernary {
            result: result(result_home)?,
            operation: *operation,
            a: first_operand.clone(),
            b: second_operand.clone(),
            c: third_operand.clone(),
        },
        Operation::PackedFloatTernary {
            result_home,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } => Kind::PackedFloatTernary {
            result: result(result_home)?,
            operation: *operation,
            a: first_operand.clone(),
            b: second_operand.clone(),
            c: third_operand.clone(),
        },
        Operation::EstablishStructuralArray {
            result_home,
            elements,
            ..
        } => Kind::EstablishStructuralArray {
            result: result(result_home)?,
            elements: std::sync::Arc::clone(elements),
            shape: result_home.layout.shape(),
        },
        Operation::EstablishActivationClaim {
            result_home,
            bound,
            committed,
            backing_type,
            established_case,
            rejected_case,
            ..
        } => Kind::EstablishActivationClaim {
            result: result(result_home)?,
            bound: *bound,
            committed: committed.source_value(),
            backing_type: *backing_type,
            established_case: *established_case,
            rejected_case: *rejected_case,
            layout: sum(result_home)?,
        },
        Operation::ReleaseActivationClaim { source, claim, .. } => Kind::ReleaseActivationClaim {
            source: source.clone(),
            claim: *claim,
        },
        Operation::SplitActivationClaim {
            result_home,
            source,
            claim,
            bound_at,
            committed,
            covered_case,
            rejected_case,
            ..
        } => Kind::SplitActivationClaim {
            result: result(result_home)?,
            source: source.clone(),
            claim: *claim,
            bound_at: *bound_at,
            committed_at: committed.source_value(),
            covered_case: *covered_case,
            rejected_case: *rejected_case,
            layout: sum(result_home)?,
        },
        Operation::MergeActivationClaim {
            result_home,
            lower,
            upper,
            lower_claim,
            upper_claim,
            covered_case,
            rejected_case,
            ..
        } => Kind::MergeActivationClaim {
            result: result(result_home)?,
            lower: lower.clone(),
            upper: upper.clone(),
            lower_claim: *lower_claim,
            upper_claim: *upper_claim,
            covered_case: *covered_case,
            rejected_case: *rejected_case,
            layout: sum(result_home)?,
        },
        Operation::CoreResidentStore {
            result_home,
            address,
            value,
            result_byte_size,
            result_alignment,
            ..
        } => Kind::CoreResidentStore {
            result: result(result_home)?,
            address: *address,
            value: value.clone(),
            result_byte_size: *result_byte_size,
            result_alignment: *result_alignment,
        },
        Operation::CoreResidentLoad {
            result_home,
            address,
            value_offset,
            value_byte_size,
            result_byte_size,
            result_alignment,
            ..
        } => Kind::CoreResidentLoad {
            result: result(result_home)?,
            address: *address,
            value_offset: *value_offset,
            value_byte_size: *value_byte_size,
            result_byte_size: *result_byte_size,
            result_alignment: *result_alignment,
        },
        Operation::CoreResidentProject {
            result_home,
            address_source,
            scalar_codec,
            ..
        } => Kind::CoreResidentProject {
            result: result(result_home)?,
            address_source: address_source.clone(),
            scalar_codec: *scalar_codec,
        },
        Operation::EstablishNativeCodeLayout {
            result_home,
            machine,
            ..
        } => Kind::EstablishNativeCodeLayout {
            result: result(result_home)?,
            machine: *machine,
            shape: result_home.layout.shape(),
        },
        Operation::EstablishRecord {
            result_home,
            fields,
            instantiated,
            ..
        } => Kind::EstablishRecord {
            result: result(result_home)?,
            fields: std::sync::Arc::clone(fields),
            instantiated: instantiated.clone(),
            shape: result_home.layout.shape(),
        },
        Operation::EstablishScalarArray {
            result_home,
            elements,
            storage,
            ..
        } => Kind::EstablishScalarArray {
            result: result(result_home)?,
            elements: std::sync::Arc::clone(elements),
            storage: *storage,
        },
        Operation::EstablishCase {
            result_home,
            result_case,
            fields,
            ..
        } => Kind::EstablishCase {
            result: result(result_home)?,
            result_case: *result_case,
            fields: std::sync::Arc::clone(fields),
            layout: sum(result_home)?,
        },
        Operation::EstablishPrimitiveLocal {
            result,
            value,
            shape,
            ..
        } => Kind::EstablishPrimitiveLocal {
            result: result.clone(),
            value: *value,
            shape: *shape,
        },
        Operation::PrimitiveLocalStore {
            destination, value, ..
        } => Kind::PrimitiveLocalStore {
            destination: *destination,
            value: *value,
        },
        Operation::DecomposeStructuralValue { subject, .. } => {
            if declared_result.is_some() {
                return Err(Error::instruction_metadata(
                    "decomposition unexpectedly defines a scalar result",
                ));
            }
            Kind::DecomposeStructuralValue {
                subject: subject.clone(),
            }
        }
        Operation::EstablishTrivialAffineLocal {
            place,
            structural_type,
            ..
        } => Kind::EstablishTrivialAffineLocal {
            place: *place,
            structural_type: structural_type.clone(),
        },
        Operation::ActivateTaskRegister {
            service,
            entries,
            gdt,
            task_state,
            selector,
            scratch,
            indices: selectors,
            ..
        } => Kind::ActivateTaskRegister {
            service: *service,
            entries: *entries,
            gdt: gdt.clone(),
            task_state: task_state.clone(),
            selector: selector.source_value(),
            scratch: scratch.clone(),
            indices: argument_indices(machine, facts, operation, selectors)?,
        },
        Operation::ReloadSegmentDescriptors {
            service,
            entries,
            gdt,
            kind,
            selector,
            scratch,
            indices: selectors,
            ..
        } => Kind::ReloadSegmentDescriptors {
            service: *service,
            entries: *entries,
            gdt: gdt.clone(),
            kind: *kind,
            selector: selector.source_value(),
            scratch: scratch.clone(),
            indices: argument_indices(machine, facts, operation, selectors)?,
        },
        Operation::ReadTaskRegister { service, .. } => Kind::ReadTaskRegister { service: *service },
        Operation::ReadSegmentSelector {
            service, register, ..
        } => Kind::ReadSegmentSelector {
            service: *service,
            register: *register,
        },
        Operation::GlobalDescriptorTable {
            service,
            operation,
            source,
            indices: selectors,
            ..
        } => Kind::GlobalDescriptorTable {
            service: *service,
            operation: *operation,
            source: source.place,
            path: std::sync::Arc::from(source.path.as_slice()),
            indices: indices(selectors)?,
        },
        Operation::FxState {
            operation,
            source,
            indices: selectors,
            ..
        } => Kind::FxState {
            operation: *operation,
            source: source.place,
            path: std::sync::Arc::from(source.path.as_slice()),
            indices: indices(selectors)?,
        },
        Operation::ObserveStorageLocation {
            query,
            source,
            path,
            indices: selectors,
            ..
        } => Kind::ObserveStorageLocation {
            query: *query,
            source: *source,
            path: std::sync::Arc::clone(path),
            indices: indices(selectors)?,
        },
        Operation::IeeeFloatClassify {
            boundary,
            realization,
            result_home,
            argument,
            ..
        } => Kind::IeeeFloatClassify {
            boundary: *boundary,
            format: realization.format,
            argument: argument.source_value(),
            result: result(result_home)?,
            layout: sum(result_home)?,
        },
        Operation::NearestIeeeFloatArithmetic {
            boundary,
            realization,
            arguments,
            ..
        } => Kind::NearestIeeeFloatArithmetic {
            boundary: *boundary,
            realization: *realization,
            arguments: arguments
                .iter()
                .map(|argument| argument.source_value())
                .collect(),
        },
        Operation::NormalizedForeignCall { .. } => {
            call_instructions::project_normalized_foreign_call(
                machine, facts, native, operation, row,
            )?
        }
        Operation::BoundarySettlement {
            boundary,
            execution,
            realization,
            runtime_scalar_arguments,
            ..
        } => match realization {
            target_operations::BoundaryRealization::HostedWriteByteI32(_) => {
                let [argument] = runtime_scalar_arguments.as_ref() else {
                    return Err(Error::custody());
                };
                Kind::HostedWriteByteI32 {
                    boundary: *boundary,
                    execution: *execution,
                    source: argument.source.source_value(),
                }
            }
            target_operations::BoundaryRealization::AlphaConsoleReadByte => {
                if !runtime_scalar_arguments.is_empty() {
                    return Err(Error::custody());
                }
                Kind::AlphaConsoleReadByte {
                    boundary: *boundary,
                    execution: *execution,
                }
            }
            target_operations::BoundaryRealization::AlphaConsoleWriteByte => {
                let [argument] = runtime_scalar_arguments.as_ref() else {
                    return Err(Error::custody());
                };
                Kind::AlphaConsoleWriteByte {
                    boundary: *boundary,
                    execution: *execution,
                    source: argument.source.source_value(),
                }
            }
            target_operations::BoundaryRealization::CoreResident(_)
            | target_operations::BoundaryRealization::CoreResidentPinnedFieldMut { .. }
            | target_operations::BoundaryRealization::CoreEach(_)
            | target_operations::BoundaryRealization::StaticInterrupt { .. }
            | target_operations::BoundaryRealization::AccessLifecycle { .. }
            | target_operations::BoundaryRealization::ProgramImageRetainedSuffixStart
            | target_operations::BoundaryRealization::WasmIntrinsic
            | target_operations::BoundaryRealization::AccessorScalarAccess(_)
            | target_operations::BoundaryRealization::MetadataOnlyPort(_)
            | target_operations::BoundaryRealization::DirectPortReadU8(_)
            | target_operations::BoundaryRealization::LinuxWriteLine(_)
            | target_operations::BoundaryRealization::HostedExitProcessI32(_)
            | target_operations::BoundaryRealization::ClaimCompletionOnly(_)
            | target_operations::BoundaryRealization::NearestIeeeFloatArithmetic(_) => {
                return Err(Error::custody());
            }
        },
        Operation::EstablishByteSequenceLiteral {
            place,
            structural_type,
            bytes,
            ..
        } => Kind::EstablishByteSequenceLiteral {
            destination: *place,
            structural_type: structural_type.clone(),
            bytes: std::sync::Arc::clone(bytes),
        },
        Operation::StructuralByteSequenceFieldByteStore {
            destination,
            field,
            index,
            value,
            length,
            obligation,
            ..
        } => Kind::StructuralByteSequenceFieldByteStore {
            destination: destination.clone(),
            field: *field,
            index: index.source_value(),
            value: value.source_value(),
            length: *length,
            obligation: *obligation,
            accepted_fact: fact(*obligation)?,
        },
        Operation::EstablishByteSequenceConcatenation {
            result,
            left,
            right,
            capacity_obligation,
            ..
        } => Kind::EstablishByteSequenceConcatenation {
            result: result.clone(),
            left: left.clone(),
            right: right.clone(),
            capacity_obligation: *capacity_obligation,
            accepted_fact: fact(*capacity_obligation)?,
        },
        Operation::ByteSequenceStore {
            destination,
            source,
            length,
            obligation,
            ..
        } => Kind::ByteSequenceStore {
            destination: *destination,
            source: *source,
            length: length.source_value(),
            obligation: *obligation,
            accepted_fact: fact(*obligation)?,
        },
        Operation::StructuralByteSequenceFieldStore {
            destination,
            field,
            source,
            length,
            obligation,
            ..
        } => Kind::StructuralByteSequenceFieldStore {
            destination: destination.clone(),
            field: *field,
            source: *source,
            length: length.source_value(),
            obligation: *obligation,
            accepted_fact: fact(*obligation)?,
        },
        Operation::ElementViewWrite {
            path,
            destination,
            indices: selectors,
            index,
            value,
            length,
            obligation,
            ..
        } => Kind::ElementViewWrite {
            path: std::sync::Arc::clone(path),
            destination: destination.clone(),
            indices: indices(selectors)?,
            index: index.source_value(),
            value: value.source_value(),
            length: *length,
            obligation: *obligation,
            accepted_fact: fact(*obligation)?,
        },
        Operation::IntegerConstant { value, .. } => Kind::Constant(*value),
        Operation::WideIntegerConstant { limbs, .. } => Kind::WideIntegerConstant {
            limbs: std::sync::Arc::clone(limbs),
        },
        Operation::BooleanConstant { value, .. } => Kind::Constant(
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(*value)),
        ),
        Operation::IeeeFloatConstant { value, .. } => {
            Kind::Constant(semantic_vocabulary::IntegerValue::Unsigned(match value {
                semantic_vocabulary::IeeeFloatValue::Binary32(bits) => u128::from(*bits),
                semantic_vocabulary::IeeeFloatValue::Binary64(bits) => u128::from(*bits),
            }))
        }
        Operation::CleanupCall { .. } | Operation::Continue { .. } | Operation::Return { .. } => {
            return Err(Error::custody());
        }
    };
    Ok(kind)
}

fn result(
    home: &target_operations::TargetStructuralHomeRequirement,
) -> Result<terminal_psi::StructuralOperationResult, Error> {
    home.operation_result()
        .map(|(_, result)| result.clone())
        .ok_or_else(Error::custody)
}

fn argument_indices<'facts, const COUNT: usize>(
    machine: MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    operation: OperationId,
    selectors: &[std::sync::Arc<[target_operations::TargetStructuralRuntimeIndex]>; COUNT],
) -> Result<[std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]>; COUNT], Error> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let mut indices = std::array::from_fn(|_| std::sync::Arc::from([]));
    for (selectors, indices) in selectors.iter().zip(&mut indices) {
        *indices = retained_operands(facts, machine, operation, selectors)?.into();
    }
    Ok(indices)
}

fn sum(
    home: &target_operations::TargetStructuralHomeRequirement,
) -> Result<std::sync::Arc<calling_conventions::ConventionalSumLayout>, Error> {
    home.layout.sum().cloned().ok_or_else(Error::custody)
}

fn scalar<'facts>(
    machine: MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    types: &crate::preparation::native_geometry::ModuleTypes,
    operation: OperationId,
    scalar_type: ScalarType,
    expression: &Scalar,
    row: &Operation,
) -> Result<Kind, Error> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let fact = |obligation| {
        crate::preparation::legalization::obligations::retained_fact(
            facts, machine, operation, obligation,
        )
    };
    Ok(match expression {
        Scalar::Integer {
            expression: Integer::ByteSequenceRead { .. },
            ..
        } => storage::project_byte_access(machine, facts, operation, row)?,
        Scalar::Integer {
            expression: Integer::ByteSequenceLength { .. } | Integer::ElementViewLength { .. },
            ..
        } => storage::project_sequence_length(machine, facts, operation, row)?,
        Scalar::Integer {
            expression: Integer::Immediate { value, .. },
            ..
        } => Kind::Constant(*value),
        Scalar::Boolean(Boolean::Immediate { value, .. }) => Kind::Constant(
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(*value)),
        ),
        Scalar::Boolean(Boolean::Not { operand, .. }) => Kind::BooleanNot {
            operand: operand.operand_value(),
        },
        Scalar::Boolean(Boolean::Equal {
            left_width,
            right_width,
            left,
            right,
            ..
        }) => Kind::Compare {
            predicate: legalized_operations::LegalizedScalarComparison::Equal,
            operand_type: left_width.map_or(
                semantic_vocabulary::ClosedScalarType::UnsizedBoolean,
                semantic_vocabulary::ClosedScalarType::BooleanBits,
            ),
            right_operand_type: right_width.map_or(
                semantic_vocabulary::ClosedScalarType::UnsizedBoolean,
                semantic_vocabulary::ClosedScalarType::BooleanBits,
            ),
            left: left.operand_value(),
            right: right.operand_value(),
        },
        Scalar::Boolean(
            Boolean::IntegerEqual {
                scalar_type,
                right_scalar_type,
                left,
                right,
                ..
            }
            | Boolean::IntegerLessThan {
                scalar_type,
                right_scalar_type,
                left,
                right,
                ..
            }
            | Boolean::IntegerLessOrEqual {
                scalar_type,
                right_scalar_type,
                left,
                right,
                ..
            },
        ) => Kind::Compare {
            predicate: match expression {
                Scalar::Boolean(Boolean::IntegerEqual { .. }) => {
                    legalized_operations::LegalizedScalarComparison::Equal
                }
                Scalar::Boolean(Boolean::IntegerLessThan { .. }) => {
                    legalized_operations::LegalizedScalarComparison::LessThan
                }
                Scalar::Source(_)
                | Scalar::IeeeFloatElementViewRead { .. }
                | Scalar::Boolean(_)
                | Scalar::Integer { .. } => {
                    legalized_operations::LegalizedScalarComparison::LessOrEqual
                }
            },
            operand_type: semantic_vocabulary::ClosedScalarType::Integer(
                types.integer(*scalar_type).ok_or_else(Error::custody)?,
            ),
            right_operand_type: semantic_vocabulary::ClosedScalarType::Integer(
                types
                    .integer(*right_scalar_type)
                    .ok_or_else(Error::custody)?,
            ),
            left: left.operand_value(),
            right: right.operand_value(),
        },
        Scalar::Boolean(Boolean::ByteSequencePredicate {
            operand, predicate, ..
        }) => Kind::ByteSequencePredicate {
            operand: operand.clone(),
            predicate: *predicate,
        },
        Scalar::Boolean(Boolean::ByteSequenceEqual { left, right, .. }) => {
            Kind::ByteSequenceEqual {
                left: left.clone(),
                right: right.clone(),
            }
        }
        Scalar::Integer { expression, .. } => match expression {
            Integer::BitwiseNot { operand, .. } => Kind::BitwiseNot {
                operand: operand.operand_value(),
            },
            Integer::BitOp {
                operation, operand, ..
            } => Kind::BitOp {
                operation: *operation,
                operand: operand.operand_value(),
            },
            Integer::BitwiseAnd { left, right, .. } => Kind::BitwiseAnd {
                left: left.operand_value(),
                right: right.operand_value(),
            },
            Integer::BitwiseOr { left, right, .. } => Kind::BitwiseOr {
                left: left.operand_value(),
                right: right.operand_value(),
            },
            Integer::BitwiseXor { left, right, .. } => Kind::BitwiseXor {
                left: left.operand_value(),
                right: right.operand_value(),
            },
            Integer::IntegerWiden {
                operand,
                source_type,
                ..
            } => Kind::IntegerWiden {
                operand: operand.operand_value(),
                source_type: types.integer(*source_type).ok_or_else(Error::custody)?,
            },
            Integer::IntegerExactCast {
                operand,
                source_type,
                obligation,
                ..
            } => Kind::IntegerExactCast {
                operand: operand.operand_value(),
                source_type: types.integer(*source_type).ok_or_else(Error::custody)?,
                obligation: *obligation,
                accepted_fact: fact(*obligation)?,
            },
            Integer::Shift {
                value,
                count,
                policy,
                direction,
                ..
            } => {
                use abstract_operations::{
                    IntegerShiftDirection as Direction, IntegerShiftPolicy as Policy,
                };
                let (value, count) = (value.operand_value(), count.operand_value());
                match (policy, direction) {
                    (Policy::Wrapping, Direction::Left) => Kind::WrappingShiftLeft { value, count },
                    (Policy::Wrapping, Direction::Right) => {
                        Kind::WrappingShiftRight { value, count }
                    }
                    (Policy::Exact { obligation }, Direction::Left) => Kind::ExactShiftLeft {
                        value,
                        count,
                        obligation: *obligation,
                        accepted_fact: fact(*obligation)?,
                    },
                    (Policy::Exact { obligation }, Direction::Right) => Kind::ExactShiftRight {
                        value,
                        count,
                        obligation: *obligation,
                        accepted_fact: fact(*obligation)?,
                    },
                }
            }
            Integer::Arithmetic {
                arithmetic,
                left,
                right,
                ..
            } => arithmetic_instruction(
                machine,
                facts,
                operation,
                scalar_type,
                *arithmetic,
                left.operand_value(),
                right.operand_value(),
            )?,
            Integer::Trapping {
                primitive,
                operand_type,
                left,
                right,
                ..
            } => {
                let ScalarType::Integer(integer) = scalar_type else {
                    return Err(Error::custody());
                };
                let form = crate::preparation::legalization::scalar_graph::trapping_form(
                    integer,
                    *operand_type,
                    *primitive,
                )
                .ok_or_else(Error::custody)?;
                if *primitive == terminal_psi::TrappingIntegerPrimitive::Convert {
                    Kind::TrappingConvert {
                        form,
                        source:
                            crate::preparation::legalization::scalar_graph::physical_trapping_carrier(
                                *operand_type,
                            )
                            .ok_or_else(Error::custody)?,
                        operand: left.operand_value(),
                    }
                } else {
                    Kind::TrappingBinary {
                        form,
                        left: left.operand_value(),
                        right: right.ok_or_else(Error::custody)?.operand_value(),
                    }
                }
            }
            Integer::BlockParameter(_)
            | Integer::ScalarHome(_)
            | Integer::ByteSequenceRead { .. }
            | Integer::ByteSequenceLength { .. }
            | Integer::ElementViewRead { .. }
            | Integer::ElementViewLength { .. }
            | Integer::Immediate { .. }
            | Integer::Parameter { .. }
            | Integer::StructuralField { .. } => return Err(Error::custody()),
        },
        Scalar::Source(_) | Scalar::IeeeFloatElementViewRead { .. } | Scalar::Boolean(_) => {
            return Err(Error::custody());
        }
    })
}

fn arithmetic_instruction<'facts>(
    machine: MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    operation: OperationId,
    scalar_type: ScalarType,
    arithmetic: abstract_operations::IntegerArithmetic,
    left: ValueId,
    right: ValueId,
) -> Result<Kind, Error> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    use abstract_operations::{
        IntegerArithmeticOperator as Operator, IntegerOverflowPolicy as Policy,
    };
    let fact = || {
        let obligation = arithmetic.obligation().ok_or_else(Error::custody)?;
        Ok::<_, Error>((
            obligation,
            crate::preparation::legalization::obligations::retained_fact(
                facts, machine, operation, obligation,
            )?,
        ))
    };
    Ok(match (arithmetic.policy(), arithmetic.operator()) {
        (Policy::Wrapping, Operator::Add) => Kind::WrappingAdd { left, right },
        (Policy::Wrapping, Operator::Subtract) => Kind::WrappingSubtract { left, right },
        (Policy::Wrapping, Operator::Multiply) => Kind::WrappingMultiply { left, right },
        (Policy::Wrapping, operator @ (Operator::Divide | Operator::Remainder)) => {
            let (obligation, accepted_fact) = fact()?;
            if target_vocabulary::arithmetic::fixed_integer_carrier(scalar_type).is_none() {
                return Err(Error::custody());
            }
            if operator == Operator::Divide {
                Kind::WrappingDivide {
                    left,
                    right,
                    obligation,
                    accepted_fact,
                }
            } else {
                Kind::WrappingRemainder {
                    left,
                    right,
                    obligation,
                    accepted_fact,
                }
            }
        }
        (Policy::Saturating, operator) => {
            use legalized_operations::LegalizedSaturatingOperator as Saturating;
            if !matches!(scalar_type, ScalarType::Integer(_)) {
                return Err(Error::custody());
            }
            let operator = match operator {
                Operator::Add => Saturating::Add,
                Operator::Subtract => Saturating::Subtract,
                Operator::Multiply => Saturating::Multiply,
                Operator::Divide | Operator::Remainder => {
                    let (obligation, accepted_fact) = fact()?;
                    if operator == Operator::Divide {
                        Saturating::Divide {
                            obligation,
                            accepted_fact,
                        }
                    } else {
                        Saturating::Remainder {
                            obligation,
                            accepted_fact,
                        }
                    }
                }
            };
            Kind::SaturatingBinary {
                operator,
                left,
                right,
            }
        }
        (Policy::Exact, operator) => {
            let (obligation, accepted_fact) = fact()?;
            Kind::ExactBinary {
                operator: match operator {
                    Operator::Add => legalized_operations::LegalizedExactIntegerOperator::Add,
                    Operator::Subtract => {
                        legalized_operations::LegalizedExactIntegerOperator::Subtract
                    }
                    Operator::Multiply => {
                        legalized_operations::LegalizedExactIntegerOperator::Multiply
                    }
                    Operator::Divide => legalized_operations::LegalizedExactIntegerOperator::Divide,
                    Operator::Remainder => {
                        legalized_operations::LegalizedExactIntegerOperator::Remainder
                    }
                },
                left,
                right,
                obligation,
                accepted_fact,
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use abstract_operations::{
        IntegerArithmetic, IntegerArithmeticOperator, IntegerOverflowPolicy,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ObligationId};

    #[test]
    fn atomic_boolean_storage_keeps_its_closed_byte_without_a_source_u8() {
        use semantic_vocabulary::{ClosedScalarType, PlaceId};
        use target_operations::{
            TargetInstruction, TargetInstructionSource, TargetOperationMetadata,
        };
        use terminal_psi::{
            AtomicAccessEvent, MemoryOrdering, StructuralAccess, StructuralArgument,
        };

        let closed =
            terminal_codec::ClosedTerminalModule::new(terminal_psi::TerminalModule::declarations())
                .unwrap();
        let types = crate::preparation::native_geometry::ModuleTypes::of(&closed);
        let event = AtomicAccessEvent::Store {
            value: ValueId::new(1).unwrap(),
            ordering: MemoryOrdering::NoOrdering,
        };
        let storage = target_operations::atomic_storage_integer_type_closed(
            event,
            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
        .unwrap();
        assert!(
            types.integer(storage.as_checking()).is_none(),
            "the physical byte must not require a phantom semantic integer"
        );
        let machine = MachineId::new(1).unwrap();
        let operation = OperationId::new(2).unwrap();
        let location = StructuralArgument::whole(PlaceId::new(1).unwrap(), StructuralAccess::Owned);
        let instruction = TargetInstruction {
            source: Some(TargetInstructionSource {
                operation,
                result: None,
                metadata: TargetOperationMetadata {
                    work: std::sync::Arc::from([]),
                    effect: operation_evidence::provenance::EffectLink {
                        input: 1,
                        output: 2,
                    },
                    ownership: std::sync::Arc::from([]),
                },
            }),
            kind: Operation::AtomicAccess {
                psi_operation: operation,
                location: location.clone(),
                indices: Vec::new().into(),
                scalar_type: storage,
                field_byte_offset: 0,
                event,
                operands: vec![
                    target_operations::TargetUnitScalarArgumentSource::BooleanImmediate {
                        scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        defining_operation: OperationId::new(3).unwrap(),
                        source_value: ValueId::new(1).unwrap(),
                        value: true,
                    },
                ]
                .into(),
                result_home: None,
                outcome_home: None,
            },
        };
        let target = target_operations::TargetOperationPlan {
            psi: closed.identity(),
            target: target::NativeTarget::linux_x64(),
            profile: None,
            entry: machine,
            functions: Vec::new(),
            native_callback_arguments: Vec::new(),
            borrowed_storage_layouts: Default::default(),
            publication: Default::default(),
            proved_value_ranges: Default::default(),
            place_facts: Default::default(),
            inlined_origins: Default::default(),
        };
        let geometry =
            crate::preparation::native_geometry::NativeGeometry::new(&[], target.target).unwrap();
        assert_eq!(
            project(machine, &[], &types, &target, &geometry, &instruction)
                .unwrap()
                .kind,
            Kind::AtomicAccess {
                location,
                indices: Vec::new().into(),
                scalar_type: storage,
                field_byte_offset: 0,
                event,
                outcome: None
            }
        );
    }

    #[test]
    fn retained_scalar_execution_keeps_operands_and_requires_the_exact_fact() {
        let machine = MachineId::new(1).unwrap();
        let operation = OperationId::new(2).unwrap();
        let left = ValueId::new(3).unwrap();
        let right = ValueId::new(4).unwrap();
        let obligation = ObligationId::new(5).unwrap();
        let scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let wrapping = IntegerArithmetic::new(
            IntegerOverflowPolicy::Wrapping,
            IntegerArithmeticOperator::Subtract,
            None,
        )
        .unwrap();
        assert_eq!(
            arithmetic_instruction(machine, &[], operation, scalar_type, wrapping, left, right)
                .unwrap(),
            Kind::WrappingSubtract { left, right }
        );
        let exact = IntegerArithmetic::new(
            IntegerOverflowPolicy::Exact,
            IntegerArithmeticOperator::Subtract,
            Some(obligation),
        )
        .unwrap();
        assert!(
            arithmetic_instruction(machine, &[], operation, scalar_type, exact, left, right)
                .is_err()
        );
        let fact = optimization_unit::AcceptedObligationFact::new(
            terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([6; 32]),
            },
            [7; 32],
            machine,
            operation,
            obligation,
            vec![8],
        );
        assert_eq!(
            arithmetic_instruction(
                machine,
                std::slice::from_ref(&fact),
                operation,
                scalar_type,
                exact,
                left,
                right
            )
            .unwrap(),
            Kind::ExactBinary {
                operator: legalized_operations::LegalizedExactIntegerOperator::Subtract,
                left,
                right,
                obligation,
                accepted_fact: fact.identity
            }
        );
        let foreign_operation = OperationId::new(9).unwrap();
        assert!(
            arithmetic_instruction(
                machine,
                &[fact],
                foreign_operation,
                scalar_type,
                exact,
                left,
                right
            )
            .is_err()
        );
    }

    #[test]
    fn install_static_interrupt_rejects_short_arguments_and_mismatched_helper_places() {
        use calling_conventions::{
            CallSignature, CallingPolicy, ValuePlacement, ValueShape, evaluate_call_plan,
        };
        use semantic_vocabulary::{BoundaryMachineId, PlaceId, StructuralTypeId};
        use target_operations::{
            InstallationCallRole, TargetInstallationCall, TargetInstruction,
            TargetInstructionSource, TargetOperationMetadata, TargetStructuralArgument,
            TargetStructuralArgumentSource, TargetUnitScalarHomeRequirement,
        };
        use terminal_psi::{StructuralAccess, StructuralArgument};

        let closed =
            terminal_codec::ClosedTerminalModule::new(terminal_psi::TerminalModule::declarations())
                .unwrap();
        let types = crate::preparation::native_geometry::ModuleTypes::of(&closed);
        let machine = MachineId::new(1).unwrap();
        let operation = OperationId::new(2).unwrap();
        let target = target_operations::TargetOperationPlan {
            psi: closed.identity(),
            target: target::NativeTarget::linux_x64(),
            profile: None,
            entry: machine,
            functions: Vec::new(),
            native_callback_arguments: Vec::new(),
            borrowed_storage_layouts: Default::default(),
            publication: Default::default(),
            proved_value_ranges: Default::default(),
            place_facts: Default::default(),
            inlined_origins: Default::default(),
        };
        let geometry =
            crate::preparation::native_geometry::NativeGeometry::new(&[], target.target).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::MicrosoftX64,
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let placement = ValuePlacement {
            shape: ValueShape::integer(8, 8),
            locations: Vec::new(),
        };
        let make_target_arg = |place: u64, access: StructuralAccess| TargetStructuralArgument {
            derivation: target_vocabulary::StructuralArgumentDerivation::whole(access),
            opened_referent: None,
            place: PlaceId::new(place).unwrap(),
            access,
            path: Vec::new().into(),
            root_structural_type: StructuralTypeId::new(1).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            shape: placement.shape,
            source_byte_offset: 0,
            fixed_array_length: None,
            element_stride: None,
            indices: Vec::new().into(),
            source: TargetStructuralArgumentSource::Placement(placement.clone()),
            destination: placement.clone(),
        };
        let make_install = |arg_count: u64, validate_place: u64| TargetInstruction {
            source: Some(TargetInstructionSource {
                operation,
                result: Some(optimization_unit::ValueDefinition {
                    value: ValueId::new(1).unwrap(),
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    site: optimization_unit::ValueDefinitionSite::Node {
                        block: semantic_vocabulary::BlockId::new(1).unwrap(),
                        node: 0,
                    },
                }),
                metadata: TargetOperationMetadata {
                    work: std::sync::Arc::from([]),
                    effect: operation_evidence::provenance::EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: std::sync::Arc::from([]),
                },
            }),
            kind: Operation::InstallStaticInterrupt {
                psi_operation: operation,
                boundary: BoundaryMachineId::new(1).unwrap(),
                arguments: (1..=arg_count)
                    .map(|id| {
                        StructuralArgument::whole(
                            PlaceId::new(id).unwrap(),
                            StructuralAccess::SharedBorrow,
                        )
                    })
                    .collect(),
                indices: vec![std::sync::Arc::from([]); arg_count as usize].into(),
                calls: [
                    TargetInstallationCall {
                        role: InstallationCallRole::Validate,
                        callee: MachineId::new(2).unwrap(),
                        call_plan: call_plan.clone(),
                        arguments: vec![make_target_arg(
                            validate_place,
                            StructuralAccess::SharedBorrow,
                        )],
                    },
                    TargetInstallationCall {
                        role: InstallationCallRole::Work,
                        callee: MachineId::new(3).unwrap(),
                        call_plan: call_plan.clone(),
                        arguments: vec![make_target_arg(6, StructuralAccess::SharedBorrow)],
                    },
                ],
                result_home: TargetUnitScalarHomeRequirement {
                    defining_operation: operation,
                    source_value: ValueId::new(1).unwrap(),
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    shape: ValueShape::integer(1, 1),
                },
            },
        };

        // Positive: 6 arguments with matching validate (arg 0 -> place 1) and work (arg 5 -> place 6).
        assert!(
            project(
                machine,
                &[],
                &types,
                &target,
                &geometry,
                &make_install(6, 1)
            )
            .is_ok()
        );
        // Negative 1: short argument list fails cleanly instead of panicking on index 5.
        assert!(
            project(
                machine,
                &[],
                &types,
                &target,
                &geometry,
                &make_install(2, 1)
            )
            .is_err()
        );
        // Negative 2: mismatched helper call place (place 99 != arg 0's place 1) fails closed.
        assert!(
            project(
                machine,
                &[],
                &types,
                &target,
                &geometry,
                &make_install(6, 99)
            )
            .is_err()
        );
    }
}
