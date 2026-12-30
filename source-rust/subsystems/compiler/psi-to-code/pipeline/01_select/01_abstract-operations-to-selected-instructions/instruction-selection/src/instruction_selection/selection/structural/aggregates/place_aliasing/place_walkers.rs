// Instruction, terminator, call, and return place walkers plus disjointness and geometry queries.

use crate::instruction_selection::native_geometry::NativeFunction;
use legalized_operations::{LegalizedScalarInstructionKind as Kind, LegalizedScalarTerminator};
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use terminal_psi::RecordFieldValue;

pub(super) fn for_each_return_value_place(
    value: &legalized_operations::LegalizedScalarReturnValue,
    mut visit: impl FnMut(PlaceId),
) {
    match value {
        legalized_operations::LegalizedScalarReturnValue::SharedDescriptor { place }
        | legalized_operations::LegalizedScalarReturnValue::StructuralParameter { place } => {
            visit(*place);
        }
        legalized_operations::LegalizedScalarReturnValue::Structural { source } => match source {
            legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                result, ..
            } => visit(result.place),
            legalized_operations::LegalizedStructuralCaseSource::Parameter { declaration }
            | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                declaration,
            }
            | legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                declaration,
                ..
            } => visit(declaration.place),
        },
        legalized_operations::LegalizedScalarReturnValue::Unit
        | legalized_operations::LegalizedScalarReturnValue::Value { .. } => {}
    }
}

pub(super) fn for_each_call_place(
    call: &legalized_operations::LegalizedScalarCall,
    mut visit: impl FnMut(PlaceId),
) {
    for argument in call.arguments.iter() {
        if let legalized_operations::LegalizedScalarArgument::Structural { semantic, .. } = argument
        {
            visit(semantic.place);
        }
    }
    for origin in call.descriptor_origins.iter() {
        match origin {
            target_vocabulary::LegalizedDescriptorOrigin::Argument { source, .. } => {
                visit(source.place);
            }
            target_vocabulary::LegalizedDescriptorOrigin::Literal { place, .. } => {
                visit(*place);
            }
            target_vocabulary::LegalizedDescriptorOrigin::Empty
            | target_vocabulary::LegalizedDescriptorOrigin::Opaque => {}
        }
    }
    if let Some(result) = &call.structural_result {
        visit(result.place);
    }
}

pub(super) fn for_each_successor_place(
    successor: &legalized_operations::LegalizedScalarSuccessor,
    mut visit: impl FnMut(PlaceId),
) {
    for binding in &successor.structural_bindings {
        visit(binding.semantic.argument.place);
    }
    for (_, call) in successor.cleanup_calls.iter() {
        for_each_call_place(call, &mut visit);
    }
}

// :PlaceMentionParity — `for_each_instruction_place` is the single exhaustive source of truth
// for all places touched by a `LegalizedScalarInstruction`; `instruction_mentions_place`
// delegates directly to it with zero wildcard or opaque fallbacks.
pub(super) fn for_each_instruction_place(
    row: legalized_operations::native_geometry::NativeRow<'_>,
    mut visit: impl FnMut(PlaceId),
) {
    match &*row.kind() {
        Kind::PackedIntegerUnary { source, result, .. }
        | Kind::PackedFloatUnary { source, result, .. } => {
            visit(source.place);
            visit(result.place);
        }
        Kind::PackedIntegerBinary {
            left,
            right,
            result,
            ..
        }
        | Kind::PackedFloatBinary {
            left,
            right,
            result,
            ..
        } => {
            visit(left.place);
            visit(right.place);
            visit(result.place);
        }
        Kind::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            result,
            ..
        }
        | Kind::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            result,
            ..
        } => {
            visit(first_operand.place);
            visit(second_operand.place);
            visit(third_operand.place);
            visit(result.place);
        }
        Kind::EstablishRecord { result, fields, .. }
        | Kind::EstablishCase { result, fields, .. } => {
            visit(result.place);
            for field in fields.iter() {
                if let RecordFieldValue::Structural(arg) = &field.value {
                    visit(arg.place);
                }
            }
        }
        Kind::EstablishStructuralArray {
            result, elements, ..
        } => {
            visit(result.place);
            for arg in elements.iter() {
                visit(arg.place);
            }
        }
        Kind::EstablishScalarArray { result, .. }
        | Kind::EstablishZeroedStructural { result, .. }
        | Kind::EstablishStructuralLocal { result, .. }
        | Kind::EstablishPrimitiveLocal { result, .. } => {
            visit(result.place);
        }
        Kind::StructuralLeafCopy { result, source, .. } => {
            visit(result.place);
            visit(*source);
        }
        Kind::StoreStructuralField {
            destination, value, ..
        } => {
            visit(destination.place());
            visit(*value);
        }
        Kind::RegisterAccess {
            event: terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. },
            ..
        } => {
            visit(*source);
        }
        Kind::PrimitiveScalarRead { source, .. }
        | Kind::StructuralCaseMembership { source, .. } => {
            visit(*source);
        }
        Kind::StructuralScalarFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldRead { source, .. }
        | Kind::StructuralByteSequenceFieldLength { source, .. }
        | Kind::ByteSequenceRead { source, .. }
        | Kind::ByteSequenceLength { source, .. }
        | Kind::ElementViewRead { source, .. }
        | Kind::ElementViewLength { source, .. } => {
            visit(source.place);
        }
        Kind::ByteSequenceEqual { left, right } => {
            visit(left.source());
            visit(right.source());
        }
        Kind::ByteSequencePredicate { operand, .. } => {
            visit(operand.source());
        }
        Kind::EstablishByteSequenceConcatenation {
            result,
            left,
            right,
            ..
        } => {
            visit(result.place);
            visit(left.source());
            visit(right.source());
        }
        Kind::StructuralScalarFieldStore { destination, .. }
        | Kind::WriteOnlyPrimitiveStore { destination, .. } => {
            visit(destination.place());
        }
        Kind::PrimitiveLocalStore { destination, .. } => {
            visit(*destination);
        }
        Kind::ByteSequenceStore {
            destination,
            source,
            ..
        } => {
            visit(*destination);
            visit(*source);
        }
        Kind::StructuralByteSequenceFieldStore {
            destination,
            source,
            ..
        }
        | Kind::StructuralByteViewFieldStore {
            destination,
            source,
            ..
        } => {
            visit(destination.place);
            visit(*source);
        }
        Kind::StructuralByteSequenceFieldByteStore { destination, .. }
        | Kind::ByteSequenceWrite { destination, .. }
        | Kind::ElementViewWrite { destination, .. } => {
            visit(destination.place);
        }
        Kind::Call(call) => {
            for_each_call_place(call, visit);
        }
        Kind::NormalizedForeignCall(call) => {
            for arg in call.structural_arguments.iter() {
                visit(arg.place);
            }
            if let Some(home) = call.result.structural_home() {
                visit(home.place());
            }
        }
        Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::SelectMachine { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::BoundarySettlement(_)
        | Kind::Constant(_)
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::FloatResultPolicy { .. } => {}
        Kind::ByteSequenceSubslice { result, source, .. }
        | Kind::ElementViewSubslice { result, source, .. }
        | Kind::ElementViewFixedArray { result, source, .. }
        | Kind::EstablishReference { result, source, .. }
        | Kind::EstablishAccessReference { result, source, .. }
        | Kind::UpgradeMutability { result, source, .. } => {
            visit(result.place);
            visit(source.place);
        }
        Kind::EstablishElementView {
            result,
            destination,
            source,
            ..
        } => {
            visit(result.place);
            visit(*destination);
            visit(source.place);
        }
        Kind::BorrowAt { result, .. }
        | Kind::EstablishNativeCodeLayout { result, .. }
        | Kind::EstablishActivationClaim { result, .. }
        | Kind::CoreResidentLoad { result, .. }
        | Kind::IeeeFloatClassify { result, .. } => {
            visit(result.place);
        }
        Kind::ReleaseReference { source, .. }
        | Kind::ObserveStorageLocation { source, .. }
        | Kind::GlobalDescriptorTable { source, .. }
        | Kind::FxState { source, .. } => {
            visit(*source);
        }
        Kind::DecomposeStructuralValue { subject, .. } => {
            visit(subject.place);
        }
        Kind::ReleaseActivationClaim { source, .. } => {
            visit(source.place);
        }
        Kind::SplitActivationClaim { result, source, .. } => {
            visit(result.place);
            visit(source.place);
        }
        Kind::MergeActivationClaim {
            result,
            lower,
            upper,
            ..
        } => {
            visit(result.place);
            visit(lower.place);
            visit(upper.place);
        }
        Kind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => {
            visit(gdt.place);
            visit(task_state.place);
            visit(scratch.place);
        }
        Kind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            visit(gdt.place);
            visit(scratch.place);
        }
        Kind::InstallStaticInterrupt {
            arguments, calls, ..
        } => {
            for argument in arguments.iter() {
                visit(argument.place);
            }
            for call in calls.iter() {
                for_each_call_place(call, &mut visit);
            }
        }
        Kind::StaticInterrupt { token, result, .. } => {
            visit(token.place);
            if let Some(result_place) = result {
                visit(result_place.place);
            }
        }
        Kind::AccessLifecycle {
            operands, result, ..
        } => {
            visit(result.place);
            use operation_operands::access_lifecycles::AccessLifecycleOperands;
            match operands {
                AccessLifecycleOperands::View { storage, profile } => {
                    visit(storage.place);
                    visit(profile.place);
                }
            }
        }
        Kind::CoreResidentStore { result, value, .. } => {
            visit(result.place);
            use target_vocabulary::CoreResidentValueSource;
            match value {
                CoreResidentValueSource::Structural { source, .. } => visit(source.place),
                CoreResidentValueSource::Scalar { .. }
                | CoreResidentValueSource::ZeroBytes { .. }
                | CoreResidentValueSource::CopyBytes { .. } => {}
            }
        }
        Kind::CoreResidentProject {
            result,
            address_source,
            ..
        } => {
            visit(result.place);
            use target_vocabulary::CoreResidentAddressSource;
            match address_source {
                CoreResidentAddressSource::PinnedField { source, .. }
                | CoreResidentAddressSource::PlaceAddress { source, .. } => visit(source.place),
                CoreResidentAddressSource::ScalarAddress(_)
                | CoreResidentAddressSource::Slice { .. } => {}
            }
        }
        Kind::AccessorScalarAccess {
            location, transfer, ..
        } => {
            visit(location.place);
            use target_vocabulary::storage::AccessorTransfer;
            match transfer {
                AccessorTransfer::Scalar { .. } => {}
                AccessorTransfer::Structural {
                    replacement,
                    displaced,
                    ..
                } => {
                    if let Some((replacement_argument, _)) = replacement {
                        visit(replacement_argument.place);
                    }
                    if let Some(displaced_result) = displaced {
                        visit(displaced_result.place);
                    }
                }
            }
        }
        Kind::AtomicAccess {
            location, outcome, ..
        } => {
            visit(location.place);
            if let Some((outcome_result, _)) = outcome {
                visit(outcome_result.place);
            }
        }
        Kind::EstablishTrivialAffineLocal { place, .. } => {
            visit(place.id);
        }
        Kind::EstablishByteSequenceLiteral { destination, .. } => {
            visit(destination.id);
        }
    }
}

pub(super) fn for_each_terminator_place(
    terminator: &LegalizedScalarTerminator,
    mut visit: impl FnMut(PlaceId),
) {
    match terminator {
        LegalizedScalarTerminator::Return(returned) => {
            for_each_return_value_place(&returned.value, visit);
        }
        LegalizedScalarTerminator::ReturnCleanup {
            returned, calls, ..
        } => {
            for_each_return_value_place(&returned.value, &mut visit);
            for (_, call) in calls.iter() {
                for_each_call_place(call, &mut visit);
            }
        }
        LegalizedScalarTerminator::Jump { successor, .. } => {
            for_each_successor_place(successor, visit);
        }
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            for_each_successor_place(when_true, &mut visit);
            for_each_successor_place(when_false, visit);
        }
        LegalizedScalarTerminator::StructuralCase {
            source: subject,
            cases,
            ..
        } => {
            let subject_place = match subject {
                legalized_operations::LegalizedStructuralCaseSource::OperationResult {
                    result,
                    ..
                } => result.place,
                legalized_operations::LegalizedStructuralCaseSource::Parameter { declaration }
                | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                    declaration,
                }
                | legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                    declaration,
                    ..
                } => declaration.place,
            };
            visit(subject_place);
            for case in cases.iter() {
                for binding in case.structural_bindings.iter() {
                    visit(binding.semantic.argument.place);
                }
                for (_, call) in case.cleanup_calls.iter() {
                    for_each_call_place(call, &mut visit);
                }
            }
        }
        LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
            for_each_call_place(call, visit);
        }
        LegalizedScalarTerminator::ExternalCompletion {
            structural_arguments,
            ..
        } => {
            for argument in structural_arguments.iter() {
                visit(argument.place);
            }
        }
        LegalizedScalarTerminator::PrivilegeExit {
            restored_registers: Some(regs),
            ..
        } => {
            visit(regs.source);
        }
        LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit {
            restored_registers: None,
            ..
        } => {}
    }
}

pub(crate) fn is_view_descriptor(source: &NativeFunction<'_>, type_id: StructuralTypeId) -> bool {
    source.structural.as_ref().is_some_and(|_| {
        source
            .geometry()
            .declaration(type_id)
            .is_ok_and(|decl| decl.shape.is_view_descriptor())
    })
}

/// Returns `(place, byte_offset, byte_size)` when `row` is a direct,
/// canonical, non-fragmented 1/2/4/8-byte scalar read (`StructuralScalarFieldRead`
/// or `PrimitiveScalarRead`) with no runtime indices and no pointer indirections.
pub(crate) fn direct_fragment_scalar_read_geometry(
    source: &NativeFunction<'_>,
    row: legalized_operations::native_geometry::NativeRow<'_>,
) -> Option<(PlaceId, u32, u32)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let expected_place = match &*row.kind() {
        Kind::StructuralScalarFieldRead {
            source: argument,
            case: None,
            ..
        } if argument.path.is_empty() => argument.place,
        Kind::PrimitiveScalarRead {
            source: place,
            indices,
            ..
        } if indices.is_empty() => *place,
        _ => return None,
    };
    let definition = row.result?;
    let (place, byte_offset, pointer_slots) =
        crate::instruction_selection::selection::primitive_local_input::read_geometry(source, row)?;
    if place != expected_place || !pointer_slots.is_empty() {
        return None;
    }
    if crate::instruction_selection::selection::primitive_local_input::read_storage_fragments(
        source,
        row.structural()?,
    )
    .is_some()
    {
        return None;
    }
    let codec = crate::instruction_selection::selection::primitive_local_input::read_storage_codec(
        source, row,
    )?;
    let canonical =
        runtime_abi::ScalarStorageCodec::from_scalar(definition.scalar_type.as_checking())?;
    if codec != canonical || !matches!(codec.byte_size(), 1 | 2 | 4 | 8) {
        return None;
    }
    let shape =
        calling_conventions::terminal_layout::register_storage_shape(definition.scalar_type)?;
    if shape.byte_size != u32::from(codec.byte_size()) {
        return None;
    }
    Some((place, byte_offset, shape.byte_size))
}

pub(super) fn fragment_compatible_call_argument(
    target: &target_vocabulary::TargetStructuralArgument,
) -> bool {
    if target.shape.byte_size == 0 || target.shape.byte_size > 16 {
        return false;
    }
    if crate::instruction_selection::selection::aggregate_result_input::indirect_argument(
        &target.destination,
    )
    .is_some()
    {
        return true;
    }
    target
        .destination
        .locations
        .iter()
        .all(|location| match location {
            calling_conventions::ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            }
            | calling_conventions::ValueLocation::Stack {
                value_byte_offset,
                byte_size,
                ..
            } => {
                *byte_size > 0
                    && value_byte_offset
                        .checked_add(*byte_size)
                        .is_some_and(|end| {
                            end <= target.shape.byte_size && *value_byte_offset / 8 == (end - 1) / 8
                        })
            }
            _ => false,
        })
}

pub(super) fn return_placement_fragment_compatible(
    placement: Option<&calling_conventions::ValuePlacement>,
) -> bool {
    let Some(placement) = placement else {
        return false;
    };
    if !crate::instruction_selection::selection::aggregate_result_input::direct_fragments(placement)
        || crate::instruction_selection::selection::aggregate_result_input::indirect_result(
            placement,
        )
        .is_some()
    {
        return false;
    }
    let total = placement.shape.byte_size;
    if total == 0 || total > 16 {
        return false;
    }
    placement.locations.iter().all(|location| match location {
        calling_conventions::ValueLocation::Register {
            value_byte_offset,
            byte_size,
            ..
        } => {
            (*value_byte_offset == 0 && *byte_size == total.min(8))
                || (*value_byte_offset == 8 && total > 8 && *byte_size == total - 8)
        }
        calling_conventions::ValueLocation::Stack { .. }
        | calling_conventions::ValueLocation::Indirect { .. } => false,
    })
}

// :PlaceMentionParity
pub(super) fn instruction_mentions_place(
    row: legalized_operations::native_geometry::NativeRow<'_>,
    target: PlaceId,
) -> bool {
    let mut mentioned = false;
    for_each_instruction_place(row, |place| {
        if place == target {
            mentioned = true;
        }
    });
    mentioned
}

/// Conservative check for whether `row` can write to pre-existing memory or invoke
/// a callee that may mutate pre-existing memory. Exhaustive over `Kind` so newly
/// added instructions must be explicitly classified.
pub(super) fn instruction_may_mutate_existing_memory(
    row: legalized_operations::native_geometry::NativeRow<'_>,
) -> bool {
    match &*row.kind() {
        // Pure scalar operations and read-only queries never write memory.
        Kind::ProgramImageAddress { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReadSegmentSelector { .. }
        | Kind::ReadTaskRegister { .. }
        | Kind::SelectMachine { .. }
        | Kind::FloatResultPolicy { .. }
        | Kind::IeeeFloatCompare { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::IeeeFloatClassify { .. }
        | Kind::BoundarySettlement(_)
        | Kind::Constant(_)
        | Kind::BooleanNot { .. }
        | Kind::IntegerWiden { .. }
        | Kind::ScalarRepresentationView { .. }
        | Kind::IntegerExactCast { .. }
        | Kind::SaturatingBinary { .. }
        | Kind::TrappingBinary { .. }
        | Kind::TrappingConvert { .. }
        | Kind::WrappingRemainder { .. }
        | Kind::WrappingDivide { .. }
        | Kind::WrappingAdd { .. }
        | Kind::WrappingSubtract { .. }
        | Kind::WrappingMultiply { .. }
        | Kind::WrappingShiftLeft { .. }
        | Kind::WrappingShiftRight { .. }
        | Kind::ExactShiftLeft { .. }
        | Kind::ExactShiftRight { .. }
        | Kind::ExactBinary { .. }
        | Kind::BitwiseAnd { .. }
        | Kind::BitwiseOr { .. }
        | Kind::BitwiseXor { .. }
        | Kind::BitwiseNot { .. }
        | Kind::BitOp { .. }
        | Kind::Compare { .. }
        | Kind::StructuralScalarFieldRead { .. }
        | Kind::PrimitiveScalarRead { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StructuralByteSequenceFieldRead { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::ByteSequenceRead { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ByteSequenceEqual { .. }
        | Kind::ByteSequencePredicate { .. }
        | Kind::ElementViewRead { .. }
        | Kind::ElementViewLength { .. }
        // Fresh structural initializations only write their own newly established place.
        | Kind::StructuralLeafCopy { .. }
        | Kind::EstablishRecord { .. }
        | Kind::EstablishCase { .. }
        | Kind::EstablishStructuralArray { .. }
        | Kind::EstablishScalarArray { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::EstablishPrimitiveLocal { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::EstablishByteSequenceConcatenation { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::EstablishNativeCodeLayout { .. }
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatTernary { .. } => false,
        // Calls, stores, descriptor mutations, atomics, and host/machine effects may
        // mutate existing memory.
        Kind::Call(_)
        | Kind::NormalizedForeignCall(_)
        | Kind::StoreStructuralField { .. }
        | Kind::StructuralScalarFieldStore { .. }
        | Kind::WriteOnlyPrimitiveStore { .. }
        | Kind::PrimitiveLocalStore { .. }
        | Kind::ByteSequenceStore { .. }
        | Kind::StructuralByteSequenceFieldStore { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::StructuralByteSequenceFieldByteStore { .. }
        | Kind::ByteSequenceWrite { .. }
        | Kind::ElementViewWrite { .. }
        | Kind::EstablishReference { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::ElementViewFixedArray { .. }
        | Kind::UpgradeMutability { .. }
        | Kind::ByteSequenceSubslice { .. }
        | Kind::ElementViewSubslice { .. }
        | Kind::SplitActivationClaim { .. }
        | Kind::CoreResidentStore { .. }
        | Kind::CoreResidentLoad { .. }
        | Kind::CoreResidentProject { .. }
        | Kind::EstablishElementView { .. }
        | Kind::BorrowAt { .. }
        | Kind::EstablishActivationClaim { .. }
        | Kind::HostedWriteByteI32 { .. }
        | Kind::AlphaConsoleReadByte { .. }
        | Kind::AlphaConsoleWriteByte { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::ReleaseReference { .. }
        | Kind::ObserveStorageLocation { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::InstallStaticInterrupt { .. }
        | Kind::StaticInterrupt { .. }
        | Kind::AccessLifecycle { .. }
        | Kind::ActivateTaskRegister { .. }
        | Kind::ReloadSegmentDescriptors { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicAccess { .. }
        | Kind::AtomicFence { .. }
        | Kind::RegisterAccess { .. }
        | Kind::PortWrite { .. } => true,
    }
}
