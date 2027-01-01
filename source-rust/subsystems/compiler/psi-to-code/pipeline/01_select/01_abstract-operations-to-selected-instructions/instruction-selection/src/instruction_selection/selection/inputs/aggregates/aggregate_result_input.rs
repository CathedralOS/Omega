// Resolves aggregate parameter homes, call-result and return placements,
// structural-case fields, and block-parameter transport geometry during
// instruction selection.

use crate::instruction_selection::selection::place_declaration::{
    arrivals, declares_block_parameter,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    PointerSlot, descriptor_source_geometry_at, leaf_copy_projection, owned_storage_shape,
    primitive_array_shape, stored_value_shape,
};

use legalized_operations::LegalizedScalarInstructionKind;
use semantic_vocabulary::PlaceId;
use terminal_psi::{StructuralAccess, StructuralTypeShape, structural_case_position};

/// Entry has validated unique places and dense parameter positions. Uses name
/// places, which can be sparse, so index only the eligible parameters here.
pub(crate) fn parameter_homes(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    signature: &legalized_operations::LegalizedStructuralContract,
) -> Vec<bool> {
    use legalized_operations::{LegalizedScalarTerminator, LegalizedStructuralCaseSource};
    let mut eligible: Vec<_> = signature
        .parameters
        .iter()
        .enumerate()
        .filter(|(_, parameter)| {
            parameter.target.shape != parameter.target.placement.shape
                || parameter.semantic.access == StructuralAccess::Owned
                    && source
                        .geometry()
                        .declaration(parameter.semantic.structural_type)
                        .is_ok_and(|declaration| {
                            matches!(
                                declaration.shape,
                                StructuralTypeShape::Reference { .. }
                                    | StructuralTypeShape::Record { .. }
                                    | terminal_psi::sum_or_mixed_shape_pattern!()
                                    | StructuralTypeShape::FixedArray { .. }
                                    | StructuralTypeShape::ByteSequence(
                                        terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                                    )
                                    | StructuralTypeShape::ElementView { access: None, .. }
                            )
                        })
        })
        .map(|(position, parameter)| (parameter.semantic.place, position))
        .collect();
    let required = vec![false; signature.parameters.len()];
    if eligible.is_empty() {
        return required;
    }
    if !eligible.is_sorted_by_key(|&(place, _)| place) {
        eligible.sort_unstable_by_key(|&(place, _)| place);
    }
    struct HomeTracker<'a> {
        eligible: &'a [(PlaceId, usize)], // Sorted by `PlaceId` for binary search; maps place -> dense parameter index.
        required: Vec<bool>,              // Indexed by dense parameter position.
        remaining_unmarked: usize, // Early-exit counter so we stop scanning blocks once every eligible parameter needs a home.
    }
    impl HomeTracker<'_> {
        #[inline]
        fn record(
            &mut self,
            place: PlaceId,
            transport: Option<&target_vocabulary::TargetStructuralArgument>,
        ) {
            if let Ok(index) = self
                .eligible
                .binary_search_by_key(&place, |&(candidate, _)| candidate)
            {
                let slot = &mut self.required[self.eligible[index].1];
                if *slot
                    || transport.is_some_and(|argument| !argument_transport_requires_home(argument))
                {
                    return;
                }
                *slot = true;
                self.remaining_unmarked -= 1;
            }
        }
    }
    let remaining_unmarked = eligible.len();
    let mut tracker = HomeTracker {
        eligible: &eligible,
        required,
        remaining_unmarked,
    };
    for block in &source.blocks {
        if tracker.remaining_unmarked == 0 {
            return tracker.required;
        }
        match &block.terminator {
            LegalizedScalarTerminator::StructuralCase {
                source: LegalizedStructuralCaseSource::Parameter { declaration },
                ..
            } => tracker.record(declaration.place, None),
            LegalizedScalarTerminator::PrivilegeExit {
                restored_registers: Some(regs),
                ..
            } => tracker.record(regs.source, None),
            LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
                call_arguments_requiring_home(call, &mut |place, transport| {
                    tracker.record(place, transport);
                });
            }
            LegalizedScalarTerminator::Return(returned)
            | LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
                if let legalized_operations::LegalizedScalarReturnValue::StructuralParameter {
                    place,
                } = &returned.value
                    && let Ok(index) =
                        eligible.binary_search_by_key(place, |&(eligible_place, _)| eligible_place)
                {
                    let parameter = &signature.parameters[eligible[index].1];
                    let return_class = source
                        .call_plan
                        .result
                        .as_ref()
                        .map(|placement| placement.shape.class);
                    let needs_indirect_home = source
                        .call_plan
                        .result
                        .as_ref()
                        .is_some_and(|placement| indirect_result(placement).is_some())
                        && !owned_parameter_has_incoming_memory(parameter);
                    if return_class != Some(parameter.target.placement.shape.class)
                        || needs_indirect_home
                    {
                        tracker.record(*place, None);
                    }
                }
            }
            LegalizedScalarTerminator::EliminateEmpty { .. }
            | LegalizedScalarTerminator::ExternalCompletion { .. }
            | LegalizedScalarTerminator::Crash { .. }
            | LegalizedScalarTerminator::PrivilegeExit { .. }
            | LegalizedScalarTerminator::StructuralCase { .. }
            | LegalizedScalarTerminator::Jump { .. }
            | LegalizedScalarTerminator::Conditional { .. } => {}
        }
        for place in super::super::established_view_input::transferred_places(&block.terminator) {
            tracker.record(place, None);
        }
        for (_, call) in block.terminator.cleanup_calls() {
            for argument in call.arguments.iter() {
                if let legalized_operations::LegalizedScalarArgument::Structural {
                    semantic,
                    target,
                    ..
                } = argument
                {
                    tracker.record(semantic.place, Some(target));
                }
            }
        }
        if tracker.remaining_unmarked == 0 {
            return tracker.required;
        }
        let is_direct_slice = |place: PlaceId| -> bool {
            eligible
                .binary_search_by_key(&place, |entry| entry.0)
                .is_ok_and(|index| {
                    let parameter = &signature.parameters[eligible[index].1];
                    parameter.target.shape != parameter.target.placement.shape
                })
        };
        for row in block.instructions.iter() {
            if tracker.remaining_unmarked == 0 {
                return tracker.required;
            }
            let mut mark = |place| tracker.record(place, None);
            let is_direct_whole_byte_operand =
                |operand: &terminal_psi::control_flow::ByteSequenceOperand| {
                    matches!(
                        operand,
                        terminal_psi::control_flow::ByteSequenceOperand::Whole { source, .. }
                            if source.path.is_empty() && is_direct_slice(source.place)
                    )
                };
            if let Some(call) = row.call_ref() {
                call_arguments_requiring_home(call, &mut |place, transport| {
                    tracker.record(place, transport);
                });
                continue;
            }
            if let Some(call) = row.foreign_call() {
                for argument in call.structural_arguments.iter() {
                    tracker.record(argument.place, Some(argument));
                }
                continue;
            }
            let Some(kind) = row.structural() else {
                continue;
            };
            match kind {
                LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                    source: arg, ..
                } => {
                    if !scalar_read_avoids_parameter_home(
                        source, signature, &eligible, row, arg.place,
                    ) {
                        mark(arg.place);
                    }
                }
                LegalizedScalarInstructionKind::ElementViewLength { source, .. }
                | LegalizedScalarInstructionKind::ElementViewRead { source, .. }
                | LegalizedScalarInstructionKind::ElementViewWrite {
                    destination: source,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewSubslice { source, .. }
                | LegalizedScalarInstructionKind::EstablishElementView { source, .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceLength { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceRead { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceWrite {
                    destination: source,
                    ..
                }
                | LegalizedScalarInstructionKind::ByteSequenceSubslice { source, .. }
                    if source.path.is_empty() && is_direct_slice(source.place) =>
                {
                    // Direct descriptors already provide both words in registers.
                }
                LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                    source,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
                    source, ..
                }
                | LegalizedScalarInstructionKind::ElementViewLength { source, .. }
                | LegalizedScalarInstructionKind::ElementViewRead { source, .. }
                | LegalizedScalarInstructionKind::ElementViewWrite {
                    destination: source,
                    ..
                }
                | LegalizedScalarInstructionKind::ByteSequenceLength { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceRead { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceWrite {
                    destination: source,
                    ..
                }
                | LegalizedScalarInstructionKind::ByteSequenceSubslice { source, .. }
                | LegalizedScalarInstructionKind::ElementViewSubslice { source, .. } => {
                    mark(source.place)
                }
                LegalizedScalarInstructionKind::StructuralCaseMembership {
                    source,
                    path,
                    tag_byte_offset,
                    ..
                } if !path.is_empty() || *tag_byte_offset != 0 => mark(*source),
                LegalizedScalarInstructionKind::ActivateTaskRegister {
                    gdt,
                    task_state,
                    scratch,
                    ..
                } => {
                    for argument in [gdt, task_state, scratch] {
                        mark(argument.place);
                    }
                }
                LegalizedScalarInstructionKind::ReloadSegmentDescriptors {
                    gdt, scratch, ..
                } => {
                    mark(gdt.place);
                    mark(scratch.place);
                }
                LegalizedScalarInstructionKind::ObserveStorageLocation { source, .. }
                | LegalizedScalarInstructionKind::GlobalDescriptorTable { source, .. }
                | LegalizedScalarInstructionKind::FxState { source, .. } => mark(*source),
                LegalizedScalarInstructionKind::PrimitiveScalarRead {
                    source: source_place,
                    ..
                } => {
                    if !scalar_read_avoids_parameter_home(
                        source,
                        signature,
                        &eligible,
                        row,
                        *source_place,
                    ) {
                        mark(*source_place);
                    }
                }
                LegalizedScalarInstructionKind::StructuralLeafCopy {
                    source: source_place,
                    ..
                } => {
                    let has_incoming_memory = eligible
                        .binary_search_by_key(source_place, |&(place, _)| place)
                        .ok()
                        .is_some_and(|index| {
                            owned_parameter_has_incoming_memory(
                                &signature.parameters[eligible[index].1],
                            )
                        });
                    if !has_incoming_memory {
                        mark(*source_place);
                    }
                }
                LegalizedScalarInstructionKind::PackedIntegerUnary { source, .. }
                | LegalizedScalarInstructionKind::PackedFloatUnary { source, .. } => {
                    mark(source.place)
                }
                LegalizedScalarInstructionKind::PackedIntegerBinary { left, right, .. }
                | LegalizedScalarInstructionKind::PackedFloatBinary { left, right, .. } => {
                    mark(left.place);
                    mark(right.place);
                }
                LegalizedScalarInstructionKind::PackedIntegerTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                }
                | LegalizedScalarInstructionKind::PackedFloatTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                } => {
                    mark(first_operand.place);
                    mark(second_operand.place);
                    mark(third_operand.place);
                }
                LegalizedScalarInstructionKind::EstablishStructuralArray { elements, .. } => {
                    for argument in elements.iter() {
                        if !argument.path.is_empty() {
                            mark(argument.place);
                        }
                    }
                }
                LegalizedScalarInstructionKind::EstablishRecord { fields, .. }
                | LegalizedScalarInstructionKind::EstablishCase { fields, .. } => {
                    for field in fields.iter() {
                        if let terminal_psi::RecordFieldValue::Structural(argument) = &field.value
                            && !argument.path.is_empty()
                        {
                            mark(argument.place);
                        }
                    }
                }
                LegalizedScalarInstructionKind::EstablishReference { source, .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { source, .. }
                | LegalizedScalarInstructionKind::EstablishAccessReference { source, .. }
                | LegalizedScalarInstructionKind::EstablishElementView { source, .. }
                | LegalizedScalarInstructionKind::CoreResidentStore {
                    value: target_vocabulary::CoreResidentValueSource::Structural { source, .. },
                    ..
                }
                | LegalizedScalarInstructionKind::CoreResidentProject {
                    address_source:
                        target_vocabulary::CoreResidentAddressSource::PinnedField { source, .. }
                        | target_vocabulary::CoreResidentAddressSource::PlaceAddress { source, .. },
                    ..
                } => mark(source.place),
                LegalizedScalarInstructionKind::AtomicAccess { location, .. } => {
                    mark(location.place)
                }
                LegalizedScalarInstructionKind::AccessorScalarAccess {
                    location, transfer, ..
                } => {
                    mark(location.place);
                    if let target_vocabulary::storage::AccessorTransfer::Structural {
                        replacement: Some((argument, _)),
                        ..
                    } = transfer
                    {
                        mark(argument.place);
                    }
                }
                LegalizedScalarInstructionKind::StaticInterrupt { token, .. } => mark(token.place),
                LegalizedScalarInstructionKind::InstallStaticInterrupt { arguments, .. } => {
                    for argument in arguments.iter() {
                        mark(argument.place);
                    }
                }
                LegalizedScalarInstructionKind::ByteSequenceStore {
                    destination,
                    source,
                    ..
                } => {
                    mark(*destination);
                    mark(*source);
                }
                LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                } => {
                    mark(destination.place);
                    mark(*source);
                }
                LegalizedScalarInstructionKind::StructuralByteViewFieldStore {
                    destination,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                    destination,
                    ..
                } => {
                    mark(destination.place);
                }
                LegalizedScalarInstructionKind::ElementViewFixedArray { source, .. }
                | LegalizedScalarInstructionKind::SplitActivationClaim { source, .. } => {
                    mark(source.place);
                }
                LegalizedScalarInstructionKind::MergeActivationClaim { lower, upper, .. } => {
                    mark(lower.place);
                    mark(upper.place);
                }
                LegalizedScalarInstructionKind::AccessLifecycle { operands, .. } => {
                    use operation_operands::access_lifecycles::AccessLifecycleOperands;
                    match operands {
                        AccessLifecycleOperands::View { storage, profile } => {
                            mark(storage.place);
                            mark(profile.place);
                        }
                    }
                }
                LegalizedScalarInstructionKind::StoreStructuralField { destination, .. } => {
                    mark(destination.place())
                }
                LegalizedScalarInstructionKind::StructuralScalarFieldStore {
                    destination, ..
                }
                | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { destination, .. } => {
                    mark(destination.place())
                }
                LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                    left,
                    right,
                    ..
                } => {
                    if !is_direct_whole_byte_operand(left) {
                        mark(left.source());
                    }
                    if !is_direct_whole_byte_operand(right) {
                        mark(right.source());
                    }
                }
                LegalizedScalarInstructionKind::ByteSequenceEqual { left, right } => {
                    if !is_direct_whole_byte_operand(left) {
                        mark(left.source());
                    }
                    if !is_direct_whole_byte_operand(right) {
                        mark(right.source());
                    }
                }
                LegalizedScalarInstructionKind::ByteSequencePredicate { operand, .. } => {
                    if !is_direct_whole_byte_operand(operand) {
                        mark(operand.source());
                    }
                }
                LegalizedScalarInstructionKind::Call(call) => {
                    call_arguments_requiring_home(call, &mut |place, transport| {
                        tracker.record(place, transport);
                    });
                }
                LegalizedScalarInstructionKind::NormalizedForeignCall(call) => {
                    for argument in call.structural_arguments.iter() {
                        tracker.record(argument.place, Some(argument));
                    }
                }
                LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                | LegalizedScalarInstructionKind::MachineAddress { .. }
                | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                | LegalizedScalarInstructionKind::RegisterAccess { .. }
                | LegalizedScalarInstructionKind::PortWrite { .. }
                | LegalizedScalarInstructionKind::AtomicFence { .. }
                | LegalizedScalarInstructionKind::SelectMachine { .. }
                | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                | LegalizedScalarInstructionKind::BorrowAt { .. }
                | LegalizedScalarInstructionKind::ReleaseReference { .. }
                | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                | LegalizedScalarInstructionKind::Constant(_)
                | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                | LegalizedScalarInstructionKind::BoundarySettlement(_)
                | LegalizedScalarInstructionKind::BooleanNot { .. }
                | LegalizedScalarInstructionKind::IntegerWiden { .. }
                | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                | LegalizedScalarInstructionKind::ScalarSelect { .. }
                | LegalizedScalarInstructionKind::ScalarClassify { .. }
                | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
                | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingConvert { .. }
                | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                | LegalizedScalarInstructionKind::WrappingDivide { .. }
                | LegalizedScalarInstructionKind::WrappingAdd { .. }
                | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactBinary { .. }
                | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                | LegalizedScalarInstructionKind::BitwiseOr { .. }
                | LegalizedScalarInstructionKind::BitwiseXor { .. }
                | LegalizedScalarInstructionKind::BitwiseNot { .. }
                | LegalizedScalarInstructionKind::BitOp { .. }
                | LegalizedScalarInstructionKind::Compare { .. }
                | LegalizedScalarInstructionKind::CoreResidentStore {
                    value:
                        target_vocabulary::CoreResidentValueSource::Scalar { .. }
                        | target_vocabulary::CoreResidentValueSource::ZeroBytes { .. }
                        | target_vocabulary::CoreResidentValueSource::CopyBytes { .. },
                    ..
                }
                | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                | LegalizedScalarInstructionKind::CoreResidentProject {
                    address_source:
                        target_vocabulary::CoreResidentAddressSource::ScalarAddress(_)
                        | target_vocabulary::CoreResidentAddressSource::Slice { .. },
                    ..
                } => {}
            }
        }
    }
    tracker.required
}

fn scalar_read_avoids_parameter_home(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    signature: &legalized_operations::LegalizedStructuralContract,
    eligible: &[(PlaceId, usize)],
    row: legalized_operations::native_geometry::NativeRow<'_>,
    place: PlaceId,
) -> bool {
    eligible
        .binary_search_by_key(&place, |&(candidate, _)| candidate)
        .ok()
        .is_some_and(|index| {
            let parameter = &signature.parameters[eligible[index].1];
            owned_parameter_has_incoming_memory(parameter)
                || (parameter.target.placement.shape.class
                    != calling_conventions::ValueClass::Vector128
                    && direct_fragments(&parameter.target.placement)
                    && crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::place_aliasing::direct_fragment_scalar_read_geometry(
                        source, row,
                    )
                    .is_some_and(|(read_place, byte_offset, byte_size)| {
                        read_place == place
                            && parameter.target.placement.locations.iter().any(|loc| {
                                matches!(
                                    loc,
                                    calling_conventions::ValueLocation::Register {
                                        value_byte_offset,
                                        byte_size: frag_size,
                                        ..
                                    } if *value_byte_offset <= byte_offset
                                        && byte_offset
                                            .checked_add(byte_size)
                                            .is_some_and(|end| {
                                                end <= value_byte_offset.saturating_add(*frag_size)
                                            })
                                )
                            })
                    }))
        })
}

fn owned_parameter_has_incoming_memory(
    parameter: &legalized_operations::LegalizedCallUnitParameter,
) -> bool {
    crate::instruction_selection::structural_inputs::structural_unit_input::owned_indirect_pointer(
        &parameter.semantic,
        &parameter.target.placement,
    )
    .is_some()
        || (inline_argument_fragments(&parameter.target.placement)
            && matches!(
                parameter.target.placement.locations.first(),
                Some(calling_conventions::ValueLocation::Stack { .. })
            ))
}

fn call_arguments_requiring_home(
    call: &legalized_operations::LegalizedScalarCall,
    record: &mut impl FnMut(PlaceId, Option<&target_vocabulary::TargetStructuralArgument>),
) {
    for argument in call.arguments.iter() {
        if let legalized_operations::LegalizedScalarArgument::Structural {
            semantic, target, ..
        } = argument
        {
            if semantic.access != StructuralAccess::Owned {
                let forward_slice = semantic.path.is_empty()
                    && target.shape != target.destination.shape
                    && matches!(&target.source, target_vocabulary::TargetStructuralArgumentSource::Placement(source)
                        if source.shape == target.destination.shape);
                if !forward_slice {
                    record(semantic.place, None);
                }
            } else if let target_vocabulary::TargetStructuralArgumentSource::Placement(source) =
                &target.source
                && (source.shape.class == calling_conventions::ValueClass::Vector128
                    || target.destination.shape.class == calling_conventions::ValueClass::Vector128)
            {
                record(semantic.place, Some(target));
            }
        }
    }
}

pub(crate) fn owned_parameter_uses_local_home(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    required: &[bool],
) -> Option<bool> {
    let position = declaration.position as usize;
    let parameter = source.structural.as_ref()?.parameters.get(position)?;
    if &parameter.semantic != declaration || declaration.access != StructuralAccess::Owned {
        return None;
    }
    Some(parameter.target.shape.byte_size != 0 && *required.get(position)?)
}

fn argument_transport_requires_home(
    argument: &target_vocabulary::TargetStructuralArgument,
) -> bool {
    if argument.access != StructuralAccess::Owned {
        return true;
    }
    let target_vocabulary::TargetStructuralArgumentSource::Placement(source) = &argument.source
    else {
        return false;
    };
    if !source.locations.iter().all(|location| {
        matches!(
            location,
            calling_conventions::ValueLocation::Register { .. }
        )
    }) {
        return false;
    }
    if (source.shape.class == calling_conventions::ValueClass::Vector128)
        != (argument.destination.shape.class == calling_conventions::ValueClass::Vector128)
    {
        return true;
    }
    let can_forward =
        |offset: u32, size: u32| {
            let Some(offset) = argument.source_byte_offset.checked_add(offset) else {
                return false;
            };
            source.locations.iter().any(|location| matches!(
            location,
            calling_conventions::ValueLocation::Register { value_byte_offset, byte_size, .. }
                if *value_byte_offset == offset && *byte_size >= size
        ))
        };
    if indirect_argument(&argument.destination).is_some() {
        return (0..argument.shape.byte_size)
            .step_by(8)
            .any(|offset| !can_forward(offset, (argument.shape.byte_size - offset).min(8)));
    }
    argument
        .destination
        .locations
        .iter()
        .any(|location| match location {
            calling_conventions::ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            }
            | calling_conventions::ValueLocation::Stack {
                value_byte_offset,
                byte_size,
                ..
            } => !can_forward(*value_byte_offset, *byte_size),
            calling_conventions::ValueLocation::Indirect { .. } => true,
        })
}

pub(crate) fn call_completion<'a>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    instruction: &'a EmissionRow<'a>,
) -> Option<(
    &'a terminal_psi::StructuralOperationResult,
    &'a calling_conventions::ValuePlacement,
)> {
    if let Some(call) = instruction.call_ref() {
        return call_result(source, call);
    }
    let call = instruction.foreign_call()?;
    let home = call.result.structural_home()?;
    let (producer, result) = home.operation_result()?;
    if producer != instruction.operation
        || operation_result(source, result.place) != Some((producer, result))
    {
        return None;
    }
    Some((
        result,
        call.binding.boundary_entry_plan.call.result.as_ref()?,
    ))
}

pub(crate) fn call_result<'a>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: &'a legalized_operations::LegalizedScalarCall,
) -> Option<(
    &'a terminal_psi::StructuralOperationResult,
    &'a calling_conventions::ValuePlacement,
)> {
    let result = call.structural_result.as_ref()?;
    let declaration = source.geometry().declaration(result.structural_type).ok()?;
    let shape = match &declaration.shape {
        terminal_psi::StructuralTypeShape::Record { .. }
        | terminal_psi::StructuralTypeShape::FixedArray { .. } => {
            primitive_array_shape(result.structural_type, source.geometry()).or_else(|| {
                crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                    result.structural_type,
                    source.geometry(),
                )
            })?
        }
        terminal_psi::StructuralTypeShape::Reference { .. }
        | terminal_psi::StructuralTypeShape::Sum { .. }
        | terminal_psi::StructuralTypeShape::Mixed { .. }
        | terminal_psi::StructuralTypeShape::TargetSum { .. } => {
            crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                result.structural_type,
                source.geometry(),
            )?
        }
        terminal_psi::StructuralTypeShape::ByteSequence(
            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. },
        )
        | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. } => {
            owned_storage_shape(result.structural_type, source.geometry())?
        }
        _ if source
            .geometry()
            .declaration(result.structural_type)
            .is_ok_and(|descriptor| descriptor.shape.is_view_descriptor())
            && matches!(
                result.multiplicity,
                terminal_psi::nonlinear_multiplicity_pair_pattern!()
            ) =>
        {
            crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                result.structural_type,
                source.geometry(),
            )?
        }
        terminal_psi::StructuralTypeShape::Opaque
        | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
        | terminal_psi::StructuralTypeShape::ByteSequence(_)
        | terminal_psi::StructuralTypeShape::ElementView { .. }
        | terminal_psi::StructuralTypeShape::AtomicCell(_)
        | terminal_psi::StructuralTypeShape::TypeParameter => return None,
    };
    let shape = source.geometry().internal_owned_value_shape(
        result.structural_type,
        call.call_plan.policy,
        shape,
    );
    let placement = call.result_placement.as_ref()?;
    if call.call_plan.result.as_ref() != Some(placement)
        || placement.shape != shape
        || !(direct_fragments(placement) || indirect_result(placement).is_some())
    {
        return None;
    }
    Some((result, placement))
}

#[cfg(test)]
#[test]
fn a_private_call_returns_a_worker_only_with_its_declared_home() {
    use calling_conventions::terminal_layout::StorageLayoutInputs;
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::native_geometry::{NativeFunction, NativeGeometry};
    use legalized_operations::{LegalizedScalarCall, LegalizedStructuralContract};
    use target_lowering::test_support::{
        HOST, block_id, machine, place, structural_result, sum_type, ty,
    };
    use target_vocabulary::{AbstractCallTarget, NativeCallOrigin};
    use terminal_psi::{StructuralMultiplicity, StructuralTypeShape, TerminalIdentityTableBuilder};

    let mut names = TerminalIdentityTableBuilder::default();
    let mut owner = sum_type(1, names.intern("Ready"), &mut names, &[]);
    owner.shape = StructuralTypeShape::BorrowingOpaque {
        lifetime_count: std::num::NonZeroU32::MIN,
    };
    owner.multiplicity = StructuralMultiplicity::Linear;
    owner.owns_linear_claim = true;
    let types = [owner];
    let homes = [runtime_abi::ExecutionOwnerHome::for_target(ty(1), HOST()).unwrap()];
    let shape = ValueShape::integer(8, 8);
    let plan = evaluate_call_plan(
        CallingPolicy::native_for_target(HOST()),
        &CallSignature {
            parameters: vec![],
            result: Some(shape),
        },
    )
    .unwrap();
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: machine(),
        attachment: None,
        provenance: Default::default(),
        call_plan: plan.clone(),
        parameters: vec![],
        entry_block: block_id(1),
        blocks: vec![],
        structural: Some(LegalizedStructuralContract {
            result: None,
            structural_types: types.to_vec().into(),
            parameters: std::sync::Arc::from([]),
            structural_places: std::sync::Arc::from([]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        }),
    };
    let mut result = structural_result(place(1), ty(1));
    result.multiplicity = StructuralMultiplicity::Linear;
    let mut call = LegalizedScalarCall {
        suspension_crossing: None,
        arguments: std::sync::Arc::from([]),
        source: NativeCallOrigin::Authored,
        target: AbstractCallTarget::Machine(machine()),
        result_placement: plan.result.clone(),
        call_plan: plan,
        structural_result: Some(result),
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: std::sync::Arc::from([]),
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
    };
    let accepts = |homes: &[runtime_abi::ExecutionOwnerHome], call: &LegalizedScalarCall| {
        let geometry = NativeGeometry::with_storage_inputs(
            &types,
            StorageLayoutInputs {
                execution_owners: homes,
                ..Default::default()
            },
            HOST(),
        )
        .unwrap();
        call_result(
            &NativeFunction::new(
                &crate::test_support::fixture_slab(function.clone()),
                &geometry,
            ),
            call,
        )
        .is_some()
    };
    assert!(accepts(&homes, &call));
    assert!(!accepts(&[], &call));
    call.result_placement.as_mut().unwrap().shape = ValueShape::integer(4, 4);
    assert!(!accepts(&homes, &call));
}

pub(crate) fn returned_descriptor<'a>(
    source: &'a crate::instruction_selection::native_geometry::NativeFunction<'a>,
    value: &legalized_operations::LegalizedScalarReturnValue,
) -> Option<(
    semantic_vocabulary::PlaceId,
    &'a calling_conventions::ValuePlacement,
    Option<selected_instructions::LocalStorageSlotId>,
)> {
    let legalized_operations::LegalizedScalarReturnValue::SharedDescriptor { place } = value else {
        return None;
    };
    let signature = source.structural.as_ref()?;
    let declared = signature.result.as_ref()?;
    let identity =
        crate::instruction_selection::selection::established_view_input::view_type(source, *place)
            .or_else(|| {
                crate::instruction_selection::selection::established_view_input::element_view_type(
                    source, *place,
                )
            })?;
    let placement = source.call_plan.result.as_ref()?;
    if identity != declared.structural_type
        || !matches!(
            declared.multiplicity,
            terminal_psi::nonlinear_multiplicity_pair_pattern!()
        )
        || !terminal_semantics::view_descriptor_projected_qualifications(
            source.declarations(),
            declared.structural_type,
            &declared.projected_qualifications,
        )
        || !source
            .geometry()
            .declaration(identity)
            .is_ok_and(|descriptor| descriptor.shape.is_view_descriptor())
        || placement.shape != calling_conventions::ValueShape::integer(16, 8)
        || !(direct_fragments(placement) || indirect_result(placement).is_some())
    {
        return None;
    }
    if signature
        .parameters
        .iter()
        .any(|parameter| parameter.semantic.place == *place)
    {
        return Some((*place, placement, None));
    }
    for block in &source.blocks {
        if block.structural_parameter(*place).is_some() {
            return Some((
                *place,
                placement,
                Some(
                    selected_instructions::LocalStorageSlotId::StructuralBlockParameter {
                        block: block.id,
                        place: *place,
                    },
                ),
            ));
        }
        for row in block.instructions.iter() {
            if row
                .structural_result()
                .is_some_and(|result| result.place == *place)
                || row.structural().is_some_and(|kind| {
                    matches!(
                        kind,
                        LegalizedScalarInstructionKind::EstablishByteSequenceLiteral {
                            destination, ..
                        } if destination.id == *place
                    )
                })
            {
                return Some((
                    *place,
                    placement,
                    Some(selected_instructions::LocalStorageSlotId::Structural {
                        operation: row.operation,
                        place: *place,
                    }),
                ));
            }
        }
    }
    None
}

pub(crate) fn returned_parameter<'a>(
    source: &'a crate::instruction_selection::native_geometry::NativeFunction<'a>,
    value: &legalized_operations::LegalizedScalarReturnValue,
) -> Option<(
    &'a legalized_operations::LegalizedCallUnitParameter,
    &'a calling_conventions::ValuePlacement,
)> {
    let legalized_operations::LegalizedScalarReturnValue::StructuralParameter { place } = value
    else {
        return None;
    };
    let signature = source.structural.as_ref()?;
    let declared = signature.result.as_ref()?;
    let parameter = signature
        .parameters
        .iter()
        .find(|parameter| parameter.semantic.place == *place)?;
    let semantic = &parameter.semantic;
    let structural_type = source
        .geometry()
        .declaration(semantic.structural_type)
        .ok()?;
    if semantic.access != terminal_psi::StructuralAccess::Owned
        || !terminal_semantics::normal_completion::structural_return_carrier_matches(
            declared,
            structural_type,
            semantic.multiplicity,
        )
    {
        return None;
    }
    let placement = source.call_plan.result.as_ref()?;
    let shape = crate::instruction_selection::structural_inputs::parameter_shape(
        semantic,
        source.geometry(),
    )?;
    let shape = source.geometry().internal_owned_value_shape(
        semantic.structural_type,
        source.call_plan.policy,
        shape,
    );
    if parameter.target.shape != shape
        || parameter.target.placement.shape != shape
        || placement.shape != shape
        || !(direct_fragments(placement) || indirect_result(placement).is_some())
        || !(inline_argument_fragments(&parameter.target.placement)
            || crate::instruction_selection::structural_inputs::structural_unit_input::owned_indirect_pointer(
                semantic,
                &parameter.target.placement,
            )
            .is_some())
    {
        return None;
    }
    Some((parameter, placement))
}

pub(crate) fn inline_argument_fragments(placement: &calling_conventions::ValuePlacement) -> bool {
    if !placement.shape.alignment.is_power_of_two() {
        return false;
    }
    if direct_fragments(placement) {
        return true;
    }
    if !(placement.shape.class.is_integer()
        || placement.shape.class == calling_conventions::ValueClass::Vector128)
        || placement.shape.byte_size == 0
    {
        return false;
    }
    let Some(calling_conventions::ValueLocation::Stack {
        stack_byte_offset: base,
        ..
    }) = placement.locations.first()
    else {
        return false;
    };
    let mut offset = 0u32;
    for location in &placement.locations {
        let calling_conventions::ValueLocation::Stack {
            stack_byte_offset,
            value_byte_offset,
            byte_size,
            alignment,
        } = location
        else {
            return false;
        };
        if *value_byte_offset != offset
            || *byte_size == 0
            || !alignment.is_power_of_two()
            || !stack_byte_offset.is_multiple_of(u32::from(*alignment))
            || base.checked_add(offset) != Some(*stack_byte_offset)
        {
            return false;
        }
        let Some(next) = offset.checked_add(*byte_size) else {
            return false;
        };
        offset = next;
    }
    offset == placement.shape.byte_size
}

pub(crate) fn owned_argument_placement(placement: &calling_conventions::ValuePlacement) -> bool {
    if indirect_argument(placement).is_some()
        || crate::instruction_selection::selection::scalar_call_abi::empty_aggregate_placement(
            placement,
        )
    {
        return true;
    }
    if !placement.shape.alignment.is_power_of_two()
        || matches!(
            placement.shape.class,
            calling_conventions::ValueClass::BorrowedReference
                | calling_conventions::ValueClass::BorrowedScalarReference
        )
        || placement.shape.byte_size == 0
    {
        return false;
    }
    // Zero-allocation fast path when locations are already in contiguous offset order.
    let mut in_order = true;
    let mut fast_end = 0_u32;
    for location in &placement.locations {
        let (offset, byte_size) = match location {
            calling_conventions::ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            } if (1..=8).contains(byte_size)
                || (placement.shape.class == calling_conventions::ValueClass::Vector128
                    && *value_byte_offset == 0
                    && *byte_size == 16) =>
            {
                (*value_byte_offset, *byte_size)
            }
            calling_conventions::ValueLocation::Stack {
                value_byte_offset,
                byte_size,
                stack_byte_offset,
                alignment,
            } if alignment.is_power_of_two()
                && stack_byte_offset.is_multiple_of(u32::from(*alignment))
                && stack_byte_offset.checked_add(*byte_size).is_some() =>
            {
                (*value_byte_offset, *byte_size)
            }
            calling_conventions::ValueLocation::Register { .. }
            | calling_conventions::ValueLocation::Stack { .. }
            | calling_conventions::ValueLocation::Indirect { .. } => return false,
        };
        if byte_size == 0 {
            return false;
        }
        if in_order {
            if offset == fast_end {
                let Some(next) = fast_end.checked_add(byte_size) else {
                    return false;
                };
                fast_end = next;
            } else {
                in_order = false;
            }
        }
    }
    if in_order {
        return fast_end == placement.shape.byte_size;
    }
    let mut ranges = Vec::with_capacity(placement.locations.len());
    for location in &placement.locations {
        let (offset, byte_size) = match location {
            calling_conventions::ValueLocation::Register {
                value_byte_offset,
                byte_size,
                ..
            }
            | calling_conventions::ValueLocation::Stack {
                value_byte_offset,
                byte_size,
                ..
            } => (*value_byte_offset, *byte_size),
            _ => return false,
        };
        ranges.push((offset, byte_size));
    }
    ranges.sort_unstable_by_key(|(offset, _)| *offset);
    let mut end = 0_u32;
    for (offset, byte_size) in ranges {
        if offset != end {
            return false;
        }
        let Some(next) = end.checked_add(byte_size) else {
            return false;
        };
        end = next;
    }
    end == placement.shape.byte_size
}

pub(crate) fn indirect_argument(
    placement: &calling_conventions::ValuePlacement,
) -> Option<(calling_conventions::IndirectPointerLocation, u32)> {
    let [
        calling_conventions::ValueLocation::Indirect {
            pointer,
            copy_stack_byte_offset: Some(copy_offset),
            byte_size,
            alignment,
        },
    ] = placement.locations.as_slice()
    else {
        return None;
    };
    if matches!(
        placement.shape.class,
        calling_conventions::ValueClass::BorrowedReference
            | calling_conventions::ValueClass::BorrowedScalarReference
    ) || *byte_size == 0
        || *byte_size != placement.shape.byte_size
        || *alignment != placement.shape.alignment
        || !alignment.is_power_of_two()
        || !copy_offset.is_multiple_of(u32::from((*alignment).clamp(8, 16)))
    {
        return None;
    }
    copy_offset
        .checked_add(*byte_size)?
        .checked_add(u32::from(alignment.saturating_sub(16)))?;
    Some((*pointer, *copy_offset))
}

pub(crate) fn direct_fragments(placement: &calling_conventions::ValuePlacement) -> bool {
    if crate::instruction_selection::selection::scalar_call_abi::empty_aggregate_placement(
        placement,
    ) {
        return true;
    }
    if placement.shape.class == calling_conventions::ValueClass::Vector128 {
        return placement.shape.byte_size == 16
            && matches!(
                placement.locations.as_slice(),
                [calling_conventions::ValueLocation::Register {
                    value_byte_offset: 0,
                    byte_size: 16,
                    ..
                }]
            );
    }
    if !placement.shape.class.is_integer() || !(1..=2).contains(&placement.locations.len()) {
        return false;
    }
    let mut offset = 0;
    for location in &placement.locations {
        let calling_conventions::ValueLocation::Register {
            value_byte_offset,
            byte_size,
            ..
        } = location
        else {
            return false;
        };
        if *value_byte_offset != offset || !(1..=8).contains(byte_size) {
            return false;
        }
        let Some(next) = offset.checked_add(*byte_size) else {
            return false;
        };
        offset = next;
    }
    offset == placement.shape.byte_size
}

pub(crate) fn returned<'a>(
    source: &'a crate::instruction_selection::native_geometry::NativeFunction<'a>,
    value: &legalized_operations::LegalizedScalarReturnValue,
) -> Option<(
    selected_instructions::LocalStorageSlotId,
    &'a calling_conventions::ValuePlacement,
)> {
    let legalized_operations::LegalizedScalarReturnValue::Structural { source: owner } = value
    else {
        return None;
    };
    let declared = source.structural.as_ref()?.result.as_ref()?;
    let (slot, shape, structural_type, multiplicity) = match owner {
        legalized_operations::LegalizedStructuralCaseSource::OperationResult {
            operation,
            result: returned,
        } => {
            let (producer, result) = home(source, returned.place)?;
            if producer != *operation {
                return None;
            }
            let shape =
                crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                    result.structural_type,
                    source.geometry(),
                )?;
            if result != returned {
                return None;
            }
            (
                selected_instructions::LocalStorageSlotId::Structural {
                    operation: *operation,
                    place: result.place,
                },
                shape,
                result.structural_type,
                result.multiplicity,
            )
        }
        legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
            block,
            declaration,
        } => {
            let parameter = source
                .block(*block)?
                .structural_parameter(declaration.place)?;
            if parameter != declaration {
                return None;
            }
            (
                selected_instructions::LocalStorageSlotId::StructuralBlockParameter {
                    block: *block,
                    place: declaration.place,
                },
                block_parameter_shape(source, parameter)?,
                parameter.structural_type,
                parameter.multiplicity,
            )
        }
        legalized_operations::LegalizedStructuralCaseSource::Parameter { .. }
        | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter { .. } => {
            return None;
        }
    };
    let structural_type_id = structural_type;
    let structural_type = source.geometry().declaration(structural_type_id).ok()?;
    if !terminal_semantics::normal_completion::structural_return_carrier_matches(
        declared,
        structural_type,
        multiplicity,
    ) {
        return None;
    }
    let placement = source.call_plan.result.as_ref()?;
    let shape = source.geometry().internal_owned_value_shape(
        structural_type_id,
        source.call_plan.policy,
        shape,
    );
    if placement.shape != shape
        || !(direct_fragments(placement) || indirect_result(placement).is_some())
    {
        return None;
    }
    Some((slot, placement))
}

pub(crate) fn fields(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
) -> Option<(
    usize,
    Vec<(
        u32,
        calling_conventions::ValueShape,
        Option<semantic_vocabulary::ScalarType>,
    )>,
)> {
    let LegalizedScalarInstructionKind::EstablishCase {
        result,
        result_case,
        fields,
        layout,
    } = row.payload()
    else {
        return None;
    };
    if row.result.is_some()
        || operation_result(source, result.place) != Some((row.operation, result))
    {
        return None;
    }
    let signature = source.structural.as_ref()?;
    let mut declarations = signature
        .structural_types
        .iter()
        .filter(|declaration| declaration.id == result.structural_type);
    let declaration = declarations.next()?;
    if declarations.next().is_some() {
        return None;
    }
    let (common, cases) = declaration.shape.sum_members()?;
    let ordinal = structural_case_position(cases, *result_case)?;
    if cases.iter().filter(|case| case.id == *result_case).count() != 1 {
        return None;
    }
    let common_count = common
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .count();
    let payload_count = cases[ordinal]
        .fields
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .count();
    if fields.len() != common_count + payload_count {
        return None;
    }
    fields
        .iter()
        .zip(
            common
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .chain(
                    cases[ordinal]
                        .fields
                        .iter()
                        .filter(|field| !field.relevance.is_erased()),
                ),
        )
        .zip(
            layout
                .common_fields
                .iter()
                .chain(&layout.cases[ordinal].fields),
        )
        .map(|((field, declaration), placed)| {
            let shape = crate::instruction_selection::selection::record_input::field_shape(
                source,
                result,
                field,
                declaration,
                &declaration.field_type,
            )?;
            (shape == placed.shape).then_some((
                placed.byte_offset,
                shape,
                declaration.field_type.scalar_type(),
            ))
        })
        .collect::<Option<Vec<_>>>()
        .map(|fields| (ordinal, fields))
}

pub(crate) fn block_parameter_shape(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    parameter: &terminal_psi::StructuralParameterDeclaration,
) -> Option<calling_conventions::ValueShape> {
    let signature = source.structural.as_ref()?;
    if matches!(
        parameter.access,
        terminal_psi::reading_borrow_pair_pattern!()
    ) {
        // A control edge copies the complete descriptor, rather than
        // retaining an address the next iteration may overwrite.
        if !structural_storage_queries::address_joins::is_descriptor_join_in(
            parameter,
            &signature.structural_types,
        ) {
            return None;
        }
        return source
            .geometry()
            .formal_storage_shape(parameter.structural_type, parameter.access)
            .ok();
    }
    if parameter.access != terminal_psi::StructuralAccess::Owned {
        return None;
    }
    stored_value_shape(parameter.structural_type, source.geometry())
}

pub(crate) struct BlockParameterProjection {
    pub(crate) transport: selected_instructions::SelectedStructuralTransport,
    pub(crate) pointer_slots: Vec<PointerSlot>, // Intermediate reference hops to dereference before the final transport.
    pub(crate) indices: Vec<legalized_operations::LegalizedRuntimeIndexOperand>, // Runtime element indices along the projection path.
    pub(crate) base_byte_offset: Option<selected_instructions::VirtualRegisterId>, // Dynamic byte offset from a view home, if any.
}

pub(crate) fn block_parameter_transport(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    target: semantic_vocabulary::BlockId,
    parameter: &terminal_psi::StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    pointers: &[(PlaceId, selected_instructions::VirtualRegisterId)],
    local_slots: &[selected_instructions::SelectedLocalStorageSlot],
    element_views: &[crate::instruction_selection::selection::element_view_homes::ElementViewHomes],
    byte_views: &[crate::instruction_selection::selection::byte_view_homes::ByteViewHomes],
) -> Option<BlockParameterProjection> {
    use selected_instructions::{LocalStorageSlotId, SelectedStructuralTransport};
    use terminal_semantics::BorrowedReferentPresentation;
    if argument.access != parameter.access
        || !(if argument.access == StructuralAccess::Owned {
            structural_storage_queries::address_joins::is_static_projection(&argument.path)
        } else {
            structural_storage_queries::address_joins::is_address_projection(&argument.path)
        })
    {
        return None;
    }
    let mut pointer_slots = Vec::new();
    let mut presentation = BorrowedReferentPresentation::Unchanged;
    let source_byte_offset = if argument.access == StructuralAccess::Owned {
        if !indices.is_empty() {
            return None;
        }
        let declarations = source.geometry();
        let root = crate::instruction_selection::selection::address_join_input::root_type(
            source,
            argument.place,
            argument.access,
            &argument.path,
        )?;
        let (selected, offset) = leaf_copy_projection(
            root,
            &argument.path,
            parameter.structural_type,
            declarations,
        )?;
        if selected != parameter.structural_type
            && terminal_semantics::borrowed_referent_presentation(
                source.declarations(),
                selected,
                parameter.structural_type,
            ) != Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
        {
            return None;
        }
        let root_shape = stored_value_shape(root, declarations)?;
        let selected_shape = block_parameter_shape(source, parameter)?;
        if offset.checked_add(selected_shape.byte_size)? > root_shape.byte_size
            || offset % u32::from(selected_shape.alignment) != 0
        {
            return None;
        }
        offset
    } else {
        let declarations = source.geometry();
        let root = crate::instruction_selection::selection::established_view_input::view_type(
            source,
            argument.place,
        )
        .or_else(|| {
            crate::instruction_selection::selection::established_view_input::element_view_type(
                source,
                argument.place,
            )
        })
        .or_else(|| {
            crate::instruction_selection::selection::reference_input::root_type(
                source,
                argument.place,
            )
        })?;
        let supplied = crate::instruction_selection::selection::reference_input::source_access(
            source,
            argument.place,
        )?;
        if supplied.structural_type != root
            || !terminal_semantics::descriptor_source_projection_accessible(
                source.declarations(),
                root,
                supplied.multiplicity,
                supplied.access,
                &argument.path,
                argument.access,
            )
        {
            return None;
        }
        let formal = crate::instruction_selection::selection::arrival_parameter_input::parameter(
            source,
            argument.place,
        );
        let geometry = descriptor_source_geometry_at(root, formal, &argument.path, declarations)?;
        if !geometry.readable
            || !crate::instruction_selection::structural_inputs::runtime_indices_match(
                indices,
                &geometry.elements,
            )
            || geometry
                .pointer_slots
                .iter()
                .any(|slot| slot.scalar_descriptor)
        {
            return None;
        }
        presentation = terminal_semantics::borrowed_referent_presentation(
            source.declarations(),
            geometry.selected,
            parameter.structural_type,
        )?;
        let selected = declarations.declaration(geometry.selected).ok()?;
        let formal_access = formal
            .filter(|_| argument.path.is_empty())
            .map(|row| row.access);
        if presentation == BorrowedReferentPresentation::Unchanged
            && !calling_conventions::terminal_layout::is_native_view_descriptor_at(
                &selected.shape,
                formal_access,
            )
        {
            return None;
        }
        pointer_slots = geometry.pointer_slots;
        geometry.byte_offset
    };
    let shape = block_parameter_shape(source, parameter)?;
    if shape.byte_size == 0 {
        return Some(BlockParameterProjection {
            transport: SelectedStructuralTransport::Unused,
            pointer_slots,
            indices: indices.to_vec(),
            base_byte_offset: None,
        });
    }
    let destination = LocalStorageSlotId::StructuralBlockParameter {
        block: target,
        place: parameter.place,
    };
    let storage_offset = pointer_slots
        .first()
        .map_or(source_byte_offset, |slot| slot.byte_offset);
    let storage_bytes = if pointer_slots.is_empty() {
        match presentation {
            BorrowedReferentPresentation::Unchanged => shape.byte_size,
            BorrowedReferentPresentation::AddressOfBacking { byte_count } => {
                u32::try_from(byte_count).ok()?
            }
        }
    } else {
        8
    };
    let (base, base_byte_offset) =
        crate::instruction_selection::selection::address_join_input::projection_base(
            argument.place,
            storage_offset,
            storage_bytes,
            &mut pointer_slots,
            pointers,
            local_slots,
            element_views,
            byte_views,
        )?;
    let transport = match presentation {
        BorrowedReferentPresentation::Unchanged => {
            let selected_instructions::SelectedAddressBase::Register(pointer) = base else {
                return None;
            };
            SelectedStructuralTransport::WholeValue {
                argument: pointer,
                source_byte_offset,
                destination,
                byte_size: shape.byte_size,
                alignment: shape.alignment,
            }
        }
        BorrowedReferentPresentation::AddressOfBacking { byte_count } => {
            let byte_count = u32::try_from(byte_count).ok()?;
            SelectedStructuralTransport::Address {
                base,
                byte_offset: source_byte_offset,
                byte_count,
                destination,
            }
        }
    };
    Some(BlockParameterProjection {
        transport,
        pointer_slots,
        indices: indices.to_vec(),
        base_byte_offset,
    })
}

/// The retained placement supplies the hidden result register. The target
/// audit separately checks that the full plan agrees with the callee's ABI.
pub(crate) fn indirect_result(
    placement: &calling_conventions::ValuePlacement,
) -> Option<calling_conventions::MachineRegister> {
    use calling_conventions::{IndirectPointerLocation, ValueLocation};
    if !placement.shape.class.is_integer()
        || placement.shape.byte_size == 0
        || !placement.shape.alignment.is_power_of_two()
    {
        return None;
    }
    let [
        ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(register),
            copy_stack_byte_offset: None,
            byte_size,
            alignment,
        },
    ] = placement.locations.as_slice()
    else {
        return None;
    };
    (*byte_size == placement.shape.byte_size && *alignment == placement.shape.alignment)
        .then_some(*register)
}

pub(crate) fn operation_result<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: semantic_vocabulary::PlaceId,
) -> Option<(
    semantic_vocabulary::OperationId,
    &'input terminal_psi::StructuralOperationResult,
)> {
    let mut selected = source.structural_result_instructions(place);
    let row = selected.next()?;
    let result = row.structural_result()?;
    let operation = row.operation;
    let signature = source.structural.as_ref()?;
    let declaration = if let Some((places_unique, _)) =
        crate::instruction_selection::selection::place_declaration::active_place_uniqueness(source)
        && places_unique
    {
        signature.structural_place(place)?
    } else {
        let mut declarations = signature
            .structural_places
            .iter()
            .filter(|declaration| declaration.id == place);
        let declaration = declarations.next()?;
        if declarations.next().is_some() {
            return None;
        }
        declaration
    };
    if selected.next().is_some()
        || declaration.kind
            != (semantic_vocabulary::StructuralPlaceKind::OperationResult {
                producer: operation,
                structural_type: result.structural_type,
            })
    {
        return None;
    }
    Some((operation, result))
}

#[cfg(test)]
#[test]
fn structural_producer_lookup_preserves_duplicates_across_blocks() {
    use calling_conventions::terminal_layout::StorageLayoutInputs;
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::native_geometry::{NativeFunction, NativeGeometry};
    use legalized_operations::{
        LegalizedScalarInstruction, LegalizedScalarInstructionKind, LegalizedScalarReturn,
        LegalizedScalarReturnValue, LegalizedScalarTerminator,
    };
    use operation_evidence::provenance::EffectLink;
    use target_lowering::test_support::{
        HOST, block_id, edge, machine, op, place, structural_result, ty,
    };

    let block = |id, place_id| crate::test_support::fixtures::BlockFixture {
        id: block_id(id),
        parameters: vec![],
        structural_parameters: Default::default(),
        instructions: vec![LegalizedScalarInstruction {
            operation: op(id),
            result: None,
            kind: LegalizedScalarInstructionKind::EstablishZeroedStructural {
                result: structural_result(place(place_id), ty(1)),
                shape: ValueShape::integer(1, 1),
            },
            work: vec![].into(),
            effect: EffectLink {
                input: 0,
                output: 1,
            },
            ownership: vec![].into(),
        }],
        terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: edge(id),
            value: LegalizedScalarReturnValue::Unit,
            work: vec![].into(),
            effect: EffectLink {
                input: 1,
                output: 2,
            },
            ownership: vec![].into(),
        }),
    };
    let function = crate::test_support::fixtures::FunctionFixture {
        machine: machine(),
        attachment: None,
        provenance: Default::default(),
        call_plan: evaluate_call_plan(
            CallingPolicy::native_for_target(HOST()),
            &CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap(),
        parameters: vec![],
        structural: None,
        entry_block: block_id(1),
        blocks: vec![block(1, 100), block(2, 2), block(3, 100)],
    };
    let geometry =
        NativeGeometry::with_storage_inputs(&[], StorageLayoutInputs::default(), HOST()).unwrap();
    let fixture = crate::test_support::fixture_slab(function.clone());
    let source = NativeFunction::new(&fixture, &geometry);
    let producers = |id| {
        let mut operations: Vec<_> = source
            .structural_result_instructions(place(id))
            .map(|row| row.operation)
            .collect();
        operations.sort_unstable();
        operations
    };
    assert_eq!(producers(100), [op(1), op(3)]);
    assert_eq!(producers(2), [op(2)]);
    assert!(producers(99).is_empty());
}

pub(crate) fn home<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: semantic_vocabulary::PlaceId,
) -> Option<(
    semantic_vocabulary::OperationId,
    &'input terminal_psi::StructuralOperationResult,
)> {
    let (operation, result) = operation_result(source, place)?;
    source.structural.as_ref()?;
    crate::instruction_selection::structural_inputs::shape(
        result.structural_type,
        source.geometry(),
    )?;
    Some((operation, result))
}

pub(crate) fn block_home<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
) -> Option<(
    semantic_vocabulary::BlockId,
    &'input terminal_psi::StructuralParameterDeclaration,
)> {
    let mut matching = arrivals(source, place);
    let (block, parameter) = matching.next()?;
    let signature = source.structural.as_ref()?;
    if matching.next().is_some()
        || parameter.access != StructuralAccess::Owned
        || !declares_block_parameter(signature, place, block, parameter.position)
    {
        return None;
    }
    block_parameter_shape(source, parameter)?;
    Some((block, parameter))
}

pub(crate) fn owned_store_destination(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    producer: semantic_vocabulary::OperationId,
    expected: &terminal_psi::StructuralOperationResult,
) -> bool {
    operation_result(source, expected.place) == Some((producer, expected))
}
