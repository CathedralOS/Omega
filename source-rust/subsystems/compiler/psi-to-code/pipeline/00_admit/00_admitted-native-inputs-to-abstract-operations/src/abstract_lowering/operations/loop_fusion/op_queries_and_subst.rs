// Abstract-operation purity/memory classification, scalar def/use queries,
// and value/place substitution helpers for loop fusion.

use super::*;

pub(in crate::abstract_lowering::operations) fn is_pure_header_op(
    operation: &AbstractOperation,
) -> bool {
    matches!(
        operation,
        AbstractOperation::IntegerConstant { .. }
            | AbstractOperation::WideIntegerConstant { .. }
            | AbstractOperation::BooleanConstant { .. }
            | AbstractOperation::IeeeFloatConstant { .. }
            | AbstractOperation::ByteSequenceLength { .. }
            | AbstractOperation::ElementViewLength { .. }
            | AbstractOperation::IntegerEqual { .. }
            | AbstractOperation::IntegerLessThan { .. }
            | AbstractOperation::IntegerLessOrEqual { .. }
            | AbstractOperation::BooleanNot { .. }
            | AbstractOperation::BooleanEqual { .. }
            | AbstractOperation::IntegerWiden { .. }
            | AbstractOperation::IntegerBitwiseNot { .. }
            | AbstractOperation::IntegerBitOp { .. }
            | AbstractOperation::IntegerBitwiseAnd { .. }
            | AbstractOperation::IntegerBitwiseOr { .. }
            | AbstractOperation::IntegerBitwiseXor { .. }
            | AbstractOperation::IntegerShift { .. }
            | AbstractOperation::IntegerArithmetic { .. }
    )
}

pub(super) fn is_allowed_body_op(operation: &AbstractOperation) -> bool {
    is_pure_header_op(operation)
        || matches!(
            operation,
            AbstractOperation::ByteSequenceRead { source, .. } if source.path.is_empty()
        )
        || matches!(
            operation,
            AbstractOperation::ByteSequenceWrite { destination, .. } if destination.path.is_empty()
        )
        || matches!(
            operation,
            AbstractOperation::ElementViewRead { source, path, .. }
                if source.path.is_empty() && path.is_empty()
        )
        || matches!(
            operation,
            AbstractOperation::ElementViewWrite {
                destination,
                path,
                ..
            } if destination.path.is_empty() && path.is_empty()
        )
        || matches!(
            operation,
            AbstractOperation::PrimitiveScalarRead { path, .. }
                if matches!(path.as_slice(), [StructuralPathSegment::RuntimeIndex { .. }])
        )
        || matches!(
            operation,
            AbstractOperation::WriteOnlyPrimitiveStore {
                destination: StructuralScalarStoreDestination::Parameter(_),
                path,
                range_obligation: None,
                ..
            } if matches!(path.as_slice(), [StructuralPathSegment::RuntimeIndex { .. }])
        )
}

pub(super) fn classify_memory_access(
    operation: &AbstractOperation,
    iv_header: ValueId,
    iv_body: ValueId,
    resolve_root: &impl Fn(PlaceId) -> PlaceId,
) -> Option<Option<MemoryAccess>> {
    let idx_kind = |index: ValueId| {
        if index == iv_body || index == iv_header {
            IndexKind::Iv
        } else {
            IndexKind::Other
        }
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only allowlisted indexed memory AbstractOperation variants are memory accesses; non-memory allowlisted ops return Some(None)"
    )]
    match operation {
        AbstractOperation::ByteSequenceRead { source, index, .. } => {
            if !source.path.is_empty() {
                return None;
            }
            Some(Some(MemoryAccess {
                root_place: resolve_root(source.place),
                index: idx_kind(*index),
                kind: AccessKind::Read,
            }))
        }
        AbstractOperation::ByteSequenceWrite {
            destination, index, ..
        } => {
            if !destination.path.is_empty() {
                return None;
            }
            Some(Some(MemoryAccess {
                root_place: resolve_root(destination.place),
                index: idx_kind(*index),
                kind: AccessKind::Write,
            }))
        }
        AbstractOperation::ElementViewRead {
            source,
            index,
            path,
            ..
        } => {
            if !source.path.is_empty() || !path.is_empty() {
                return None;
            }
            Some(Some(MemoryAccess {
                root_place: resolve_root(source.place),
                index: idx_kind(*index),
                kind: AccessKind::Read,
            }))
        }
        AbstractOperation::ElementViewWrite {
            destination,
            index,
            path,
            ..
        } => {
            if !destination.path.is_empty() || !path.is_empty() {
                return None;
            }
            Some(Some(MemoryAccess {
                root_place: resolve_root(destination.place),
                index: idx_kind(*index),
                kind: AccessKind::Write,
            }))
        }
        AbstractOperation::PrimitiveScalarRead { source, path, .. } => {
            let [StructuralPathSegment::RuntimeIndex { index, .. }] = path.as_slice() else {
                return None;
            };
            Some(Some(MemoryAccess {
                root_place: resolve_root(*source),
                index: idx_kind(*index),
                kind: AccessKind::Read,
            }))
        }
        AbstractOperation::WriteOnlyPrimitiveStore {
            destination, path, ..
        } => {
            let StructuralScalarStoreDestination::Parameter(param) = destination else {
                return None;
            };
            let [StructuralPathSegment::RuntimeIndex { index, .. }] = path.as_slice() else {
                return None;
            };
            Some(Some(MemoryAccess {
                root_place: resolve_root(param.place),
                index: idx_kind(*index),
                kind: AccessKind::Write,
            }))
        }
        _ => Some(None),
    }
}

pub(super) fn written_scalar_value(
    operation: &AbstractOperation,
    scalar_types: &FlatMap<ValueId, ScalarType>,
) -> Option<(ValueId, Option<ScalarType>)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only the three allowlisted scalar-store AbstractOperation variants produce a forwarded write value"
    )]
    match operation {
        AbstractOperation::ByteSequenceWrite { value, .. }
        | AbstractOperation::ElementViewWrite { value, .. } => {
            Some((*value, scalar_types.get(value).copied()))
        }
        AbstractOperation::WriteOnlyPrimitiveStore { value, .. } => {
            Some((value.value, Some(value.scalar_type)))
        }
        _ => None,
    }
}

pub(super) fn read_scalar_result(operation: &AbstractOperation) -> Option<(ValueId, ScalarType)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only the three allowlisted scalar-read AbstractOperation variants participate in SSA read forwarding"
    )]
    match operation {
        AbstractOperation::ByteSequenceRead { result, .. }
        | AbstractOperation::ElementViewRead { result, .. }
        | AbstractOperation::PrimitiveScalarRead { result, .. } => {
            Some((result.value, result.scalar_type))
        }
        _ => None,
    }
}

pub(super) fn defined_scalar_value(operation: &AbstractOperation) -> Option<ValueId> {
    defined_scalar_value_and_type(operation).map(|(value, _)| value)
}

pub(super) fn defined_scalar_value_and_type(
    operation: &AbstractOperation,
) -> Option<(ValueId, ScalarType)> {
    match operation {
        AbstractOperation::IntegerConstant {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::WideIntegerConstant {
            result,
            scalar_type,
            ..
        } => Some((*result, *scalar_type)),
        AbstractOperation::BooleanConstant {
            result,
            result_type,
            ..
        }
        | AbstractOperation::BooleanNot {
            result,
            result_type,
            ..
        }
        | AbstractOperation::BooleanEqual {
            result,
            result_type,
            ..
        }
        | AbstractOperation::IntegerEqual {
            result,
            result_type,
            ..
        }
        | AbstractOperation::IntegerLessThan {
            result,
            result_type,
            ..
        }
        | AbstractOperation::IntegerLessOrEqual {
            result,
            result_type,
            ..
        }
        | AbstractOperation::IeeeFloatCompare {
            result,
            result_type,
            ..
        } => Some((*result, *result_type)),
        AbstractOperation::IeeeFloatConstant { result, value, .. } => {
            Some((*result, ScalarType::IeeeFloat(value.format())))
        }
        AbstractOperation::FloatResultPolicy { result, format, .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { result, format, .. } => {
            Some((*result, ScalarType::IeeeFloat(*format)))
        }
        AbstractOperation::IntegerBitwiseNot {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerBitOp {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerBitwiseAnd {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerBitwiseOr {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerBitwiseXor {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerArithmetic {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::TrappingInteger {
            result,
            scalar_type,
            ..
        } => Some((*result, ScalarType::Integer(*scalar_type))),
        AbstractOperation::IntegerShift {
            result, value_type, ..
        } => Some((*result, ScalarType::Integer(*value_type))),
        AbstractOperation::ScalarSelect { result, .. }
        | AbstractOperation::ScalarClassify { result, .. }
        | AbstractOperation::ScalarDeclassify { result, .. } => {
            Some((result.value, result.scalar_type))
        }
        AbstractOperation::IntegerWiden {
            result,
            target_type,
            ..
        }
        | AbstractOperation::IntegerExactCast {
            result,
            target_type,
            ..
        } => Some((*result, ScalarType::Integer(*target_type))),
        AbstractOperation::ScalarRepresentationView {
            result,
            target_type,
            ..
        } => Some((*result, *target_type)),
        AbstractOperation::ActivateTaskRegister { result, .. }
        | AbstractOperation::ReloadSegmentDescriptors { result, .. }
        | AbstractOperation::ReadSegmentSelector { result, .. }
        | AbstractOperation::ReadTaskRegister { result, .. }
        | AbstractOperation::ByteSequenceRead { result, .. }
        | AbstractOperation::ByteSequenceLength { result, .. }
        | AbstractOperation::ElementViewRead { result, .. }
        | AbstractOperation::ElementViewLength { result, .. }
        | AbstractOperation::PrimitiveScalarRead { result, .. }
        | AbstractOperation::StructuralScalarFieldRead { result, .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { result, .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { result, .. }
        | AbstractOperation::ByteSequencePredicate { result, .. }
        | AbstractOperation::ByteSequenceEqual { result, .. }
        | AbstractOperation::ObserveStorageLocation { result, .. }
        | AbstractOperation::StructuralCaseMembership { result, .. }
        | AbstractOperation::MachineAddress { result, .. }
        | AbstractOperation::SelectMachine { result, .. } => {
            Some((result.value, result.scalar_type))
        }
        AbstractOperation::RegisterAccess { result, .. } => {
            result.map(|scalar| (scalar.value, scalar.scalar_type))
        }
        AbstractOperation::CallStructural { result, .. } => match result {
            AbstractStructuralCallResult::Scalar(scalar) => {
                Some((scalar.value, scalar.scalar_type))
            }
            AbstractStructuralCallResult::Unit
            | AbstractStructuralCallResult::Structural { .. } => None,
        },
        AbstractOperation::BoundaryCall { result, .. } => match result {
            AbstractBoundaryResult::Scalar(scalar) => Some((scalar.value, scalar.scalar_type)),
            AbstractBoundaryResult::Unit | AbstractBoundaryResult::Structural(_) => None,
        },
        AbstractOperation::AtomicEvent { event, .. } => match event {
            AbstractAtomicEvent::Load { result, .. }
            | AbstractAtomicEvent::ReadModifyWrite { prior: result, .. }
            | AbstractAtomicEvent::Swap { prior: result, .. }
            | AbstractAtomicEvent::CompareExchange {
                observed: result, ..
            } => Some((result.value, result.scalar_type)),
            AbstractAtomicEvent::Store { .. }
            | AbstractAtomicEvent::CompareExchangeOnce { .. }
            | AbstractAtomicEvent::Fence { .. } => None,
        },
        AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::EstablishScalarArray { .. }
        | AbstractOperation::EstablishStructuralArray { .. }
        | AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::ByteSequenceSubslice { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::ElementViewSubslice { .. }
        | AbstractOperation::ElementViewFixedArray { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::EstablishCase { .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::EstablishRecord { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::Return { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => None,
    }
}

pub(super) fn visit_used_scalar_values(
    operation: &AbstractOperation,
    mut visit: impl FnMut(ValueId),
) {
    operation.for_each_runtime_index(|index, _| visit(index));
    match operation {
        AbstractOperation::BooleanNot { operand, .. }
        | AbstractOperation::IntegerBitwiseNot { operand, .. }
        | AbstractOperation::IntegerBitOp { operand, .. }
        | AbstractOperation::IntegerWiden { operand, .. }
        | AbstractOperation::IntegerExactCast { operand, .. }
        | AbstractOperation::ScalarRepresentationView { operand, .. } => visit(*operand),
        AbstractOperation::ScalarClassify { value, .. }
        | AbstractOperation::ScalarDeclassify { value, .. } => visit(*value),
        AbstractOperation::ScalarSelect {
            condition,
            when_true,
            when_false,
            ..
        } => {
            visit(*condition);
            visit(*when_true);
            visit(*when_false);
        }
        AbstractOperation::BooleanEqual { left, right, .. }
        | AbstractOperation::IntegerEqual { left, right, .. }
        | AbstractOperation::IntegerLessThan { left, right, .. }
        | AbstractOperation::IntegerLessOrEqual { left, right, .. }
        | AbstractOperation::IntegerBitwiseAnd { left, right, .. }
        | AbstractOperation::IntegerBitwiseOr { left, right, .. }
        | AbstractOperation::IntegerBitwiseXor { left, right, .. }
        | AbstractOperation::IntegerArithmetic { left, right, .. }
        | AbstractOperation::IeeeFloatCompare { left, right, .. } => {
            visit(*left);
            visit(*right);
        }
        AbstractOperation::IntegerShift { value, count, .. } => {
            visit(*value);
            visit(*count);
        }
        AbstractOperation::TrappingInteger {
            operation: trapping,
            ..
        } => trapping.operands().for_each(visit),
        AbstractOperation::FloatResultPolicy { policy, .. } => policy.operands().for_each(visit),
        AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
            left,
            right,
            addend,
            ..
        } => {
            visit(*left);
            visit(*right);
            visit(*addend);
        }
        AbstractOperation::EstablishActivationClaim { committed, .. } => visit(*committed),
        AbstractOperation::SplitActivationClaim { committed_at, .. } => visit(*committed_at),
        AbstractOperation::ActivateTaskRegister { selector, .. }
        | AbstractOperation::ReloadSegmentDescriptors { selector, .. } => visit(*selector),
        AbstractOperation::EstablishScalarArray { elements, .. } => {
            for &element in elements {
                visit(element);
            }
        }
        AbstractOperation::ByteSequenceRead { index, length, .. }
        | AbstractOperation::ElementViewRead { index, length, .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { index, length, .. } => {
            visit(*index);
            visit(*length);
        }
        AbstractOperation::ByteSequencePredicate { operand, .. } => visit(operand.length()),
        AbstractOperation::ByteSequenceEqual { left, right, .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { left, right, .. } => {
            visit(left.length());
            visit(right.length());
        }
        AbstractOperation::ByteSequenceWrite {
            index,
            value,
            length,
            ..
        }
        | AbstractOperation::ElementViewWrite {
            index,
            value,
            length,
            ..
        }
        | AbstractOperation::StructuralByteSequenceFieldByteStore {
            index,
            value,
            length,
            ..
        } => {
            visit(*index);
            visit(*value);
            visit(*length);
        }
        AbstractOperation::WriteOnlyPrimitiveStore { value, .. }
        | AbstractOperation::PrimitiveLocalStore { value, .. }
        | AbstractOperation::EstablishPrimitiveLocal { value, .. }
        | AbstractOperation::StructuralScalarFieldStore { value, .. } => {
            visit(value.value);
        }
        AbstractOperation::ByteSequenceSubslice {
            start, end, length, ..
        }
        | AbstractOperation::ElementViewSubslice {
            start, end, length, ..
        } => {
            visit(*start);
            visit(*end);
            visit(*length);
        }
        AbstractOperation::ByteSequenceStore { length, .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { length, .. }
        | AbstractOperation::ElementViewFixedArray { length, .. } => visit(*length),
        AbstractOperation::EstablishCase { fields, .. }
        | AbstractOperation::EstablishRecord { fields, .. } => {
            for field in fields {
                match &field.value {
                    RecordFieldValue::PendingScalar { value }
                    | RecordFieldValue::Scalar { value, .. } => visit(*value),
                    RecordFieldValue::Uninitialized | RecordFieldValue::Structural(_) => {}
                }
            }
        }
        AbstractOperation::AtomicEvent { event, .. } => match event {
            AbstractAtomicEvent::Store { value, .. } | AbstractAtomicEvent::Swap { value, .. } => {
                visit(*value);
            }
            AbstractAtomicEvent::ReadModifyWrite { operand, .. } => visit(*operand),
            AbstractAtomicEvent::CompareExchange {
                expected,
                replacement,
                ..
            }
            | AbstractAtomicEvent::CompareExchangeOnce {
                expected,
                replacement,
                ..
            } => {
                visit(*expected);
                visit(*replacement);
            }
            AbstractAtomicEvent::Load { .. } | AbstractAtomicEvent::Fence { .. } => {}
        },
        AbstractOperation::RegisterAccess { event, .. } => match event {
            RegisterAccessEvent::Write { value, .. }
            | RegisterAccessEvent::Aarch64RestoreDit { value } => visit(*value),
            RegisterAccessEvent::PortRead { port }
            | RegisterAccessEvent::PortRead16 { port }
            | RegisterAccessEvent::PortRead32 { port } => visit(*port),
            RegisterAccessEvent::PortWrite { port, value }
            | RegisterAccessEvent::PortWrite16 { port, value }
            | RegisterAccessEvent::PortWrite32 { port, value } => {
                visit(*port);
                visit(*value);
            }
            RegisterAccessEvent::ModelSpecificRead { index }
            | RegisterAccessEvent::ModelSpecificEntryWrite { index, .. } => visit(*index),
            RegisterAccessEvent::ModelSpecificWrite { index, value } => {
                visit(*index);
                visit(*value);
            }
            RegisterAccessEvent::CpuPause
            | RegisterAccessEvent::CpuNop
            | RegisterAccessEvent::Aarch64ReadDit
            | RegisterAccessEvent::Aarch64EnableDit
            | RegisterAccessEvent::Aarch64SpeculationBarrier
            | RegisterAccessEvent::PrefetchRead { .. }
            | RegisterAccessEvent::ProcessorHalt
            | RegisterAccessEvent::SwapGsBase
            | RegisterAccessEvent::SoftwareInterrupt { .. }
            | RegisterAccessEvent::MemoryFence { .. }
            | RegisterAccessEvent::InterruptControl { .. }
            | RegisterAccessEvent::Read { .. }
            | RegisterAccessEvent::CpuFeatureProbe(_)
            | RegisterAccessEvent::TimeStampCounterRead => {}
        },
        AbstractOperation::CallStructural { arguments, .. }
        | AbstractOperation::BoundaryCall { arguments, .. }
        | AbstractOperation::InvokeNoNormal { arguments, .. }
        | AbstractOperation::ExternalCompletion { arguments, .. } => {
            for &argument in arguments {
                visit(argument);
            }
            if let AbstractOperation::CallStructural { callee, .. } = operation
                && let Some(selector) = callee.selector()
            {
                visit(selector);
            }
        }
        AbstractOperation::BorrowAt {
            address,
            element_count,
            ..
        } => {
            visit(*address);
            if let Some(count) = element_count {
                visit(*count);
            }
        }
        AbstractOperation::PrivilegeExit { operands, .. } => {
            for &operand in operands {
                visit(operand);
            }
        }
        AbstractOperation::Jump { bindings, .. } => {
            for binding in bindings {
                visit(binding.argument);
            }
        }
        AbstractOperation::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            visit(*condition);
            for binding in &when_true.bindings {
                visit(binding.argument);
            }
            for binding in &when_false.bindings {
                visit(binding.argument);
            }
        }
        AbstractOperation::Return { value, .. } => visit(*value),
        AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::EstablishStructuralArray { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::WideIntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::Crash { .. } => {}
    }
}

fn sub_val(value: &mut ValueId, map: &FlatMap<ValueId, ValueId>) {
    if let Some(&mapped) = map.get(value) {
        *value = mapped;
    }
}

fn sub_place(place: &mut PlaceId, place_map: &FlatMap<PlaceId, PlaceTarget>) {
    if let Some(target) = place_map.get(place) {
        *place = target.place;
    }
}

fn sub_arg(arg: &mut StructuralArgument, place_map: &FlatMap<PlaceId, PlaceTarget>) {
    sub_place(&mut arg.place, place_map);
}

fn sub_byte_sequence_operand(
    operand: &mut ByteSequenceOperand,
    val_map: &FlatMap<ValueId, ValueId>,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) {
    match operand {
        ByteSequenceOperand::Whole { source, length }
        | ByteSequenceOperand::Field { source, length, .. } => {
            sub_arg(source, place_map);
            sub_val(length, val_map);
        }
    }
}

fn sub_cleanup_actions(
    actions: &mut [TerminalAffineCleanupAction],
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) {
    for action in actions {
        match action {
            TerminalAffineCleanupAction::DiscardRoot(place)
            | TerminalAffineCleanupAction::RetireHome(place) => sub_place(place, place_map),
            TerminalAffineCleanupAction::DiscardResidual(discard) => {
                sub_place(&mut discard.place, place_map);
            }
            TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
                sub_arg(&mut cleanup.subject, place_map);
            }
        }
    }
}

fn sub_store_destination(
    destination: &mut StructuralScalarStoreDestination,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    match destination {
        StructuralScalarStoreDestination::Parameter(param) => {
            if let Some(target) = place_map.get(&param.place) {
                if let Some(decl) = &target.param_decl {
                    *param = decl.clone();
                } else {
                    return false;
                }
            }
            true
        }
        StructuralScalarStoreDestination::OwnedResult { .. } => true,
        StructuralScalarStoreDestination::OwnedBlockParameter { parameter, .. } => {
            !place_map.contains_key(&parameter.place)
        }
    }
}

pub(super) fn can_substitute_store_destination(
    destination: &StructuralScalarStoreDestination,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    match destination {
        StructuralScalarStoreDestination::Parameter(param) => place_map
            .get(&param.place)
            .is_none_or(|target| target.param_decl.is_some()),
        StructuralScalarStoreDestination::OwnedResult { .. } => true,
        StructuralScalarStoreDestination::OwnedBlockParameter { parameter, .. } => {
            !place_map.contains_key(&parameter.place)
        }
    }
}

pub(super) fn can_substitute_surviving_ops(
    function: &AbstractFunction,
    eliminated_blocks: &FlatSet<BlockId>,
    l1: &CountedLoop,
    _val_map: &FlatMap<ValueId, ValueId>,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    for block in &function.blocks {
        if block.block == l1.header
            || block.block == l1.body
            || eliminated_blocks.contains(&block.block)
        {
            continue;
        }
        for operation in &block.operations {
            if let AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
            | AbstractOperation::StructuralScalarFieldStore { destination, .. }
            | AbstractOperation::StoreStructuralField { destination, .. }
            | AbstractOperation::MoveStructuralField {
                source: destination,
                ..
            } = operation
                && !can_substitute_store_destination(destination, place_map)
            {
                return false;
            }
        }
    }
    true
}

pub(super) fn substitute_op(
    operation: &mut AbstractOperation,
    val_map: &FlatMap<ValueId, ValueId>,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    operation.for_each_runtime_index_mut(|index| sub_val(index, val_map));
    match operation {
        AbstractOperation::IntegerConstant {
            observed: Some(obs),
            ..
        } => {
            sub_arg(obs, place_map);
        }
        AbstractOperation::IntegerConstant { observed: None, .. }
        | AbstractOperation::WideIntegerConstant { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::Crash { .. } => {}
        AbstractOperation::BooleanNot { operand, .. }
        | AbstractOperation::IntegerBitwiseNot { operand, .. }
        | AbstractOperation::IntegerBitOp { operand, .. }
        | AbstractOperation::IntegerWiden { operand, .. }
        | AbstractOperation::IntegerExactCast { operand, .. }
        | AbstractOperation::ScalarRepresentationView { operand, .. } => sub_val(operand, val_map),
        AbstractOperation::ScalarClassify { value, .. }
        | AbstractOperation::ScalarDeclassify { value, .. } => sub_val(value, val_map),
        AbstractOperation::ScalarSelect {
            condition,
            when_true,
            when_false,
            ..
        } => {
            sub_val(condition, val_map);
            sub_val(when_true, val_map);
            sub_val(when_false, val_map);
        }
        AbstractOperation::BooleanEqual { left, right, .. }
        | AbstractOperation::IntegerEqual { left, right, .. }
        | AbstractOperation::IntegerLessThan { left, right, .. }
        | AbstractOperation::IntegerLessOrEqual { left, right, .. }
        | AbstractOperation::IntegerBitwiseAnd { left, right, .. }
        | AbstractOperation::IntegerBitwiseOr { left, right, .. }
        | AbstractOperation::IntegerBitwiseXor { left, right, .. }
        | AbstractOperation::IntegerArithmetic { left, right, .. }
        | AbstractOperation::IeeeFloatCompare { left, right, .. } => {
            sub_val(left, val_map);
            sub_val(right, val_map);
        }
        AbstractOperation::IntegerShift { value, count, .. } => {
            sub_val(value, val_map);
            sub_val(count, val_map);
        }
        AbstractOperation::TrappingInteger {
            operation: trapping,
            ..
        } => {
            trapping.map_operands(&mut |value| val_map.get(&value).copied().unwrap_or(value));
        }
        AbstractOperation::FloatResultPolicy { policy, .. } => {
            policy.map_operands(&mut |value| val_map.get(&value).copied().unwrap_or(value));
        }
        AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
            left,
            right,
            addend,
            ..
        } => {
            sub_val(left, val_map);
            sub_val(right, val_map);
            sub_val(addend, val_map);
        }
        AbstractOperation::EstablishActivationClaim { committed, .. } => {
            sub_val(committed, val_map);
        }
        AbstractOperation::ReleaseActivationClaim { source, .. }
        | AbstractOperation::GlobalDescriptorTable { source, .. }
        | AbstractOperation::FxState { source, .. }
        | AbstractOperation::MoveStructuralValue { source, .. }
        | AbstractOperation::PackedIntegerUnary { source, .. }
        | AbstractOperation::PackedFloatUnary { source, .. }
        | AbstractOperation::EstablishAccessReference { source, .. }
        | AbstractOperation::UpgradeMutability { source, .. }
        | AbstractOperation::EstablishReference { source, .. } => sub_arg(source, place_map),
        AbstractOperation::SplitActivationClaim {
            source,
            committed_at,
            ..
        } => {
            sub_arg(source, place_map);
            sub_val(committed_at, val_map);
        }
        AbstractOperation::MergeActivationClaim { lower, upper, .. } => {
            sub_arg(lower, place_map);
            sub_arg(upper, place_map);
        }
        AbstractOperation::ActivateTaskRegister {
            gdt,
            task_state,
            selector,
            scratch,
            ..
        } => {
            sub_arg(gdt, place_map);
            sub_arg(task_state, place_map);
            sub_val(selector, val_map);
            sub_arg(scratch, place_map);
        }
        AbstractOperation::ReloadSegmentDescriptors {
            gdt,
            selector,
            scratch,
            ..
        } => {
            sub_arg(gdt, place_map);
            sub_val(selector, val_map);
            sub_arg(scratch, place_map);
        }
        AbstractOperation::EstablishScalarArray { elements, .. } => {
            for element in elements {
                sub_val(element, val_map);
            }
        }
        AbstractOperation::EstablishStructuralArray { elements, .. } => {
            for element in elements {
                sub_arg(element, place_map);
            }
        }
        AbstractOperation::EstablishPrimitiveLocal { value, .. } => {
            sub_val(&mut value.value, val_map);
        }
        AbstractOperation::PrimitiveLocalStore {
            destination, value, ..
        } => {
            sub_place(destination, place_map);
            sub_val(&mut value.value, val_map);
        }
        AbstractOperation::DecomposeStructuralValue { subject, .. } => sub_arg(subject, place_map),
        AbstractOperation::TransformContent {
            source, parents, ..
        } => {
            sub_arg(source, place_map);
            for parent in parents {
                sub_arg(parent, place_map);
            }
        }
        AbstractOperation::PackedIntegerBinary { left, right, .. }
        | AbstractOperation::PackedFloatBinary { left, right, .. } => {
            sub_arg(left, place_map);
            sub_arg(right, place_map);
        }
        AbstractOperation::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        }
        | AbstractOperation::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } => {
            sub_arg(first_operand, place_map);
            sub_arg(second_operand, place_map);
            sub_arg(third_operand, place_map);
        }
        AbstractOperation::CallStructural {
            callee,
            arguments,
            structural_arguments,
            ..
        } => {
            for argument in arguments {
                sub_val(argument, val_map);
            }
            for argument in structural_arguments {
                sub_arg(argument, place_map);
            }
            if let AbstractCallTarget::Callable { callee, .. } = callee {
                sub_val(callee, val_map);
            }
        }
        AbstractOperation::BoundaryCall {
            arguments,
            structural_arguments,
            ..
        }
        | AbstractOperation::InvokeNoNormal {
            arguments,
            structural_arguments,
            ..
        }
        | AbstractOperation::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => {
            for argument in arguments {
                sub_val(argument, val_map);
            }
            for argument in structural_arguments {
                sub_arg(argument, place_map);
            }
        }
        AbstractOperation::ByteSequenceLength { source, .. }
        | AbstractOperation::ElementViewLength { source, .. } => {
            sub_arg(source, place_map);
        }
        AbstractOperation::EstablishElementView {
            destination,
            source,
            ..
        } => {
            sub_place(destination, place_map);
            sub_arg(source, place_map);
        }
        AbstractOperation::ByteSequenceRead {
            source,
            index,
            length,
            ..
        }
        | AbstractOperation::ElementViewRead {
            source,
            index,
            length,
            ..
        } => {
            sub_arg(source, place_map);
            sub_val(index, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::ByteSequenceSubslice {
            source,
            start,
            end,
            length,
            ..
        }
        | AbstractOperation::ElementViewSubslice {
            source,
            start,
            end,
            length,
            ..
        } => {
            sub_arg(source, place_map);
            sub_val(start, val_map);
            sub_val(end, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::ElementViewFixedArray { source, length, .. } => {
            sub_arg(source, place_map);
            sub_val(length, val_map);
        }
        AbstractOperation::ByteSequencePredicate { operand, .. } => {
            sub_byte_sequence_operand(operand, val_map, place_map);
        }
        AbstractOperation::ByteSequenceEqual { left, right, .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { left, right, .. } => {
            sub_byte_sequence_operand(left, val_map, place_map);
            sub_byte_sequence_operand(right, val_map, place_map);
        }
        AbstractOperation::ByteSequenceWrite {
            destination,
            index,
            value,
            length,
            ..
        }
        | AbstractOperation::ElementViewWrite {
            destination,
            index,
            value,
            length,
            ..
        } => {
            sub_arg(destination, place_map);
            sub_val(index, val_map);
            sub_val(value, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::StructuralByteSequenceFieldByteStore {
            destination,
            index,
            value,
            length,
            ..
        } => {
            sub_place(destination, place_map);
            sub_val(index, val_map);
            sub_val(value, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::ByteSequenceStore {
            destination,
            source,
            length,
            ..
        }
        | AbstractOperation::StructuralByteSequenceFieldStore {
            destination,
            source,
            length,
            ..
        } => {
            sub_place(destination, place_map);
            sub_place(source, place_map);
            sub_val(length, val_map);
        }
        AbstractOperation::StructuralByteViewFieldStore {
            destination,
            source,
            ..
        } => {
            sub_place(destination, place_map);
            sub_place(source, place_map);
        }
        AbstractOperation::StructuralByteSequenceFieldRead {
            source,
            index,
            length,
            ..
        } => {
            sub_place(source, place_map);
            sub_val(index, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::PrimitiveScalarRead { source, .. }
        | AbstractOperation::ObserveStorageLocation { source, .. }
        | AbstractOperation::StructuralCaseMembership { source, .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { source, .. }
        | AbstractOperation::StructuralLeafCopy { source, .. }
        | AbstractOperation::StructuralScalarFieldRead { source, .. }
        | AbstractOperation::ReleaseReference { source, .. }
        | AbstractOperation::EliminateEmpty { source, .. } => {
            sub_place(source, place_map);
        }
        AbstractOperation::WriteOnlyPrimitiveStore {
            destination, value, ..
        }
        | AbstractOperation::StructuralScalarFieldStore {
            destination, value, ..
        } => {
            sub_val(&mut value.value, val_map);
            if !sub_store_destination(destination, place_map) {
                return false;
            }
        }
        AbstractOperation::MoveStructuralField { source, .. } => {
            if !sub_store_destination(source, place_map) {
                return false;
            }
        }
        AbstractOperation::StoreStructuralField {
            destination, value, ..
        } => {
            sub_arg(value, place_map);
            if !sub_store_destination(destination, place_map) {
                return false;
            }
        }
        AbstractOperation::EstablishCase { fields, .. }
        | AbstractOperation::EstablishRecord { fields, .. } => {
            for field in fields {
                match &mut field.value {
                    RecordFieldValue::PendingScalar { value }
                    | RecordFieldValue::Scalar { value, .. } => sub_val(value, val_map),
                    RecordFieldValue::Structural(arg) => sub_arg(arg, place_map),
                    RecordFieldValue::Uninitialized => {}
                }
            }
        }
        AbstractOperation::AtomicEvent { event, .. } => match event {
            AbstractAtomicEvent::Load { location, .. } => {
                sub_place(&mut location.root, place_map);
            }
            AbstractAtomicEvent::Store {
                location, value, ..
            }
            | AbstractAtomicEvent::Swap {
                location, value, ..
            } => {
                sub_place(&mut location.root, place_map);
                sub_val(value, val_map);
            }
            AbstractAtomicEvent::ReadModifyWrite {
                location, operand, ..
            } => {
                sub_place(&mut location.root, place_map);
                sub_val(operand, val_map);
            }
            AbstractAtomicEvent::CompareExchange {
                location,
                expected,
                replacement,
                ..
            }
            | AbstractAtomicEvent::CompareExchangeOnce {
                location,
                expected,
                replacement,
                ..
            } => {
                sub_place(&mut location.root, place_map);
                sub_val(expected, val_map);
                sub_val(replacement, val_map);
            }
            AbstractAtomicEvent::Fence { .. } => {}
        },
        AbstractOperation::RegisterAccess { event, .. } => match event {
            RegisterAccessEvent::PrefetchRead { source, .. } => sub_place(source, place_map),
            RegisterAccessEvent::Write { value, .. }
            | RegisterAccessEvent::Aarch64RestoreDit { value } => sub_val(value, val_map),
            RegisterAccessEvent::PortRead { port }
            | RegisterAccessEvent::PortRead16 { port }
            | RegisterAccessEvent::PortRead32 { port } => sub_val(port, val_map),
            RegisterAccessEvent::PortWrite { port, value }
            | RegisterAccessEvent::PortWrite16 { port, value }
            | RegisterAccessEvent::PortWrite32 { port, value } => {
                sub_val(port, val_map);
                sub_val(value, val_map);
            }
            RegisterAccessEvent::ModelSpecificRead { index }
            | RegisterAccessEvent::ModelSpecificEntryWrite { index, .. } => {
                sub_val(index, val_map);
            }
            RegisterAccessEvent::ModelSpecificWrite { index, value } => {
                sub_val(index, val_map);
                sub_val(value, val_map);
            }
            RegisterAccessEvent::CpuPause
            | RegisterAccessEvent::CpuNop
            | RegisterAccessEvent::Aarch64ReadDit
            | RegisterAccessEvent::Aarch64EnableDit
            | RegisterAccessEvent::Aarch64SpeculationBarrier
            | RegisterAccessEvent::ProcessorHalt
            | RegisterAccessEvent::SwapGsBase
            | RegisterAccessEvent::SoftwareInterrupt { .. }
            | RegisterAccessEvent::MemoryFence { .. }
            | RegisterAccessEvent::InterruptControl { .. }
            | RegisterAccessEvent::Read { .. }
            | RegisterAccessEvent::CpuFeatureProbe(_)
            | RegisterAccessEvent::TimeStampCounterRead => {}
        },
        AbstractOperation::BorrowAt {
            address,
            element_count,
            ..
        } => {
            sub_val(address, val_map);
            if let Some(count) = element_count {
                sub_val(count, val_map);
            }
        }
        AbstractOperation::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for operand in operands {
                sub_val(operand, val_map);
            }
            if let Some(restored) = restored_registers {
                sub_arg(restored, place_map);
            }
        }
        AbstractOperation::Jump {
            bindings,
            structural_bindings,
            cleanup_actions,
            ..
        } => {
            for binding in bindings {
                sub_val(&mut binding.argument, val_map);
            }
            for sb in structural_bindings {
                sub_arg(&mut sb.argument, place_map);
            }
            sub_cleanup_actions(cleanup_actions, place_map);
        }
        AbstractOperation::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            sub_val(condition, val_map);
            for succ in [when_true, when_false] {
                for binding in &mut succ.bindings {
                    sub_val(&mut binding.argument, val_map);
                }
                for sb in &mut succ.structural_bindings {
                    sub_arg(&mut sb.argument, place_map);
                }
                sub_cleanup_actions(&mut succ.cleanup_actions, place_map);
            }
        }
        AbstractOperation::StructuralCase { source, cases, .. } => {
            sub_place(source, place_map);
            for case in cases {
                for sb in &mut case.structural_bindings {
                    sub_arg(&mut sb.argument, place_map);
                }
                sub_cleanup_actions(&mut case.cleanup_actions, place_map);
            }
        }
        AbstractOperation::Return {
            value,
            cleanup_actions,
            ..
        } => {
            sub_val(value, val_map);
            sub_cleanup_actions(cleanup_actions, place_map);
        }
        AbstractOperation::ReturnUnit {
            cleanup_actions, ..
        } => {
            sub_cleanup_actions(cleanup_actions, place_map);
        }
        AbstractOperation::ReturnStructural {
            source,
            cleanup_actions,
            ..
        } => {
            sub_place(source, place_map);
            sub_cleanup_actions(cleanup_actions, place_map);
        }
    }
    true
}
