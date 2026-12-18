// Checks whether a structural place is referenced by any instruction,
// terminator, cleanup call, or established-view transfer in a native function.

use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstructionKind,
};
use semantic_vocabulary::PlaceId;

fn call_uses_referent(call: &LegalizedScalarCall, place: PlaceId) -> bool {
    call.arguments.iter().any(|argument| {
        matches!(argument, LegalizedScalarArgument::Structural { semantic, .. } if semantic.place == place)
    })
}

pub(crate) fn referent_used(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> bool {
    if super::super::established_view_input::transferred(source, place) {
        return true;
    }
    source.blocks.iter().any(|block| {
        if block
            .terminator
            .cleanup_calls()
            .any(|(_, call)| call_uses_referent(call, place))
        {
            return true;
        }
        let terminator_uses = match &block.terminator {
            legalized_operations::LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
                call_uses_referent(call, place)
            }
            legalized_operations::LegalizedScalarTerminator::StructuralCase { source, .. } => {
                source.place() == place
            }
            legalized_operations::LegalizedScalarTerminator::PrivilegeExit {
                restored_registers: Some(regs),
                ..
            } => regs.source == place,
            legalized_operations::LegalizedScalarTerminator::Return(returned)
            | legalized_operations::LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
                matches!(
                    returned.value,
                    legalized_operations::LegalizedScalarReturnValue::StructuralParameter {
                        place: returned
                    } | legalized_operations::LegalizedScalarReturnValue::SharedDescriptor {
                        place: returned
                    } if returned == place
                )
            }
            _ => false,
        };
        terminator_uses
            || block.instructions.iter().any(|row| match &row.kind {
                LegalizedScalarInstructionKind::RegisterAccess {
                    event: terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. }, ..
                } => *source == place,
                LegalizedScalarInstructionKind::ByteSequenceLength { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceSubslice { source, .. }
                | LegalizedScalarInstructionKind::ElementViewSubslice { source, .. }
                | LegalizedScalarInstructionKind::EstablishReference { source, .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { source, .. }
                | LegalizedScalarInstructionKind::EstablishAccessReference { source, .. } => source.place == place,
                LegalizedScalarInstructionKind::AtomicAccess { location, .. }
                => location.place == place,
                LegalizedScalarInstructionKind::AccessorScalarAccess { location, transfer, .. } => {
                    location.place == place || matches!(transfer, target_vocabulary::storage::AccessorTransfer::Structural { replacement: Some((argument, _)), .. } if argument.place == place)
                }
                LegalizedScalarInstructionKind::StaticInterrupt { token, .. } => token.place == place,
                LegalizedScalarInstructionKind::InstallStaticInterrupt { arguments, .. } =>
                    arguments.iter().any(|argument| argument.place == place),
                LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { left, right, .. } => left.source() == place || right.source() == place,
                LegalizedScalarInstructionKind::ByteSequenceEqual { left, right } => left.source() == place || right.source() == place,
                LegalizedScalarInstructionKind::ByteSequencePredicate { operand, .. } => operand.source() == place,
                LegalizedScalarInstructionKind::ByteSequenceStore { destination, source, .. } => *destination == place || *source == place,
                LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteViewFieldStore {
                    destination,
                    source,
                    ..
                } => destination.place == place || *source == place,
                LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                    source: argument,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                    source: argument,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
                    source: argument,
                    ..
                } => argument.place == place,
                LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                    destination,
                    ..
                } => destination.place == place,
                LegalizedScalarInstructionKind::StoreStructuralField { destination, .. } => {
                    destination.place() == place
                }
                LegalizedScalarInstructionKind::StructuralScalarFieldStore {
                    destination, ..
                } => destination.place() == place,
                LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { destination, .. } => {
                    destination.place() == place
                }
                LegalizedScalarInstructionKind::ActivateTaskRegister { gdt, task_state, scratch, .. } =>
                    [gdt, task_state, scratch].into_iter().any(|argument| argument.place == place),
LegalizedScalarInstructionKind::ReloadSegmentDescriptors { gdt, scratch, .. } =>
                    [gdt, scratch].into_iter().any(|argument| argument.place == place),
                LegalizedScalarInstructionKind::ObserveStorageLocation { source, .. }
                | LegalizedScalarInstructionKind::GlobalDescriptorTable { source, .. }
                | LegalizedScalarInstructionKind::FxState { source, .. }
                | LegalizedScalarInstructionKind::PrimitiveScalarRead { source, .. }
                | LegalizedScalarInstructionKind::StructuralCaseMembership { source, .. }
                | LegalizedScalarInstructionKind::StructuralLeafCopy { source, .. } => {
                    *source == place
                }
                LegalizedScalarInstructionKind::PackedIntegerUnary { source, .. }
                | LegalizedScalarInstructionKind::PackedFloatUnary { source, .. } => {
                    source.place == place
                }
                LegalizedScalarInstructionKind::PackedIntegerBinary { left, right, .. }
                | LegalizedScalarInstructionKind::PackedFloatBinary { left, right, .. } => {
                    left.place == place || right.place == place
                }
                LegalizedScalarInstructionKind::PackedIntegerTernary { a, b, c, .. }
                | LegalizedScalarInstructionKind::PackedFloatTernary { a, b, c, .. } => {
                    a.place == place || b.place == place || c.place == place
                }
                LegalizedScalarInstructionKind::EstablishElementView { source, .. }
                | LegalizedScalarInstructionKind::EstablishRunSlice { source, .. }
                | LegalizedScalarInstructionKind::InitializeByteRun { source, .. }
                | LegalizedScalarInstructionKind::SplitRun { source, .. }
                | LegalizedScalarInstructionKind::ElementViewRead { source, .. }
                | LegalizedScalarInstructionKind::ElementViewWrite {
                    destination: source,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewLength { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceRead { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceWrite {
                    destination: source,
                    ..
                } => source.place == place,
                LegalizedScalarInstructionKind::MergeRun { left, right, .. } => {
                    left.place == place || right.place == place
                }
                LegalizedScalarInstructionKind::Call(call) => call_uses_referent(call, place),
                LegalizedScalarInstructionKind::NormalizedForeignCall(call) => call
                    .structural_arguments
                    .iter()
                    .any(|argument| argument.place == place),
                _ => false,
            })
    })
}
