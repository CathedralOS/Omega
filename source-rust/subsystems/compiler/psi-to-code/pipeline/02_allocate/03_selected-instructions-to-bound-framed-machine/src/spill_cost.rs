// We sum selected spill transfer bytes for a completed allocation, excluding
// unrelated frame traffic and returning `None` if any spill address is unresolved.
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedFunction, SelectedInstruction,
    SelectedInstructionKind as Kind, terminator_instruction,
};

pub(crate) fn candidate_bytes(function: &SelectedFunction) -> Option<usize> {
    let mut total = 0usize;
    for block in &function.blocks {
        let mut stream = block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
            .peekable();
        while let Some(instruction) = stream.next() {
            let bytes = match instruction.kind {
                Kind::FrameAddress {
                    slot: packed_slot,
                    byte_offset,
                } if let FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }) =
                    packed_slot.expand() =>
                {
                    if byte_offset != 0 {
                        return None;
                    }
                    indirect_transfer(instruction, stream.peek()?)?.1
                }
                kind @ (Kind::MaterializeI64 { .. }
                | Kind::CopyI64
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(
                    packed_integer_arithmetic
                )
                | selected_instructions::selected_instruction_family!(packed_shifts)
                | selected_instructions::selected_instruction_family!(
                    packed_width_changes
                )
                | selected_instructions::selected_instruction_family!(packed_permutation)
                | selected_instructions::selected_instruction_family!(packed_bitwise)
                | selected_instructions::selected_instruction_family!(packed_register)
                | selected_instructions::selected_instruction_family!(scalar_float)
                | selected_instructions::selected_instruction_family!(system)
                | selected_instructions::selected_instruction_family!(byte_sequence)
                | selected_instructions::selected_instruction_family!(frame_access)
                | selected_instructions::selected_instruction_family!(memory)
                | selected_instructions::selected_instruction_family!(branch)
                | selected_instructions::selected_instruction_family!(call_return)
                | selected_instructions::selected_instruction_family!(comparison)
                | selected_instructions::selected_instruction_family!(bit_count)
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic)) => {
                    match kind.direct_frame_access() {
                        Some((
                            FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
                            _,
                            _,
                            bytes,
                        )) => bytes,
                        Some((
                            FrameStorageSlotId::ActivationBase
                            | FrameStorageSlotId::Incoming { .. }
                            | FrameStorageSlotId::Outgoing(..)
                            | FrameStorageSlotId::Local(
                                LocalStorageSlotId::InvocationResult { .. }
                                | LocalStorageSlotId::InvocationArgument { .. }
                                | LocalStorageSlotId::StructuralParameter { .. }
                                | LocalStorageSlotId::StructuralBlockParameter { .. }
                                | LocalStorageSlotId::Structural { .. }
                                | LocalStorageSlotId::StructuralCallArgument { .. }
                                | LocalStorageSlotId::EdgeSnapshot { .. }
                                | LocalStorageSlotId::Boundary { .. }
                                | LocalStorageSlotId::BoundaryResult { .. }
                                | LocalStorageSlotId::Inlined { .. }
                                | LocalStorageSlotId::WideScalar { .. }
                                | LocalStorageSlotId::WideScratch { .. },
                            ),
                            _,
                            _,
                            _,
                        ))
                        | None => continue,
                    }
                }
            };
            total = total.checked_add(bytes)?;
        }
    }
    Some(total)
}

// Match only the address + access sequence emitted by runtime spill admission.
pub(crate) fn indirect_transfer(
    address: &SelectedInstruction,
    next: &SelectedInstruction,
) -> Option<(bool, usize)> {
    if address.vreg_defs().next()? != next.vreg_uses().next()? {
        return None;
    }
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    let transfer = match next.kind {
        Kind::Load64 { byte_offset: 0 } => (false, 8),
        Kind::PackedLoad128 { byte_offset: 0 } => (false, 16),
        Kind::PackedLoad256 { byte_offset: 0 } => (false, 32),
        Kind::PackedLoad512 { byte_offset: 0 } => (false, 64),
        Kind::PackedStore128 { byte_offset: 0 } => (true, 16),
        Kind::PackedStore256 { byte_offset: 0 } => (true, 32),
        Kind::PackedStore512 { byte_offset: 0 } => (true, 64),
        _ => return None,
    };
    Some(transfer)
}
