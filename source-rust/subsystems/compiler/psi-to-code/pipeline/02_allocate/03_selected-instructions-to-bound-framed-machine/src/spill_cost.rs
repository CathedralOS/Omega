// We sum selected spill transfer bytes for a completed allocation, excluding
// unrelated frame traffic and returning `None` if any spill address is unresolved.
use optimization_core::emission::Cost;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedFunction, SelectedInstruction,
    SelectedInstructionKind as Kind, terminator_instruction, terminator_successors,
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

#[derive(Clone, Copy)]
struct InstructionCostClass {
    loads: u64,
    stores: u64,
    latency: u64,
    is_barrier: bool,
}

fn classify_instruction_cost(kind: Kind) -> InstructionCostClass {
    if let Some((_, writes, _, _)) = kind.direct_frame_access() {
        return if writes {
            InstructionCostClass {
                loads: 0,
                stores: 1,
                latency: 1,
                is_barrier: false,
            }
        } else {
            InstructionCostClass {
                loads: 1,
                stores: 0,
                latency: 4,
                is_barrier: false,
            }
        };
    }
    match kind {
        Kind::LoadPacked { .. }
        | Kind::Load8Indexed
        | Kind::Load16Indexed
        | Kind::Load32Indexed
        | Kind::Load64Indexed
        | Kind::LoadIndexed { .. }
        | Kind::CompareMemI64 { .. }
        | Kind::CompareMemI64Immediate { .. }
        | Kind::Load64 { .. }
        | Kind::Load64Pair { .. }
        | Kind::Load8 { .. }
        | Kind::Load16 { .. }
        | Kind::Load32 { .. }
        | Kind::LoadEncodedScalar
        | Kind::PackedLoadI16x4ZeroExtend
        | Kind::PackedLoad128 { .. }
        | Kind::PackedLoad64ZeroExtend { .. }
        | Kind::PackedLoad32ZeroExtend { .. }
        | Kind::PackedLoad32ZeroExtendIndexed
        | Kind::PackedLoad32ScaledIndexed { .. }
        | Kind::PackedLoad64ZeroExtendIndexed { .. }
        | Kind::PackedLoad128Indexed { .. }
        | Kind::PackedLoad256Indexed { .. }
        | Kind::PackedLoad128Pair { .. }
        | Kind::PackedLoadInteger512 { .. }
        | Kind::PackedLoad512 { .. }
        | Kind::PackedLoad256 { .. }
        | Kind::PackedLoad128Frame { .. }
        | Kind::PackedLoad256Frame { .. }
        | Kind::PackedLoad512Frame { .. }
        | Kind::PackedLoad128FramePair { .. }
        | Kind::Load8Frame { .. }
        | Kind::Load16Frame { .. }
        | Kind::Load32Frame { .. }
        | Kind::Load64Frame { .. }
        | Kind::LoadFloat64Frame { .. } => InstructionCostClass {
            loads: 1,
            stores: 0,
            latency: 4,
            is_barrier: false,
        },
        Kind::StorePacked { .. }
        | Kind::Store { .. }
        | Kind::StoreIndexed { .. }
        | Kind::Store64Pair { .. }
        | Kind::Store64 { .. }
        | Kind::StoreEncodedScalar
        | Kind::PackedStore128 { .. }
        | Kind::PackedStore128Streaming { .. }
        | Kind::PackedStore64 { .. }
        | Kind::PackedStore32 { .. }
        | Kind::PackedStore32Indexed
        | Kind::PackedStore128Indexed { .. }
        | Kind::PackedStore256Indexed { .. }
        | Kind::PackedStore64Indexed { .. }
        | Kind::PackedStore128Pair { .. }
        | Kind::PackedStoreInteger512 { .. }
        | Kind::PackedStore512 { .. }
        | Kind::PackedStore256 { .. }
        | Kind::PackedStore128Frame { .. }
        | Kind::PackedStore256Frame { .. }
        | Kind::PackedStore512Frame { .. }
        | Kind::PackedStore128FramePair { .. }
        | Kind::Store8Frame { .. }
        | Kind::Store16Frame { .. }
        | Kind::Store32Frame { .. }
        | Kind::StoreFloat64Frame { .. } => InstructionCostClass {
            loads: 0,
            stores: 1,
            latency: 1,
            is_barrier: false,
        },
        Kind::AddMemI64 { .. } => InstructionCostClass {
            loads: 1,
            stores: 1,
            latency: 5,
            is_barrier: false,
        },
        selected_instructions::selected_instruction_family!(call_return)
        | selected_instructions::selected_instruction_family!(system)
        | Kind::CopyBytes
        | Kind::VectorCopyBytes
        | Kind::StreamingCopy
        | Kind::ZeroBytes
        | Kind::VectorZeroBytes
        | Kind::ScanByteSequence { .. }
        | Kind::CompareByteSequences => InstructionCostClass {
            loads: 0,
            stores: 0,
            latency: 1,
            is_barrier: true,
        },
        selected_instructions::selected_instruction_family!(division) => InstructionCostClass {
            loads: 0,
            stores: 0,
            latency: 12,
            is_barrier: false,
        },
        selected_instructions::selected_instruction_family!(scalar_float)
        | selected_instructions::selected_instruction_family!(packed_float)
        | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
        | selected_instructions::selected_instruction_family!(packed_permutation) => {
            InstructionCostClass {
                loads: 0,
                stores: 0,
                latency: 3,
                is_barrier: false,
            }
        }
        Kind::MaterializeI64 { .. }
        | Kind::CopyI64
        | Kind::FrameAddress { .. }
        | Kind::AddressOffset { .. }
        | Kind::ByteViewAddress
        | Kind::ImageAddress { .. }
        | selected_instructions::selected_instruction_family!(branch)
        | selected_instructions::selected_instruction_family!(comparison)
        | selected_instructions::selected_instruction_family!(bit_count)
        | selected_instructions::selected_instruction_family!(shift)
        | selected_instructions::selected_instruction_family!(extension)
        | selected_instructions::selected_instruction_family!(bitwise)
        | selected_instructions::selected_instruction_family!(integer_arithmetic)
        | selected_instructions::selected_instruction_family!(packed_shifts)
        | selected_instructions::selected_instruction_family!(packed_width_changes)
        | selected_instructions::selected_instruction_family!(packed_bitwise)
        | selected_instructions::selected_instruction_family!(packed_register) => {
            InstructionCostClass {
                loads: 0,
                stores: 0,
                latency: 1,
                is_barrier: false,
            }
        }
    }
}

/// Estimate static throughput cost (instructions, loads, stores, and intra-block
/// dependency critical path weighted by simple back-edge loop membership) directly
/// on a recovered `SelectedFunction` before emitting `MachineRows`.
pub(crate) fn estimate_cost(function: &SelectedFunction) -> Cost {
    let block_count = function.blocks.len();
    let mut block_weights = vec![1u64; block_count];
    for (block_position, block) in function.blocks.iter().enumerate() {
        for edge in terminator_successors(&block.terminator) {
            if let Some(target_position) = function.block_index(edge.block)
                && target_position <= block_position
            {
                for weight in &mut block_weights[target_position..=block_position] {
                    *weight = (*weight).max(10);
                }
            }
        }
    }
    let mut ready = vec![0u64; function.virtual_registers.len()];
    let mut cost = Cost::default();
    for (block, weight) in function.blocks.iter().zip(block_weights) {
        ready.fill(0);
        let mut barrier_floor = 0u64;
        let mut end = 0u64;
        for instruction in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            let class = classify_instruction_cost(instruction.kind);
            cost.instructions = cost.instructions.saturating_add(weight);
            cost.loads = cost
                .loads
                .saturating_add(class.loads.saturating_mul(weight));
            cost.stores = cost
                .stores
                .saturating_add(class.stores.saturating_mul(weight));
            if class.is_barrier {
                end = end.saturating_add(1);
                barrier_floor = end;
                continue;
            }
            let mut start = barrier_floor;
            for used_register in instruction.vreg_uses() {
                if let Some(slot) = function.vreg_index(used_register) {
                    start = start.max(ready[slot]);
                }
            }
            let done = start.saturating_add(class.latency);
            end = end.max(done);
            for defined_register in instruction.vreg_defs() {
                if let Some(slot) = function.vreg_index(defined_register) {
                    ready[slot] = done;
                }
            }
        }
        cost.critical = cost.critical.saturating_add(end.saturating_mul(weight));
    }
    cost
}
