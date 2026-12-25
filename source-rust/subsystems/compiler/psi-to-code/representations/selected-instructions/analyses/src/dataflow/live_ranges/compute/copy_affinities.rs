// Extracts coalescing `CopyAffinity` hints from copies and tied-destination SIMD ops, plus `ConsecutiveRegisterTuple` constraints from multi-register SIMD ops.

use crate::LiveRangeError;
use selected_instructions::{
    ConsecutiveRegisterTuple, CopyAffinity, SelectedFunction, SelectedInstructionKind,
    VirtualRegisterId,
};

pub(super) fn derive_consecutive_tuples(
    selected: &SelectedFunction,
) -> Vec<ConsecutiveRegisterTuple> {
    let mut tuples = Vec::new();
    for block in &selected.blocks {
        for instruction in &block.instructions {
            push_consecutive_tuple(instruction, &mut tuples);
        }
    }
    finalize_consecutive_tuples(&mut tuples);
    tuples
}

#[inline]
pub(super) fn push_consecutive_tuple(
    instruction: &selected_instructions::SelectedInstruction,
    tuples: &mut Vec<ConsecutiveRegisterTuple>,
) {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for lane-group ops.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (start_operand, count, expected_len) = match instruction.kind {
        SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
        | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem => (1usize, 3usize, 4usize),
        SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
        | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
        | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem => (1usize, 4usize, 5usize),
        SelectedInstructionKind::PackedTableLookup2U8x16Reg => (0usize, 2usize, 4usize),
        _ => return,
    };
    if instruction.operands.len() != expected_len {
        return;
    }
    let mut regs = [VirtualRegisterId(0); 4];
    let mut distinct = true;
    for operand_offset in 0..count {
        let register = instruction.operands[start_operand + operand_offset].virtual_register;
        if regs[..operand_offset].contains(&register) {
            distinct = false;
            break;
        }
        regs[operand_offset] = register;
    }
    if distinct {
        tuples.push(ConsecutiveRegisterTuple {
            count: count as u8,
            registers: regs,
        });
    }
}

pub(super) fn finalize_consecutive_tuples(tuples: &mut Vec<ConsecutiveRegisterTuple>) {
    if tuples.len() > 1 {
        tuples.sort_unstable();
        tuples.dedup();
    }
}

pub(super) fn derive(
    function_index: usize,
    selected: &SelectedFunction,
) -> Result<Vec<CopyAffinity>, LiveRangeError> {
    let mut rows = Vec::new();
    for (block_index, block) in selected.blocks.iter().enumerate() {
        if let Some((block_affinities, has_malformed_copy)) =
            selected.blocks.block_copy_affinities(block_index)
        {
            if has_malformed_copy {
                return Err(LiveRangeError::FunctionMismatch {
                    function: function_index,
                });
            }
            rows.extend_from_slice(block_affinities);
            continue;
        }
        for instruction in &block.instructions {
            // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for copy-affinity forms.
            #[allow(clippy::wildcard_enum_match_arm)]
            match instruction.kind {
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::CopyFloat64
                | SelectedInstructionKind::Float64ToVector128
                | SelectedInstructionKind::Vector128ToFloat64
                | SelectedInstructionKind::PackedCopy128Reg
                | SelectedInstructionKind::PackedCopy512Reg
                | SelectedInstructionKind::PackedCopy256Reg => {
                    let [source, destination] = instruction.operands.as_slice() else {
                        return Err(LiveRangeError::FunctionMismatch {
                            function: function_index,
                        });
                    };
                    if source.virtual_register != destination.virtual_register {
                        rows.push(CopyAffinity {
                            block: block.id,
                            instruction: instruction.id,
                            source: source.virtual_register,
                            destination: destination.virtual_register,
                        });
                    }
                }
                SelectedInstructionKind::Vpternlogd128 { .. }
                | SelectedInstructionKind::Vpternlogd256 { .. }
                | SelectedInstructionKind::Vpternlogd512 { .. }
                | SelectedInstructionKind::PackedFmaF32x16
                | SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16
                | SelectedInstructionKind::PackedFmaF32x4Reg
                | SelectedInstructionKind::PackedFmaF64x2Reg
                | SelectedInstructionKind::PackedMulAddI32x4Reg
                | SelectedInstructionKind::PackedMulSubI32x4Reg
                | SelectedInstructionKind::PackedMulAddI16x8Reg
                | SelectedInstructionKind::PackedMulSubI16x8Reg
                | SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg
                | SelectedInstructionKind::PackedWidenMulAddHighU8x16ToU16x8Reg
                | SelectedInstructionKind::PackedWidenMulAddI16x4ToI32x4Reg
                | SelectedInstructionKind::PackedWidenMulAddHighI16x8ToI32x4Reg
                | SelectedInstructionKind::PackedWidenMulAddI32x2ToI64x2Reg
                | SelectedInstructionKind::PackedWidenMulAddHighI32x4ToI64x2Reg
                | SelectedInstructionKind::PackedWidenMulAddU32x2ToU64x2Reg
                | SelectedInstructionKind::PackedWidenMulAddHighU32x4ToU64x2Reg
                | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg
                | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
                | SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg => {
                    if let [_, _, source, destination] = instruction.operands.as_slice()
                        && source.virtual_register != destination.virtual_register
                    {
                        rows.push(CopyAffinity {
                            block: block.id,
                            instruction: instruction.id,
                            source: source.virtual_register,
                            destination: destination.virtual_register,
                        });
                    }
                }
                SelectedInstructionKind::PackedFmaF32x8Reg
                | SelectedInstructionKind::PackedBitSelectF32x4Reg
                | SelectedInstructionKind::PackedBitSelectI16x8Reg => {
                    if let [source, _, _, destination] = instruction.operands.as_slice()
                        && source.virtual_register != destination.virtual_register
                    {
                        rows.push(CopyAffinity {
                            block: block.id,
                            instruction: instruction.id,
                            source: source.virtual_register,
                            destination: destination.virtual_register,
                        });
                    }
                }
                _ => {}
            }
        }
    }
    if rows.windows(2).any(|pair| pair[0] > pair[1]) {
        rows.sort_unstable();
    }
    Ok(rows)
}
