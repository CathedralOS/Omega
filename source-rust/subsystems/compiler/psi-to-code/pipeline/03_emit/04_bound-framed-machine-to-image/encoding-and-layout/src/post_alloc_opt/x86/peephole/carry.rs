// Multi-limb carry fusion (`setb; movzbl; lea/sub` -> `adc`/`sbb`).

use super::codec::{
    EncodedInsn16, FlagsLivenessCursor, encode_mov_r64_r64, is_gpr_dead_from, match_lea64,
    match_mov_r64_r64, match_movzbl_same_reg, match_setcc_r8, next_non_empty,
};
use crate::post_alloc_opt::aarch64::decode::REG_FLAGS;
use machine_code::FunctionFragmentInstructionSpan;

// Recognize the adjacent high limb before and after scheduling. The decoder
// tracks the implicit carry input so the scheduler respects its producer.
pub(in crate::post_alloc_opt) fn fuse_carry(
    rows: &mut [FunctionFragmentInstructionSpan],
    flags_dead: bool,
    live: u16,
) -> bool {
    let mut changed = false;
    for set_index in 0..rows.len() {
        let bytes = &rows[set_index].bytes;
        let set_length = if bytes.first() == Some(&0x0f) { 3 } else { 4 };
        let Some(carry_reg) = bytes
            .get(..set_length)
            .and_then(|slice| match_setcc_r8(slice, 0x92))
        else {
            continue;
        };
        let zero_extend_index = if bytes.len() == set_length {
            let Some(next_index) = next_non_empty(rows, set_index + 1) else {
                continue;
            };
            if !match_movzbl_same_reg(&rows[next_index].bytes, carry_reg) {
                continue;
            }
            next_index
        } else if match_movzbl_same_reg(&bytes[set_length..], carry_reg) {
            set_index
        } else {
            continue;
        };
        let Some(first) = next_non_empty(rows, zero_extend_index + 1) else {
            continue;
        };
        let Some(first_consumer) = carry_consumer(rows, first, carry_reg) else {
            continue;
        };
        // A zero high operand leaves just a carry increment or decrement.
        let single = if let Some((destination, left, right)) = sum(&rows[first_consumer].bytes)
            && (left == carry_reg || right == carry_reg)
        {
            Some((
                destination,
                if left == carry_reg { right } else { left },
                0xd0,
            ))
        } else if let Some((carry_operand, high_reg)) = sub_regs(&rows[first_consumer].bytes)
            && carry_operand == carry_reg
        {
            Some((high_reg, high_reg, 0xd8))
        } else {
            None
        };
        if let Some((destination, source, opcode)) = single
            && (source == destination || first == first_consumer)
            && source != carry_reg
            && ![source, destination, carry_reg].contains(&4)
            && (destination == carry_reg
                || is_gpr_dead_from(rows, first_consumer + 1, carry_reg, live))
            && FlagsLivenessCursor::default().is_dead_from(rows, first_consumer + 1, flags_dead)
        {
            rows[set_index].bytes.clear();
            if source == destination {
                rows[zero_extend_index].bytes.clear();
            } else {
                encode_mov_r64_r64(source, destination)
                    .write_into(&mut rows[zero_extend_index].bytes);
            }
            EncodedInsn16::from_slice(&[
                0x48 | (destination >> 3),
                0x83,
                opcode | (destination & 7),
                0,
            ])
            .write_into(&mut rows[first_consumer].bytes);
            changed = true;
            continue;
        }
        let Some(second_consumer) = carry_consumer(rows, first_consumer + 1, carry_reg) else {
            continue;
        };
        let first_bytes = &rows[first_consumer].bytes;
        let second_bytes = &rows[second_consumer].bytes;
        let (opcode, high_reg, other_source, destination) =
            if let (Some((high_reg, left, right)), Some((destination, sum_left, sum_right))) =
                (sum(first_bytes), sum(second_bytes))
            {
                if !((sum_left == high_reg && sum_right == carry_reg)
                    || (sum_left == carry_reg && sum_right == high_reg))
                {
                    continue;
                }
                // A three-address LEA may place the partial sum in a fresh
                // register. Adjacent sums can accumulate directly into destination.
                // Neither the partial sum nor the carry byte may escape.
                if high_reg != left
                    && high_reg != right
                    && ![carry_reg, high_reg, left, right, destination].contains(&4)
                    && ![high_reg, left, right].contains(&carry_reg)
                    && next_non_empty(rows, first_consumer + 1) == Some(second_consumer)
                    && (destination == carry_reg
                        || is_gpr_dead_from(rows, second_consumer + 1, carry_reg, live))
                    && (destination == high_reg
                        || is_gpr_dead_from(rows, second_consumer + 1, high_reg, live))
                    && FlagsLivenessCursor::default().is_dead_from(
                        rows,
                        second_consumer + 1,
                        flags_dead,
                    )
                {
                    let (base, addend) = if destination == right {
                        (right, left)
                    } else {
                        (left, right)
                    };
                    let mut adc = encode_mov_r64_r64(addend, destination);
                    adc.bytes[1] = 0x11;
                    rows[set_index].bytes.clear();
                    rows[zero_extend_index].bytes.clear();
                    if base == destination {
                        rows[first_consumer].bytes.clear();
                    } else {
                        encode_mov_r64_r64(base, destination)
                            .write_into(&mut rows[first_consumer].bytes);
                    }
                    adc.write_into(&mut rows[second_consumer].bytes);
                    changed = true;
                    continue;
                }
                let other_source = if left == high_reg {
                    right
                } else if right == high_reg {
                    left
                } else {
                    continue;
                };
                (0x11, high_reg, other_source, destination)
            } else if let (Some((other_source, high_reg)), Some((carry_operand, diff_dest))) =
                (sub_regs(first_bytes), sub_regs(second_bytes))
            {
                if diff_dest != high_reg || carry_operand != carry_reg {
                    continue;
                }
                (0x19, high_reg, other_source, high_reg)
            } else {
                continue;
            };
        // The high result changes at first_consumer. No intervening instruction
        // may read or overwrite the intermediate value.
        if rows[first_consumer + 1..second_consumer]
            .iter()
            .filter(|row| !row.bytes.is_empty())
            .any(|row| {
                let decoded = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
                (decoded.reads | decoded.writes) & (1u128 << high_reg) != 0
            })
        {
            continue;
        }
        if [carry_reg, high_reg, other_source, destination].contains(&4)
            || carry_reg == high_reg
            || carry_reg == other_source
            || (destination != carry_reg
                && !is_gpr_dead_from(rows, second_consumer + 1, carry_reg, live))
            || (destination != high_reg
                && !is_gpr_dead_from(rows, second_consumer + 1, high_reg, live))
            || !FlagsLivenessCursor::default().is_dead_from(rows, second_consumer + 1, flags_dead)
        {
            continue;
        }
        let mut fused = encode_mov_r64_r64(other_source, high_reg);
        fused.bytes[1] = opcode;
        rows[set_index].bytes.clear();
        rows[zero_extend_index].bytes.clear();
        fused.write_into(&mut rows[first_consumer].bytes);
        if destination == high_reg {
            rows[second_consumer].bytes.clear();
        } else {
            encode_mov_r64_r64(high_reg, destination).write_into(&mut rows[second_consumer].bytes);
        }
        changed = true;
    }
    changed
}
/// Follow the carry through unrelated reloads and stores. Never cross
/// an unknown encoding, flag access, or use/definition of the carry byte.
/// Bound the search even in heavily spilled arithmetic blocks.
pub(super) fn carry_consumer(
    rows: &[FunctionFragmentInstructionSpan],
    start: usize,
    carry_register: u8,
) -> Option<usize> {
    let protected = REG_FLAGS | (1u128 << carry_register);
    for (offset, row) in rows[start..].iter().take(12).enumerate() {
        if row.bytes.is_empty() {
            continue;
        }
        if sum(&row.bytes).is_some() || sub_regs(&row.bytes).is_some() {
            return Some(start + offset);
        }
        let decoded = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
        if decoded.is_barrier || (decoded.reads | decoded.writes) & protected != 0 {
            return None;
        }
    }
    None
}
pub(super) fn sum(bytes: &[u8]) -> Option<(u8, u8, u8)> {
    let (destination, address) = match_lea64(bytes)?;
    let sib = address.sib?;
    let index = ((sib >> 3) & 7) | (address.rex_x << 3);
    if sib >> 6 != 0
        || index == 4
        || address.disp != [0; 4]
        || (address.mod_bits == 0 && sib & 7 == 5)
    {
        return None;
    }
    Some((destination, (sib & 7) | (address.rex_b << 3), index))
}
pub(super) fn sub_regs(bytes: &[u8]) -> Option<(u8, u8)> {
    let &[rex, opcode, modrm] = bytes else {
        return None;
    };
    match_mov_r64_r64(&[
        rex,
        match opcode {
            0x29 => 0x89,
            0x2b => 0x8b,
            _ => return None,
        },
        modrm,
    ])
}
