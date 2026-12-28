// Scalar/address/memory operand folding, bit-scan specialization, and masked-shift folds.

use super::codec::{
    EncodedInsn16, FlagsLivenessCursor, LIVENESS_TABLE_MIN_LEN, MemAddr, SCALAR_WINDOW, VexPrefix,
    dword_copy, encode_gpr_copy, encode_lea_base_disp, encode_lea_base_index1,
    encode_lea_scaled_index, encode_mov_r64_r64, ensure_region_liveness, gpr_dead_after_or_scan,
    is_partial_gpr_write, match_and64_imm, match_lea64, match_mov_imm_to_gpr, match_mov_r32_self,
    match_mov_r64_r64, match_movzbl_same_reg, match_movzwl_same_reg, next_non_empty,
    writes_zero_extended_u32_to,
};
use super::memory_folds;
use super::vex_simd::{VexMemEffect, classify_vex_simd_mem, is_vec_dead_from};
use crate::post_alloc_opt::aarch64::decode::{MemAccess, MemLoc};
use crate::post_alloc_opt::aarch64::ldpstp::may_alias_loc;
use crate::post_alloc_opt::x86::decode::{bmi2_register_shift, decode_liveness, decode_x86_64};
use machine_code::FunctionFragmentInstructionSpan;

/// Try to fold `mov %src, %dst; <alu on %dst>` into a single 3-address `lea`
/// writing `%dst` (caller verifies `src != dst`, `dst != 4`, and `RFLAGS` is dead after).
pub(super) fn try_fold_mov_and_alu_to_lea(
    bytes: &[u8],
    source: u8,
    destination: u8,
) -> Option<EncodedInsn16> {
    // `add $imm32, %rax` (`48 05 id`) / `sub $imm32, %rax` (`48 2d id`).
    if destination == 0
        && let [0x48, opcode @ (0x05 | 0x2d), b0, b1, b2, b3] = *bytes
    {
        let immediate = i32::from_le_bytes([b0, b1, b2, b3]);
        let disp = if opcode == 0x05 {
            immediate
        } else {
            immediate.checked_neg()?
        };
        return Some(encode_lea_base_disp(destination, source, disp));
    }

    if bytes.len() < 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 || ((rex >> 1) & 1) != 0 {
        return None;
    }
    let rex_r = (rex >> 2) & 1;
    let rex_b = rex & 1;
    let opcode = bytes[1];
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let register_field = (modrm >> 3) & 7;
    let register = register_field | (rex_r << 3);
    let rm = (modrm & 7) | (rex_b << 3);

    match opcode {
        // `shl $1, %dst` (`REX.W 0xd1 /4`)
        0xd1 if bytes.len() == 3 && rex_r == 0 && register_field == 4 && rm == destination => {
            if source == 4 {
                return None;
            }
            Some(encode_lea_base_index1(destination, source, source))
        }
        // `shl $1/$2/$3, %dst` (`REX.W 0xc1 /4 ib`)
        0xc1 if bytes.len() == 4 && rex_r == 0 && register_field == 4 && rm == destination => {
            if source == 4 {
                return None;
            }
            match bytes[3] {
                1 => Some(encode_lea_base_index1(destination, source, source)),
                s @ (2 | 3) => Some(encode_lea_scaled_index(destination, source, s)),
                _ => None,
            }
        }
        // `add $imm8, %dst` (`0x83 /0`) / `sub $imm8, %dst` (`0x83 /5`)
        0x83 if bytes.len() == 4
            && rex_r == 0
            && rm == destination
            && matches!(register_field, 0 | 5) =>
        {
            let immediate = i32::from(bytes[3] as i8);
            let disp = if register_field == 0 {
                immediate
            } else {
                -immediate
            };
            Some(encode_lea_base_disp(destination, source, disp))
        }
        // `add $imm32, %dst` (`0x81 /0`) / `sub $imm32, %dst` (`0x81 /5`)
        0x81 if bytes.len() == 7
            && rex_r == 0
            && rm == destination
            && matches!(register_field, 0 | 5) =>
        {
            let immediate = i32::from_le_bytes([bytes[3], bytes[4], bytes[5], bytes[6]]);
            let disp = if register_field == 0 {
                immediate
            } else {
                immediate.checked_neg()?
            };
            Some(encode_lea_base_disp(destination, source, disp))
        }
        // `add %rC, %dst` (`0x01 /r` writes `rm`, `0x03 /r` writes `reg`)
        0x01 | 0x03 if bytes.len() == 3 => {
            let other = if opcode == 0x01 && rm == destination {
                register
            } else if opcode == 0x03 && register == destination {
                rm
            } else {
                return None;
            };
            let other = if other == destination { source } else { other };
            if source == 4 && other == 4 {
                return None;
            }
            let (base, index) = if other == 4 {
                (other, source)
            } else {
                (source, other)
            };
            Some(encode_lea_base_index1(destination, base, index))
        }
        _ => None,
    }
}

/// Match the entire baseline BSF/BSR span from append_baseline_bit_scan.
/// The scan sets ZF for zero and leaves its destination undefined in that
/// case. Preserve the final XOR for leading zeros, including its flags.
pub(super) fn specialize_bit_scan(
    region: &mut [FunctionFragmentInstructionSpan],
    index: usize,
) -> bool {
    let bytes = &region[index].bytes;
    let (prefix, instruction) = match bytes.as_slice() {
        [prefix @ 0x40..=0x4f, instruction @ ..] => (*prefix, instruction),
        _ => (0, bytes.as_slice()),
    };
    let [
        0x0f,
        opcode @ (0xbc | 0xbd),
        operands @ 0xc0..=0xff,
        0x75,
        skip @ (5 | 6),
        tail @ ..,
    ] = instruction
    else {
        return false;
    };
    let source = (operands & 7) | ((prefix & 1) << 3);
    let destination = ((operands >> 3) & 7) | ((prefix & 4) << 1);
    let wide = prefix & 8 != 0;
    let width = if wide { 64 } else { 32 };
    let leading = *opcode == 0xbd;
    let sentinel = if leading { 2 * width - 1 } else { width };
    let Some((fallback, suffix)) = tail.split_at_checked(usize::from(*skip)) else {
        return false;
    };
    let expected_xor = [0x41, 0x83, 0xf0 | (destination & 7), width - 1];
    if destination == 4
        || match_mov_imm_to_gpr(fallback) != Some((destination, u64::from(sentinel)))
        || if leading {
            suffix != &expected_xor[usize::from(destination < 8)..]
        } else {
            !suffix.is_empty()
        }
    {
        return false;
    }
    let scan_end = bytes.len() - tail.len() - 2;
    let suffix_start = bytes.len() - suffix.len();
    if scan_source_nonzero(&region[..index], source, wide) {
        region[index].bytes.drain(scan_end..suffix_start);
        return true;
    }
    // Only borrow a register that this straight-line region already
    // overwrites before reading. A dead live-out alone would not authorize
    // clobbering an otherwise untouched nonvolatile register.
    let Some(scratch) = scan_scratch(&region[index + 1..], destination) else {
        return false;
    };
    let output = &mut region[index].bytes;
    output.truncate(scan_end);
    if scratch >= 8 {
        output.push(0x41);
    }
    output.extend([0xb8 | (scratch & 7), sentinel, 0, 0, 0]);
    let rex = 0x40 | ((destination >> 3) << 2) | (scratch >> 3);
    if rex != 0x40 {
        output.push(rex);
    }
    // CMOVZ r32 clears the high half. A nonzero scan index fits in six bits.
    output.extend([0x0f, 0x44, 0xc0 | ((destination & 7) << 3) | (scratch & 7)]);
    if leading {
        output.extend_from_slice(&expected_xor[usize::from(destination < 8)..]);
    }
    true
}

pub(super) fn scan_source_nonzero(
    preceding: &[FunctionFragmentInstructionSpan],
    mut source: u8,
    wide: bool,
) -> bool {
    for row in preceding.iter().rev().take(16) {
        let bytes = row.bytes.as_slice();
        if bytes.is_empty() {
            continue;
        }
        if let Some((register, value)) = match_mov_imm_to_gpr(bytes)
            && register == source
        {
            return if wide { value != 0 } else { value as u32 != 0 };
        }
        if let Some((original, copy)) = match_mov_r64_r64(bytes)
            && copy == source
        {
            source = original;
            continue;
        }
        // A selected OR can include the initializing copy. A nonzero
        // imm8/imm32 always sets at least one bit in the low 32 bits.
        let operation = if bytes.len() > 3 && match_mov_r64_r64(&bytes[..3]).is_some() {
            &bytes[3..]
        } else {
            bytes
        };
        let (extension, operation) = match operation {
            [prefix @ (0x40 | 0x41 | 0x48 | 0x49), rest @ ..] => ((prefix & 1) << 3, rest),
            _ => (0, operation),
        };
        if let [opcode, operand @ 0xc8..=0xcf, immediate @ ..] = operation
            && matches!((*opcode, immediate.len()), (0x83, 1) | (0x81, 4))
            && (operand & 7) | extension == source
            && immediate.iter().any(|&byte| byte != 0)
        {
            return true;
        }
        let effects = crate::post_alloc_opt::x86::decode::decode_liveness(bytes);
        if effects.is_barrier || effects.writes & (1 << source) != 0 {
            return false;
        }
    }
    false
}

pub(super) fn scan_scratch(
    following: &[FunctionFragmentInstructionSpan],
    destination: u8,
) -> Option<u8> {
    let mut available: u16 = !(1 << 4) & !(1 << destination);
    for row in following.iter().take(8) {
        if row.bytes.is_empty() {
            continue;
        }
        let effects = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
        if effects.is_barrier {
            break;
        }
        available &= !(effects.reads as u16);
        let overwritten = effects.writes as u16 & available;
        if overwritten != 0 && !is_partial_gpr_write(&row.bytes) {
            return Some(overwritten.trailing_zeros() as u8);
        }
    }
    None
}

/// On BMI2, RORX can extract the same low field as a copied right shift.
/// The consumer must overwrite the rotated value and discard every wrapped
/// bit. AND replaces the shift flags, while MOVZX leaves them live.
pub(in crate::post_alloc_opt) fn fold_masked_shifts(
    region: &mut [FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
) -> bool {
    let mut changed = false;
    let mut flags = FlagsLivenessCursor::default();
    for index in 0..region.len() {
        let bytes = &region[index].bytes;
        let Some((source, destination)) = bytes.get(..3).and_then(match_mov_r64_r64) else {
            continue;
        };
        if source == destination || destination == 4 {
            continue;
        }
        // Immediate shifts can include their input copy in the same span.
        let (shift_index, shift) = if bytes.len() == 3 {
            let Some(next) = next_non_empty(region, index + 1) else {
                continue;
            };
            (next, region[next].bytes.as_slice())
        } else {
            (index, &bytes[3..])
        };
        let prefix = 0x48 | (destination >> 3);
        let operand = 0xe8 | (destination & 7);
        let count = match *shift {
            [rex, 0xc1, register, count @ 1..=63] if rex == prefix && register == operand => count,
            [rex, 0xd1, register] if rex == prefix && register == operand => 1,
            _ => continue,
        };
        let Some(consumer) = next_non_empty(region, shift_index + 1) else {
            continue;
        };
        let mask = &region[consumer].bytes;
        if let Some((register, retained)) = immediate_mask(mask) {
            if register != destination || retained > (u64::MAX >> count) {
                continue;
            }
        } else if !((count <= 56 && match_movzbl_same_reg(mask, destination))
            || (count <= 48 && match_movzwl_same_reg(mask, destination))
            || (count <= 32 && match_mov_r32_self(mask) == Some(destination)))
            || !flags.is_dead_from(region, consumer + 1, flags_dead_at_end)
        {
            continue;
        }
        // VEX.LZ.F2.0F3A.W1 F0 /r ib. RORX has no implicit count register.
        let map = 0xe3 ^ ((destination & 8) << 4) ^ ((source & 8) << 2);
        let operands = 0xc0 | ((destination & 7) << 3) | (source & 7);
        region[index].bytes.clear();
        let output = &mut region[shift_index].bytes;
        output.clear();
        output.extend([0xc4, map, 0xfb, 0xf0, operands, count]);
        changed = true;
        flags.valid = false;
    }
    changed
}

pub(super) fn immediate_mask(bytes: &[u8]) -> Option<(u8, u64)> {
    if let Some((register, mask)) = match_and64_imm(bytes) {
        return Some((register, mask as i64 as u64));
    }
    let (extension, instruction) = match bytes {
        [0x41, instruction @ ..] => (8, instruction),
        _ => (0, bytes),
    };
    let (operand, mask) = match *instruction {
        [0x25, low, second, third, high] if extension == 0 => {
            return Some((0, u64::from(u32::from_le_bytes([low, second, third, high]))));
        }
        [0x83, operand, immediate] => (operand, i32::from(immediate as i8) as u32),
        [0x81, operand, low, second, third, high] => {
            (operand, u32::from_le_bytes([low, second, third, high]))
        }
        _ => return None,
    };
    (operand & 0xf8 == 0xe0).then_some((extension | (operand & 7), u64::from(mask)))
}

/// Forward-fold `mov %src, %dst` into the immediately following instruction `bytes`
/// (caller has verified `src != dst` and `dst != 4`).
/// Returns `Some((new_bytes, overwrites_dst))`, where `overwrites_dst == true` means
/// `new_bytes` overwrites `%dst` itself so the caller does not need `%dst` to be dead
/// after `new_bytes`.
pub(super) fn try_fold_mov_r64_into_next(
    bytes: &[u8],
    source_register: u8,
    destination_register: u8,
) -> Option<(EncodedInsn16, bool)> {
    if let Some(shift) = bmi2_register_shift(bytes) {
        if shift.value != destination_register && shift.count != destination_register {
            return None;
        }
        // Both inputs are read before the destination is written. Replace
        // both when they alias, preserving W, the direction and VEX.R.
        let mut rewritten = EncodedInsn16::from_slice(bytes);
        if shift.value == destination_register {
            rewritten.bytes[1] = (bytes[1] & !0x20) | ((!source_register & 8) << 2);
            rewritten.bytes[4] = (bytes[4] & !7) | (source_register & 7);
        }
        if shift.count == destination_register {
            rewritten.bytes[2] = (bytes[2] & !0x78) | ((!source_register & 15) << 3);
        }
        return Some((rewritten, shift.destination == destination_register));
    }
    // 1. `mov %src, %dst; mov %dst, %c` -> `mov %src, %c` (or empty if `src == c`).
    if let Some((next_src, next_dst)) = match_mov_r64_r64(bytes)
        && next_src == destination_register
    {
        return Some((
            if source_register == next_dst {
                EncodedInsn16::empty()
            } else {
                encode_mov_r64_r64(source_register, next_dst)
            },
            false,
        ));
    }

    // 1b. VEX/EVEX SIMD memory op reading `%dst` in its base/index addressing mode:
    //     `mov %src, %dst; vmov*/vpmadd*/vpadd* ...(%dst)...` -> substitute `%dst -> %src`.
    if matches!(bytes.first(), Some(0xc4 | 0xc5 | 0x62))
        && let Some(mut vex) = VexPrefix::parse(bytes)
        && let Some(expected_imm) = vex.immediate_len()
        && let Some((reg_low, cur_addr, end)) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)
        && end + usize::from(expected_imm) == bytes.len()
        && let Some(new_addr) = cur_addr.replace_gpr(destination_register, source_register)
    {
        vex.x = new_addr.rex_x;
        vex.b = new_addr.rex_b;
        let mut out = EncodedInsn16::empty();
        vex.emit(&mut out);
        new_addr.emit(reg_low, &mut out);
        if expected_imm > 0 {
            out.extend_from_slice(&bytes[end..]);
        }
        return Some((out, false));
    }

    // 2. Scalar memory ops using `%dst` in their addressing mode (or as the stored
    //    value of `mov %dst, mem`).
    if let Some(result) =
        try_fold_mov_r64_into_scalar_mem_op(bytes, source_register, destination_register)
    {
        return Some(result);
    }

    if bytes.len() < 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 {
        return None;
    }
    let rex_r = (rex >> 2) & 1;
    let rex_x = (rex >> 1) & 1;
    let rex_b = rex & 1;
    let opcode = bytes[1];
    let modrm = bytes[2];

    // Two-operand IMUL reads its destination. Only replace the other input.
    if let [_, 0x0f, 0xaf, operands] = *bytes
        && rex_x == 0
        && operands >> 6 == 3
        && (operands & 7) | (rex_b << 3) == destination_register
        && ((operands >> 3) & 7) | (rex_r << 3) != destination_register
    {
        let prefix = (rex & !1) | (source_register >> 3);
        let source = (operands & 0xf8) | (source_register & 7);
        return Some((
            EncodedInsn16::from_slice(&[prefix, 0x0f, 0xaf, source]),
            false,
        ));
    }

    if (modrm >> 6) != 3 || rex_x != 0 {
        return None;
    }
    let register = ((modrm >> 3) & 7) | (rex_r << 3);
    let rm = (modrm & 7) | (rex_b << 3);

    // 3. `cmp`/`test` reg-reg (`0x39`/`0x3b`/`0x85`): substitute `dst -> src` in either/both operands.
    if matches!(opcode, 0x39 | 0x3b | 0x85)
        && bytes.len() == 3
        && (register == destination_register || rm == destination_register)
    {
        let new_register = if register == destination_register {
            source_register
        } else {
            register
        };
        let new_rm = if rm == destination_register {
            source_register
        } else {
            rm
        };
        let new_rex = 0x48 | (((new_register >> 3) & 1) << 2) | ((new_rm >> 3) & 1);
        let new_modrm = 0xc0 | ((new_register & 7) << 3) | (new_rm & 7);
        return Some((
            EncodedInsn16::from_slice(&[new_rex, opcode, new_modrm]),
            false,
        ));
    }

    // 4. `cmp $imm, %dst` (`0x83 /7`, `0x81 /7`) or `test $imm32, %dst` (`0xf7 /0`).
    if ((opcode == 0x83 && bytes.len() == 4 && ((modrm >> 3) & 7) == 7 && rex_r == 0)
        || (opcode == 0x81 && bytes.len() == 7 && ((modrm >> 3) & 7) == 7 && rex_r == 0)
        || (opcode == 0xf7 && bytes.len() == 7 && ((modrm >> 3) & 7) == 0 && rex_r == 0))
        && rm == destination_register
    {
        let mut out = EncodedInsn16::from_slice(bytes);
        out.bytes[0] = 0x48 | ((source_register >> 3) & 1);
        out.bytes[2] = (modrm & 0xf8) | (source_register & 7);
        return Some((out, false));
    }

    // 5. 64-bit reg-reg ALU (`add`/`or`/`and`/`sub`/`xor`): substitute non-destination source `dst -> src`.
    if bytes.len() == 3 {
        match opcode {
            // `op r/m64, r64`: writes `rm`, reads `reg` and `rm`.
            0x01 | 0x09 | 0x21 | 0x29 | 0x31
                if register == destination_register && rm != destination_register =>
            {
                let new_rex = 0x48 | (((source_register >> 3) & 1) << 2) | ((rm >> 3) & 1);
                let new_modrm = 0xc0 | ((source_register & 7) << 3) | (rm & 7);
                return Some((
                    EncodedInsn16::from_slice(&[new_rex, opcode, new_modrm]),
                    false,
                ));
            }
            // `op r64, r/m64`: writes `reg`, reads `reg` and `rm`.
            0x03 | 0x0b | 0x23 | 0x2b | 0x33
                if rm == destination_register && register != destination_register =>
            {
                let new_rex = 0x48 | (((register >> 3) & 1) << 2) | ((source_register >> 3) & 1);
                let new_modrm = 0xc0 | ((register & 7) << 3) | (source_register & 7);
                return Some((
                    EncodedInsn16::from_slice(&[new_rex, opcode, new_modrm]),
                    false,
                ));
            }
            _ => return None,
        }
    }

    None
}

/// Forward-fold `mov %src, %dst` into a scalar memory op (load, store, `lea`,
/// `movzx`/`movsx`/`movslq`, or mem-reg ALU/`cmp`).
/// Substitutes `%dst -> %src` in the memory addressing mode and (for `mov %dst, mem`)
/// in the stored value register.
pub(super) fn try_fold_mov_r64_into_scalar_mem_op(
    bytes: &[u8],
    source_register: u8,
    destination_register: u8,
) -> Option<(EncodedInsn16, bool)> {
    let mut index = 0usize;
    let has_66 = bytes.first().copied() == Some(0x66);
    if has_66 {
        index += 1;
    }
    let (had_rex, rex_w, rex_r, rex_x, rex_b) = if let Some(&byte) = bytes.get(index)
        && (byte & 0xf0) == 0x40
    {
        index += 1;
        (
            true,
            (byte >> 3) & 1,
            (byte >> 2) & 1,
            (byte >> 1) & 1,
            byte & 1,
        )
    } else {
        (false, 0, 0, 0, 0)
    };
    let op_start = index;
    let first_opcode = *bytes.get(index)?;
    let (op_len, is_load_or_lea, is_mov64_store, is_8bit_reg) = match first_opcode {
        // `mov r/m, r` (load), `lea r/m, r`, `movslq r/m32, r64`
        0x8b | 0x8d | 0x63 => (1, true, false, false),
        // `mov r, r/m` (store)
        0x89 => (1, false, !has_66 && rex_w == 1, false),
        // `mov r8, r/m8` (store) / `mov r/m8, r8` (load — partial write, doesn't overwrite full 64b)
        0x88 | 0x8a => (1, false, false, true),
        // `add`/`or`/`and`/`sub`/`xor`/`cmp` with memory operand
        0x01 | 0x03 | 0x09 | 0x0b | 0x21 | 0x23 | 0x29 | 0x2b | 0x31 | 0x33 | 0x39 | 0x3b => {
            (1, false, false, false)
        }
        // `movzbl`/`movzwl`/`movsbl`/`movswl` (`0x0f 0xb6/0xb7/0xbe/0xbf`)
        0x0f => {
            let second_opcode = *bytes.get(index + 1)?;
            if matches!(second_opcode, 0xb6 | 0xb7 | 0xbe | 0xbf) {
                (2, true, false, false)
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let modrm_index = index + op_len;
    let (reg_low, cur_addr, end) = MemAddr::parse(bytes, modrm_index, rex_x, rex_b)?;
    if end != bytes.len() {
        return None;
    }
    let register_full = reg_low | (rex_r << 3);

    // For 8-bit ops without REX, `reg_low >= 4` refers to `ah`/`ch`/`dh`/`bh` which
    // would change meaning if we added a REX prefix.
    if is_8bit_reg && !had_rex && reg_low >= 4 {
        return None;
    }

    let address_replaced = cur_addr.replace_gpr(destination_register, source_register);
    let store_val_replaced = is_mov64_store && register_full == destination_register;
    if address_replaced.is_none() && !store_val_replaced {
        return None;
    }
    // If `reg_full == dst` is read (or partially written, preserving upper bits of `dst`)
    // and we did not also replace it with `src`, we cannot delete `mov %src, %dst`.
    if register_full == destination_register && !store_val_replaced && (!is_load_or_lea || has_66) {
        return None;
    }
    let new_address = address_replaced.unwrap_or(cur_addr);
    let new_register = if store_val_replaced {
        source_register
    } else {
        register_full
    };

    // A full 32-bit or 64-bit load/lea whose destination register IS `dst` overwrites
    // all 64 bits of `dst`, so `dst` does not need to be dead afterward.
    let overwrites_dst = is_load_or_lea && !has_66 && new_register == destination_register;

    let new_rex_r = (new_register >> 3) & 1;
    let new_rex =
        0x40 | (rex_w << 3) | (new_rex_r << 2) | (new_address.rex_x << 1) | new_address.rex_b;
    let mut out = EncodedInsn16::empty();
    if has_66 {
        out.push(0x66);
    }
    if new_rex != 0x40 || (is_8bit_reg && had_rex) {
        out.push(new_rex);
    }
    out.extend_from_slice(&bytes[op_start..modrm_index]);
    new_address.emit(new_register & 7, &mut out);
    Some((out, overwrites_dst))
}

/// Expose frame operands before forwarding and folding extensions.
pub(super) fn fold_scalar_operands(
    region: &mut [FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
    live_after: &mut Vec<u32>,
    liveness_valid: &mut bool,
) -> bool {
    let mut changed = false;
    let mut deferred_invalidate = false;
    for index in 0..region.len() {
        if region[index].bytes.is_empty() {
            continue;
        }
        if let Some((temporary, address)) = match_lea64(&region[index].bytes)
            && temporary != 4
        {
            let live_slice = if region.len() >= LIVENESS_TABLE_MIN_LEN {
                ensure_region_liveness(
                    region,
                    flags_dead_at_end,
                    live_gpr_at_end,
                    live_after,
                    liveness_valid,
                );
                live_after.as_slice()
            } else {
                &[]
            };
            if gpr_dead_after_or_scan(region, index, temporary, live_gpr_at_end, live_slice) {
                region[index].bytes.clear();
                changed = true;
                deferred_invalidate = true;
                continue;
            }
            if let Some((consumer, rewritten)) = fold_address(
                region,
                index,
                temporary,
                address,
                live_gpr_at_end,
                live_slice,
            ) {
                region[index].bytes.clear();
                rewritten.write_into(&mut region[consumer].bytes);
                changed = true;
                *liveness_valid = false;
                continue;
            }
        }
        let load = match_mov_mem_to_gpr(&region[index].bytes);
        if let Some(load) = load {
            let live_slice = if region.len() >= LIVENESS_TABLE_MIN_LEN {
                ensure_region_liveness(
                    region,
                    flags_dead_at_end,
                    live_gpr_at_end,
                    live_after,
                    liveness_valid,
                );
                live_after.as_slice()
            } else {
                &[]
            };
            if memory_folds::fold_stack_update(region, index, load, live_gpr_at_end, live_slice) {
                changed = true;
                *liveness_valid = false;
                continue;
            }
        }
        let (before, current) = region.split_at_mut(index);
        let bytes = &mut current[0].bytes;
        if let Some(load) = load
            && load.dst != 4
            && let Some((4, offset)) = load.addr.base_and_offset()
            && let Some(source) = stack_source(before, offset, load.is_64)
        {
            // Even a self-copy must clear the high half after a dword store.
            if load.is_64 && source == load.dst {
                bytes.clear();
            } else {
                encode_gpr_copy(source, load.dst, load.is_64).write_into(bytes);
            }
            changed = true;
            deferred_invalidate = true;
        }
        if fold_self_extension(before, bytes) {
            bytes.clear();
            changed = true;
            deferred_invalidate = true;
        }
    }
    if deferred_invalidate {
        *liveness_valid = false;
    }
    changed
}

/// Find an unchanged MOV source for these exact bytes. A wider source
/// also supplies its low dword on x86. Stop at the first possible alias,
/// including stores through a register holding an escaped frame address.
pub(super) fn stack_source(
    before: &[FunctionFragmentInstructionSpan],
    offset: i64,
    wide: bool,
) -> Option<u8> {
    let size = if wide { 8 } else { 4 };
    let stack_range = |offset, size| MemLoc::BaseOffset {
        base: 4,
        offset,
        size,
    };
    let slot = stack_range(offset, size);
    let mut clobbered = 1u16 << 4;
    for row in before.iter().rev().take(SCALAR_WINDOW) {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_liveness(&row.bytes);
        if decoded.writes & (1 << 4) != 0 {
            return None;
        }
        if decoded.is_barrier {
            match classify_vex_simd_mem(&row.bytes) {
                Some(VexMemEffect::NoneOrLoad) => continue,
                Some(VexMemEffect::StoreSp { offset, size }) => {
                    if may_alias_loc(slot, stack_range(offset, size)) {
                        return None;
                    }
                    continue;
                }
                Some(VexMemEffect::StoreOther) | None => return None,
            }
        }
        if let MemAccess::Load(location) | MemAccess::Store(location) = decoded.mem {
            if let MemLoc::BaseOffset {
                base: 4,
                offset: start,
                size: width,
            } = location
                && start == offset
                && width >= size
            {
                let (rex, body) = match row.bytes.as_slice() {
                    [prefix @ 0x40..=0x4f, rest @ ..] => (*prefix, rest),
                    bytes => (0, bytes),
                };
                if let [0x89 | 0x8b, operands, ..] = body {
                    let source = ((operands >> 3) & 7) | ((rex & 4) << 1);
                    if clobbered & (1 << source) == 0 {
                        return Some(source);
                    }
                }
            }
            if matches!(decoded.mem, MemAccess::Store(_)) && may_alias_loc(slot, location) {
                return None;
            }
        }
        clobbered |= decoded.writes as u16;
    }
    None
}

/// Keep the memory access at its original position. A dword MOV followed
/// by self-MOVSXD needs a signed load, even if the MOV cleared bits 63:32.
/// LEA can truncate its result without changing the address size or flags.
pub(super) fn fold_self_extension(
    before: &mut [FunctionFragmentInstructionSpan],
    bytes: &[u8],
) -> bool {
    // A self MOVZX is an identity only if the entire register already fits
    // in the source width. Match the actual low byte (never AH..BH).
    let narrow = match bytes {
        [0x0f, 0xb6 | 0xb7, operands] => Some(operands & 7),
        [prefix @ 0x40..=0x47, 0x0f, 0xb6 | 0xb7, operands] => {
            Some((operands & 7) | ((prefix & 1) << 3))
        }
        _ => None,
    };
    let (register, signed, limit) = match bytes {
        _ if let Some(register) = narrow => {
            let limit = if match_movzbl_same_reg(bytes, register) {
                0xff
            } else if match_movzwl_same_reg(bytes, register) {
                0xffff
            } else {
                return false;
            };
            (register, false, Some(limit))
        }
        [rex @ (0x48 | 0x4d), 0x63, operands]
            if operands >> 6 == 3 && (operands >> 3) & 7 == operands & 7 =>
        {
            ((operands & 7) | ((rex & 1) << 3), true, None)
        }
        _ => {
            let Some((source, destination)) = dword_copy(bytes) else {
                return false;
            };
            // A reverse copy restores the same low bits, but still clears
            // the high half. Apply the same producer proof as a self-copy.
            if source != destination
                && before.last().and_then(|row| dword_copy(&row.bytes))
                    != Some((destination, source))
            {
                return false;
            }
            (destination, false, None)
        }
    };
    if register == 4 {
        return false;
    }
    let mask = 1 << register;
    let mut observed = false;
    for row in before.iter_mut().rev().take(SCALAR_WINDOW) {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_liveness(&row.bytes);
        if decoded.is_barrier || decoded.writes & (1 << 4) != 0 {
            return false;
        }
        if decoded.writes & mask == 0 {
            observed |= decoded.reads & mask != 0;
            continue;
        }
        if let Some(limit) = limit {
            if let Some((destination, mask)) = immediate_mask(&row.bytes) {
                return destination == register && mask <= limit;
            }
            // Require one exact instruction. A compound span may have
            // another writer, even if its combined footprint looks right.
            let producer = row.bytes.as_slice();
            let prefix = usize::from(matches!(producer.first(), Some(0x40..=0x4f)));
            return !decode_x86_64(producer).is_barrier
                && match &producer[prefix..] {
                    [0x0f, 0xb6, ..] => true,
                    [0x0f, 0xb7, ..] => limit == 0xffff,
                    _ => false,
                };
        }
        if !signed && writes_zero_extended_u32_to(&row.bytes, register) {
            return true;
        }
        if observed {
            return false;
        }
        if signed {
            let Some(load) = match_mov_mem_to_gpr(&row.bytes) else {
                return false;
            };
            if load.dst != register
                || load.is_64
                || !matches!(load.addr.base_and_offset(), Some((4, _)))
            {
                return false;
            }
            let mut result = EncodedInsn16::from_slice(&[0x48 | ((register >> 3) << 2), 0x63]);
            load.addr.emit(register & 7, &mut result);
            result.write_into(&mut row.bytes);
            return true;
        }
        if matches!(match_lea64(&row.bytes), Some((destination, _)) if destination == register) {
            row.bytes[0] &= !8;
            if row.bytes[0] == 0x40 {
                row.bytes.remove(0);
            }
            return true;
        }
        return false;
    }
    false
}

/// Fold a `lea` address into a later memory operand within `SCALAR_WINDOW` as
/// long as no intervening instruction is a barrier, clobbers any base/index
/// register read by `address`, or reads/writes `temporary`.
pub(super) fn fold_address(
    region: &[FunctionFragmentInstructionSpan],
    index: usize,
    temporary: u8,
    address: MemAddr,
    live_gpr_at_end: u16,
    live_after: &[u32],
) -> Option<(usize, EncodedInsn16)> {
    let first = next_non_empty(region, index + 1)?;
    let address_reads = u128::from(address.gpr_reads());
    let temporary_mask = 1u128 << temporary;
    for (consumer, row) in region.iter().enumerate().skip(first).take(SCALAR_WINDOW) {
        if row.bytes.is_empty() {
            continue;
        }
        if let Some(rewritten) = try_fold_lea_into_mem_op(
            region,
            consumer,
            temporary,
            address,
            live_gpr_at_end,
            live_after,
        ) {
            return Some((consumer, rewritten));
        }
        let decoded = decode_liveness(&row.bytes);
        if decoded.is_barrier
            || decoded.writes & address_reads != 0
            || (decoded.reads | decoded.writes) & temporary_mask != 0
        {
            return None;
        }
    }
    None
}

/// Rule A: Rewrite `mem_op (%tmp)` at `region[j]` to `mem_op addr` when `%tmp` is dead
/// after `region[j]` (or overwritten by a scalar load into `%tmp` itself).
pub(super) fn try_fold_lea_into_mem_op(
    region: &[FunctionFragmentInstructionSpan],
    target_index: usize,
    temporary_register: u8,
    address: MemAddr,
    live_gpr_at_end: u16,
    live_after: &[u32],
) -> Option<EncodedInsn16> {
    let bytes = &region[target_index].bytes;
    if bytes.is_empty() {
        return None;
    }
    if matches!(bytes[0], 0xc4 | 0xc5 | 0x62) {
        return try_fold_lea_into_vex_mem_op(
            region,
            target_index,
            temporary_register,
            address,
            live_gpr_at_end,
            live_after,
        );
    }
    try_fold_lea_into_scalar_mem_op(
        region,
        target_index,
        temporary_register,
        address,
        live_gpr_at_end,
        live_after,
    )
}

pub(super) fn try_fold_lea_into_vex_mem_op(
    region: &[FunctionFragmentInstructionSpan],
    target_index: usize,
    temporary_register: u8,
    addr: MemAddr,
    live_gpr_at_end: u16,
    live_after: &[u32],
) -> Option<EncodedInsn16> {
    let bytes = &region[target_index].bytes;
    let mut vex = VexPrefix::parse(bytes)?;
    let expected_imm = vex.immediate_len()?;
    let (reg_low, cur_addr, end) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
    if end + usize::from(expected_imm) != bytes.len() {
        return None;
    }
    if cur_addr.zero_disp_base_only() != Some(temporary_register) {
        return None;
    }
    // VEX/EVEX SIMD memory ops never overwrite GPR `tmp`; require `tmp` dead afterward.
    if !gpr_dead_after_or_scan(
        region,
        target_index,
        temporary_register,
        live_gpr_at_end,
        live_after,
    ) {
        return None;
    }
    // LEA disp8 is in bytes. EVEX disp8 counts full vectors. Leave
    // non-multiples alone and never reinterpret an existing consumer offset.
    let mut addr = addr;
    if vex.evex && addr.disp_len == 1 {
        let displacement = addr.disp[0] as i8;
        let scale = vex.vector_bytes() as i8;
        if displacement % scale != 0 {
            return None;
        }
        addr.disp[0] = (displacement / scale) as u8;
    }
    vex.x = addr.rex_x;
    vex.b = addr.rex_b;
    let mut out = EncodedInsn16::empty();
    vex.emit(&mut out);
    addr.emit(reg_low, &mut out);
    if expected_imm > 0 {
        out.extend_from_slice(&bytes[end..]);
    }
    Some(out)
}

pub(super) fn try_fold_lea_into_scalar_mem_op(
    region: &[FunctionFragmentInstructionSpan],
    target_index: usize,
    temporary_register: u8,
    addr: MemAddr,
    live_gpr_at_end: u16,
    live_after: &[u32],
) -> Option<EncodedInsn16> {
    let bytes = &region[target_index].bytes;
    let mut index = 0;
    let mut has_66 = false;
    if *bytes.get(index)? == 0x66 {
        has_66 = true;
        index += 1;
    }
    let mut rex = 0u8;
    if index < bytes.len() && (bytes[index] & 0xf0) == 0x40 {
        rex = bytes[index];
        index += 1;
    }
    let rex_w = (rex >> 3) & 1;
    let rex_r = (rex >> 2) & 1;
    let rex_x = (rex >> 1) & 1;
    let rex_b = rex & 1;

    let first_opcode = *bytes.get(index)?;
    index += 1;

    // Classify opcode: (is_two_byte_0f, op2_or_0, overwrites_reg_full_64, reads_reg_gpr, is_byte_reg_op, expected_imm_len)
    let (second_opcode, overwrites_full_reg, reads_reg, is_byte_reg, expected_imm) = if first_opcode
        == 0x0f
    {
        let second_opcode = *bytes.get(index)?;
        index += 1;
        match second_opcode {
            // movzx / movsx (always zero/sign-extends full 32->64 or 64-bit register when !has_66)
            0xb6 | 0xb7 | 0xbe | 0xbf => (Some(second_opcode), !has_66, false, false, 0u8),
            // imul r, r/m (reads & writes reg)
            0xaf => (Some(second_opcode), false, true, false, 0u8),
            _ => return None,
        }
    } else {
        match first_opcode {
            // mov r, r/m
            0x8b => (None, !has_66, false, false, 0u8),
            // mov r8, r/m8 (partial 8-bit write; never kills full 64-bit reg)
            0x8a if !has_66 => (None, false, false, true, 0u8),
            // movslq r64, r/m32
            0x63 if !has_66 && rex_w == 1 => (None, true, false, false, 0u8),
            // mov r/m, r
            0x89 => (None, false, true, false, 0u8),
            // mov r/m8, r8
            0x88 if !has_66 => (None, false, true, true, 0u8),
            // ALU r, r/m (reads & writes reg; cmp reads reg)
            0x03 | 0x0b | 0x23 | 0x2b | 0x33 | 0x3b if !has_66 => (None, false, true, false, 0u8),
            // movb imm8, r/m8 (`0xc6 /0`)
            0xc6 if !has_66 => (None, false, false, false, 1u8),
            // movl/movq imm32, r/m (`0xc7 /0`)
            0xc7 if !has_66 => (None, false, false, false, 4u8),
            _ => return None,
        }
    };

    let (reg_low, cur_addr, end) = MemAddr::parse(bytes, index, rex_x, rex_b)?;
    if end + usize::from(expected_imm) != bytes.len() {
        return None;
    }
    // For `0xc6`/`0xc7`, only `/0` (MOV) is valid.
    if matches!(first_opcode, 0xc6 | 0xc7) && (reg_low != 0 || rex_r != 0) {
        return None;
    }
    let mut addr = addr;
    if cur_addr.zero_disp_base_only() != Some(temporary_register) {
        let (4, start) = addr.base_and_offset()? else {
            return None;
        };
        let (base, displacement) = cur_addr.base_and_offset()?;
        if base != temporary_register {
            return None;
        }
        let offset = i32::try_from(start + displacement).ok()?;
        (addr.mod_bits, addr.disp_len) = if offset == 0 {
            (0, 0)
        } else if i8::try_from(offset).is_ok() {
            (1, 1)
        } else {
            (2, 4)
        };
        addr.disp = offset.to_le_bytes();
    }
    let register = reg_low | (rex_r << 3);
    // Avoid changing high-byte AH/CH/DH/BH semantics if a REX prefix is newly added.
    if is_byte_reg && rex == 0 && register >= 4 {
        return None;
    }
    // If `mem_op` also reads `reg` (e.g. store `mov %tmp, (%tmp)` or `add (%tmp), %tmp`),
    // `lea` was needed for `reg` as well and cannot be folded away.
    if reads_reg && register == temporary_register {
        return None;
    }
    let tmp_killed_by_self = overwrites_full_reg && register == temporary_register;
    if !tmp_killed_by_self
        && !gpr_dead_after_or_scan(
            region,
            target_index,
            temporary_register,
            live_gpr_at_end,
            live_after,
        )
    {
        return None;
    }

    let new_rex = 0x40 | (rex_w << 3) | (rex_r << 2) | (addr.rex_x << 1) | addr.rex_b;
    let need_rex = new_rex != 0x40 || (is_byte_reg && rex != 0);
    let mut out = EncodedInsn16::empty();
    if has_66 {
        out.push(0x66);
    }
    if need_rex {
        out.push(new_rex);
    }
    out.push(first_opcode);
    if let Some(second_opcode) = second_opcode {
        out.push(second_opcode);
    }
    addr.emit(reg_low, &mut out);
    if expected_imm > 0 {
        out.extend_from_slice(&bytes[end..]);
    }
    Some(out)
}

#[derive(Debug, Clone, Copy)]
pub(super) struct VexVecLoad {
    pub(super) evex: bool,
    pub(super) dst: u8,
    pub(super) l: u8,
    pub(super) addr: MemAddr,
}

/// Match VEX/EVEX full-width vector load from non-RIP-relative memory into `xmm`/`ymm`/`zmm`:
/// `vmovups`/`vmovupd`/`vmovdqu`/`vmovaps`/`vmovapd`/`vmovdqa`.
pub(super) fn match_vex_vec_load(bytes: &[u8]) -> Option<VexVecLoad> {
    let vex = VexPrefix::parse(bytes)?;
    if vex.map != 1 || vex.vvvv != 0 {
        return None;
    }
    let is_load = (vex.evex && vex.pp == 3 && vex.opcode == 0x6f)
        || matches!(
            (vex.pp, vex.opcode),
            (0 | 1, 0x10) | (0 | 1, 0x28) | (1 | 2, 0x6f)
        );
    if !is_load {
        return None;
    }
    let (reg_low, addr, end) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
    if end != bytes.len() {
        return None;
    }
    Some(VexVecLoad {
        evex: vex.evex,
        dst: reg_low | (vex.r << 3),
        l: vex.l,
        addr,
    })
}

/// Rule B: Fold `vmovups/vmovdqu mem, %tmp; VEX_ALU %tmp, %src, %dst` into
/// `VEX_ALU mem, %src, %dst` when widths match and `%tmp` is dead after `VEX_ALU`.
pub(super) fn try_fold_vex_load_into_alu(
    region: &[FunctionFragmentInstructionSpan],
    target_index: usize,
    load: VexVecLoad,
) -> Option<EncodedInsn16> {
    let bytes = &region[target_index].bytes;
    let mut vex = VexPrefix::parse(bytes)?;
    // Same encoding and full tuple width preserve compressed displacements.
    if vex.l != load.l
        || vex.evex != load.evex
        || (vex.pp != 1 && !matches!((vex.map, vex.pp, vex.opcode), (1, 0, 0x58 | 0x59)))
    {
        return None;
    }
    let is_commutative = match (vex.map, vex.opcode) {
        // Preserve FP operand order (including NaN payload selection).
        (1, 0x58 | 0x59) => false,
        _ if vex.packed_fma() => false,
        (
            1,
            0x74..=0x76
            | 0xd4
            | 0xd5
            | 0xda..=0xde
            | 0xe0
            | 0xe3..=0xe5
            | 0xea..=0xed
            | 0xee
            | 0xef
            | 0xf5
            | 0xfc..=0xfe,
        ) => true,
        (2, 0x0b | 0x29 | 0x38..=0x40) => true,
        (1, 0x60..=0x6d | 0xd8 | 0xd9 | 0xdf | 0xe8 | 0xe9 | 0xf8..=0xfb) => false,
        (2, 0x04 | 0x2b | 0x37) => false,
        _ => return None,
    };
    if bytes.len() != vex.modrm_idx + 1 {
        return None;
    }
    let modrm = bytes[vex.modrm_idx];
    if (modrm >> 6) != 3 {
        return None;
    }
    let register_low = (modrm >> 3) & 7;
    let destination = register_low | (vex.r << 3);
    // FMA reads the old destination in addition to both explicit sources.
    if vex.packed_fma() && destination == load.dst {
        return None;
    }
    let rm_reg = vex.rm_register(modrm);
    let vvvv_register = vex.vvvv;

    // Cannot fold if both source operands are `load.dst`.
    if rm_reg == load.dst && vvvv_register == load.dst {
        return None;
    }
    let new_vvvv = if rm_reg == load.dst {
        vvvv_register
    } else if is_commutative && vvvv_register == load.dst {
        rm_reg
    } else {
        return None;
    };

    if destination != load.dst && !is_vec_dead_from(region, target_index + 1, load.dst) {
        return None;
    }

    vex.vvvv = new_vvvv;
    vex.x = load.addr.rex_x;
    vex.b = load.addr.rex_b;
    let mut out = EncodedInsn16::empty();
    vex.emit(&mut out);
    load.addr.emit(register_low, &mut out);
    Some(out)
}

#[derive(Debug, Clone, Copy)]
pub(super) struct GprMemLoad {
    pub(super) dst: u8,
    pub(super) is_64: bool,
    pub(super) addr: MemAddr,
}

/// Match 64-bit or 32-bit `mov mem, r64/r32` (`[REX] 0x8b ModRM ...`).
pub(super) fn match_mov_mem_to_gpr(bytes: &[u8]) -> Option<GprMemLoad> {
    if bytes.len() < 2 {
        return None;
    }
    let mut index = 0;
    let mut rex = 0u8;
    if (bytes[index] & 0xf0) == 0x40 {
        rex = bytes[index];
        index += 1;
    }
    if *bytes.get(index)? != 0x8b {
        return None;
    }
    index += 1;
    let is_64 = (rex & 0x08) != 0;
    let rex_r = (rex >> 2) & 1;
    let rex_x = (rex >> 1) & 1;
    let rex_b = rex & 1;
    let (reg_low, addr, end) = MemAddr::parse(bytes, index, rex_x, rex_b)?;
    if end != bytes.len() {
        return None;
    }
    Some(GprMemLoad {
        dst: reg_low | (rex_r << 3),
        is_64,
        addr,
    })
}

/// Fold an adjacent reload at the same width. MemAddr rejects RIP-relative
/// operands because the folded instruction can end at a different address.
pub(super) fn try_fold_mov_into_alu_or_cmp(
    region: &[FunctionFragmentInstructionSpan],
    target_index: usize,
    load: GprMemLoad,
    live_gpr_at_end: u16,
    live_after: &[u32],
) -> Option<EncodedInsn16> {
    // A selected two-address operation can include its input copy in
    // the same span. Only consume an exact copy + register ALU pair.
    let mut bytes = region[target_index].bytes.as_slice();
    let copy = if load.is_64
        && bytes.len() >= 6
        && let Some((source, destination)) = match_mov_r64_r64(&bytes[..3])
    {
        if destination == 4
            || destination == load.dst
            || load.addr.gpr_reads() & (1 << destination) != 0
        {
            return None;
        }
        bytes = &bytes[3..];
        Some((source, destination))
    } else {
        None
    };
    let mut index = 0;
    let mut rex = 0u8;
    if index < bytes.len() && (bytes[index] & 0xf0) == 0x40 {
        rex = bytes[index];
        index += 1;
    }
    let is_64 = (rex & 0x08) != 0;
    if is_64 != load.is_64 {
        return None;
    }
    let opcode = *bytes.get(index)?;
    index += 1;
    // Accumulator CMP/TEST omit ModRM. Convert them to the corresponding
    // group opcode and supply the implicit register for the same checks.
    let (opcode, accumulator) = match opcode {
        0x3d => (0x81, Some(0xf8)),
        0xa9 => (0xf7, Some(0xc0)),
        _ => (opcode, None),
    };
    // Keep the original immediate bytes, including sign-extended imm8 forms.
    let immediate_len = match opcode {
        0x0f if *bytes.get(index)? == 0xaf => {
            index += 1;
            0
        }
        0x0f => return None,
        0x6b | 0x83 => 1,
        0x69 | 0x81 | 0xf7 => 4,
        _ => 0,
    };
    let immediate_start = index + usize::from(accumulator.is_none());
    if immediate_start + immediate_len != bytes.len() {
        return None;
    }
    let modrm = accumulator.unwrap_or(bytes[index]);
    if (modrm >> 6) != 3 {
        return None;
    }
    let rex_r = (rex >> 2) & 1;
    let rex_b = rex & 1;
    let register = ((modrm >> 3) & 7) | (rex_r << 3);
    let rm = if accumulator.is_some() {
        0
    } else {
        (modrm & 7) | (rex_b << 3)
    };

    if copy.is_some()
        && !matches!(
            opcode,
            0x01 | 0x03 | 0x09 | 0x0b | 0x21 | 0x23 | 0x29 | 0x2b | 0x31 | 0x33 | 0x0f
        )
    {
        return None;
    }

    // CMP /7 and TEST /0 read the loaded value and write only flags. Their
    // ModRM.reg is an opcode extension, never a destination register.
    let comparison = match opcode {
        0x81 | 0x83 if (register & 7) == 7 => Some((opcode, 7, &bytes[immediate_start..])),
        0xf7 if (register & 7) == 0 => Some((opcode, 0, &bytes[immediate_start..])),
        _ => None,
    };
    if let Some((opcode, extension, immediate)) = comparison {
        if rm != load.dst
            || !gpr_dead_after_or_scan(region, target_index, load.dst, live_gpr_at_end, live_after)
        {
            return None;
        }
        let new_rex_w = u8::from(load.is_64);
        let new_rex = 0x40 | (new_rex_w << 3) | (load.addr.rex_x << 1) | load.addr.rex_b;
        let mut out = EncodedInsn16::empty();
        if new_rex != 0x40 {
            out.push(new_rex);
        }
        out.push(opcode);
        load.addr.emit(extension, &mut out);
        out.extend_from_slice(immediate);
        return Some(out);
    }

    // Determine (lhs/dst, rhs/src) in `lhs OP rhs`.
    let (lhs, mut rhs) = match opcode {
        0x01 | 0x09 | 0x21 | 0x29 | 0x31 | 0x39 | 0x85 | 0x89 => (rm, register),
        0x03 | 0x0b | 0x23 | 0x2b | 0x33 | 0x3b | 0x0f | 0x69 | 0x6b | 0x8b => (register, rm),
        _ => return None,
    };

    let mut out = EncodedInsn16::empty();
    if let Some((source, destination)) = copy {
        if destination != lhs || rhs == destination {
            return None;
        }
        // mov dst, tmp; op dst, other -> mov dst, other; op dst, [mem].
        // The destination and all flags stay the same. SUB cannot commute.
        let mut input = source;
        if input == load.dst && !matches!(opcode, 0x29 | 0x2b) {
            std::mem::swap(&mut input, &mut rhs);
        }
        if input == load.dst {
            return None;
        }
        if input != destination {
            out = encode_mov_r64_r64(input, destination);
        }
    }

    let (new_op, new_register) = match opcode {
        0x89 | 0x8b if rhs == load.dst && lhs != 4 => (0x8b, lhs),
        // TEST has only r/m, reg. Either order computes the same flags.
        0x85 if rhs == load.dst && lhs != rhs => (opcode, lhs),
        0x85 if lhs == load.dst && lhs != rhs => (opcode, rhs),
        // CMP computes lhs - rhs and writes only RFLAGS.
        0x39 | 0x3b => {
            if lhs == rhs {
                return None;
            }
            if rhs == load.dst {
                // `lhs - mem` -> `CMP r, r/m` (`0x3b`)
                (0x3b, lhs)
            } else if lhs == load.dst {
                // `mem - rhs` -> `CMP r/m, r` (`0x39`)
                (0x39, rhs)
            } else {
                return None;
            }
        }
        // Two-operand IMUL reads its destination. Immediate IMUL overwrites it,
        // so the load can also feed its own register in that case.
        0x0f if rhs == load.dst && lhs != load.dst => (opcode, lhs),
        0x69 | 0x6b if rhs == load.dst => (opcode, lhs),
        // `add`/`or`/`and`/`sub`/`xor`: writes `lhs = lhs OP rhs`.
        // Only fold when `rhs == load.dst && lhs != load.dst` so `lhs` remains the destination.
        0x01 | 0x03 if rhs == load.dst && lhs != load.dst => (0x03, lhs),
        0x09 | 0x0b if rhs == load.dst && lhs != load.dst => (0x0b, lhs),
        0x21 | 0x23 if rhs == load.dst && lhs != load.dst => (0x23, lhs),
        0x29 | 0x2b if rhs == load.dst && lhs != load.dst => (0x2b, lhs),
        0x31 | 0x33 if rhs == load.dst && lhs != load.dst => (0x33, lhs),
        _ => return None,
    };

    let replaces_load = (immediate_len != 0 || new_op == 0x8b) && new_register == load.dst;
    if !replaces_load
        && !gpr_dead_after_or_scan(region, target_index, load.dst, live_gpr_at_end, live_after)
    {
        return None;
    }

    let new_rex_w = u8::from(load.is_64);
    let new_rex_r = (new_register >> 3) & 1;
    let new_rex =
        0x40 | (new_rex_w << 3) | (new_rex_r << 2) | (load.addr.rex_x << 1) | load.addr.rex_b;
    if new_rex != 0x40 {
        out.push(new_rex);
    }
    out.push(new_op);
    if new_op == 0x0f {
        out.push(0xaf);
    }
    load.addr.emit(new_register & 7, &mut out);
    out.extend_from_slice(&bytes[index + 1..]);
    Some(out)
}
