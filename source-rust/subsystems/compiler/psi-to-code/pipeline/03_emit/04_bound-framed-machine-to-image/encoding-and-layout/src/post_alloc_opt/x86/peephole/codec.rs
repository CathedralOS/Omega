// x86-64 instruction encoding, decoding, MemAddr/VexPrefix codecs, and liveness helpers.

use super::memory_folds;
use super::vex_simd::{decode_vex_simd_gpr_reads, vex_simd_mem_op_imm_len};
use crate::post_alloc_opt::aarch64::decode::{MemAccess, REG_FLAGS};
use crate::post_alloc_opt::x86::decode::decode_x86_64;
use machine_code::FunctionFragmentInstructionSpan;

/// Fixed-capacity stack buffer for rewritten x86-64 instructions (at most 15 bytes,
/// including two-instruction split lane reloads). Reuses the target span's existing
/// `Vec<u8>` buffer via [`Self::write_into`] so peephole rewrites perform zero
/// temporary heap allocations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct EncodedInsn16 {
    pub(super) bytes: [u8; 16],
    pub(super) len: u8,
}

impl EncodedInsn16 {
    pub(super) const fn empty() -> Self {
        Self {
            bytes: [0; 16],
            len: 0,
        }
    }

    pub(super) fn from_slice(source: &[u8]) -> Self {
        debug_assert!(source.len() <= 16);
        let mut out = Self::empty();
        out.bytes[..source.len()].copy_from_slice(source);
        out.len = source.len() as u8;
        out
    }

    pub(super) fn push(&mut self, byte: u8) {
        let index = usize::from(self.len);
        debug_assert!(index < 16);
        self.bytes[index] = byte;
        self.len += 1;
    }

    pub(super) fn extend_from_slice(&mut self, source: &[u8]) {
        let start = usize::from(self.len);
        let end = start + source.len();
        debug_assert!(end <= 16);
        self.bytes[start..end].copy_from_slice(source);
        self.len = end as u8;
    }

    pub(super) fn len(&self) -> usize {
        usize::from(self.len)
    }

    pub(super) fn as_slice(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }

    pub(super) fn write_into(&self, destination: &mut machine_code::InstructionBytes) {
        destination.clear();
        destination.extend_from_slice(self.as_slice());
    }
}

/// CMOVcc preserves flags. A full-width register self move also preserves
/// the destination for either condition. A 32-bit destination zero-extends
/// and a memory source can fault even when the condition is false.
#[cfg(feature = "elide-self-cmov")]
pub(super) fn is_conditional_self_move64(bytes: &[u8]) -> bool {
    // Canonical REX.W with R and B both clear or both set, no index prefix.
    let [0x48 | 0x4d, 0x0f, 0x40..=0x4f, modrm] = bytes else {
        return false;
    };
    modrm >> 6 == 3 && (modrm >> 3) & 7 == modrm & 7
}

pub(super) fn next_non_empty(
    region: &[FunctionFragmentInstructionSpan],
    start: usize,
) -> Option<usize> {
    region[start..]
        .iter()
        .position(|row| !row.bytes.is_empty())
        .map(|offset| start + offset)
}

/// Forward-scanning cursor tracking the next instruction in `region` that
/// either reads, writes, or acts as a barrier for `RFLAGS`. Keeps `RFLAGS`
/// liveness checks linear across the whole region with zero allocations.
#[derive(Default)]
pub(super) struct FlagsLivenessCursor {
    pub(super) valid: bool, // Must be cleared whenever any instruction in `region` is mutated.
    scan_start: usize, // Start index of the cached scan; queries inside `scan_start..=next_event` hit the cache.
    next_event: usize, // Index of the first flag read/write/barrier at or after `scan_start` (or `region.len()`).
    dead_before_event: bool, // True iff `next_event` overwrites `RFLAGS` before any read (or `flags_dead_at_end` at end).
}

impl FlagsLivenessCursor {
    /// Returns `true` if `RFLAGS` is unconditionally overwritten by some later
    /// instruction in `region[start..]` before any instruction that reads
    /// `RFLAGS` or is a scheduling barrier.
    pub(super) fn is_dead_from(
        &mut self,
        region: &[FunctionFragmentInstructionSpan],
        start: usize,
        flags_dead_at_end: bool,
    ) -> bool {
        if self.valid && start >= self.scan_start && start <= self.next_event {
            return self.dead_before_event;
        }
        self.valid = true;
        self.scan_start = start;
        for (offset, row) in region[start..].iter().enumerate() {
            if row.bytes.is_empty() {
                continue;
            }
            let decoded = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
            if decoded.is_barrier {
                if row.bytes.as_slice() == [0xc5, 0xf8, 0x77]
                    || decode_vex_simd_gpr_reads(&row.bytes).is_some()
                {
                    continue;
                }
                self.next_event = start + offset;
                self.dead_before_event = false;
                return false;
            }
            if (decoded.reads & REG_FLAGS) != 0 {
                self.next_event = start + offset;
                self.dead_before_event = false;
                return false;
            }
            if (decoded.writes & REG_FLAGS) != 0 {
                self.next_event = start + offset;
                self.dead_before_event = true;
                return true;
            }
        }
        self.next_event = region.len();
        self.dead_before_event = flags_dead_at_end;
        flags_dead_at_end
    }
}

#[derive(Debug, Clone, Copy)]
pub(super) enum KnownFlagOp {
    /// Exact pure register-only `cmp`/`test` instruction and its GPR dependencies.
    ExactRegCmpOrTest {
        len: u8,
        bytes: [u8; 15],
        dep_gprs: u16,
    },
    Result {
        register: u8,
        wide: bool,
        logical: bool,
    },
}

impl KnownFlagOp {
    pub(super) fn dep_gprs(&self) -> u16 {
        match *self {
            Self::ExactRegCmpOrTest { dep_gprs, .. } => dep_gprs,
            Self::Result { register, .. } => 1u16 << register,
        }
    }
}

/// Match a pure register-only `cmp` or `test` instruction (`mod == 3`, no memory
/// operands) and return the bitmask of GPRs it depends on.
pub(super) fn match_pure_reg_cmp_or_test(bytes: &[u8]) -> Option<u16> {
    if bytes.len() < 2 || bytes[0] == 0x66 {
        return None;
    }
    let mut index = 0;
    let mut rex = 0u8;
    if (bytes[index] & 0xf0) == 0x40 {
        rex = bytes[index];
        index += 1;
        if index >= bytes.len() {
            return None;
        }
    }
    let rex_r = ((rex >> 2) & 1) << 3;
    let rex_x = (rex >> 1) & 1;
    let rex_b = (rex & 1) << 3;
    if rex_x != 0 {
        return None;
    }
    let opcode = bytes[index];
    index += 1;
    let modrm = *bytes.get(index)?;
    index += 1;
    if (modrm >> 6) != 3 {
        return None;
    }
    let register_low = (modrm >> 3) & 7;
    let rm = (modrm & 7) | rex_b;
    match opcode {
        // `cmp r, r` (`0x39`, `0x3b`) and `test r, r` (`0x85`)
        0x39 | 0x3b | 0x85 if index == bytes.len() => {
            let register = register_low | rex_r;
            Some((1u16 << register) | (1u16 << rm))
        }
        // `cmp r, imm8` (`0x83 /7`)
        0x83 if register_low == 7 && rex_r == 0 && index + 1 == bytes.len() => Some(1u16 << rm),
        // `cmp r, imm32` (`0x81 /7`)
        0x81 if register_low == 7 && rex_r == 0 && index + 4 == bytes.len() => Some(1u16 << rm),
        // `test r8, imm8` (`0xf6 /0`)
        0xf6 if register_low == 0
            && rex_r == 0
            && index + 1 == bytes.len()
            && (rex != 0 || rm < 4) =>
        {
            Some(1u16 << rm)
        }
        // `test r32/r64, imm32` (`0xf7 /0`)
        0xf7 if register_low == 0 && rex_r == 0 && index + 4 == bytes.len() => Some(1u16 << rm),
        _ => None,
    }
}

/// Match 64-bit `mov %src, %dst` (`REX.W 0x89|0x8b modrm(mod=3)`), returning `(src, dst)`.
pub(super) fn match_mov_r64_r64(bytes: &[u8]) -> Option<(u8, u8)> {
    if bytes.len() != 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xfa) != 0x48 {
        return None;
    }
    let opcode = bytes[1];
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let register = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    let rm = (modrm & 7) | ((rex & 1) << 3);
    match opcode {
        0x89 => Some((register, rm)),
        0x8b => Some((rm, register)),
        _ => None,
    }
}

/// Match 64-bit `and $imm, %dst` (`REX.W 0x83 /4 imm8` or `REX.W 0x81 /4 imm32`),
/// returning `(dst, sign_extended_imm32)`.
pub(super) fn match_and64_imm(bytes: &[u8]) -> Option<(u8, i32)> {
    if bytes.len() < 4 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xfe) != 0x48 {
        return None;
    }
    let opcode = bytes[1];
    let modrm = bytes[2];
    if (modrm >> 6) != 3 || ((modrm >> 3) & 7) != 4 {
        return None;
    }
    let destination = (modrm & 7) | ((rex & 1) << 3);
    match opcode {
        0x83 if bytes.len() == 4 => Some((destination, i32::from(bytes[3] as i8))),
        0x81 if bytes.len() == 7 => {
            let immediate = i32::from_le_bytes([bytes[3], bytes[4], bytes[5], bytes[6]]);
            Some((destination, immediate))
        }
        _ => None,
    }
}

/// Match 64-bit `and %src, %dst` (`REX.W 0x21|0x23 modrm(mod=3)`), returning `(dst, src)`.
pub(super) fn match_and64_reg_reg(bytes: &[u8]) -> Option<(u8, u8)> {
    if bytes.len() != 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xfa) != 0x48 {
        return None;
    }
    let opcode = bytes[1];
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let register = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    let rm = (modrm & 7) | ((rex & 1) << 3);
    match opcode {
        0x21 => Some((rm, register)),
        0x23 => Some((register, rm)),
        _ => None,
    }
}

/// Encode `test $imm, %reg` with bit-identical SF/ZF/PF/CF/OF to 64-bit `and $imm, %reg`.
/// Uses 3–4 byte `testb $imm8, %r8` for `0..=0x7f` (bit 7 == 0 so SF == 0 in both 8-bit
/// and 64-bit widths) and 7-byte `testq $imm32, %r64` otherwise.
pub(super) fn encode_test64_imm(
    register: u8,
    immediate: i32,
    instruction_bytes: &mut machine_code::InstructionBytes,
) {
    instruction_bytes.clear();
    let low = register & 7;
    if (0..=0x7f).contains(&immediate) {
        if register >= 8 {
            instruction_bytes.push(0x41);
        } else if register >= 4 {
            instruction_bytes.push(0x40);
        }
        instruction_bytes.extend_from_slice(&[0xf6, 0xc0 | low, immediate as u8]);
    } else {
        let rex = 0x48 | ((register >> 3) & 1);
        instruction_bytes.extend_from_slice(&[rex, 0xf7, 0xc0 | low]);
        instruction_bytes.extend_from_slice(&immediate.to_le_bytes());
    }
}

/// Encode `testq %a, %b` (`REX.W 0x85 /r`).
pub(super) fn encode_test64_reg(
    left: u8,
    right: u8,
    instruction_bytes: &mut machine_code::InstructionBytes,
) {
    let rex = 0x48 | (((left >> 3) & 1) << 2) | ((right >> 3) & 1);
    let modrm = 0xc0 | ((left & 7) << 3) | (right & 7);
    instruction_bytes.clear();
    instruction_bytes.extend_from_slice(&[rex, 0x85, modrm]);
}

/// Use the exact decoder for operand direction, memory addressing and REX.
pub(super) fn scalar_result_flags(bytes: &[u8]) -> Option<KnownFlagOp> {
    let (wide, instruction) = scalar_operands(bytes);
    let logical = match instruction {
        [0x09 | 0x0b | 0x21 | 0x23 | 0x25 | 0x31 | 0x33, ..] => true,
        [0x01 | 0x03 | 0x29 | 0x2b, ..] => false,
        [0x81 | 0x83, operands, ..] => match (operands >> 3) & 7 {
            1 | 4 | 6 => true,
            0 | 5 => false,
            _ => return None,
        },
        _ => return None,
    };
    let decoded = decode_x86_64(bytes);
    let written = decoded.writes as u16;
    if decoded.is_barrier
        || matches!(decoded.mem, MemAccess::ReadModifyWrite(_))
        || !written.is_power_of_two()
        || decoded.writes & REG_FLAGS == 0
    {
        return None;
    }
    Some(KnownFlagOp::Result {
        register: written.trailing_zeros() as u8,
        wide,
        logical,
    })
}

/// Match BMI1 `blsr dst, src` (`VEX.NDD.LZ.0F38.W1 F3 /1`) and return `dst`.
pub(super) fn match_bmi1_blsr_dst(bytes: &[u8]) -> Option<u8> {
    let &[0xc4, map, control, 0xf3, operands] = bytes else {
        return None;
    };
    if (map & 0x1f) == 2
        && (control & 0x87) == 0x80
        && (operands >> 6) == 3
        && ((operands >> 3) & 7) == 1
    {
        Some((!control >> 3) & 15)
    } else {
        None
    }
}

/// True iff all subsequent readers of `RFLAGS` read only `ZF` (`E`/`NE`),
/// which BMI1 `blsr` sets identically to `test dst, dst` (leaving `PF` undefined).
pub(super) fn blsr_zf_suffices(
    following: &[FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    final_branch: Option<&[u8]>,
) -> bool {
    let is_zf_only = |opcode: u8| matches!(opcode & 15, 4 | 5);
    for row in following {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_x86_64(&row.bytes);
        if decoded.is_barrier {
            return false;
        }
        if decoded.reads & REG_FLAGS != 0 {
            let (_, instruction) = scalar_operands(&row.bytes);
            if !matches!(instruction, [0x0f, condition @ (0x40..=0x4f | 0x90..=0x9f), _] if is_zf_only(*condition))
            {
                return false;
            }
        }
        if decoded.writes & REG_FLAGS != 0 {
            return true;
        }
    }
    if flags_dead_at_end {
        return true;
    }
    let Some(branch) = final_branch else {
        return false;
    };
    match branch {
        [condition @ 0x70..=0x7f, ..] => is_zf_only(*condition),
        [0x0f, condition @ 0x80..=0x8f, ..] => is_zf_only(*condition),
        _ => false,
    }
}

/// Match `test r64, r64` (`REX.W 0x85 /r` with `mod == 3 && reg == rm`).
pub(super) fn match_test_r64_self(bytes: &[u8]) -> Option<u8> {
    if bytes.len() != 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 || bytes[1] != 0x85 {
        return None;
    }
    let rex_r = ((rex >> 2) & 1) << 3;
    let rex_x = (rex >> 1) & 1;
    let rex_b = (rex & 1) << 3;
    if rex_x != 0 {
        return None;
    }
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let register = ((modrm >> 3) & 7) | rex_r;
    let rm = (modrm & 7) | rex_b;
    if register == rm { Some(register) } else { None }
}

pub(super) fn dword_copy(bytes: &[u8]) -> Option<(u8, u8)> {
    let (prefix, instruction) = match bytes {
        [prefix @ (0x40 | 0x41 | 0x44 | 0x45), instruction @ ..] => (*prefix, instruction),
        _ => (0, bytes),
    };
    let [opcode @ (0x89 | 0x8b), operands @ 0xc0..=0xff] = instruction else {
        return None;
    };
    let register = ((operands >> 3) & 7) | ((prefix & 4) << 1);
    let other = (operands & 7) | ((prefix & 1) << 3);
    Some(if *opcode == 0x89 {
        (register, other)
    } else {
        (other, register)
    })
}

pub(super) fn match_mov_r32_self(bytes: &[u8]) -> Option<u8> {
    let (source, destination) = dword_copy(bytes)?;
    (source == destination).then_some(destination)
}

/// Returns `true` if `bytes` writes a 32-bit (zero-extended to 64-bit) result into `dst`
/// (`0..15`), making an immediately following `mov %r32, %r32` a dead NOP.
pub(super) fn writes_zero_extended_u32_to(bytes: &[u8], destination: u8) -> bool {
    if bytes.is_empty() || bytes[0] == 0x66 || decode_x86_64(bytes).is_barrier {
        return false;
    }
    let mut index = 0;
    let mut rex = 0u8;
    if (bytes[index] & 0xf0) == 0x40 {
        rex = bytes[index];
        index += 1;
        if index >= bytes.len() {
            return false;
        }
    }
    let rex_w = (rex >> 3) & 1;
    let rex_r = ((rex >> 2) & 1) << 3;
    let rex_x = (rex >> 1) & 1;
    let rex_b = (rex & 1) << 3;
    let opcode = bytes[index];
    index += 1;

    // `movzbl` (`0x0f 0xb6`) / `movzwl` (`0x0f 0xb7`) always zero-extend to 64 bits
    // regardless of `REX.W`.
    if opcode == 0x0f {
        let Some(&second_opcode) = bytes.get(index) else {
            return false;
        };
        index += 1;
        if matches!(second_opcode, 0xb6 | 0xb7) {
            let Some(&modrm) = bytes.get(index) else {
                return false;
            };
            let register = ((modrm >> 3) & 7) | rex_r;
            return register == destination;
        }
        // IMUL and MOVSX into r32 both clear bits 63:32.
        if matches!(second_opcode, 0xaf | 0xbe | 0xbf) && rex_w == 0 {
            let Some(&modrm) = bytes.get(index) else {
                return false;
            };
            let register = ((modrm >> 3) & 7) | rex_r;
            return register == destination;
        }
        return false;
    }

    // All remaining forms require 32-bit operand size (`REX.W == 0`).
    if rex_w != 0 {
        return false;
    }

    // `mov r32, imm32` (`0xb8..=0xbf`)
    if (0xb8..=0xbf).contains(&opcode) {
        return rex_x == 0 && bytes.len() == index + 4 && ((opcode - 0xb8) | rex_b) == destination;
    }

    let Some(&modrm) = bytes.get(index) else {
        return false;
    };
    let mode = modrm >> 6;
    let register = ((modrm >> 3) & 7) | rex_r;
    let rm = (modrm & 7) | rex_b;

    match opcode {
        0x25 => destination == 0,
        0xd1 => mode == 3 && rm == destination,
        // MOV, LEA, ALU and IMUL with the destination in ModRM.reg.
        0x8b | 0x8d | 0x03 | 0x0b | 0x23 | 0x2b | 0x33 | 0x69 | 0x6b => register == destination,
        // `mov r/m32, r32`, 32-bit ALU `r/m32, r32` (register destination only)
        0x89 | 0x01 | 0x09 | 0x21 | 0x29 | 0x31 => mode == 3 && rm == destination,
        // 32-bit immediate ALU (`0x81`/`0x83`, subop != 7 [cmp]) and shifts (`0xc1`, subop in 4|5|7)
        0x81 | 0x83 => mode == 3 && ((modrm >> 3) & 7) != 7 && rm == destination,
        0xc1 => {
            mode == 3
                && matches!((modrm >> 3) & 7, 4 | 5 | 7)
                && rm == destination
                && bytes.get(index + 1).is_some_and(|&count| (count & 31) != 0)
        }
        _ => false,
    }
}

/// Match `mov $imm, %r` (`mov r32, imm32`, `movq $imm32, r64`, or `movabs $imm64, r64`),
/// returning `(dst, exact_64bit_value)`. None of these modify `RFLAGS`.
pub(super) fn match_mov_imm_to_gpr(bytes: &[u8]) -> Option<(u8, u64)> {
    match bytes {
        [opcode @ 0xb8..=0xbf, b0, b1, b2, b3] => Some((
            opcode - 0xb8,
            u64::from(u32::from_le_bytes([*b0, *b1, *b2, *b3])),
        )),
        [0x41, opcode @ 0xb8..=0xbf, b0, b1, b2, b3] => Some((
            8 + (opcode - 0xb8),
            u64::from(u32::from_le_bytes([*b0, *b1, *b2, *b3])),
        )),
        [rex @ (0x48 | 0x49), 0xc7, modrm, b0, b1, b2, b3]
            if (*modrm >> 6) == 3 && ((*modrm >> 3) & 7) == 0 =>
        {
            let destination = (modrm & 7) | ((rex & 1) << 3);
            let immediate = i64::from(i32::from_le_bytes([*b0, *b1, *b2, *b3])) as u64;
            Some((destination, immediate))
        }
        [
            rex @ (0x48 | 0x49),
            opcode @ 0xb8..=0xbf,
            b0,
            b1,
            b2,
            b3,
            b4,
            b5,
            b6,
            b7,
        ] => {
            let destination = (opcode - 0xb8) | ((rex & 1) << 3);
            let immediate = u64::from_le_bytes([*b0, *b1, *b2, *b3, *b4, *b5, *b6, *b7]);
            Some((destination, immediate))
        }
        _ => None,
    }
}

/// Match `xor %r32, %r32` (`[0x45]? 0x31|0x33 modrm(mod=3, reg==rm)`).
pub(super) fn match_xor_r32_self(bytes: &[u8]) -> Option<u8> {
    let (rex_r, rex_b, modrm) = match bytes {
        [0x31 | 0x33, modrm_byte] => (0u8, 0u8, *modrm_byte),
        [0x45, 0x31 | 0x33, modrm_byte] => (8u8, 8u8, *modrm_byte),
        _ => return None,
    };
    if (modrm >> 6) != 3 {
        return None;
    }
    let register = ((modrm >> 3) & 7) | rex_r;
    let rm = (modrm & 7) | rex_b;
    if register == rm { Some(register) } else { None }
}

pub(super) fn encode_mov_r64_r64(source: u8, destination: u8) -> EncodedInsn16 {
    encode_gpr_copy(source, destination, true)
}

pub(super) fn encode_gpr_copy(source: u8, destination: u8, wide: bool) -> EncodedInsn16 {
    let rex = 0x40 | (u8::from(wide) << 3) | (((source >> 3) & 1) << 2) | ((destination >> 3) & 1);
    let modrm = 0xc0 | ((source & 7) << 3) | (destination & 7);
    EncodedInsn16::from_slice(&[rex, 0x89, modrm][usize::from(rex == 0x40)..])
}

pub(super) fn encode_lea_base_disp(destination: u8, base: u8, disp: i32) -> EncodedInsn16 {
    let rex = 0x48 | (((destination >> 3) & 1) << 2) | ((base >> 3) & 1);
    let base_low = base & 7;
    let needs_sib = base_low == 4;
    let mut out = EncodedInsn16::empty();
    out.push(rex);
    out.push(0x8d);
    if disp == 0 && base_low != 5 {
        out.push(((destination & 7) << 3) | base_low);
        if needs_sib {
            out.push(0x24);
        }
    } else if let Ok(disp8) = i8::try_from(disp) {
        out.push(0x40 | ((destination & 7) << 3) | base_low);
        if needs_sib {
            out.push(0x24);
        }
        out.push(disp8 as u8);
    } else {
        out.push(0x80 | ((destination & 7) << 3) | base_low);
        if needs_sib {
            out.push(0x24);
        }
        out.extend_from_slice(&disp.to_le_bytes());
    }
    out
}

pub(super) fn encode_lea_base_index1(destination: u8, base: u8, index: u8) -> EncodedInsn16 {
    debug_assert_ne!(index, 4, "rsp cannot be a SIB index register");
    let rex =
        0x48 | (((destination >> 3) & 1) << 2) | (((index >> 3) & 1) << 1) | ((base >> 3) & 1);
    let sib = ((index & 7) << 3) | (base & 7);
    if (base & 7) == 5 {
        EncodedInsn16::from_slice(&[rex, 0x8d, 0x40 | ((destination & 7) << 3) | 4, sib, 0x00])
    } else {
        EncodedInsn16::from_slice(&[rex, 0x8d, ((destination & 7) << 3) | 4, sib])
    }
}

pub(super) fn encode_lea_scaled_index(destination: u8, index: u8, shift: u8) -> EncodedInsn16 {
    debug_assert_ne!(index, 4, "rsp cannot be a SIB index register");
    debug_assert!(matches!(shift, 2 | 3));
    let rex = 0x48 | (((destination >> 3) & 1) << 2) | (((index >> 3) & 1) << 1);
    let modrm = ((destination & 7) << 3) | 4;
    let sib = (shift << 6) | ((index & 7) << 3) | 5;
    EncodedInsn16::from_slice(&[rex, 0x8d, modrm, sib, 0, 0, 0, 0])
}

pub(super) fn encode_xor_r32_self(
    register: u8,
    instruction_bytes: &mut machine_code::InstructionBytes,
) {
    let low = register & 7;
    let modrm = 0xc0 | (low << 3) | low;
    instruction_bytes.clear();
    if register >= 8 {
        instruction_bytes.extend_from_slice(&[0x45, 0x31, modrm]);
    } else {
        instruction_bytes.extend_from_slice(&[0x31, modrm]);
    }
}

/// Match `sete r8` (`[0x40|0x41]? 0x0f 0x94 /0` with `mod == 3`).
pub(super) fn match_sete_r8(bytes: &[u8]) -> Option<u8> {
    match_setcc_r8(bytes, 0x94)
}
pub(super) fn match_setcc_r8(bytes: &[u8], opcode: u8) -> Option<u8> {
    let (rex_b, rest) = match bytes {
        [0x0f, op, modrm] if *op == opcode => (0u8, *modrm),
        [rex @ (0x40 | 0x41), 0x0f, op, modrm] if *op == opcode => ((rex & 1) << 3, *modrm),
        _ => return None,
    };
    if (rest >> 6) != 3 || ((rest >> 3) & 7) != 0 {
        return None;
    }
    let register = (rest & 7) | rex_b;
    // Without REX, rm 4..7 refers to ah/ch/dh/bh; only match spl/bpl/sil/dil with REX.
    if bytes.len() == 3 && register >= 4 {
        return None;
    }
    Some(register)
}

pub(super) fn flip_sete_to_setne(bytes: &mut [u8]) {
    if bytes.len() == 3 {
        bytes[1] = 0x95;
    } else if bytes.len() == 4 {
        bytes[2] = 0x95;
    }
}

/// Match `movzbl r8, r32` where source and destination are the same register `target`.
pub(super) fn match_movzbl_same_reg(bytes: &[u8], target: u8) -> bool {
    match_movzx_same_reg(bytes, target, 0xb6)
}

pub(super) fn match_movzwl_same_reg(bytes: &[u8], target: u8) -> bool {
    match_movzx_same_reg(bytes, target, 0xb7)
}

pub(super) fn match_movzx_same_reg(bytes: &[u8], target: u8, opcode: u8) -> bool {
    let operands = 0xc0 | ((target & 7) << 3) | (target & 7);
    let prefix = if target < 8 { 0x40 } else { 0x45 };
    bytes == [prefix, 0x0f, opcode, operands]
        || (target < 8 && (opcode != 0xb6 || target < 4) && bytes == [0x0f, opcode, operands])
}

/// Parsed x86-64 non-RIP-relative memory operand (`ModRM` + optional `SIB` + optional `disp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::post_alloc_opt::x86) struct MemAddr {
    pub(in crate::post_alloc_opt::x86) rex_x: u8, // 0 or 1
    pub(in crate::post_alloc_opt::x86) rex_b: u8, // 0 or 1
    pub(in crate::post_alloc_opt::x86) mod_bits: u8, // 0, 1, or 2 (never 3)
    pub(in crate::post_alloc_opt::x86) rm_low: u8, // 0..=7 (never mod==0 && rm_low==5)
    pub(in crate::post_alloc_opt::x86) sib: Option<u8>, // Some(sib) iff rm_low == 4
    pub(in crate::post_alloc_opt::x86) disp_len: u8, // 0, 1, or 4
    pub(in crate::post_alloc_opt::x86) disp: [u8; 4], // little-endian displacement bytes
}

impl MemAddr {
    /// Parse a non-RIP-relative memory operand starting at `bytes[modrm_idx]`.
    /// Returns `(reg_low, addr, end_idx)`.
    pub(in crate::post_alloc_opt::x86) fn parse(
        bytes: &[u8],
        modrm_index: usize,
        rex_x: u8,
        rex_b: u8,
    ) -> Option<(u8, Self, usize)> {
        let modrm = *bytes.get(modrm_index)?;
        let mod_bits = modrm >> 6;
        if mod_bits == 3 {
            return None;
        }
        let register_low = (modrm >> 3) & 7;
        let rm_low = modrm & 7;
        // Reject RIP-relative (`mod == 0 && rm == 5`).
        if mod_bits == 0 && rm_low == 5 {
            return None;
        }
        let mut index = modrm_index + 1;
        let (sib, disp_len) = if rm_low == 4 {
            let sib_byte = *bytes.get(index)?;
            index += 1;
            let base_low = sib_byte & 7;
            let disp_byte_count = match mod_bits {
                0 if base_low == 5 => 4,
                0 => 0,
                1 => 1,
                2 => 4,
                _ => return None,
            };
            (Some(sib_byte), disp_byte_count)
        } else {
            let disp_byte_count = match mod_bits {
                0 => 0,
                1 => 1,
                2 => 4,
                _ => return None,
            };
            (None, disp_byte_count)
        };
        let mut disp = [0u8; 4];
        if disp_len > 0 {
            let slice = bytes.get(index..index + usize::from(disp_len))?;
            disp[..usize::from(disp_len)].copy_from_slice(slice);
            index += usize::from(disp_len);
        }
        Some((
            register_low,
            Self {
                rex_x: rex_x & 1,
                rex_b: rex_b & 1,
                mod_bits,
                rm_low,
                sib,
                disp_len,
                disp,
            },
            index,
        ))
    }

    /// Returns `Some(base_reg)` iff this addressing mode is an exact zero-displacement,
    /// index-free `(%base_reg)` access.
    pub(super) fn zero_disp_base_only(&self) -> Option<u8> {
        match (self.mod_bits, self.rm_low, self.sib) {
            // Direct `(%base)` where base_low != 4, 5.
            (0, rm, None) if rm != 4 && rm != 5 && self.rex_x == 0 && self.disp_len == 0 => {
                Some(rm | (self.rex_b << 3))
            }
            // `(%rsp)` or `(%r12)` via SIB `0x24` (scale=0, index=4=none, base=4).
            (0, 4, Some(0x24)) if self.rex_x == 0 && self.disp_len == 0 => {
                Some(4 | (self.rex_b << 3))
            }
            // `0(%rbp)` or `0(%r13)` via mod=1, disp8=0.
            (1, 5, None) if self.rex_x == 0 && self.disp_len == 1 && self.disp[0] == 0 => {
                Some(5 | (self.rex_b << 3))
            }
            _ => None,
        }
    }

    /// Bitmask of GPRs (`0..15`) read by this memory operand.
    pub(in crate::post_alloc_opt::x86) fn gpr_reads(&self) -> u16 {
        if let Some(sib) = self.sib {
            let base_low = sib & 7;
            let index_low = (sib >> 3) & 7;
            let mut mask = 0u16;
            if !(self.mod_bits == 0 && base_low == 5) {
                let base = base_low | (self.rex_b << 3);
                mask |= 1u16 << base;
            }
            let index = index_low | (self.rex_x << 3);
            if index != 4 {
                mask |= 1u16 << index;
            }
            mask
        } else {
            let base = self.rm_low | (self.rex_b << 3);
            1u16 << base
        }
    }

    /// Replace every occurrence of GPR `from` (`0..15`) in this addressing mode's
    /// base and/or index register with `to`. Returns `None` if `from` does not appear
    /// or if substituting `to` into a SIB index would require `%rsp` (`to == 4`).
    pub(super) fn replace_gpr(&self, from: u8, to: u8) -> Option<Self> {
        if let Some(sib) = self.sib {
            let scale = sib & 0xc0;
            let base_low = sib & 7;
            let index_low = (sib >> 3) & 7;
            let has_base = !(self.mod_bits == 0 && base_low == 5);
            let old_base = base_low | (self.rex_b << 3);
            let old_index = index_low | (self.rex_x << 3);
            let has_index = old_index != 4;

            let replace_base = has_base && old_base == from;
            let replace_index = has_index && old_index == from;
            if !replace_base && !replace_index {
                return None;
            }
            if replace_index && to == 4 {
                return None;
            }
            let new_base = if replace_base { to } else { old_base };
            let new_index = if replace_index { to } else { old_index };
            let new_rex_b = if has_base {
                (new_base >> 3) & 1
            } else {
                self.rex_b
            };
            let new_rex_x = if has_index { (new_index >> 3) & 1 } else { 0 };
            let new_base_low = if has_base { new_base & 7 } else { 5 };
            let new_index_low = if has_index { new_index & 7 } else { 4 };
            let new_sib = scale | (new_index_low << 3) | new_base_low;
            let (mod_bits, disp_len, disp) = if has_base && new_base_low == 5 && self.mod_bits == 0
            {
                (1u8, 1u8, [0u8; 4])
            } else {
                (self.mod_bits, self.disp_len, self.disp)
            };
            Some(Self {
                rex_x: new_rex_x,
                rex_b: new_rex_b,
                mod_bits,
                rm_low: 4,
                sib: Some(new_sib),
                disp_len,
                disp,
            })
        } else {
            let old_base = self.rm_low | (self.rex_b << 3);
            if old_base != from {
                return None;
            }
            let new_base_low = to & 7;
            let new_rex_b = (to >> 3) & 1;
            let sib = if new_base_low == 4 { Some(0x24) } else { None };
            let (mod_bits, disp_len, disp) = if new_base_low == 5 && self.mod_bits == 0 {
                (1u8, 1u8, [0u8; 4])
            } else {
                (self.mod_bits, self.disp_len, self.disp)
            };
            Some(Self {
                rex_x: 0,
                rex_b: new_rex_b,
                mod_bits,
                rm_low: new_base_low,
                sib,
                disp_len,
                disp,
            })
        }
    }

    pub(super) fn emit(&self, register_low: u8, encoded_instruction: &mut EncodedInsn16) {
        encoded_instruction
            .push((self.mod_bits << 6) | ((register_low & 7) << 3) | (self.rm_low & 7));
        if let Some(sib) = self.sib {
            encoded_instruction.push(sib);
        }
        if self.disp_len > 0 {
            encoded_instruction.extend_from_slice(&self.disp[..usize::from(self.disp_len)]);
        }
    }
}

/// Canonical VEX or unmasked, full-tuple EVEX prefix.
#[derive(Debug, Clone, Copy)]
pub(in crate::post_alloc_opt::x86) struct VexPrefix {
    pub(in crate::post_alloc_opt::x86) evex: bool,
    /// Logical register extension R + 2*R' (EVEX bits 7 and 4).
    pub(in crate::post_alloc_opt::x86) r: u8,
    /// Logical REX.X bit (`0` or `1`, non-inverted).
    pub(in crate::post_alloc_opt::x86) x: u8,
    /// Logical REX.B bit (`0` or `1`, non-inverted).
    pub(in crate::post_alloc_opt::x86) b: u8,
    /// Opcode map (`1` = `0F`, `2` = `0F38`, `3` = `0F3A`).
    pub(in crate::post_alloc_opt::x86) map: u8,
    /// VEX.W bit (`0` or `1`).
    pub(in crate::post_alloc_opt::x86) w: u8,
    /// Logical source register encoded in `vvvv` (`0..=31`, non-inverted).
    pub(in crate::post_alloc_opt::x86) vvvv: u8,
    /// Vector length (`0` = 128-bit, `1` = 256-bit, `2` = 512-bit).
    pub(in crate::post_alloc_opt::x86) l: u8,
    /// Implied legacy prefix (`0` = none, `1` = `66`, `2` = `F3`, `3` = `F2`).
    pub(in crate::post_alloc_opt::x86) pp: u8,
    /// Opcode byte immediately following the VEX prefix.
    pub(in crate::post_alloc_opt::x86) opcode: u8,
    /// Index of the `ModRM` byte in the instruction slice.
    pub(in crate::post_alloc_opt::x86) modrm_idx: usize,
}

impl VexPrefix {
    pub(in crate::post_alloc_opt::x86) fn rm_register(self, modrm: u8) -> u8 {
        debug_assert_eq!(modrm >> 6, 3);
        (modrm & 7) | (self.b << 3) | if self.evex { self.x << 4 } else { 0 }
    }

    pub(in crate::post_alloc_opt::x86) fn vector_bytes(self) -> u8 {
        16 << self.l
    }

    // Keep the EVEX whitelist separate: identical VEX opcode bytes can
    // designate mask destinations, scalar tuples or GPR operands in EVEX.
    pub(super) fn supported_evex(self) -> bool {
        match (self.map, self.opcode, self.pp) {
            (1, 0x10 | 0x11 | 0x28 | 0x29, 0 | 1) => self.w == self.pp && self.vvvv == 0,
            (1, 0x6f | 0x7f, 1..=3) => self.vvvv == 0,
            (1, 0x58 | 0x59 | 0x5c..=0x5f, 0 | 1) => self.w == self.pp,
            (1, opcode, 1) if memory_folds::evex_packed_integer(opcode) => true,
            (1, 0xfe | 0xfa, 1) => self.w == 0,
            (1, 0xd4 | 0xfb, 1) => self.w == 1,
            _ => self.packed_fma(),
        }
    }

    pub(in crate::post_alloc_opt::x86) fn packed_fma(self) -> bool {
        self.map == 2
            && self.pp == 1
            // 132, 213 and 231 opcodes share the same packed forms.
            && matches!(self.opcode >> 4, 9..=11)
            && matches!(self.opcode & 0xf, 6..=8 | 10 | 12 | 14)
    }

    // Outer None means unknown effects. Inner None means register-only SIMD.
    pub(super) fn simd_operand(self, bytes: &[u8]) -> Option<Option<MemAddr>> {
        let immediate = usize::from(self.immediate_len()?);
        if bytes[self.modrm_idx] >> 6 == 3 {
            // GPR transfers and memory-only encodings.
            if self.map == 1 && matches!(self.opcode, 0x13 | 0x17 | 0x6e | 0x7e | 0xe7) {
                return None;
            }
            return (self.modrm_idx + 1 + immediate == bytes.len()).then_some(None);
        }
        let (_, address, end) = MemAddr::parse(bytes, self.modrm_idx, self.x, self.b)?;
        (end + immediate == bytes.len()).then_some(Some(address))
    }

    pub(super) fn immediate_len(self) -> Option<u8> {
        if self.evex || self.packed_fma() {
            Some(0)
        } else {
            vex_simd_mem_op_imm_len(self.map, self.pp, self.opcode)
        }
    }

    pub(in crate::post_alloc_opt::x86) fn parse(bytes: &[u8]) -> Option<Self> {
        match *bytes.first()? {
            0x62 => {
                let &[_, p0, p1, p2, opcode, _, ..] = bytes else {
                    return None;
                };
                let mask = p2 & 7;
                let zeroing = p2 & 0x80 != 0;
                let broadcast_or_rounding = p2 & 0x10 != 0;
                let length = (p2 >> 5) & 3;
                if p0 & 0x0c != 0
                    || p1 & 4 == 0
                    || mask != 0
                    || zeroing
                    || broadcast_or_rounding
                    || length == 3
                {
                    return None;
                }
                let prefix = Self {
                    evex: true,
                    r: (!p0 >> 7) | ((!p0 >> 3) & 2),
                    x: (!p0 >> 6) & 1,
                    b: (!p0 >> 5) & 1,
                    map: p0 & 3,
                    w: p1 >> 7,
                    vvvv: ((!p1 >> 3) & 15) | ((!p2 & 8) << 1),
                    l: length,
                    pp: p1 & 3,
                    opcode,
                    modrm_idx: 5,
                };
                prefix.supported_evex().then_some(prefix)
            }
            0xc5 => {
                if bytes.len() < 4 {
                    return None;
                }
                let b1 = bytes[1];
                Some(Self {
                    evex: false,
                    r: ((b1 >> 7) & 1) ^ 1,
                    x: 0,
                    b: 0,
                    map: 1,
                    w: 0,
                    vvvv: ((b1 >> 3) & 0x0f) ^ 0x0f,
                    l: (b1 >> 2) & 1,
                    pp: b1 & 3,
                    opcode: bytes[2],
                    modrm_idx: 3,
                })
            }
            0xc4 => {
                if bytes.len() < 5 {
                    return None;
                }
                let b1 = bytes[1];
                let b2 = bytes[2];
                let map = b1 & 0x1f;
                if !matches!(map, 1..=3) {
                    return None;
                }
                Some(Self {
                    evex: false,
                    r: ((b1 >> 7) & 1) ^ 1,
                    x: ((b1 >> 6) & 1) ^ 1,
                    b: ((b1 >> 5) & 1) ^ 1,
                    map,
                    w: (b2 >> 7) & 1,
                    vvvv: ((b2 >> 3) & 0x0f) ^ 0x0f,
                    l: (b2 >> 2) & 1,
                    pp: b2 & 3,
                    opcode: bytes[3],
                    modrm_idx: 4,
                })
            }
            _ => None,
        }
    }

    /// Preserve EVEX encoding or emit the shortest valid VEX prefix (2-byte `0xC5` when `map == 1 && w == 0 && x == 0 && b == 0`,
    /// otherwise 3-byte `0xC4`) followed by the opcode byte.
    pub(super) fn emit(&self, encoded_instruction: &mut EncodedInsn16) {
        let inv_r = (self.r & 1) ^ 1;
        let inv_vvvv = (self.vvvv & 0x0f) ^ 0x0f;
        if self.evex {
            encoded_instruction.push(0x62);
            encoded_instruction.push(
                (inv_r << 7)
                    | ((self.x ^ 1) << 6)
                    | ((self.b ^ 1) << 5)
                    | ((!self.r & 2) << 3)
                    | self.map,
            );
            encoded_instruction.push((self.w << 7) | (inv_vvvv << 3) | 4 | self.pp);
            encoded_instruction.push((self.l << 5) | ((!self.vvvv & 16) >> 1));
        } else if self.map == 1 && self.w == 0 && self.x == 0 && self.b == 0 {
            encoded_instruction.push(0xc5);
            encoded_instruction
                .push((inv_r << 7) | (inv_vvvv << 3) | ((self.l & 1) << 2) | (self.pp & 3));
        } else {
            let inv_x = (self.x & 1) ^ 1;
            let inv_b = (self.b & 1) ^ 1;
            encoded_instruction.push(0xc4);
            encoded_instruction
                .push((inv_r << 7) | (inv_x << 6) | (inv_b << 5) | (self.map & 0x1f));
            encoded_instruction
                .push(((self.w & 1) << 7) | (inv_vvvv << 3) | ((self.l & 1) << 2) | (self.pp & 3));
        }
        encoded_instruction.push(self.opcode);
    }
}

/// Match 64-bit `lea addr, r64` (non-RIP-relative).
pub(super) fn match_lea64(bytes: &[u8]) -> Option<(u8, MemAddr)> {
    if bytes.len() < 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 || bytes[1] != 0x8d {
        return None;
    }
    let rex_r = (rex >> 2) & 1;
    let rex_x = (rex >> 1) & 1;
    let rex_b = rex & 1;
    let (reg_low, addr, end) = MemAddr::parse(bytes, 2, rex_x, rex_b)?;
    if end != bytes.len() {
        return None;
    }
    Some((reg_low | (rex_r << 3), addr))
}

// Bound work even for a very large straight-line block. The CFG pass runs
// before copy and address folding, when some stack operands are still hidden.
pub(super) const SCALAR_WINDOW: usize = 32;

pub(super) fn scalar_operands(bytes: &[u8]) -> (bool, &[u8]) {
    match bytes {
        [prefix @ 0x40..=0x4f, instruction @ ..] => (prefix & 8 != 0, instruction),
        _ => (false, bytes),
    }
}

// TEST and CMP against zero agree on SF/ZF/PF and clear CF/OF.
// CMP additionally defines AF, so require known readers for that case.
pub(super) fn result_flags_suffice(
    following: &[FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    final_branch: Option<&[u8]>,
    logical: bool,
) -> bool {
    // Only E/NE, S/NS and P/NP are independent of both carry and overflow.
    let accepts = |opcode: u8| logical || matches!(opcode & 15, 4 | 5 | 8..=11);
    for row in following {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_x86_64(&row.bytes);
        if decoded.is_barrier {
            return false;
        }
        if decoded.reads & REG_FLAGS != 0 {
            let (_, instruction) = scalar_operands(&row.bytes);
            if !matches!(instruction, [0x0f, condition @ (0x40..=0x4f | 0x90..=0x9f), _] if accepts(*condition))
            {
                return false;
            }
        }
        // The decoder excludes zero-count shifts from flag definitions.
        if decoded.writes & REG_FLAGS != 0 {
            return true;
        }
    }
    flags_dead_at_end
        || matches!(final_branch,
        Some([condition @ 0x70..=0x7f, _] | [0x0f, condition @ 0x80..=0x8f, _, _, _, _])
        if accepts(*condition))
}

/// Returns `true` if `bytes` performs a partial (8-bit or 16-bit) GPR write that does
/// not overwrite all 64 bits of the destination register.
pub(in crate::post_alloc_opt) fn is_partial_gpr_write(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    if bytes[0] == 0x66 {
        return true;
    }
    let op_idx = usize::from((bytes[0] & 0xf0) == 0x40);
    match bytes.get(op_idx) {
        Some(0x88 | 0x8a) => true,
        Some(0x0f) => {
            matches!(bytes.get(op_idx + 1), Some(0x90..=0x9f))
                && crate::post_alloc_opt::x86::decode::materialize_boolean_span(bytes).is_none()
        }
        _ => false,
    }
}

/// Returns `true` if GPR `reg` (`0..15`, excluding `%rsp`) is provably dead from
/// `region[start..]` onward, taking `live_gpr_at_end` into account at region exit.
pub(super) fn is_gpr_dead_from(
    region: &[FunctionFragmentInstructionSpan],
    start: usize,
    register: u8,
    live_gpr_at_end: u16,
) -> bool {
    if register == 4 {
        return false;
    }
    let register_bit = 1u128 << (register & 15);
    let reg_bit16 = 1u16 << (register & 15);
    for row in &region[start..] {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = crate::post_alloc_opt::x86::decode::decode_liveness(&row.bytes);
        if !decoded.is_barrier {
            if (decoded.reads & register_bit) != 0 {
                return false;
            }
            if (decoded.writes & register_bit) != 0 && !is_partial_gpr_write(&row.bytes) {
                return true;
            }
            continue;
        }
        // See through recognized VEX/EVEX SIMD instructions (which never write GPRs and
        // only read GPRs through their ModRM/SIB memory operands).
        if let Some(gpr_reads) = decode_vex_simd_gpr_reads(&row.bytes) {
            if (gpr_reads & reg_bit16) != 0 {
                return false;
            }
            continue;
        }
        return false;
    }
    (live_gpr_at_end & reg_bit16) == 0
}

pub(super) const REGION_LIVE_FLAGS_BIT: u32 = 1 << 16;

/// Compute exact backward liveness across `region` in one O(L) pass.
/// `live_after[index]` holds the conservative GPR (bits `0..15`) and `RFLAGS`
/// (bit `16`) liveness across `region[index + 1..]` plus exit live state,
/// matching `is_gpr_dead_from` and `FlagsLivenessCursor::is_dead_from`.
pub(super) fn compute_region_liveness_after(
    region: &[FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
    live_after: &mut Vec<u32>,
) {
    live_after.resize(region.len(), 0);
    let mut live = u32::from(live_gpr_at_end)
        | (1u32 << 4)
        | if flags_dead_at_end {
            0
        } else {
            REGION_LIVE_FLAGS_BIT
        };
    for index in (0..region.len()).rev() {
        live_after[index] = live;
        let bytes = region[index].bytes.as_slice();
        if bytes.is_empty() {
            continue;
        }
        let decoded = crate::post_alloc_opt::x86::decode::decode_liveness(bytes);
        if !decoded.is_barrier {
            if !is_partial_gpr_write(bytes) {
                live &= !((decoded.writes as u32) & 0xffef);
            }
            if (decoded.writes & REG_FLAGS) != 0 {
                live &= !REGION_LIVE_FLAGS_BIT;
            }
            live |= (decoded.reads as u32) & 0xffff;
            if (decoded.reads & REG_FLAGS) != 0 {
                live |= REGION_LIVE_FLAGS_BIT;
            }
        } else if bytes == [0xc5, 0xf8, 0x77] {
            // `vzeroupper` preserves `RFLAGS` (matching `FlagsLivenessCursor`)
            // while remaining conservative on GPRs (matching `is_gpr_dead_from`).
            live |= 0xffff;
        } else if let Some(gpr_reads) = decode_vex_simd_gpr_reads(bytes) {
            live |= u32::from(gpr_reads);
        } else {
            live = 0xffff | REGION_LIVE_FLAGS_BIT;
        }
        live |= 1u32 << 4;
    }
}

#[inline]
pub(super) fn ensure_region_liveness(
    region: &[FunctionFragmentInstructionSpan],
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
    live_after: &mut Vec<u32>,
    valid: &mut bool,
) {
    if !*valid {
        compute_region_liveness_after(region, flags_dead_at_end, live_gpr_at_end, live_after);
        *valid = true;
    }
}

#[inline]
pub(super) fn gpr_dead_after(live_after: &[u32], index: usize, reg: u8) -> bool {
    reg != 4 && (live_after[index] & (1u32 << (reg & 15))) == 0
}

#[inline]
pub(super) fn flags_dead_after(live_after: &[u32], index: usize) -> bool {
    (live_after[index] & REGION_LIVE_FLAGS_BIT) == 0
}

pub(super) const LIVENESS_TABLE_MIN_LEN: usize = 24;

#[inline]
pub(super) fn query_gpr_dead_after(
    region: &[FunctionFragmentInstructionSpan],
    index: usize,
    reg: u8,
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
    live_after: &mut Vec<u32>,
    liveness_valid: &mut bool,
) -> bool {
    if reg == 4 {
        return false;
    }
    if region.len() < LIVENESS_TABLE_MIN_LEN {
        return is_gpr_dead_from(region, index + 1, reg, live_gpr_at_end);
    }
    ensure_region_liveness(
        region,
        flags_dead_at_end,
        live_gpr_at_end,
        live_after,
        liveness_valid,
    );
    gpr_dead_after(live_after, index, reg)
}

#[inline]
pub(super) fn query_flags_dead_after(
    region: &[FunctionFragmentInstructionSpan],
    index: usize,
    flags_dead_at_end: bool,
    live_gpr_at_end: u16,
    live_after: &mut Vec<u32>,
    liveness_valid: &mut bool,
) -> bool {
    if region.len() < LIVENESS_TABLE_MIN_LEN {
        return FlagsLivenessCursor::default().is_dead_from(region, index + 1, flags_dead_at_end);
    }
    ensure_region_liveness(
        region,
        flags_dead_at_end,
        live_gpr_at_end,
        live_after,
        liveness_valid,
    );
    flags_dead_after(live_after, index)
}

#[inline]
pub(super) fn gpr_dead_after_or_scan(
    region: &[FunctionFragmentInstructionSpan],
    index: usize,
    reg: u8,
    live_gpr_at_end: u16,
    live_after: &[u32],
) -> bool {
    if reg == 4 {
        return false;
    }
    if live_after.is_empty() {
        is_gpr_dead_from(region, index + 1, reg, live_gpr_at_end)
    } else {
        gpr_dead_after(live_after, index, reg)
    }
}

impl MemAddr {
    pub(super) fn base_and_offset(&self) -> Option<(u8, i64)> {
        if self.rex_x != 0 || !matches!(self.sib, None | Some(0x24)) {
            return None;
        }
        let offset = match self.disp_len {
            0 => 0,
            1 => i64::from(i8::from_le_bytes([self.disp[0]])),
            4 => i64::from(i32::from_le_bytes(self.disp)),
            _ => return None,
        };
        Some((self.rm_low | self.rex_b << 3, offset))
    }
}
