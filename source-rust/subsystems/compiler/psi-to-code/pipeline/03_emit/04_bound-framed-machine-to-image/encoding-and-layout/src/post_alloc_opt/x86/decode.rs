// Conservative x86-64 instruction decoder for post-allocation latency list
// scheduling and liveness; recognizes hot-loop GPR ALU, `mov`, `lea`, `imul`,
// shift, and base+disp load/store forms with exact `RFLAGS` tracking and treats
// everything else as `DecodedInsn::BARRIER`.

use crate::post_alloc_opt::aarch64::decode::{DecodedInsn, MemAccess, MemLoc, REG_FLAGS, RegMask};
use selected_instruction_analyses::simd_cost::MicroarchModel;
use selected_instructions::InstructionSchedulingClass;

#[inline]
const fn x86_gpr(register: u8) -> RegMask {
    1_u128 << (register & 15)
}

/// Track register effects even for spans that must remain scheduling barriers.
pub(in crate::post_alloc_opt) fn decode_liveness(bytes: &[u8]) -> DecodedInsn {
    // The selector can emit a destructive ALU operation and the copy
    // that initializes its destination as a single span. Compose the
    // effects only for two exactly decoded register instructions.
    if let [0x48..=0x4f, 0x89 | 0x8b, 0xc0..=0xff, suffix @ ..] = bytes
        && !suffix.is_empty()
    {
        let copy = decode_x86_64(&bytes[..3]);
        let operation = decode_x86_64(suffix);
        if !operation.is_barrier && operation.mem == MemAccess::None {
            return DecodedInsn::pure(
                copy.reads | (operation.reads & !copy.writes),
                copy.writes | operation.writes,
                copy.latency + operation.latency,
            );
        }
    }
    // MUL/IMUL consume RAX and r/m64, define RDX:RAX, and kill incoming
    // flags.
    if let &[rex @ (0x48 | 0x49), 0xf7, m] = bytes
        && matches!(m & 0xf8, 0xe0 | 0xe8)
    {
        let right_operand = (m & 7) | ((rex & 1) << 3);
        return DecodedInsn::pure(
            x86_gpr(0) | x86_gpr(right_operand),
            x86_gpr(0) | x86_gpr(2) | REG_FLAGS,
            4,
        );
    }
    // `not r64` (`REX.W 0xf7 /2`) preserves flags; `neg r64` (`REX.W 0xf7 /3`) writes flags.
    if let &[rex @ (0x48 | 0x49), 0xf7, m] = bytes
        && (m >> 6) == 3
    {
        let register = (m & 7) | ((rex & 1) << 3);
        let extension = (m >> 3) & 7;
        if matches!(extension, 2 | 3) {
            let flags = if extension == 3 { REG_FLAGS } else { 0 };
            return DecodedInsn::pure(x86_gpr(register), x86_gpr(register) | flags, 1);
        }
    }
    // Baseline bit-scan sequence: `[REX]? 0x0f (0xbc|0xbd) modrm 0x75 skip [REX]? 0xb8+r imm32 ([REX]? 0x83 0xf0+r imm8)?`.
    if let Some((source, destination)) = baseline_bit_scan(bytes) {
        return DecodedInsn::pure(x86_gpr(source), x86_gpr(destination) | REG_FLAGS, 5);
    }
    if let &[0xc4, map, 0xfb, 0xf0, operands, _] = bytes
        && map & 0x5f == 0x43
        && operands >> 6 == 3
    {
        let source = (operands & 7) | ((!map >> 2) & 8);
        let destination = ((operands >> 3) & 7) | ((!map >> 4) & 8);
        return DecodedInsn::pure(x86_gpr(source), x86_gpr(destination), 1);
    }
    if let Some(shift) = bmi2_register_shift(bytes) {
        return DecodedInsn::pure(
            x86_gpr(shift.value) | x86_gpr(shift.count),
            x86_gpr(shift.destination),
            1,
        );
    }
    // BMI1 `blsr dst, src`: VEX.NDD.LZ.0F38.W1 F3 /1 (reads src, writes dst + flags).
    if let &[0xc4, map, control, 0xf3, operands] = bytes
        && map & 0x1f == 2
        && (control & 0x87) == 0x80
        && (operands >> 6) == 3
        && ((operands >> 3) & 7) == 1
    {
        let source = (operands & 7) | ((!map >> 2) & 8);
        let destination = (!control >> 3) & 15;
        return DecodedInsn::pure(x86_gpr(source), x86_gpr(destination) | REG_FLAGS, 1);
    }
    // BMI1 `tzcnt r64/r32, r64/r32`: F3 [REX]? 0F BC /r (reads src, writes dst + flags).
    if let Some((source, destination)) = bmi1_tzcnt(bytes) {
        return DecodedInsn::pure(x86_gpr(source), x86_gpr(destination) | REG_FLAGS, 3);
    }
    decode_x86_64(bytes)
}

fn baseline_bit_scan(bytes: &[u8]) -> Option<(u8, u8)> {
    let (prefix, instruction) = match bytes {
        [prefix @ 0x40..=0x4f, tail @ ..] => (*prefix, tail),
        _ => (0, bytes),
    };
    let &[
        0x0f,
        opcode @ (0xbc | 0xbd),
        operands @ 0xc0..=0xff,
        0x75,
        skip @ (5 | 6),
        ref tail @ ..,
    ] = instruction
    else {
        return None;
    };
    let (fallback, suffix) = tail.split_at_checked(usize::from(skip))?;
    let source = (operands & 7) | ((prefix & 1) << 3);
    let destination = ((operands >> 3) & 7) | ((prefix & 4) << 1);
    let mov_ok = match fallback {
        [op @ 0xb8..=0xbf, _, _, _, _] => (*op & 7) == destination,
        [0x41, op @ 0xb8..=0xbf, _, _, _, _] => ((*op & 7) | 8) == destination,
        _ => false,
    };
    if !mov_ok {
        return None;
    }
    if opcode == 0xbc {
        if !suffix.is_empty() {
            return None;
        }
    } else {
        let xor_ok = match suffix {
            [0x83, rm, _] => (rm & 0xf8) == 0xf0 && (rm & 7) == destination,
            [0x41, 0x83, rm, _] => (rm & 0xf8) == 0xf0 && ((rm & 7) | 8) == destination,
            _ => false,
        };
        if !xor_ok {
            return None;
        }
    }
    Some((source, destination))
}

fn bmi1_tzcnt(bytes: &[u8]) -> Option<(u8, u8)> {
    let rest = bytes.strip_prefix(&[0xf3])?;
    let (rex, body) = match rest {
        [prefix @ 0x40..=0x4f, tail @ ..] => (*prefix, tail),
        _ => (0, rest),
    };
    let &[0x0f, 0xbc, modrm] = body else {
        return None;
    };
    if (modrm >> 6) != 3 {
        return None;
    }
    let source = (modrm & 7) | ((rex & 1) << 3);
    let destination = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    Some((source, destination))
}

pub(in crate::post_alloc_opt) struct Bmi2Shift {
    pub value: u8,
    pub count: u8,
    pub destination: u8,
}

/// VEX.LZ.0F38.F7 with 66/F3/F2 selects SHLX/SARX/SHRX. With no
/// mandatory prefix the opcode is BEXTR, which has different flag effects.
pub(in crate::post_alloc_opt) fn bmi2_register_shift(bytes: &[u8]) -> Option<Bmi2Shift> {
    let &[0xc4, map, control, 0xf7, operands] = bytes else {
        return None;
    };
    if map & 31 != 2 || control & 4 != 0 || control & 3 == 0 || operands >> 6 != 3 {
        return None;
    }
    Some(Bmi2Shift {
        value: (operands & 7) | ((!map >> 2) & 8),
        count: (!control >> 3) & 15,
        destination: ((operands >> 3) & 7) | ((!map >> 4) & 8),
    })
}

/// Decode a single x86-64 instruction byte slice into its register/flag
/// footprint, memory access classification, and issue latency from the default x86-64 `MicroarchModel`.
pub(crate) fn decode_x86_64(bytes: &[u8]) -> DecodedInsn {
    decode_x86_64_for_model(bytes, &MicroarchModel::X86_64_ZEN4)
}

/// Decode a single x86-64 instruction byte slice against a specific `MicroarchModel`.
pub(crate) fn decode_x86_64_for_model(bytes: &[u8], model: &MicroarchModel) -> DecodedInsn {
    if bytes.is_empty() {
        return DecodedInsn::BARRIER;
    }
    let mut index = 0;
    let mut rex = 0_u8;
    // Only accept optional 0x66 (operand-size) followed by optional single REX.
    // Reject LOCK (0xf0), REP (0xf2/0xf3), segment overrides, and VEX/EVEX as barriers.
    let has_66 = bytes[index] == 0x66;
    if has_66 {
        index += 1;
        if index >= bytes.len() {
            return DecodedInsn::BARRIER;
        }
    }
    if (bytes[index] & 0xf0) == 0x40 {
        rex = bytes[index];
        index += 1;
        if index >= bytes.len() {
            return DecodedInsn::BARRIER;
        }
    }
    // 0x66 without REX.W selects 16-bit partial-register operands and 16-bit immediates/memory;
    // fail closed as a barrier (matching `post_alloc_decode_and_liveness.omg`).
    if has_66 && (rex & 0x08) == 0 {
        return DecodedInsn::BARRIER;
    }
    let rex_r = ((rex >> 2) & 1) << 3;
    let rex_x = ((rex >> 1) & 1) << 3;
    let rex_b = (rex & 1) << 3;

    let opcode = bytes[index];
    index += 1;

    // `mov r64/r32, imm` (`0xb8..=0xbf`)
    if (0xb8..=0xbf).contains(&opcode) {
        let immediate_length = if (rex & 0x08) != 0 { 8 } else { 4 };
        if bytes.len() == index + immediate_length {
            let destination = (opcode - 0xb8) | rex_b;
            return DecodedInsn::pure_classed(
                0,
                x86_gpr(destination),
                InstructionSchedulingClass::ScalarMove,
                model,
            );
        }
        return DecodedInsn::BARRIER;
    }

    // Two-byte opcode (`0x0f ...`)
    if opcode == 0x0f {
        if index >= bytes.len() {
            return DecodedInsn::BARRIER;
        }
        let second_opcode = bytes[index];
        index += 1;
        // `cmovcc r, r` (`0x0f 0x40..=0x4f`, reg-reg only, no 0x66).
        if (0x40..=0x4f).contains(&second_opcode) && bytes[0] != 0x66 {
            let size = if (rex & 0x08) != 0 { 8 } else { 4 };
            let Some((reg, RmOperand::Reg(source), end)) =
                decode_modrm(bytes, index, rex_r, rex_x, rex_b, size)
            else {
                return DecodedInsn::BARRIER;
            };
            if end != bytes.len() {
                return DecodedInsn::BARRIER;
            }
            return DecodedInsn::pure_classed(
                x86_gpr(reg) | x86_gpr(source) | REG_FLAGS,
                x86_gpr(reg),
                InstructionSchedulingClass::ScalarSelect,
                model,
            );
        }
        // `setcc r8` (`0x0f 0x90..=0x9f /0`, reg only, no 0x66; avoid high-byte ah..bh without REX).
        if (0x90..=0x9f).contains(&second_opcode) && bytes[0] != 0x66 {
            let Some((subop, RmOperand::Reg(destination), end)) =
                decode_modrm(bytes, index, 0, rex_x, rex_b, 1)
            else {
                return DecodedInsn::BARRIER;
            };
            if end != bytes.len() || subop != 0 || (rex == 0 && destination >= 4) {
                return DecodedInsn::BARRIER;
            }
            return DecodedInsn::pure_classed(
                x86_gpr(destination) | REG_FLAGS,
                x86_gpr(destination),
                InstructionSchedulingClass::ScalarSelect,
                model,
            );
        }
        // `imul r, r/m` (`0x0f 0xaf /r`)
        if second_opcode == 0xaf {
            let size = if (rex & 0x08) != 0 { 8 } else { 4 };
            let Some((reg, rm, end)) = decode_modrm(bytes, index, rex_r, rex_x, rex_b, size) else {
                return DecodedInsn::BARRIER;
            };
            if end != bytes.len() {
                return DecodedInsn::BARRIER;
            }
            return match rm {
                RmOperand::Reg(source) => DecodedInsn::pure_classed(
                    x86_gpr(reg) | x86_gpr(source),
                    x86_gpr(reg) | REG_FLAGS,
                    InstructionSchedulingClass::ScalarMul,
                    model,
                ),
                RmOperand::Mem { reads, loc } => DecodedInsn::memory_classed(
                    x86_gpr(reg) | reads,
                    x86_gpr(reg) | REG_FLAGS,
                    MemAccess::Load(loc),
                    InstructionSchedulingClass::ScalarLoad,
                    model,
                ),
            };
        }
        // `movzx` (`0x0f 0xb6`, `0x0f 0xb7`) and `movsx` (`0x0f 0xbe`, `0x0f 0xbf`)
        if matches!(second_opcode, 0xb6 | 0xb7 | 0xbe | 0xbf) {
            let size = if matches!(second_opcode, 0xb6 | 0xbe) {
                1
            } else {
                2
            };
            let Some((reg, rm, end)) = decode_modrm(bytes, index, rex_r, rex_x, rex_b, size) else {
                return DecodedInsn::BARRIER;
            };
            if end != bytes.len() {
                return DecodedInsn::BARRIER;
            }
            return match rm {
                RmOperand::Reg(source) => {
                    if size == 1 && rex == 0 && source >= 4 {
                        return DecodedInsn::BARRIER;
                    }
                    DecodedInsn::pure_classed(
                        x86_gpr(source),
                        x86_gpr(reg),
                        InstructionSchedulingClass::ScalarAlu,
                        model,
                    )
                }
                RmOperand::Mem { reads, loc } => DecodedInsn::memory_classed(
                    reads,
                    x86_gpr(reg),
                    MemAccess::Load(loc),
                    InstructionSchedulingClass::ScalarLoad,
                    model,
                ),
            };
        }
        return DecodedInsn::BARRIER;
    }

    // `movslq r64, r/m32` (`REX.W 0x63 /r`, no 0x66)
    if opcode == 0x63 && (rex & 0x08) != 0 && bytes[0] != 0x66 {
        let Some((reg, rm, end)) = decode_modrm(bytes, index, rex_r, rex_x, rex_b, 4) else {
            return DecodedInsn::BARRIER;
        };
        if end != bytes.len() {
            return DecodedInsn::BARRIER;
        }
        return match rm {
            RmOperand::Reg(source) => DecodedInsn::pure_classed(
                x86_gpr(source),
                x86_gpr(reg),
                InstructionSchedulingClass::ScalarAlu,
                model,
            ),
            RmOperand::Mem { reads, loc } => DecodedInsn::memory_classed(
                reads,
                x86_gpr(reg),
                MemAccess::Load(loc),
                InstructionSchedulingClass::ScalarLoad,
                model,
            ),
        };
    }

    // `not r64` (`REX.W 0xf7 /2`) preserves flags; `neg r64` (`REX.W 0xf7 /3`) writes flags.
    if let &[rex @ (0x48 | 0x49), 0xf7, m] = bytes
        && (m >> 6) == 3
        && ((m >> 3) & 7) == 2
    {
        let reg = (m & 7) | ((rex & 1) << 3);
        return DecodedInsn::pure_classed(
            x86_gpr(reg),
            x86_gpr(reg),
            InstructionSchedulingClass::ScalarAlu,
            model,
        );
    }
    // `mov r, r/m` (`0x8b`), `mov r/m, r` (`0x89`), `lea r, m` (`0x8d`)
    if matches!(opcode, 0x89 | 0x8b | 0x8d) {
        let size = if (rex & 0x08) != 0 { 8 } else { 4 };
        let Some((reg, rm, end)) = decode_modrm(bytes, index, rex_r, rex_x, rex_b, size) else {
            return DecodedInsn::BARRIER;
        };
        if end != bytes.len() {
            return DecodedInsn::BARRIER;
        }
        return match (opcode, rm) {
            (0x8b, RmOperand::Reg(source)) => DecodedInsn::pure_classed(
                x86_gpr(source),
                x86_gpr(reg),
                InstructionSchedulingClass::ScalarMove,
                model,
            ),
            (0x8b, RmOperand::Mem { reads, loc }) => DecodedInsn::memory_classed(
                reads,
                x86_gpr(reg),
                MemAccess::Load(loc),
                InstructionSchedulingClass::ScalarLoad,
                model,
            ),
            (0x89, RmOperand::Reg(destination)) => DecodedInsn::pure_classed(
                x86_gpr(reg),
                x86_gpr(destination),
                InstructionSchedulingClass::ScalarMove,
                model,
            ),
            (0x89, RmOperand::Mem { reads, loc }) => DecodedInsn::memory_classed(
                reads | x86_gpr(reg),
                0,
                MemAccess::Store(loc),
                InstructionSchedulingClass::ScalarStore,
                model,
            ),
            (0x8d, RmOperand::Mem { reads, .. }) => DecodedInsn::pure_classed(
                reads,
                x86_gpr(reg),
                InstructionSchedulingClass::ScalarLea,
                model,
            ),
            _ => DecodedInsn::BARRIER,
        };
    }

    // `mov r/m8, r8` (`0x88`) / `mov r8, r/m8` (`0x8a`) — only when REX is present or byte regs < 4
    // (avoiding high-byte AH/CH/DH/BH aliasing).
    if matches!(opcode, 0x88 | 0x8a) {
        let Some((reg, rm, end)) = decode_modrm(bytes, index, rex_r, rex_x, rex_b, 1) else {
            return DecodedInsn::BARRIER;
        };
        if end != bytes.len() {
            return DecodedInsn::BARRIER;
        }
        if rex == 0 {
            let rm_high_byte = matches!(rm, RmOperand::Reg(other) if other >= 4);
            if reg >= 4 || rm_high_byte {
                return DecodedInsn::BARRIER;
            }
        }
        return match (opcode, rm) {
            // 8-bit register writes preserve bits [63:8] of the destination register.
            (0x8a, RmOperand::Reg(source)) => DecodedInsn::pure_classed(
                x86_gpr(source) | x86_gpr(reg),
                x86_gpr(reg),
                InstructionSchedulingClass::ScalarMove,
                model,
            ),
            (0x8a, RmOperand::Mem { reads, loc }) => DecodedInsn::memory_classed(
                reads | x86_gpr(reg),
                x86_gpr(reg),
                MemAccess::Load(loc),
                InstructionSchedulingClass::ScalarLoad,
                model,
            ),
            (0x88, RmOperand::Reg(destination)) => DecodedInsn::pure_classed(
                x86_gpr(reg) | x86_gpr(destination),
                x86_gpr(destination),
                InstructionSchedulingClass::ScalarMove,
                model,
            ),
            (0x88, RmOperand::Mem { reads, loc }) => DecodedInsn::memory_classed(
                reads | x86_gpr(reg),
                0,
                MemAccess::Store(loc),
                InstructionSchedulingClass::ScalarStore,
                model,
            ),
            _ => DecodedInsn::BARRIER,
        };
    }

    // ADC/SBB r64,r64 consume the carry as well as producing flags.
    if matches!(opcode, 0x11 | 0x19) && rex & 8 != 0 {
        if let Some((source, RmOperand::Reg(destination), end)) =
            decode_modrm(bytes, index, rex_r, rex_x, rex_b, 8)
            && end == bytes.len()
        {
            return DecodedInsn::pure_classed(
                x86_gpr(source) | x86_gpr(destination) | REG_FLAGS,
                x86_gpr(destination) | REG_FLAGS,
                InstructionSchedulingClass::ScalarAlu,
                model,
            );
        }
        return DecodedInsn::BARRIER;
    }

    // The selector uses the accumulator encoding for AND EAX, imm32.
    if opcode == 0x25 && index + 4 == bytes.len() {
        return DecodedInsn::pure_classed(
            x86_gpr(0),
            x86_gpr(0) | REG_FLAGS,
            InstructionSchedulingClass::ScalarAlu,
            model,
        );
    }

    // Standard ALU reg-reg / reg-mem (`add`/`or`/`and`/`sub`/`xor`/`cmp`: `0x01,0x03,0x09,0x0b,0x21,0x23,0x29,0x2b,0x31,0x33,0x39,0x3b`, `test`: `0x85`)
    if matches!(
        opcode,
        0x01 | 0x03 | 0x09 | 0x0b | 0x21 | 0x23 | 0x29 | 0x2b | 0x31 | 0x33 | 0x39 | 0x3b | 0x85
    ) {
        let size = if (rex & 0x08) != 0 { 8 } else { 4 };
        let Some((reg, rm, end)) = decode_modrm(bytes, index, rex_r, rex_x, rex_b, size) else {
            return DecodedInsn::BARRIER;
        };
        if end != bytes.len() {
            return DecodedInsn::BARRIER;
        }
        let is_cmp_or_test = matches!(opcode, 0x39 | 0x3b | 0x85);
        let destination_is_register = (opcode & 2) != 0;
        return match rm {
            RmOperand::Reg(rm_reg) => {
                // `xor r, r` (`0x31`/`0x33` with reg == rm_reg) is a zero-idiom (no true read dep).
                let is_zero_idiom = matches!(opcode, 0x31 | 0x33) && reg == rm_reg;
                let reads = if is_zero_idiom {
                    0
                } else {
                    x86_gpr(reg) | x86_gpr(rm_reg)
                };
                let writes = if is_cmp_or_test {
                    REG_FLAGS
                } else if destination_is_register {
                    x86_gpr(reg) | REG_FLAGS
                } else {
                    x86_gpr(rm_reg) | REG_FLAGS
                };
                let class = if is_zero_idiom {
                    InstructionSchedulingClass::ZeroIdiom
                } else {
                    InstructionSchedulingClass::ScalarAlu
                };
                DecodedInsn::pure_classed(reads, writes, class, model)
            }
            RmOperand::Mem { reads, loc } if destination_is_register || is_cmp_or_test => {
                DecodedInsn::memory_classed(
                    reads | x86_gpr(reg),
                    if is_cmp_or_test {
                        REG_FLAGS
                    } else {
                        x86_gpr(reg) | REG_FLAGS
                    },
                    MemAccess::Load(loc),
                    InstructionSchedulingClass::ScalarLoad,
                    model,
                )
            }
            RmOperand::Mem { .. } => DecodedInsn::BARRIER,
        };
    }

    // Byte TEST without REX can name a high byte register.
    if opcode == 0xf6 && bytes[0] != 0x66 {
        let Some((subop, RmOperand::Reg(rm_reg), end)) =
            decode_modrm(bytes, index, 0, rex_x, rex_b, 8)
        else {
            return DecodedInsn::BARRIER;
        };
        if subop == 0 && end + 1 == bytes.len() && (rex != 0 || rm_reg < 4) {
            return DecodedInsn::pure_classed(
                x86_gpr(rm_reg),
                REG_FLAGS,
                InstructionSchedulingClass::ScalarAlu,
                model,
            );
        }
        return DecodedInsn::BARRIER;
    }

    // SHL/SHR/SAR by one or CL. A zero masked count preserves flags.
    // For CL retain the incoming flags dependency and model a possible
    // write so the scheduler cannot move flag users across the shift.
    if matches!(opcode, 0xd1 | 0xd3)
        && let [modrm] = bytes[index..]
        && matches!(modrm & 0xf8, 0xe0 | 0xe8 | 0xf8)
    {
        let destination = x86_gpr((modrm & 7) | rex_b);
        let count_reads = if opcode == 0xd3 {
            x86_gpr(1) | REG_FLAGS
        } else {
            0
        };
        return DecodedInsn::pure_classed(
            destination | count_reads,
            destination | REG_FLAGS,
            InstructionSchedulingClass::ScalarShift,
            model,
        );
    }

    // Only CMP and TEST can read memory here without writing it.
    if matches!(opcode, 0x81 | 0x83 | 0xc1 | 0xf7) {
        let immediate_length = if matches!(opcode, 0x81 | 0xf7) { 4 } else { 1 };
        let size = if rex & 8 != 0 { 8 } else { 4 };
        let Some((subop, rm, end)) = decode_modrm(bytes, index, 0, rex_x, rex_b, size) else {
            return DecodedInsn::BARRIER;
        };
        if end + immediate_length != bytes.len() || (opcode == 0xf7 && subop != 0) {
            return DecodedInsn::BARRIER;
        }
        if opcode == 0xf7 || (opcode != 0xc1 && subop == 7) {
            return match rm {
                RmOperand::Reg(register) => DecodedInsn::pure_classed(
                    x86_gpr(register),
                    REG_FLAGS,
                    InstructionSchedulingClass::ScalarAlu,
                    model,
                ),
                RmOperand::Mem { reads, loc } => DecodedInsn::memory_classed(
                    reads,
                    REG_FLAGS,
                    MemAccess::Load(loc),
                    InstructionSchedulingClass::ScalarLoad,
                    model,
                ),
            };
        }
        let RmOperand::Reg(rm_reg) = rm else {
            return DecodedInsn::BARRIER;
        };
        if opcode == 0xc1 && !matches!(subop, 4 | 5 | 7) {
            return DecodedInsn::BARRIER;
        }
        let writes_flags = if opcode == 0xc1 {
            let count_mask = if (rex & 0x08) != 0 { 63 } else { 31 };
            (bytes[end] & count_mask) != 0
        } else {
            true
        };
        let flag_write = if writes_flags { REG_FLAGS } else { 0 };
        let writes = x86_gpr(rm_reg) | flag_write;
        let carry = if opcode != 0xc1 && matches!(subop, 2 | 3) {
            REG_FLAGS
        } else {
            0
        };
        let class = if opcode == 0xc1 {
            InstructionSchedulingClass::ScalarShift
        } else {
            InstructionSchedulingClass::ScalarAlu
        };
        return DecodedInsn::pure_classed(x86_gpr(rm_reg) | carry, writes, class, model);
    }

    // `imul r, r/m, imm8/imm32` (`0x6b` / `0x69`)
    if matches!(opcode, 0x69 | 0x6b) {
        let immediate_length = if opcode == 0x69 { 4 } else { 1 };
        let size = if (rex & 0x08) != 0 { 8 } else { 4 };
        let Some((reg, rm, end)) = decode_modrm(bytes, index, rex_r, rex_x, rex_b, size) else {
            return DecodedInsn::BARRIER;
        };
        if end + immediate_length != bytes.len() {
            return DecodedInsn::BARRIER;
        }
        return match rm {
            RmOperand::Reg(source) => DecodedInsn::pure_classed(
                x86_gpr(source),
                x86_gpr(reg) | REG_FLAGS,
                InstructionSchedulingClass::ScalarMul,
                model,
            ),
            RmOperand::Mem { reads, loc } => DecodedInsn::memory_classed(
                reads,
                x86_gpr(reg) | REG_FLAGS,
                MemAccess::Load(loc),
                InstructionSchedulingClass::ScalarLoad,
                model,
            ),
        };
    }

    DecodedInsn::BARRIER
}

enum RmOperand {
    Reg(u8),
    Mem { reads: RegMask, loc: MemLoc },
}

fn decode_modrm(
    bytes: &[u8],
    mut index: usize,
    rex_r: u8,
    rex_x: u8,
    rex_b: u8,
    access_size: u8,
) -> Option<(u8, RmOperand, usize)> {
    let modrm = *bytes.get(index)?;
    index += 1;
    let mode = modrm >> 6;
    let register = ((modrm >> 3) & 7) | rex_r;
    let rm_low = modrm & 7;
    if mode == 3 {
        return Some((register, RmOperand::Reg(rm_low | rex_b), index));
    }
    // RIP-relative addressing (`mode == 0 && rm_low == 5`) -> treat as barrier.
    if mode == 0 && rm_low == 5 {
        return None;
    }
    let (reads, base_only) = if rm_low == 4 {
        // SIB byte
        let sib = *bytes.get(index)?;
        index += 1;
        let index_low = (sib >> 3) & 7;
        let base_low = sib & 7;
        let index_register = index_low | rex_x;
        let base = base_low | rex_b;
        if mode == 0 && base_low == 5 {
            // disp32 without base register -> conservative Unknown
            let _disp = bytes.get(index..index + 4)?;
            index += 4;
            let reads = if index_register == 4 {
                0
            } else {
                x86_gpr(index_register)
            };
            return Some((
                register,
                RmOperand::Mem {
                    reads,
                    loc: MemLoc::Unknown,
                },
                index,
            ));
        }
        if index_register == 4 {
            // No index register: `[base + disp]`
            (x86_gpr(base), Some(base))
        } else {
            (x86_gpr(base) | x86_gpr(index_register), None)
        }
    } else {
        let base = rm_low | rex_b;
        (x86_gpr(base), Some(base))
    };

    let disp: i64 = match mode {
        0 => 0,
        1 => {
            let displacement = *bytes.get(index)? as i8;
            index += 1;
            i64::from(displacement)
        }
        2 => {
            let displacement = i32::from_le_bytes(bytes.get(index..index + 4)?.try_into().ok()?);
            index += 4;
            i64::from(displacement)
        }
        _ => return None,
    };

    let loc = match base_only {
        Some(base) => MemLoc::BaseOffset {
            base,
            offset: disp,
            size: access_size,
        },
        None => MemLoc::Unknown,
    };
    Some((register, RmOperand::Mem { reads, loc }, index))
}
