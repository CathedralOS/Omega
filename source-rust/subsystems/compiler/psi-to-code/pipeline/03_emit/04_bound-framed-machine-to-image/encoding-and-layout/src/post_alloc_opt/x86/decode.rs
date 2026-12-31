// Conservative x86-64 instruction decoder for post-allocation latency list
// scheduling and liveness; recognizes hot-loop GPR ALU, `mov`, `lea`, `imul`,
// shift, base+disp load/store/RMW, and VEX (`0xC5`/`0xC4`) SIMD forms with
// exact `RFLAGS` and XMM/YMM tracking, failing closed to `DecodedInsn::BARRIER`
// on unknown opcodes, RIP-relative addressing, and EVEX opmasks.

use crate::post_alloc_opt::aarch64::decode::{
    DecodedInsn, MemAccess, MemLoc, REG_FLAGS, RegMask, simd_reg,
};
use crate::post_alloc_opt::x86::peephole::{MemAddr, VexPrefix};
use selected_instruction_analyses::simd_cost::SimdProfile;
use selected_instructions::InstructionSchedulingClass;

#[inline]
const fn x86_gpr(register: u8) -> RegMask {
    1_u128 << (register & 15)
}

/// Track register effects even for spans that must remain scheduling barriers.
pub(in crate::post_alloc_opt) fn decode_liveness(bytes: &[u8]) -> DecodedInsn {
    let Some(&first) = bytes.first() else {
        return DecodedInsn::BARRIER;
    };
    if (0x40..=0x4f).contains(&first) {
        if let Some(&second) = bytes.get(1) {
            if matches!(second, 0x89 | 0x8b) && bytes.len() > 3 && first >= 0x48 && bytes[2] >= 0xc0
            {
                // The selector can emit a destructive ALU operation and the copy
                // that initializes its destination as a single span. Compose the
                // effects only for two exactly decoded register instructions.
                let copy = decode_x86_64(&bytes[..3]);
                let operation = decode_x86_64(&bytes[3..]);
                if !operation.is_barrier && operation.mem == MemAccess::None {
                    return DecodedInsn::pure(
                        copy.reads | (operation.reads & !copy.writes),
                        copy.writes | operation.writes,
                        copy.latency + operation.latency,
                    );
                }
            } else if second == 0xf7 && matches!(first, 0x48 | 0x49) {
                if let &[rex, 0xf7, m] = bytes {
                    // MUL/IMUL consume RAX and r/m64, define RDX:RAX, and kill incoming flags.
                    if matches!(m & 0xf8, 0xe0 | 0xe8) {
                        let right_operand = (m & 7) | ((rex & 1) << 3);
                        return DecodedInsn::pure(
                            x86_gpr(0) | x86_gpr(right_operand),
                            x86_gpr(0) | x86_gpr(2) | REG_FLAGS,
                            4,
                        );
                    }
                    // `not r64` (`REX.W 0xf7 /2`) preserves flags; `neg r64` (`REX.W 0xf7 /3`) writes flags.
                    if (m >> 6) == 3 {
                        let register = (m & 7) | ((rex & 1) << 3);
                        let extension = (m >> 3) & 7;
                        if matches!(extension, 2 | 3) {
                            let flags = if extension == 3 { REG_FLAGS } else { 0 };
                            return DecodedInsn::pure(
                                x86_gpr(register),
                                x86_gpr(register) | flags,
                                1,
                            );
                        }
                    }
                } else if bytes.len() == 6
                    && let Some((source, destination)) = neg_add_span(bytes)
                {
                    // `neg r64; add r64, r64` emitted as `WrappingSubtractI64` variant 2.
                    return DecodedInsn::pure(
                        x86_gpr(source) | x86_gpr(destination),
                        x86_gpr(destination) | REG_FLAGS,
                        2,
                    );
                }
            } else if second == 0x0f {
                if let Some(destination) = materialize_boolean_span(bytes) {
                    return DecodedInsn::pure(REG_FLAGS, x86_gpr(destination), 2);
                }
                if let Some((source, destination)) = nonzero_bit_scan(bytes) {
                    return DecodedInsn::pure(x86_gpr(source), x86_gpr(destination) | REG_FLAGS, 3);
                }
                if let Some((source, destination)) = baseline_bit_scan(bytes) {
                    return DecodedInsn::pure(x86_gpr(source), x86_gpr(destination) | REG_FLAGS, 5);
                }
            }
        }
    } else if first == 0x0f {
        // `setcc r8; movzbl r8, r32` emitted as a single `MaterializeBoolean*` span.
        if let Some(destination) = materialize_boolean_span(bytes) {
            return DecodedInsn::pure(REG_FLAGS, x86_gpr(destination), 2);
        }
        // Non-zero `bsf` / `bsr; xor imm8` bit-scan spans.
        if let Some((source, destination)) = nonzero_bit_scan(bytes) {
            return DecodedInsn::pure(x86_gpr(source), x86_gpr(destination) | REG_FLAGS, 3);
        }
        // Baseline bit-scan sequence.
        if let Some((source, destination)) = baseline_bit_scan(bytes) {
            return DecodedInsn::pure(x86_gpr(source), x86_gpr(destination) | REG_FLAGS, 5);
        }
    } else if first == 0xc4 {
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
        // BMI1 `andn` (`0xf2`) and BMI2 `bzhi` (`0xf5`): VEX.NDS.LZ.0F38.W0/W1 reg-reg.
        if let &[0xc4, map, control, 0xf2 | 0xf5, operands] = bytes
            && map & 0x1f == 2
            && (control & 0x07) == 0
            && (operands >> 6) == 3
        {
            let source_vvvv = (!control >> 3) & 15;
            let source_rm = (operands & 7) | ((!map >> 2) & 8);
            let destination = ((operands >> 3) & 7) | ((!map >> 4) & 8);
            return DecodedInsn::pure(
                x86_gpr(source_vvvv) | x86_gpr(source_rm),
                x86_gpr(destination) | REG_FLAGS,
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
    } else if first == 0xf3 {
        // BMI1 `tzcnt` (`0xbc`) / ABM `lzcnt` (`0xbd`): F3 [REX]? 0F (BC|BD) /r.
        if let Some((source, destination)) = bmi1_bit_count(bytes) {
            return DecodedInsn::pure(x86_gpr(source), x86_gpr(destination) | REG_FLAGS, 3);
        }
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

fn neg_add_span(bytes: &[u8]) -> Option<(u8, u8)> {
    let &[
        neg_rex @ (0x48 | 0x49),
        0xf7,
        neg_modrm,
        add_rex @ 0x48..=0x4f,
        0x01,
        add_modrm,
    ] = bytes
    else {
        return None;
    };
    if (neg_modrm & 0xf8) != 0xd8 || (add_rex & 2) != 0 || (add_modrm >> 6) != 3 {
        return None;
    }
    let neg_register = (neg_modrm & 7) | ((neg_rex & 1) << 3);
    let add_source = ((add_modrm >> 3) & 7) | (((add_rex >> 2) & 1) << 3);
    let add_destination = (add_modrm & 7) | ((add_rex & 1) << 3);
    (add_destination == neg_register).then_some((add_source, add_destination))
}

/// Match `setcc r8; movzbl r8, r32` emitted as a single `MaterializeBoolean*` span.
/// Writes the full 64-bit destination (zero-extended 0/1) and reads only `RFLAGS`.
pub(in crate::post_alloc_opt) fn materialize_boolean_span(bytes: &[u8]) -> Option<u8> {
    let (set_rex, rest) = match bytes {
        [prefix @ 0x40..=0x4f, tail @ ..] => (*prefix, tail),
        _ => (0, bytes),
    };
    let &[0x0f, 0x90..=0x9f, set_modrm, ref tail @ ..] = rest else {
        return None;
    };
    if (set_modrm >> 6) != 3 || ((set_modrm >> 3) & 7) != 0 {
        return None;
    }
    let set_destination = (set_modrm & 7) | ((set_rex & 1) << 3);
    if set_rex == 0 && set_destination >= 4 {
        return None;
    }
    let (mov_rex, mov_body) = match tail {
        [prefix @ 0x40..=0x4f, tail @ ..] => (*prefix, tail),
        _ => (0, tail),
    };
    let &[0x0f, 0xb6, mov_modrm] = mov_body else {
        return None;
    };
    if (mov_modrm >> 6) != 3 {
        return None;
    }
    let mov_source = (mov_modrm & 7) | ((mov_rex & 1) << 3);
    let mov_destination = ((mov_modrm >> 3) & 7) | (((mov_rex >> 2) & 1) << 3);
    if (mov_rex == 0 && mov_source >= 4)
        || mov_source != set_destination
        || mov_destination != set_destination
    {
        return None;
    }
    Some(mov_destination)
}

fn nonzero_bit_scan(bytes: &[u8]) -> Option<(u8, u8)> {
    let (rex, rest) = match bytes {
        [prefix @ 0x40..=0x4f, tail @ ..] => (*prefix, tail),
        _ => (0, bytes),
    };
    let &[0x0f, opcode @ (0xbc | 0xbd), modrm, ref suffix @ ..] = rest else {
        return None;
    };
    if (modrm >> 6) != 3 {
        return None;
    }
    let source = (modrm & 7) | ((rex & 1) << 3);
    let destination = ((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3);
    if opcode == 0xbc {
        return suffix.is_empty().then_some((source, destination));
    }
    let xor_ok = match suffix {
        [0x83, rm, _] => (rm & 0xf8) == 0xf0 && (rm & 7) == destination,
        [0x41, 0x83, rm, _] => (rm & 0xf8) == 0xf0 && ((rm & 7) | 8) == destination,
        _ => false,
    };
    xor_ok.then_some((source, destination))
}

fn bmi1_bit_count(bytes: &[u8]) -> Option<(u8, u8)> {
    let rest = bytes.strip_prefix(&[0xf3])?;
    let (rex, body) = match rest {
        [prefix @ 0x40..=0x4f, tail @ ..] => (*prefix, tail),
        _ => (0, rest),
    };
    let &[0x0f, 0xbc | 0xbd, modrm] = body else {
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
/// footprint, memory access classification, and issue latency from the default x86-64 `SimdProfile`.
pub(crate) fn decode_x86_64(bytes: &[u8]) -> DecodedInsn {
    decode_x86_64_for_model(bytes, &SimdProfile::X86_64_ZEN4)
}

/// Decode a single x86-64 instruction byte slice against a specific `SimdProfile`.
pub(crate) fn decode_x86_64_for_model(bytes: &[u8], model: &SimdProfile) -> DecodedInsn {
    if bytes.is_empty() {
        return DecodedInsn::BARRIER;
    }
    if matches!(bytes[0], 0xc4 | 0xc5) {
        return decode_vex_x86_64(bytes, model);
    }
    let mut index = 0;
    let mut rex = 0_u8;
    // Only accept optional 0x66 (operand-size) followed by optional single REX.
    // Reject LOCK (0xf0), REP (0xf2/0xf3), segment overrides, and EVEX (0x62) as barriers.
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
                    InstructionSchedulingClass::ScalarMulMem,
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
        // `bswap r32/r64` (`0x0f 0xc8..=0xcf`, no 0x66).
        if (0xc8..=0xcf).contains(&second_opcode) && !has_66 && index == bytes.len() {
            let destination = (second_opcode - 0xc8) | rex_b;
            return DecodedInsn::pure_classed(
                x86_gpr(destination),
                x86_gpr(destination),
                InstructionSchedulingClass::ScalarAlu,
                model,
            );
        }
        return DecodedInsn::BARRIER;
    }

    // `mov r/m32|64, imm32` (`0xc7 /0`, no 0x66; sign-extends imm32 when REX.W is set).
    if opcode == 0xc7 && !has_66 {
        let size = if (rex & 0x08) != 0 { 8 } else { 4 };
        let Some((subop, rm, end)) = decode_modrm(bytes, index, 0, rex_x, rex_b, size) else {
            return DecodedInsn::BARRIER;
        };
        if subop == 0 && end + 4 == bytes.len() {
            return match rm {
                RmOperand::Reg(destination) => DecodedInsn::pure_classed(
                    0,
                    x86_gpr(destination),
                    InstructionSchedulingClass::ScalarMove,
                    model,
                ),
                RmOperand::Mem { reads, loc } => DecodedInsn::memory_classed(
                    reads,
                    0,
                    MemAccess::Store(loc),
                    InstructionSchedulingClass::ScalarStore,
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
                    InstructionSchedulingClass::ScalarAluMem,
                    model,
                )
            }
            RmOperand::Mem { reads, loc } => DecodedInsn::memory_classed(
                reads | x86_gpr(reg),
                REG_FLAGS,
                MemAccess::ReadModifyWrite(loc),
                InstructionSchedulingClass::ScalarRmwMem,
                model,
            ),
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

    // Immediate ALU (`0x81`/`0x83`), shift (`0xc1`), and `test` (`0xf7 /0`).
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
                    InstructionSchedulingClass::ScalarAluMem,
                    model,
                ),
            };
        }
        let rm_reg = match rm {
            RmOperand::Reg(register) => register,
            RmOperand::Mem { reads, loc }
                if matches!(opcode, 0x81 | 0x83) && matches!(subop, 0 | 1 | 4 | 5 | 6) =>
            {
                return DecodedInsn::memory_classed(
                    reads,
                    REG_FLAGS,
                    MemAccess::ReadModifyWrite(loc),
                    InstructionSchedulingClass::ScalarRmwMem,
                    model,
                );
            }
            RmOperand::Mem { .. } => return DecodedInsn::BARRIER,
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
                InstructionSchedulingClass::ScalarMulMem,
                model,
            ),
        };
    }

    DecodedInsn::BARRIER
}

fn mem_addr_to_loc(address: &MemAddr, access_size: u8) -> (RegMask, MemLoc) {
    let reads = RegMask::from(address.gpr_reads());
    let base_only = if let Some(sib) = address.sib {
        let base_low = sib & 7;
        let index_register = ((sib >> 3) & 7) | (address.rex_x << 3);
        if (address.mod_bits == 0 && base_low == 5) || index_register != 4 {
            None
        } else {
            Some(base_low | (address.rex_b << 3))
        }
    } else {
        Some(address.rm_low | (address.rex_b << 3))
    };
    let loc = match base_only {
        Some(base) => {
            let offset = match address.disp_len {
                0 => 0_i64,
                1 => i64::from(address.disp[0] as i8),
                4 => i64::from(i32::from_le_bytes(address.disp)),
                _ => return (reads, MemLoc::Unknown),
            };
            MemLoc::BaseOffset {
                base,
                offset,
                size: access_size,
            }
        }
        None => MemLoc::Unknown,
    };
    (reads, loc)
}

/// Decode a VEX (`0xC5`/`0xC4`) SIMD instruction into exact `simd_reg` (`32..=47`)
/// and GPR address masks, `MemAccess`, and `InstructionSchedulingClass` (including
/// split-port load+op memory-operand classes). Fails closed to `DecodedInsn::BARRIER`
/// on EVEX, `vzeroupper`, RIP-relative memory operands, or unknown opcodes.
fn decode_vex_x86_64(bytes: &[u8], model: &SimdProfile) -> DecodedInsn {
    let Some(vex) = VexPrefix::parse(bytes) else {
        return DecodedInsn::BARRIER;
    };
    if vex.evex {
        return DecodedInsn::BARRIER;
    }
    let Some(&modrm) = bytes.get(vex.modrm_idx) else {
        return DecodedInsn::BARRIER;
    };
    let is_reg = (modrm >> 6) == 3;
    let register = ((modrm >> 3) & 7) | (vex.r << 3);
    let rm_register = if is_reg { vex.rm_register(modrm) } else { 0 };
    let vec_bytes = vex.vector_bytes();

    let reg_len_ok = |expected_imm: usize| vex.modrm_idx + 1 + expected_imm == bytes.len();
    let parse_mem = |access_size: u8, expected_imm: usize| -> Option<(RegMask, MemLoc)> {
        let (_, address, end) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
        if end + expected_imm != bytes.len() {
            return None;
        }
        Some(mem_addr_to_loc(&address, access_size))
    };

    // Helper for 2-operand unary VEX ops (`vvvv == 0`): reads `rm` (vec or mem), writes `reg`.
    let decode_unary = |access_size: u8,
                        expected_imm: usize,
                        reg_class: InstructionSchedulingClass,
                        mem_class: InstructionSchedulingClass|
     -> DecodedInsn {
        if vex.vvvv != 0 {
            return DecodedInsn::BARRIER;
        }
        if is_reg {
            if !reg_len_ok(expected_imm) {
                return DecodedInsn::BARRIER;
            }
            DecodedInsn::pure_classed(
                simd_reg(u32::from(rm_register)),
                simd_reg(u32::from(register)),
                reg_class,
                model,
            )
        } else {
            let Some((mem_reads, loc)) = parse_mem(access_size, expected_imm) else {
                return DecodedInsn::BARRIER;
            };
            DecodedInsn::memory_classed(
                mem_reads,
                simd_reg(u32::from(register)),
                MemAccess::Load(loc),
                mem_class,
                model,
            )
        }
    };

    // Helper for 3-operand VEX ops: reads `vvvv` and `rm` (vec or mem), writes `reg`.
    let decode_binary = |access_size: u8,
                         expected_imm: usize,
                         reg_class: InstructionSchedulingClass,
                         mem_class: InstructionSchedulingClass|
     -> DecodedInsn {
        if is_reg {
            if !reg_len_ok(expected_imm) {
                return DecodedInsn::BARRIER;
            }
            DecodedInsn::pure_classed(
                simd_reg(u32::from(vex.vvvv)) | simd_reg(u32::from(rm_register)),
                simd_reg(u32::from(register)),
                reg_class,
                model,
            )
        } else {
            let Some((mem_reads, loc)) = parse_mem(access_size, expected_imm) else {
                return DecodedInsn::BARRIER;
            };
            DecodedInsn::memory_classed(
                simd_reg(u32::from(vex.vvvv)) | mem_reads,
                simd_reg(u32::from(register)),
                MemAccess::Load(loc),
                mem_class,
                model,
            )
        }
    };

    // Packed FMA (`vfmadd*`/`vfmsub*`/`vfnmadd*`/`vfnmsub*` ps/pd): reads `reg`, `vvvv`, and `rm`.
    if vex.packed_fma() {
        let base_reads = simd_reg(u32::from(register)) | simd_reg(u32::from(vex.vvvv));
        return if is_reg {
            if !reg_len_ok(0) {
                return DecodedInsn::BARRIER;
            }
            DecodedInsn::pure_classed(
                base_reads | simd_reg(u32::from(rm_register)),
                simd_reg(u32::from(register)),
                InstructionSchedulingClass::VecFpFma,
                model,
            )
        } else {
            let Some((mem_reads, loc)) = parse_mem(vec_bytes, 0) else {
                return DecodedInsn::BARRIER;
            };
            DecodedInsn::memory_classed(
                base_reads | mem_reads,
                simd_reg(u32::from(register)),
                MemAccess::Load(loc),
                InstructionSchedulingClass::VecFpFmaMem,
                model,
            )
        };
    }

    match vex.map {
        1 => match vex.opcode {
            // Full-vector loads/copies (`vmovups/upd/aps/apd/dqa/dqu`) and scalar `vmovss`/`vmovsd`.
            0x10 | 0x28 if matches!(vex.pp, 0 | 1) => {
                if vex.vvvv != 0 {
                    return DecodedInsn::BARRIER;
                }
                decode_unary(
                    vec_bytes,
                    0,
                    InstructionSchedulingClass::VecCopy,
                    InstructionSchedulingClass::VecLoad,
                )
            }
            0x6f if matches!(vex.pp, 1 | 2) => decode_unary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecCopy,
                InstructionSchedulingClass::VecLoad,
            ),
            0x10 if matches!(vex.pp, 2 | 3) => {
                let scalar_size = if vex.pp == 2 { 4 } else { 8 };
                if is_reg {
                    if !reg_len_ok(0) {
                        return DecodedInsn::BARRIER;
                    }
                    DecodedInsn::pure_classed(
                        simd_reg(u32::from(vex.vvvv)) | simd_reg(u32::from(rm_register)),
                        simd_reg(u32::from(register)),
                        InstructionSchedulingClass::VecShuffleInLane,
                        model,
                    )
                } else if vex.vvvv == 0 {
                    let Some((mem_reads, loc)) = parse_mem(scalar_size, 0) else {
                        return DecodedInsn::BARRIER;
                    };
                    DecodedInsn::memory_classed(
                        mem_reads,
                        simd_reg(u32::from(register)),
                        MemAccess::Load(loc),
                        InstructionSchedulingClass::VecLoad,
                        model,
                    )
                } else {
                    DecodedInsn::BARRIER
                }
            }
            // Full-vector stores/copies (`vmovups/upd/aps/apd/dqa/dqu/ntdq`) and scalar `vmovss`/`vmovsd` stores.
            0x11 | 0x29 if matches!(vex.pp, 0 | 1) => {
                if vex.vvvv != 0 {
                    return DecodedInsn::BARRIER;
                }
                if is_reg {
                    if !reg_len_ok(0) {
                        return DecodedInsn::BARRIER;
                    }
                    DecodedInsn::pure_classed(
                        simd_reg(u32::from(register)),
                        simd_reg(u32::from(rm_register)),
                        InstructionSchedulingClass::VecCopy,
                        model,
                    )
                } else {
                    let Some((mem_reads, loc)) = parse_mem(vec_bytes, 0) else {
                        return DecodedInsn::BARRIER;
                    };
                    DecodedInsn::memory_classed(
                        simd_reg(u32::from(register)) | mem_reads,
                        0,
                        MemAccess::Store(loc),
                        InstructionSchedulingClass::VecStore,
                        model,
                    )
                }
            }
            0x7f if matches!(vex.pp, 1 | 2) => {
                if vex.vvvv != 0 {
                    return DecodedInsn::BARRIER;
                }
                if is_reg {
                    if !reg_len_ok(0) {
                        return DecodedInsn::BARRIER;
                    }
                    DecodedInsn::pure_classed(
                        simd_reg(u32::from(register)),
                        simd_reg(u32::from(rm_register)),
                        InstructionSchedulingClass::VecCopy,
                        model,
                    )
                } else {
                    let Some((mem_reads, loc)) = parse_mem(vec_bytes, 0) else {
                        return DecodedInsn::BARRIER;
                    };
                    DecodedInsn::memory_classed(
                        simd_reg(u32::from(register)) | mem_reads,
                        0,
                        MemAccess::Store(loc),
                        InstructionSchedulingClass::VecStore,
                        model,
                    )
                }
            }
            0xe7 if vex.pp == 1 && !is_reg && vex.vvvv == 0 => {
                let Some((mem_reads, loc)) = parse_mem(vec_bytes, 0) else {
                    return DecodedInsn::BARRIER;
                };
                DecodedInsn::memory_classed(
                    simd_reg(u32::from(register)) | mem_reads,
                    0,
                    MemAccess::Store(loc),
                    InstructionSchedulingClass::VecStore,
                    model,
                )
            }
            0x11 if matches!(vex.pp, 2 | 3) => {
                let scalar_size = if vex.pp == 2 { 4 } else { 8 };
                if is_reg {
                    if !reg_len_ok(0) {
                        return DecodedInsn::BARRIER;
                    }
                    DecodedInsn::pure_classed(
                        simd_reg(u32::from(vex.vvvv)) | simd_reg(u32::from(register)),
                        simd_reg(u32::from(rm_register)),
                        InstructionSchedulingClass::VecShuffleInLane,
                        model,
                    )
                } else if vex.vvvv == 0 {
                    let Some((mem_reads, loc)) = parse_mem(scalar_size, 0) else {
                        return DecodedInsn::BARRIER;
                    };
                    DecodedInsn::memory_classed(
                        simd_reg(u32::from(register)) | mem_reads,
                        0,
                        MemAccess::Store(loc),
                        InstructionSchedulingClass::VecStore,
                        model,
                    )
                } else {
                    DecodedInsn::BARRIER
                }
            }
            // Half-vector loads (`vmovlps/lpd/hps/hpd`) merge 8 bytes from memory with `vvvv`.
            0x12 | 0x16 if matches!(vex.pp, 0 | 1) && !is_reg => {
                let Some((mem_reads, loc)) = parse_mem(8, 0) else {
                    return DecodedInsn::BARRIER;
                };
                DecodedInsn::memory_classed(
                    simd_reg(u32::from(vex.vvvv)) | mem_reads,
                    simd_reg(u32::from(register)),
                    MemAccess::Load(loc),
                    InstructionSchedulingClass::VecShuffleInLaneMem,
                    model,
                )
            }
            // Half-vector stores (`vmovlps/lpd/hps/hpd`).
            0x13 | 0x17 if matches!(vex.pp, 0 | 1) && !is_reg && vex.vvvv == 0 => {
                let Some((mem_reads, loc)) = parse_mem(8, 0) else {
                    return DecodedInsn::BARRIER;
                };
                DecodedInsn::memory_classed(
                    simd_reg(u32::from(register)) | mem_reads,
                    0,
                    MemAccess::Store(loc),
                    InstructionSchedulingClass::VecStore,
                    model,
                )
            }
            // `vmovd`/`vmovq` GPR/mem -> XMM (`map 1, pp=1, 0x6e`).
            0x6e if vex.pp == 1 && vex.vvvv == 0 => {
                if is_reg {
                    if !reg_len_ok(0) {
                        return DecodedInsn::BARRIER;
                    }
                    DecodedInsn::pure_classed(
                        x86_gpr(rm_register),
                        simd_reg(u32::from(register)),
                        InstructionSchedulingClass::VecGprTransfer,
                        model,
                    )
                } else {
                    let size = if vex.w != 0 { 8 } else { 4 };
                    let Some((mem_reads, loc)) = parse_mem(size, 0) else {
                        return DecodedInsn::BARRIER;
                    };
                    DecodedInsn::memory_classed(
                        mem_reads,
                        simd_reg(u32::from(register)),
                        MemAccess::Load(loc),
                        InstructionSchedulingClass::VecLoad,
                        model,
                    )
                }
            }
            // `vmovd`/`vmovq` XMM -> GPR/mem (`map 1, pp=1, 0x7e`) and `vmovq` XMM/m64 -> XMM (`pp=2, 0x7e`).
            0x7e if vex.pp == 1 && vex.vvvv == 0 => {
                if is_reg {
                    if !reg_len_ok(0) {
                        return DecodedInsn::BARRIER;
                    }
                    DecodedInsn::pure_classed(
                        simd_reg(u32::from(register)),
                        x86_gpr(rm_register),
                        InstructionSchedulingClass::VecGprTransfer,
                        model,
                    )
                } else {
                    let size = if vex.w != 0 { 8 } else { 4 };
                    let Some((mem_reads, loc)) = parse_mem(size, 0) else {
                        return DecodedInsn::BARRIER;
                    };
                    DecodedInsn::memory_classed(
                        simd_reg(u32::from(register)) | mem_reads,
                        0,
                        MemAccess::Store(loc),
                        InstructionSchedulingClass::VecStore,
                        model,
                    )
                }
            }
            0x7e if vex.pp == 2 && vex.vvvv == 0 => decode_unary(
                8,
                0,
                InstructionSchedulingClass::VecCopy,
                InstructionSchedulingClass::VecLoad,
            ),
            // `vmovq` XMM -> XMM/m64 (`map 1, pp=1, 0xd6`).
            0xd6 if vex.pp == 1 && vex.vvvv == 0 => {
                if is_reg {
                    if !reg_len_ok(0) {
                        return DecodedInsn::BARRIER;
                    }
                    DecodedInsn::pure_classed(
                        simd_reg(u32::from(register)),
                        simd_reg(u32::from(rm_register)),
                        InstructionSchedulingClass::VecCopy,
                        model,
                    )
                } else {
                    let Some((mem_reads, loc)) = parse_mem(8, 0) else {
                        return DecodedInsn::BARRIER;
                    };
                    DecodedInsn::memory_classed(
                        simd_reg(u32::from(register)) | mem_reads,
                        0,
                        MemAccess::Store(loc),
                        InstructionSchedulingClass::VecStore,
                        model,
                    )
                }
            }
            // `vpmovmskb r32/r64, xmm/ymm`.
            0xd7 if vex.pp == 1 && is_reg && vex.vvvv == 0 && reg_len_ok(0) => {
                DecodedInsn::pure_classed(
                    simd_reg(u32::from(rm_register)),
                    x86_gpr(register),
                    InstructionSchedulingClass::VecGprTransfer,
                    model,
                )
            }
            // Bitwise FP logic (`vandps/pd`, `vandnps/pd`, `vorps/pd`, `vxorps/pd`).
            0x57 if matches!(vex.pp, 0 | 1)
                && is_reg
                && vex.vvvv == rm_register
                && reg_len_ok(0) =>
            {
                DecodedInsn::pure_classed(
                    0,
                    simd_reg(u32::from(register)),
                    InstructionSchedulingClass::VecZero,
                    model,
                )
            }
            0x54..=0x57 if matches!(vex.pp, 0 | 1) => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecIntAlu,
                InstructionSchedulingClass::VecIntAluMem,
            ),
            // Floating-point arithmetic (`vadd/vmul/vsub/vmin/vdiv/vmax ps/pd/ss/sd`).
            0x58 | 0x5c | 0x5d | 0x5f => {
                let (access_size, reg_class, mem_class) = match vex.pp {
                    0 => (
                        vec_bytes,
                        InstructionSchedulingClass::VecF32Alu,
                        InstructionSchedulingClass::VecF32AluMem,
                    ),
                    1 => (
                        vec_bytes,
                        InstructionSchedulingClass::VecF64Alu,
                        InstructionSchedulingClass::VecF64AluMem,
                    ),
                    2 => (
                        4,
                        InstructionSchedulingClass::VecF32Alu,
                        InstructionSchedulingClass::VecF32AluMem,
                    ),
                    _ => (
                        8,
                        InstructionSchedulingClass::VecF64Alu,
                        InstructionSchedulingClass::VecF64AluMem,
                    ),
                };
                decode_binary(access_size, 0, reg_class, mem_class)
            }
            0x59 => {
                let (access_size, reg_class, mem_class) = match vex.pp {
                    0 => (
                        vec_bytes,
                        InstructionSchedulingClass::VecF32Mul,
                        InstructionSchedulingClass::VecF32MulMem,
                    ),
                    1 => (
                        vec_bytes,
                        InstructionSchedulingClass::VecF64Mul,
                        InstructionSchedulingClass::VecF64MulMem,
                    ),
                    2 => (
                        4,
                        InstructionSchedulingClass::VecF32Mul,
                        InstructionSchedulingClass::VecF32MulMem,
                    ),
                    _ => (
                        8,
                        InstructionSchedulingClass::VecF64Mul,
                        InstructionSchedulingClass::VecF64MulMem,
                    ),
                };
                decode_binary(access_size, 0, reg_class, mem_class)
            }
            0x5e => {
                let access_size = match vex.pp {
                    2 => 4,
                    3 => 8,
                    _ => vec_bytes,
                };
                decode_binary(
                    access_size,
                    0,
                    InstructionSchedulingClass::VecFpDiv,
                    InstructionSchedulingClass::VecFpDivMem,
                )
            }
            // Floating-point / integer conversions (`vcvt*`).
            0x5a => match vex.pp {
                0 => decode_unary(
                    vec_bytes / 2,
                    0,
                    InstructionSchedulingClass::VecConvert,
                    InstructionSchedulingClass::VecConvertMem,
                ),
                1 => decode_unary(
                    vec_bytes,
                    0,
                    InstructionSchedulingClass::VecConvert,
                    InstructionSchedulingClass::VecConvertMem,
                ),
                2 => decode_binary(
                    4,
                    0,
                    InstructionSchedulingClass::VecConvert,
                    InstructionSchedulingClass::VecConvertMem,
                ),
                _ => decode_binary(
                    8,
                    0,
                    InstructionSchedulingClass::VecConvert,
                    InstructionSchedulingClass::VecConvertMem,
                ),
            },
            0x5b if matches!(vex.pp, 0..=2) => decode_unary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecConvert,
                InstructionSchedulingClass::VecConvertMem,
            ),
            0xe6 if matches!(vex.pp, 1..=3) => {
                let access_size = if vex.pp == 2 {
                    vec_bytes / 2
                } else {
                    vec_bytes
                };
                decode_unary(
                    access_size,
                    0,
                    InstructionSchedulingClass::VecConvert,
                    InstructionSchedulingClass::VecConvertMem,
                )
            }
            // In-lane immediate shuffles (`vpshufd`/`vpshuflw`/`vpshufhw`).
            0x70 if matches!(vex.pp, 1..=3) => decode_unary(
                vec_bytes,
                1,
                InstructionSchedulingClass::VecShuffleInLane,
                InstructionSchedulingClass::VecShuffleInLaneMem,
            ),
            // Immediate packed integer shifts (`vpsll*/vpsrl*/vpsra*/vpslldq/vpsrldq`).
            0x71..=0x73 if vex.pp == 1 && is_reg && reg_len_ok(1) => {
                let subop = (modrm >> 3) & 7;
                let valid_subop = match vex.opcode {
                    0x71 | 0x72 => matches!(subop, 2 | 4 | 6),
                    0x73 => matches!(subop, 2 | 3 | 6 | 7),
                    _ => false,
                };
                if !valid_subop {
                    return DecodedInsn::BARRIER;
                }
                DecodedInsn::pure_classed(
                    simd_reg(u32::from(rm_register)),
                    simd_reg(u32::from(vex.vvvv)),
                    InstructionSchedulingClass::VecShift,
                    model,
                )
            }
            // `vshufps`/`vshufpd`.
            0xc6 if matches!(vex.pp, 0 | 1) => decode_binary(
                vec_bytes,
                1,
                InstructionSchedulingClass::VecShuffleInLane,
                InstructionSchedulingClass::VecShuffleInLaneMem,
            ),
            // `vpxor` zero-idiom (`vpxor reg, src, src`).
            0xef if vex.pp == 1 && is_reg && vex.vvvv == rm_register && reg_len_ok(0) => {
                DecodedInsn::pure_classed(
                    0,
                    simd_reg(u32::from(register)),
                    InstructionSchedulingClass::VecZero,
                    model,
                )
            }
            // Packed integer unpack (`vpunpck*`).
            0x60..=0x62 | 0x68..=0x6a | 0x6c | 0x6d if vex.pp == 1 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecShuffleInLane,
                InstructionSchedulingClass::VecShuffleInLaneMem,
            ),
            // Packed integer narrow/pack (`vpacksswb`, `vpackuswb`, `vpackssdw`).
            0x63 | 0x67 | 0x6b if vex.pp == 1 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecNarrow,
                InstructionSchedulingClass::VecNarrowMem,
            ),
            // Packed integer saturating add/sub (`vpaddsb/sw/usb/usw`, `vpsubsb/sw/usb/usw`).
            0xd8 | 0xd9 | 0xdc | 0xdd | 0xe8 | 0xe9 | 0xec | 0xed if vex.pp == 1 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecSatAlu,
                InstructionSchedulingClass::VecSatAluMem,
            ),
            // Packed 16-bit integer multiply and `vpmuludq`.
            0xd5 | 0xe4 | 0xe5 | 0xf4 if vex.pp == 1 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecMulI16,
                InstructionSchedulingClass::VecMulI16Mem,
            ),
            // `vpmaddwd`.
            0xf5 if vex.pp == 1 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecMlaI16,
                InstructionSchedulingClass::VecMlaI16Mem,
            ),
            // General packed integer ALU / compare / bitwise / min / max / avg / sad.
            0x64..=0x66
            | 0x74..=0x76
            | 0xd4
            | 0xda
            | 0xdb
            | 0xde
            | 0xdf
            | 0xe0
            | 0xe3
            | 0xea
            | 0xeb
            | 0xee
            | 0xef
            | 0xf6
            | 0xf8..=0xfe
                if vex.pp == 1 =>
            {
                decode_binary(
                    vec_bytes,
                    0,
                    InstructionSchedulingClass::VecIntAlu,
                    InstructionSchedulingClass::VecIntAluMem,
                )
            }
            _ => DecodedInsn::BARRIER,
        },
        2 if vex.pp == 1 => match vex.opcode {
            // `vpshufb`.
            0x00 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecShuffleInLane,
                InstructionSchedulingClass::VecShuffleInLaneMem,
            ),
            // `vpmaddubsw`.
            0x04 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecMlaI16,
                InstructionSchedulingClass::VecMlaI16Mem,
            ),
            // `vpmulhrsw`.
            0x0b => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecMulI16,
                InstructionSchedulingClass::VecMulI16Mem,
            ),
            // Cross-lane permutes (`vpermps`, `vpermd`).
            0x16 | 0x36 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecPermuteCrossLane,
                InstructionSchedulingClass::VecPermuteCrossLaneMem,
            ),
            // Broadcasts (`vbroadcastss/sd/f128`, `vpbroadcastb/w/d/q/i128`).
            0x18 | 0x19 | 0x58 | 0x59 | 0x78 | 0x79 => {
                let access_size = match vex.opcode {
                    0x78 => 1,
                    0x79 => 2,
                    0x18 | 0x58 => 4,
                    _ => 8,
                };
                decode_unary(
                    access_size,
                    0,
                    InstructionSchedulingClass::VecShuffleInLane,
                    InstructionSchedulingClass::VecBroadcastMem,
                )
            }
            0x1a | 0x5a if !is_reg => decode_unary(
                16,
                0,
                InstructionSchedulingClass::VecShuffleInLane,
                InstructionSchedulingClass::VecBroadcastMem,
            ),
            // Packed integer abs (`vpabsb/w/d`).
            0x1c..=0x1e => decode_unary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecIntAlu,
                InstructionSchedulingClass::VecIntAluMem,
            ),
            // Widening sign/zero extensions (`vpmovsx*`/`vpmovzx*`) with exact sub-vector memory width.
            0x20..=0x25 | 0x30..=0x35 => {
                let access_size = match vex.opcode & 0x0f {
                    0x0 | 0x3 | 0x5 => vec_bytes / 2,
                    0x1 | 0x4 => vec_bytes / 4,
                    _ => vec_bytes / 8,
                };
                decode_unary(
                    access_size,
                    0,
                    InstructionSchedulingClass::VecWiden,
                    InstructionSchedulingClass::VecWidenMem,
                )
            }
            // `vpackusdw`.
            0x2b => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecNarrow,
                InstructionSchedulingClass::VecNarrowMem,
            ),
            // `vpmulld`.
            0x40 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecMulI32,
                InstructionSchedulingClass::VecMulI32Mem,
            ),
            // Variable shifts (`vpsrlvd/q`, `vpsravd`, `vpsllvd/q`).
            0x45..=0x47 => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecShift,
                InstructionSchedulingClass::VecShiftMem,
            ),
            // Packed integer compare / min / max (`vpcmpeqq`, `vpcmpgtq`, `vpmin*`, `vpmax*`).
            0x29 | 0x37..=0x3f => decode_binary(
                vec_bytes,
                0,
                InstructionSchedulingClass::VecIntAlu,
                InstructionSchedulingClass::VecIntAluMem,
            ),
            _ => DecodedInsn::BARRIER,
        },
        3 if vex.pp == 1 => match vex.opcode {
            // `vpermq`/`vpermpd`.
            0x00 | 0x01 => decode_unary(
                vec_bytes,
                1,
                InstructionSchedulingClass::VecPermuteCrossLane,
                InstructionSchedulingClass::VecPermuteCrossLaneMem,
            ),
            // `vperm2i128`.
            0x46 => decode_binary(
                vec_bytes,
                1,
                InstructionSchedulingClass::VecPermuteCrossLane,
                InstructionSchedulingClass::VecPermuteCrossLaneMem,
            ),
            // `vpblendd`, `vpblendw`, `vpalignr`.
            0x02 | 0x0e | 0x0f => decode_binary(
                vec_bytes,
                1,
                InstructionSchedulingClass::VecShuffleInLane,
                InstructionSchedulingClass::VecShuffleInLaneMem,
            ),
            // `vinsertf128`/`vinserti128` (memory operand is always 16 bytes).
            0x18 | 0x38 => decode_binary(
                16,
                1,
                InstructionSchedulingClass::VecLaneInsertReg,
                InstructionSchedulingClass::VecLaneInsertMem,
            ),
            // `vextractf128`/`vextracti128` (memory operand is always 16 bytes).
            0x19 | 0x39 if vex.vvvv == 0 => {
                if is_reg {
                    if !reg_len_ok(1) {
                        return DecodedInsn::BARRIER;
                    }
                    DecodedInsn::pure_classed(
                        simd_reg(u32::from(register)),
                        simd_reg(u32::from(rm_register)),
                        InstructionSchedulingClass::VecLaneExtractReg,
                        model,
                    )
                } else {
                    let Some((mem_reads, loc)) = parse_mem(16, 1) else {
                        return DecodedInsn::BARRIER;
                    };
                    DecodedInsn::memory_classed(
                        simd_reg(u32::from(register)) | mem_reads,
                        0,
                        MemAccess::Store(loc),
                        InstructionSchedulingClass::VecLaneExtractMem,
                        model,
                    )
                }
            }
            _ => DecodedInsn::BARRIER,
        },
        _ => DecodedInsn::BARRIER,
    }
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
