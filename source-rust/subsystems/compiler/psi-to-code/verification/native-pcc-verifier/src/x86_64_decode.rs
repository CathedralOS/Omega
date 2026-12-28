//! Independent linear-time single-pass `x86_64` instruction decoder.
//!
//! Designed strictly for the native PCC TCB: `#![forbid(unsafe_code)]`, zero
//! heap allocations, zero backtracking, and fail-closed rejection of unknown,
//! reserved, or truncated encodings.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub const X86_REG_RAX: u8 = 0;
pub const X86_REG_RCX: u8 = 1;
pub const X86_REG_RDX: u8 = 2;
pub const X86_REG_RBX: u8 = 3;
pub const X86_REG_RSP: u8 = 4;
pub const X86_REG_RBP: u8 = 5;
pub const X86_REG_RSI: u8 = 6;
pub const X86_REG_RDI: u8 = 7;
pub const X86_REG_R8: u8 = 8;
pub const X86_REG_R9: u8 = 9;
pub const X86_REG_R10: u8 = 10;
pub const X86_REG_R11: u8 = 11;
pub const X86_REG_R12: u8 = 12;
pub const X86_REG_R13: u8 = 13;
pub const X86_REG_R14: u8 = 14;
pub const X86_REG_R15: u8 = 15;

#[inline]
pub const fn gpr_bit(register: u8) -> u16 {
    1u16 << (register & 15)
}

#[inline]
pub const fn vec_bit(register: u8) -> u32 {
    1u32 << (register & 31)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86DecodeError {
    EmptyInput,
    TooManyPrefixes,
    InvalidVexOrEvexPrefix,
    TruncatedInstruction,
    UnknownOpcode { map: u8, opcode: u8, extension: u8 },
    InvalidOperandForm,
    InstructionTooLong,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86InsnKind {
    Nop,
    Push { reg: u8 },
    Pop { reg: u8 },
    StackAdjust { delta: i32 },
    StackProbeTouch,
    Move,
    Lea,
    Alu,
    VectorOrFloat,
    JumpRel,
    JumpIndirect,
    CondJumpRel,
    CallRel,
    CallIndirect,
    Return,
    Trap,
    Syscall,
    FenceOrSystem,
    StringOp,
    Atomic,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86MemAccess {
    pub base_reg: Option<u8>,
    pub index_reg: Option<u8>,
    pub rip_relative: bool,
    pub disp: i32,
    pub is_read: bool,
    pub is_write: bool,
    pub is_vector: bool,
    pub access_reg: Option<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedX86Insn {
    pub len: u8,
    pub kind: X86InsnKind,
    pub gpr_reads: u16,
    pub gpr_writes: u16,
    pub vec_reads: u32,
    pub vec_writes: u32,
    pub mem_access: Option<X86MemAccess>,
    pub stack_delta: i32,
    pub rel_branch_target: Option<i32>,
    pub is_zero_idiom: bool,
}

#[derive(Clone, Copy)]
struct Prefixes {
    has_lock: bool,
    has_rep: bool,
    has_repne: bool,
    has_op_size: bool,
    has_addr_size: bool,
    has_rex: bool,
    rex_w: bool,
    rex_r: u8,
    rex_x: u8,
    rex_b: u8,
}

#[derive(Clone, Copy)]
struct ModRmDecoded {
    mod_bits: u8,
    reg_field: u8,
    reg_full: u8,
    rm_reg_full: u8,
    mem_base: Option<u8>,
    mem_index: Option<u8>,
    rip_relative: bool,
    disp: i32,
}

fn take_byte(bytes: &[u8], cursor: &mut usize) -> Result<u8, X86DecodeError> {
    let byte = *bytes
        .get(*cursor)
        .ok_or(X86DecodeError::TruncatedInstruction)?;
    *cursor += 1;
    Ok(byte)
}

fn take_i8(bytes: &[u8], cursor: &mut usize) -> Result<i8, X86DecodeError> {
    Ok(take_byte(bytes, cursor)? as i8)
}

fn take_u16(bytes: &[u8], cursor: &mut usize) -> Result<u16, X86DecodeError> {
    let slice = bytes
        .get(*cursor..*cursor + 2)
        .ok_or(X86DecodeError::TruncatedInstruction)?;
    *cursor += 2;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn take_i32(bytes: &[u8], cursor: &mut usize) -> Result<i32, X86DecodeError> {
    let slice = bytes
        .get(*cursor..*cursor + 4)
        .ok_or(X86DecodeError::TruncatedInstruction)?;
    *cursor += 4;
    Ok(i32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn skip_bytes(bytes: &[u8], cursor: &mut usize, count: usize) -> Result<(), X86DecodeError> {
    if bytes.len().saturating_sub(*cursor) < count {
        return Err(X86DecodeError::TruncatedInstruction);
    }
    *cursor += count;
    Ok(())
}

fn decode_modrm(
    bytes: &[u8],
    cursor: &mut usize,
    ext_r: u8,
    ext_x: u8,
    ext_b: u8,
    evex_disp8_scale: i32,
) -> Result<ModRmDecoded, X86DecodeError> {
    let modrm = take_byte(bytes, cursor)?;
    let mod_bits = modrm >> 6;
    let reg_field = (modrm >> 3) & 7;
    let rm_field = modrm & 7;
    let reg_full = reg_field | (ext_r << 3);

    if mod_bits == 3 {
        let rm_reg_full = rm_field | (ext_b << 3);
        return Ok(ModRmDecoded {
            mod_bits,
            reg_field,
            reg_full,
            rm_reg_full,
            mem_base: None,
            mem_index: None,
            rip_relative: false,
            disp: 0,
        });
    }

    let mut mem_base = None;
    let mut mem_index = None;
    let mut rip_relative = false;
    let mut disp = 0i32;

    if rm_field == 4 {
        let sib = take_byte(bytes, cursor)?;
        let index_field = (sib >> 3) & 7;
        let base_field = sib & 7;
        let index_full = index_field | (ext_x << 3);
        let base_full = base_field | (ext_b << 3);
        if index_full != X86_REG_RSP {
            mem_index = Some(index_full);
        }
        if base_field == 5 && mod_bits == 0 {
            disp = take_i32(bytes, cursor)?;
        } else {
            mem_base = Some(base_full);
        }
    } else if rm_field == 5 && mod_bits == 0 {
        rip_relative = true;
        disp = take_i32(bytes, cursor)?;
    } else {
        mem_base = Some(rm_field | (ext_b << 3));
    }

    if mod_bits == 1 {
        let raw_disp = i32::from(take_i8(bytes, cursor)?);
        disp = raw_disp.wrapping_mul(evex_disp8_scale);
    } else if mod_bits == 2 {
        disp = take_i32(bytes, cursor)?;
    }

    Ok(ModRmDecoded {
        mod_bits,
        reg_field,
        reg_full,
        rm_reg_full: rm_field | (ext_b << 3),
        mem_base,
        mem_index,
        rip_relative,
        disp,
    })
}

fn address_reads(modrm: &ModRmDecoded) -> u16 {
    let mut mask = 0u16;
    if let Some(base) = modrm.mem_base {
        mask |= gpr_bit(base);
    }
    if let Some(index) = modrm.mem_index {
        mask |= gpr_bit(index);
    }
    mask
}

fn build_mem_access(
    modrm: &ModRmDecoded,
    is_read: bool,
    is_write: bool,
    is_vector: bool,
    access_reg: Option<u8>,
) -> Option<X86MemAccess> {
    if modrm.mod_bits == 3 {
        None
    } else {
        Some(X86MemAccess {
            base_reg: modrm.mem_base,
            index_reg: modrm.mem_index,
            rip_relative: modrm.rip_relative,
            disp: modrm.disp,
            is_read,
            is_write,
            is_vector,
            access_reg,
        })
    }
}

fn finish_insn(
    cursor: usize,
    kind: X86InsnKind,
    gpr_reads: u16,
    gpr_writes: u16,
    vec_reads: u32,
    vec_writes: u32,
    mem_access: Option<X86MemAccess>,
    stack_delta: i32,
    rel_branch_target: Option<i32>,
    is_zero_idiom: bool,
) -> Result<DecodedX86Insn, X86DecodeError> {
    if cursor == 0 || cursor > 15 {
        return Err(X86DecodeError::InstructionTooLong);
    }
    Ok(DecodedX86Insn {
        len: cursor as u8,
        kind,
        gpr_reads,
        gpr_writes,
        vec_reads,
        vec_writes,
        mem_access,
        stack_delta,
        rel_branch_target,
        is_zero_idiom,
    })
}

pub fn decode_x86_64_instruction(bytes: &[u8]) -> Result<DecodedX86Insn, X86DecodeError> {
    if bytes.is_empty() {
        return Err(X86DecodeError::EmptyInput);
    }
    let mut cursor = 0usize;
    let mut prefixes = Prefixes {
        has_lock: false,
        has_rep: false,
        has_repne: false,
        has_op_size: false,
        has_addr_size: false,
        has_rex: false,
        rex_w: false,
        rex_r: 0,
        rex_x: 0,
        rex_b: 0,
    };

    let mut legacy_count = 0u8;
    loop {
        let next = *bytes
            .get(cursor)
            .ok_or(X86DecodeError::TruncatedInstruction)?;
        match next {
            0xF0 => prefixes.has_lock = true,
            0xF2 => prefixes.has_repne = true,
            0xF3 => prefixes.has_rep = true,
            0x66 => prefixes.has_op_size = true,
            0x67 => prefixes.has_addr_size = true,
            0x26 | 0x2E | 0x36 | 0x3E | 0x64 | 0x65 => {}
            _ => break,
        }
        legacy_count += 1;
        if legacy_count > 4 {
            return Err(X86DecodeError::TooManyPrefixes);
        }
        cursor += 1;
    }

    let peek = *bytes
        .get(cursor)
        .ok_or(X86DecodeError::TruncatedInstruction)?;
    if matches!(peek, 0xC4 | 0xC5 | 0x62) {
        if prefixes.has_lock || prefixes.has_op_size || prefixes.has_rep || prefixes.has_repne {
            return Err(X86DecodeError::InvalidVexOrEvexPrefix);
        }
        return decode_vex_or_evex(bytes, &mut cursor, peek);
    }

    if (0x40..=0x4F).contains(&peek) {
        prefixes.has_rex = true;
        prefixes.rex_w = (peek & 0x08) != 0;
        prefixes.rex_r = (peek >> 2) & 1;
        prefixes.rex_x = (peek >> 1) & 1;
        prefixes.rex_b = peek & 1;
        cursor += 1;
    }

    let opcode = take_byte(bytes, &mut cursor)?;
    if opcode == 0x0F {
        return decode_0f(bytes, &mut cursor, prefixes);
    }
    decode_primary(bytes, &mut cursor, prefixes, opcode)
}

fn decode_vex_or_evex(
    bytes: &[u8],
    cursor: &mut usize,
    lead: u8,
) -> Result<DecodedX86Insn, X86DecodeError> {
    *cursor += 1;
    let (map, ext_r, ext_x, ext_b, vvvv, pp, vex_l, is_evex) = match lead {
        0xC5 => {
            let byte1 = take_byte(bytes, cursor)?;
            let ext_r = (!byte1 >> 7) & 1;
            let vvvv = (!byte1 >> 3) & 15;
            let vex_l = (byte1 >> 2) & 1;
            let pp = byte1 & 3;
            (1u8, ext_r, 0u8, 0u8, vvvv, pp, vex_l, false)
        }
        0xC4 => {
            let byte1 = take_byte(bytes, cursor)?;
            let byte2 = take_byte(bytes, cursor)?;
            let ext_r = (!byte1 >> 7) & 1;
            let ext_x = (!byte1 >> 6) & 1;
            let ext_b = (!byte1 >> 5) & 1;
            let map = byte1 & 0x1F;
            if !matches!(map, 1..=3) {
                return Err(X86DecodeError::InvalidVexOrEvexPrefix);
            }
            let vvvv = (!byte2 >> 3) & 15;
            let vex_l = (byte2 >> 2) & 1;
            let pp = byte2 & 3;
            (map, ext_r, ext_x, ext_b, vvvv, pp, vex_l, false)
        }
        0x62 => {
            let payload0 = take_byte(bytes, cursor)?;
            let payload1 = take_byte(bytes, cursor)?;
            let payload2 = take_byte(bytes, cursor)?;
            if (payload0 & 0x0C) != 0 || (payload1 & 0x04) == 0 {
                return Err(X86DecodeError::InvalidVexOrEvexPrefix);
            }
            let map = payload0 & 0x03;
            if !matches!(map, 1..=3) {
                return Err(X86DecodeError::InvalidVexOrEvexPrefix);
            }
            let ext_r = (!payload0 >> 7) & 1;
            let ext_x = (!payload0 >> 6) & 1;
            let ext_b = (!payload0 >> 5) & 1;
            let vvvv = ((!payload1 >> 3) & 15) | (((!payload2 >> 3) & 1) << 4);
            let pp = payload1 & 3;
            (map, ext_r, ext_x, ext_b, vvvv, pp, 0u8, true)
        }
        _ => return Err(X86DecodeError::InvalidVexOrEvexPrefix),
    };

    let opcode = take_byte(bytes, cursor)?;

    // VZEROUPPER (`vex_l == 0`, `C5 F8 77`) only clears upper YMM lanes (bits 128..255),
    // preserving the Win64 callee-saved lower 128-bit XMM6..XMM15 lanes (`vec_writes = 0`).
    // VZEROALL (`vex_l == 1`, `C5 FC 77`) clears all 16 XMM/YMM registers (`vec_writes = 0xFFFF`).
    if map == 1 && opcode == 0x77 && !is_evex {
        let vec_writes = if vex_l == 0 { 0 } else { 0xFFFF };
        return finish_insn(
            *cursor,
            X86InsnKind::VectorOrFloat,
            0,
            0,
            0,
            vec_writes,
            None,
            0,
            None,
            false,
        );
    }

    let modrm = decode_modrm(bytes, cursor, ext_r, ext_x, ext_b, 1)?;
    let addr_reads = address_reads(&modrm);

    // BMI1 / BMI2 GPR-only instructions in map 2 (`0F38`) and map 3 (`0F3A`).
    if !is_evex && map == 2 && matches!(opcode, 0xF2 | 0xF3 | 0xF5 | 0xF6 | 0xF7) {
        let mut gpr_reads = addr_reads;
        if modrm.mod_bits == 3 {
            gpr_reads |= gpr_bit(modrm.rm_reg_full);
        }
        let gpr_writes = if opcode == 0xF3 {
            // BLSR/BLSMSK/BLSI write to vvvv
            gpr_bit(vvvv)
        } else {
            // ANDN (F2), BZHI/PEXT/PDEP (F5), MULX (F6), SHLX/SARX/SHRX/BEXTR (F7)
            gpr_reads |= gpr_bit(vvvv);
            if opcode == 0xF6 {
                gpr_reads |= gpr_bit(X86_REG_RDX);
                gpr_bit(modrm.reg_full) | gpr_bit(vvvv)
            } else {
                gpr_bit(modrm.reg_full)
            }
        };
        let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
        return finish_insn(
            *cursor,
            X86InsnKind::Alu,
            gpr_reads,
            gpr_writes,
            0,
            0,
            mem,
            0,
            None,
            false,
        );
    }
    if !is_evex && map == 3 && opcode == 0xF0 {
        // RORX r, r/m, imm8
        let _imm = take_byte(bytes, cursor)?;
        let mut gpr_reads = addr_reads;
        if modrm.mod_bits == 3 {
            gpr_reads |= gpr_bit(modrm.rm_reg_full);
        }
        let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
        return finish_insn(
            *cursor,
            X86InsnKind::Alu,
            gpr_reads,
            gpr_bit(modrm.reg_full),
            0,
            0,
            mem,
            0,
            None,
            false,
        );
    }

    // Immediate byte rules for VEX/EVEX vector instructions.
    let has_imm8 = match map {
        3 => true,
        1 => matches!(
            opcode,
            0x70 | 0x71 | 0x72 | 0x73 | 0xC2 | 0xC4 | 0xC5 | 0xC6
        ),
        2 => false,
        _ => return Err(X86DecodeError::InvalidVexOrEvexPrefix),
    };
    if has_imm8 {
        let _imm = take_byte(bytes, cursor)?;
    }

    // Classify store vs load/reg vector operations accurately (critical for XMM callee-saves!).
    let is_vec_store = map == 1
        && matches!(
            opcode,
            0x11 | 0x13 | 0x17 | 0x29 | 0x2B | 0x7F | 0xD6 | 0xE7
        )
        && modrm.mod_bits != 3;
    let is_vec_load = map == 1
        && matches!(opcode, 0x10 | 0x12 | 0x16 | 0x28 | 0x6F | 0x7E)
        && modrm.mod_bits != 3;

    if is_vec_store {
        let mem = build_mem_access(&modrm, false, true, true, Some(modrm.reg_full));
        return finish_insn(
            *cursor,
            X86InsnKind::Move,
            addr_reads,
            0,
            vec_bit(modrm.reg_full),
            0,
            mem,
            0,
            None,
            false,
        );
    }
    if is_vec_load {
        let mem = build_mem_access(&modrm, true, false, true, Some(modrm.reg_full));
        return finish_insn(
            *cursor,
            X86InsnKind::Move,
            addr_reads,
            0,
            0,
            vec_bit(modrm.reg_full),
            mem,
            0,
            None,
            false,
        );
    }

    // Scalar GPR <-> Vector transfers: vmovd/vmovq (0x6E / 0x7E), vcvtsi2s* (0x2A),
    // vcvtts*2si (0x2C / 0x2D), vpmovmskb (0xD7), vmovmskp* (0x50), vpextr* / vpinsr*.
    let mut gpr_reads = addr_reads;
    let mut gpr_writes = 0u16;
    let mut vec_reads = 0u32;
    let mut vec_writes = 0u32;

    if map == 1 && opcode == 0x6E {
        // vmovd/vmovq xmm, r/m
        if modrm.mod_bits == 3 {
            gpr_reads |= gpr_bit(modrm.rm_reg_full);
        }
        vec_writes |= vec_bit(modrm.reg_full);
    } else if map == 1 && opcode == 0x7E && pp == 1 {
        // vmovd/vmovq r/m, xmm
        vec_reads |= vec_bit(modrm.reg_full);
        if modrm.mod_bits == 3 {
            gpr_writes |= gpr_bit(modrm.rm_reg_full);
        }
    } else if map == 1 && opcode == 0x2A {
        // vcvtsi2ss/vcvtsi2sd xmm, xmm, r/m
        if modrm.mod_bits == 3 {
            gpr_reads |= gpr_bit(modrm.rm_reg_full);
        }
        vec_reads |= vec_bit(vvvv);
        vec_writes |= vec_bit(modrm.reg_full);
    } else if map == 1 && matches!(opcode, 0x2C | 0x2D | 0x50 | 0xD7 | 0xC5) {
        // Vector -> GPR conversions / mask extraction
        if modrm.mod_bits == 3 {
            vec_reads |= vec_bit(modrm.rm_reg_full);
        }
        gpr_writes |= gpr_bit(modrm.reg_full);
    } else if map == 3 && matches!(opcode, 0x14..=0x17) {
        // vpextrb/w/d/q r/m, xmm, imm8
        vec_reads |= vec_bit(modrm.reg_full);
        if modrm.mod_bits == 3 {
            gpr_writes |= gpr_bit(modrm.rm_reg_full);
        }
    } else if (map == 1 && opcode == 0xC4) || (map == 3 && matches!(opcode, 0x20 | 0x22)) {
        // vpinsrb/w/d/q xmm, xmm, r/m, imm8
        if modrm.mod_bits == 3 {
            gpr_reads |= gpr_bit(modrm.rm_reg_full);
        }
        vec_reads |= vec_bit(vvvv);
        vec_writes |= vec_bit(modrm.reg_full);
    } else if map == 1 && matches!(opcode, 0x71..=0x73) {
        // Vector immediate shift: writes vvvv, reads rm
        if modrm.mod_bits == 3 {
            vec_reads |= vec_bit(modrm.rm_reg_full);
        }
        vec_writes |= vec_bit(vvvv);
    } else {
        // General 2- or 3-operand VEX/EVEX vector instruction.
        let is_zero = map == 1
            && matches!(opcode, 0xEF | 0x57)
            && modrm.mod_bits == 3
            && vvvv == modrm.rm_reg_full;
        if !is_zero {
            vec_reads |= vec_bit(vvvv);
            if modrm.mod_bits == 3 {
                vec_reads |= vec_bit(modrm.rm_reg_full);
            }
        }
        let writes_vec = !(map == 1 && matches!(opcode, 0x2E | 0x2F));
        if writes_vec {
            vec_writes |= vec_bit(modrm.reg_full);
        } else {
            vec_reads |= vec_bit(modrm.reg_full);
        }
        let mem = build_mem_access(&modrm, true, false, true, Some(modrm.reg_full));
        return finish_insn(
            *cursor,
            X86InsnKind::VectorOrFloat,
            gpr_reads,
            gpr_writes,
            vec_reads,
            vec_writes,
            mem,
            0,
            None,
            is_zero,
        );
    }

    let mem = build_mem_access(
        &modrm,
        true,
        map == 1 && opcode == 0x7E && pp == 1,
        false,
        Some(modrm.reg_full),
    );
    finish_insn(
        *cursor,
        X86InsnKind::VectorOrFloat,
        gpr_reads,
        gpr_writes,
        vec_reads,
        vec_writes,
        mem,
        0,
        None,
        false,
    )
}

fn decode_primary(
    bytes: &[u8],
    cursor: &mut usize,
    prefixes: Prefixes,
    opcode: u8,
) -> Result<DecodedX86Insn, X86DecodeError> {
    let imm_word_len = if prefixes.has_op_size && !prefixes.rex_w {
        2usize
    } else {
        4usize
    };

    // Standard ALU family: add(0), or(1), adc(2), sbb(3), and(4), sub(5), xor(6), cmp(7).
    if opcode < 0x40 && (opcode & 7) < 6 {
        let group = opcode >> 3;
        let sub = opcode & 7;
        let is_cmp = group == 7;
        let is_xor_or_sub = group == 5 || group == 6;
        match sub {
            0 | 1 => {
                // ALU r/m, r
                let modrm = decode_modrm(
                    bytes,
                    cursor,
                    prefixes.rex_r,
                    prefixes.rex_x,
                    prefixes.rex_b,
                    1,
                )?;
                let is_zero =
                    is_xor_or_sub && modrm.mod_bits == 3 && modrm.reg_full == modrm.rm_reg_full;
                let mut reads = address_reads(&modrm);
                let mut writes = 0u16;
                if !is_zero {
                    reads |= gpr_bit(modrm.reg_full);
                    if modrm.mod_bits == 3 {
                        reads |= gpr_bit(modrm.rm_reg_full);
                    }
                }
                if !is_cmp && modrm.mod_bits == 3 {
                    writes |= gpr_bit(modrm.rm_reg_full);
                }
                let kind = if prefixes.has_lock {
                    X86InsnKind::Atomic
                } else {
                    X86InsnKind::Alu
                };
                let mem = build_mem_access(&modrm, true, !is_cmp, false, Some(modrm.reg_full));
                return finish_insn(*cursor, kind, reads, writes, 0, 0, mem, 0, None, is_zero);
            }
            2 | 3 => {
                // ALU r, r/m
                let modrm = decode_modrm(
                    bytes,
                    cursor,
                    prefixes.rex_r,
                    prefixes.rex_x,
                    prefixes.rex_b,
                    1,
                )?;
                let is_zero =
                    is_xor_or_sub && modrm.mod_bits == 3 && modrm.reg_full == modrm.rm_reg_full;
                let mut reads = address_reads(&modrm);
                if !is_zero {
                    reads |= gpr_bit(modrm.reg_full);
                    if modrm.mod_bits == 3 {
                        reads |= gpr_bit(modrm.rm_reg_full);
                    }
                }
                let writes = if is_cmp { 0 } else { gpr_bit(modrm.reg_full) };
                let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
                return finish_insn(
                    *cursor,
                    X86InsnKind::Alu,
                    reads,
                    writes,
                    0,
                    0,
                    mem,
                    0,
                    None,
                    is_zero,
                );
            }
            4 => {
                let _imm = take_byte(bytes, cursor)?;
                let writes = if is_cmp { 0 } else { gpr_bit(X86_REG_RAX) };
                return finish_insn(
                    *cursor,
                    X86InsnKind::Alu,
                    gpr_bit(X86_REG_RAX),
                    writes,
                    0,
                    0,
                    None,
                    0,
                    None,
                    false,
                );
            }
            5 => {
                skip_bytes(bytes, cursor, imm_word_len)?;
                let writes = if is_cmp { 0 } else { gpr_bit(X86_REG_RAX) };
                return finish_insn(
                    *cursor,
                    X86InsnKind::Alu,
                    gpr_bit(X86_REG_RAX),
                    writes,
                    0,
                    0,
                    None,
                    0,
                    None,
                    false,
                );
            }
            _ => unreachable!("sub < 6"),
        }
    }

    match opcode {
        0x50..=0x57 => {
            let reg = (opcode & 7) | (prefixes.rex_b << 3);
            finish_insn(
                *cursor,
                X86InsnKind::Push { reg },
                gpr_bit(reg) | gpr_bit(X86_REG_RSP),
                gpr_bit(X86_REG_RSP),
                0,
                0,
                None,
                -8,
                None,
                false,
            )
        }
        0x58..=0x5F => {
            let reg = (opcode & 7) | (prefixes.rex_b << 3);
            finish_insn(
                *cursor,
                X86InsnKind::Pop { reg },
                gpr_bit(X86_REG_RSP),
                gpr_bit(reg) | gpr_bit(X86_REG_RSP),
                0,
                0,
                None,
                8,
                None,
                false,
            )
        }
        0x63 => {
            // movsxd r64, r/m32
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                reads,
                gpr_bit(modrm.reg_full),
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0x68 => {
            skip_bytes(bytes, cursor, imm_word_len)?;
            finish_insn(
                *cursor,
                X86InsnKind::StackAdjust { delta: -8 },
                gpr_bit(X86_REG_RSP),
                gpr_bit(X86_REG_RSP),
                0,
                0,
                None,
                -8,
                None,
                false,
            )
        }
        0x6A => {
            let _imm = take_byte(bytes, cursor)?;
            finish_insn(
                *cursor,
                X86InsnKind::StackAdjust { delta: -8 },
                gpr_bit(X86_REG_RSP),
                gpr_bit(X86_REG_RSP),
                0,
                0,
                None,
                -8,
                None,
                false,
            )
        }
        0x69 | 0x6B => {
            // imul r, r/m, imm32/imm8
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            if opcode == 0x69 {
                skip_bytes(bytes, cursor, imm_word_len)?;
            } else {
                let _imm = take_byte(bytes, cursor)?;
            }
            let mut reads = address_reads(&modrm);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                gpr_bit(modrm.reg_full),
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0x70..=0x7F => {
            let disp = i32::from(take_i8(bytes, cursor)?);
            finish_insn(
                *cursor,
                X86InsnKind::CondJumpRel,
                0,
                0,
                0,
                0,
                None,
                0,
                Some(disp),
                false,
            )
        }
        0x80 | 0x81 | 0x83 => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let imm = match opcode {
                0x80 | 0x83 => i32::from(take_i8(bytes, cursor)?),
                0x81 => {
                    if prefixes.has_op_size && !prefixes.rex_w {
                        i32::from(take_u16(bytes, cursor)? as i16)
                    } else {
                        take_i32(bytes, cursor)?
                    }
                }
                _ => unreachable!(),
            };
            let is_cmp = modrm.reg_field == 7;
            // Detect canonical stack probe: `cmp byte ptr [rsp...], 0`.
            if opcode == 0x80
                && is_cmp
                && modrm.mod_bits != 3
                && modrm.mem_base == Some(X86_REG_RSP)
                && imm == 0
            {
                let mem = build_mem_access(&modrm, true, false, false, None);
                return finish_insn(
                    *cursor,
                    X86InsnKind::StackProbeTouch,
                    address_reads(&modrm),
                    0,
                    0,
                    0,
                    mem,
                    0,
                    None,
                    false,
                );
            }
            // Detect `sub rsp, imm` / `add rsp, imm`.
            if modrm.mod_bits == 3 && modrm.rm_reg_full == X86_REG_RSP && prefixes.rex_w {
                if modrm.reg_field == 5 {
                    let delta = imm
                        .checked_neg()
                        .ok_or(X86DecodeError::InvalidOperandForm)?;
                    return finish_insn(
                        *cursor,
                        X86InsnKind::StackAdjust { delta },
                        gpr_bit(X86_REG_RSP),
                        gpr_bit(X86_REG_RSP),
                        0,
                        0,
                        None,
                        delta,
                        None,
                        false,
                    );
                }
                if modrm.reg_field == 0 {
                    return finish_insn(
                        *cursor,
                        X86InsnKind::StackAdjust { delta: imm },
                        gpr_bit(X86_REG_RSP),
                        gpr_bit(X86_REG_RSP),
                        0,
                        0,
                        None,
                        imm,
                        None,
                        false,
                    );
                }
            }
            let mut reads = address_reads(&modrm);
            let mut writes = 0u16;
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                if !is_cmp {
                    writes |= gpr_bit(modrm.rm_reg_full);
                }
            }
            let kind = if prefixes.has_lock {
                X86InsnKind::Atomic
            } else {
                X86InsnKind::Alu
            };
            let mem = build_mem_access(&modrm, true, !is_cmp, false, None);
            finish_insn(*cursor, kind, reads, writes, 0, 0, mem, 0, None, false)
        }
        0x84 | 0x85 => {
            // test r/m, r
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm) | gpr_bit(modrm.reg_full);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                0,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0x86 | 0x87 => {
            // xchg r/m, r
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm) | gpr_bit(modrm.reg_full);
            let mut writes = gpr_bit(modrm.reg_full);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                writes |= gpr_bit(modrm.rm_reg_full);
            }
            let kind = if modrm.mod_bits != 3 || prefixes.has_lock {
                X86InsnKind::Atomic
            } else {
                X86InsnKind::Move
            };
            let mem = build_mem_access(&modrm, true, true, false, Some(modrm.reg_full));
            finish_insn(*cursor, kind, reads, writes, 0, 0, mem, 0, None, false)
        }
        0x88 | 0x89 => {
            // mov r/m, r
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let reads = address_reads(&modrm) | gpr_bit(modrm.reg_full);
            let writes = if modrm.mod_bits == 3 {
                gpr_bit(modrm.rm_reg_full)
            } else {
                0
            };
            let mem = build_mem_access(&modrm, false, true, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0x8A | 0x8B => {
            // mov r, r/m
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                reads,
                gpr_bit(modrm.reg_full),
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0x8C | 0x8E => {
            // mov r/m, sreg | mov sreg, r/m
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm);
            let mut writes = 0u16;
            if opcode == 0x8C && modrm.mod_bits == 3 {
                writes |= gpr_bit(modrm.rm_reg_full);
            } else if opcode == 0x8E && modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, opcode == 0x8E, opcode == 0x8C, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::FenceOrSystem,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0x8D => {
            // lea r, m
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            if modrm.mod_bits == 3 {
                return Err(X86DecodeError::InvalidOperandForm);
            }
            let reads = address_reads(&modrm);
            let writes = gpr_bit(modrm.reg_full);
            if modrm.reg_full == X86_REG_RSP
                && modrm.mem_base == Some(X86_REG_RSP)
                && modrm.mem_index.is_none()
                && prefixes.rex_w
            {
                return finish_insn(
                    *cursor,
                    X86InsnKind::StackAdjust { delta: modrm.disp },
                    reads,
                    writes,
                    0,
                    0,
                    None,
                    modrm.disp,
                    None,
                    false,
                );
            }
            finish_insn(
                *cursor,
                X86InsnKind::Lea,
                reads,
                writes,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0x8F => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            if modrm.reg_field != 0 {
                return Err(X86DecodeError::UnknownOpcode {
                    map: 0,
                    opcode,
                    extension: modrm.reg_field,
                });
            }
            let reads = address_reads(&modrm) | gpr_bit(X86_REG_RSP);
            let mut writes = gpr_bit(X86_REG_RSP);
            if modrm.mod_bits == 3 {
                writes |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, false, true, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::StackAdjust { delta: 8 },
                reads,
                writes,
                0,
                0,
                mem,
                8,
                None,
                false,
            )
        }
        0x90 => {
            if prefixes.rex_b == 0 {
                let kind = if prefixes.has_rep {
                    X86InsnKind::FenceOrSystem // pause
                } else {
                    X86InsnKind::Nop
                };
                finish_insn(*cursor, kind, 0, 0, 0, 0, None, 0, None, false)
            } else {
                let reg = 8;
                let mask = gpr_bit(X86_REG_RAX) | gpr_bit(reg);
                finish_insn(
                    *cursor,
                    X86InsnKind::Move,
                    mask,
                    mask,
                    0,
                    0,
                    None,
                    0,
                    None,
                    false,
                )
            }
        }
        0x91..=0x97 => {
            let reg = (opcode & 7) | (prefixes.rex_b << 3);
            let mask = gpr_bit(X86_REG_RAX) | gpr_bit(reg);
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                mask,
                mask,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0x98 => finish_insn(
            *cursor,
            X86InsnKind::Alu,
            gpr_bit(X86_REG_RAX),
            gpr_bit(X86_REG_RAX),
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0x99 => finish_insn(
            *cursor,
            X86InsnKind::Alu,
            gpr_bit(X86_REG_RAX),
            gpr_bit(X86_REG_RDX),
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0x9C => finish_insn(
            *cursor,
            X86InsnKind::FenceOrSystem,
            gpr_bit(X86_REG_RSP),
            gpr_bit(X86_REG_RSP),
            0,
            0,
            None,
            -8,
            None,
            false,
        ),
        0x9D => finish_insn(
            *cursor,
            X86InsnKind::FenceOrSystem,
            gpr_bit(X86_REG_RSP),
            gpr_bit(X86_REG_RSP),
            0,
            0,
            None,
            8,
            None,
            false,
        ),
        0xA4 | 0xA5 => {
            // movsb/movsq
            let mut mask = gpr_bit(X86_REG_RSI) | gpr_bit(X86_REG_RDI);
            if prefixes.has_rep {
                mask |= gpr_bit(X86_REG_RCX);
            }
            finish_insn(
                *cursor,
                X86InsnKind::StringOp,
                mask,
                mask,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xA6 | 0xA7 => {
            // cmpsb/cmpsq
            let mut mask = gpr_bit(X86_REG_RSI) | gpr_bit(X86_REG_RDI);
            if prefixes.has_rep || prefixes.has_repne {
                mask |= gpr_bit(X86_REG_RCX);
            }
            finish_insn(
                *cursor,
                X86InsnKind::StringOp,
                mask,
                mask,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xA8 => {
            let _imm = take_byte(bytes, cursor)?;
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                gpr_bit(X86_REG_RAX),
                0,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xA9 => {
            skip_bytes(bytes, cursor, imm_word_len)?;
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                gpr_bit(X86_REG_RAX),
                0,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xAA | 0xAB => {
            // stosb/stosq
            let mut reads = gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RDI);
            let mut writes = gpr_bit(X86_REG_RDI);
            if prefixes.has_rep {
                reads |= gpr_bit(X86_REG_RCX);
                writes |= gpr_bit(X86_REG_RCX);
            }
            finish_insn(
                *cursor,
                X86InsnKind::StringOp,
                reads,
                writes,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xAC..=0xAF => {
            let mut reads = gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RSI) | gpr_bit(X86_REG_RDI);
            let mut writes = gpr_bit(X86_REG_RSI) | gpr_bit(X86_REG_RDI);
            if prefixes.has_rep || prefixes.has_repne {
                reads |= gpr_bit(X86_REG_RCX);
                writes |= gpr_bit(X86_REG_RCX);
            }
            finish_insn(
                *cursor,
                X86InsnKind::StringOp,
                reads,
                writes,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xB0..=0xB7 => {
            let reg = (opcode & 7) | (prefixes.rex_b << 3);
            let _imm = take_byte(bytes, cursor)?;
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                0,
                gpr_bit(reg),
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xB8..=0xBF => {
            let reg = (opcode & 7) | (prefixes.rex_b << 3);
            let imm_len = if prefixes.rex_w {
                8usize
            } else if prefixes.has_op_size {
                2usize
            } else {
                4usize
            };
            skip_bytes(bytes, cursor, imm_len)?;
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                0,
                gpr_bit(reg),
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xC0 | 0xC1 | 0xD0 | 0xD1 | 0xD2 | 0xD3 => {
            // Shift / rotate r/m by imm8, 1, or CL
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            if modrm.reg_field == 6 {
                return Err(X86DecodeError::UnknownOpcode {
                    map: 0,
                    opcode,
                    extension: modrm.reg_field,
                });
            }
            if matches!(opcode, 0xC0 | 0xC1) {
                let _imm = take_byte(bytes, cursor)?;
            }
            let mut reads = address_reads(&modrm);
            let mut writes = 0u16;
            if matches!(opcode, 0xD2 | 0xD3) {
                reads |= gpr_bit(X86_REG_RCX);
            }
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                writes |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, true, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xC2 => {
            let _imm = take_u16(bytes, cursor)?;
            finish_insn(
                *cursor,
                X86InsnKind::Return,
                0,
                0,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xC3 | 0xCF => finish_insn(
            *cursor,
            X86InsnKind::Return,
            0,
            0,
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0xC6 | 0xC7 => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            if modrm.reg_field != 0 {
                return Err(X86DecodeError::UnknownOpcode {
                    map: 0,
                    opcode,
                    extension: modrm.reg_field,
                });
            }
            if opcode == 0xC6 {
                let _imm = take_byte(bytes, cursor)?;
            } else {
                skip_bytes(bytes, cursor, imm_word_len)?;
            }
            let reads = address_reads(&modrm);
            let writes = if modrm.mod_bits == 3 {
                gpr_bit(modrm.rm_reg_full)
            } else {
                0
            };
            let mem = build_mem_access(&modrm, false, true, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xE4 | 0xE5 => {
            let _port = take_byte(bytes, cursor)?;
            finish_insn(
                *cursor,
                X86InsnKind::FenceOrSystem,
                0,
                gpr_bit(X86_REG_RAX),
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xE6 | 0xE7 => {
            let _port = take_byte(bytes, cursor)?;
            finish_insn(
                *cursor,
                X86InsnKind::FenceOrSystem,
                gpr_bit(X86_REG_RAX),
                0,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0xE8 => {
            let disp = take_i32(bytes, cursor)?;
            finish_insn(
                *cursor,
                X86InsnKind::CallRel,
                0,
                0,
                0,
                0,
                None,
                0,
                Some(disp),
                false,
            )
        }
        0xE9 => {
            let disp = take_i32(bytes, cursor)?;
            finish_insn(
                *cursor,
                X86InsnKind::JumpRel,
                0,
                0,
                0,
                0,
                None,
                0,
                Some(disp),
                false,
            )
        }
        0xEB => {
            let disp = i32::from(take_i8(bytes, cursor)?);
            finish_insn(
                *cursor,
                X86InsnKind::JumpRel,
                0,
                0,
                0,
                0,
                None,
                0,
                Some(disp),
                false,
            )
        }
        0xEC | 0xED => finish_insn(
            *cursor,
            X86InsnKind::FenceOrSystem,
            gpr_bit(X86_REG_RDX),
            gpr_bit(X86_REG_RAX),
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0xEE | 0xEF => finish_insn(
            *cursor,
            X86InsnKind::FenceOrSystem,
            gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RDX),
            0,
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0xF4 | 0xF5 | 0xF8 | 0xF9 | 0xFA | 0xFB | 0xFC | 0xFD => finish_insn(
            *cursor,
            X86InsnKind::FenceOrSystem,
            0,
            0,
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0xF6 | 0xF7 => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm);
            let mut writes = 0u16;
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let is_write_mem = match modrm.reg_field {
                0 | 1 => {
                    if opcode == 0xF6 {
                        let _imm = take_byte(bytes, cursor)?;
                    } else {
                        skip_bytes(bytes, cursor, imm_word_len)?;
                    }
                    false
                }
                2 | 3 => {
                    if modrm.mod_bits == 3 {
                        writes |= gpr_bit(modrm.rm_reg_full);
                    }
                    modrm.mod_bits != 3
                }
                4 | 5 => {
                    reads |= gpr_bit(X86_REG_RAX);
                    writes |= gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RDX);
                    false
                }
                6 | 7 => {
                    reads |= gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RDX);
                    writes |= gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RDX);
                    false
                }
                _ => unreachable!(),
            };
            let mem = build_mem_access(&modrm, true, is_write_mem, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xFE => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            if modrm.reg_field > 1 {
                return Err(X86DecodeError::UnknownOpcode {
                    map: 0,
                    opcode,
                    extension: modrm.reg_field,
                });
            }
            let mut reads = address_reads(&modrm);
            let mut writes = 0u16;
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                writes |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, true, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xFF => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm);
            let mut writes = 0u16;
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            match modrm.reg_field {
                0 | 1 => {
                    if modrm.mod_bits == 3 {
                        writes |= gpr_bit(modrm.rm_reg_full);
                    }
                    let kind = if prefixes.has_lock {
                        X86InsnKind::Atomic
                    } else {
                        X86InsnKind::Alu
                    };
                    let mem = build_mem_access(&modrm, true, true, false, None);
                    finish_insn(*cursor, kind, reads, writes, 0, 0, mem, 0, None, false)
                }
                2 => {
                    let mem = build_mem_access(&modrm, true, false, false, None);
                    finish_insn(
                        *cursor,
                        X86InsnKind::CallIndirect,
                        reads,
                        0,
                        0,
                        0,
                        mem,
                        0,
                        None,
                        false,
                    )
                }
                4 => {
                    let mem = build_mem_access(&modrm, true, false, false, None);
                    finish_insn(
                        *cursor,
                        X86InsnKind::JumpIndirect,
                        reads,
                        0,
                        0,
                        0,
                        mem,
                        0,
                        None,
                        false,
                    )
                }
                6 => {
                    let mem = build_mem_access(&modrm, true, false, false, None);
                    finish_insn(
                        *cursor,
                        X86InsnKind::StackAdjust { delta: -8 },
                        reads | gpr_bit(X86_REG_RSP),
                        gpr_bit(X86_REG_RSP),
                        0,
                        0,
                        mem,
                        -8,
                        None,
                        false,
                    )
                }
                extension => Err(X86DecodeError::UnknownOpcode {
                    map: 0,
                    opcode,
                    extension,
                }),
            }
        }
        other => Err(X86DecodeError::UnknownOpcode {
            map: 0,
            opcode: other,
            extension: 0,
        }),
    }
}

fn decode_0f(
    bytes: &[u8],
    cursor: &mut usize,
    prefixes: Prefixes,
) -> Result<DecodedX86Insn, X86DecodeError> {
    let opcode = take_byte(bytes, cursor)?;
    match opcode {
        0x00 | 0x01 => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm);
            let mut writes = 0u16;
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                writes |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, true, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::FenceOrSystem,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0x05 => finish_insn(
            *cursor,
            X86InsnKind::Syscall,
            gpr_bit(X86_REG_RAX)
                | gpr_bit(X86_REG_RDI)
                | gpr_bit(X86_REG_RSI)
                | gpr_bit(X86_REG_RDX)
                | gpr_bit(X86_REG_R10)
                | gpr_bit(X86_REG_R8)
                | gpr_bit(X86_REG_R9),
            gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RCX) | gpr_bit(X86_REG_R11),
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0x07 => finish_insn(
            *cursor,
            X86InsnKind::Return,
            gpr_bit(X86_REG_RCX) | gpr_bit(X86_REG_R11),
            0,
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0x0B => finish_insn(*cursor, X86InsnKind::Trap, 0, 0, 0, 0, None, 0, None, false),
        0x18..=0x1F => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let kind = if opcode == 0x1F && modrm.reg_field == 0 {
                X86InsnKind::Nop
            } else {
                X86InsnKind::FenceOrSystem
            };
            finish_insn(*cursor, kind, 0, 0, 0, 0, None, 0, None, false)
        }
        0x20..=0x23 => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let (reads, writes) = if opcode == 0x20 || opcode == 0x21 {
                (0, gpr_bit(modrm.rm_reg_full))
            } else {
                (gpr_bit(modrm.rm_reg_full), 0)
            };
            finish_insn(
                *cursor,
                X86InsnKind::FenceOrSystem,
                reads,
                writes,
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        0x30 => finish_insn(
            *cursor,
            X86InsnKind::FenceOrSystem,
            gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RCX) | gpr_bit(X86_REG_RDX),
            0,
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0x31 | 0x32 => finish_insn(
            *cursor,
            X86InsnKind::FenceOrSystem,
            if opcode == 0x32 {
                gpr_bit(X86_REG_RCX)
            } else {
                0
            },
            gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RDX),
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0x38 => {
            let op3 = take_byte(bytes, cursor)?;
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut gpr_reads = address_reads(&modrm);
            let mut gpr_writes = 0u16;
            let mut vec_reads = 0u32;
            let mut vec_writes = 0u32;
            if matches!(op3, 0xF0 | 0xF1 | 0xF6) {
                // movbe / adcx / adox / crc32
                if modrm.mod_bits == 3 {
                    gpr_reads |= gpr_bit(modrm.rm_reg_full);
                }
                if op3 == 0xF1 && !prefixes.has_repne {
                    gpr_reads |= gpr_bit(modrm.reg_full);
                } else {
                    gpr_writes |= gpr_bit(modrm.reg_full);
                }
            } else {
                vec_reads |= vec_bit(modrm.reg_full);
                if modrm.mod_bits == 3 {
                    vec_reads |= vec_bit(modrm.rm_reg_full);
                }
                vec_writes |= vec_bit(modrm.reg_full);
            }
            let mem = build_mem_access(&modrm, true, false, true, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::VectorOrFloat,
                gpr_reads,
                gpr_writes,
                vec_reads,
                vec_writes,
                mem,
                0,
                None,
                false,
            )
        }
        0x3A => {
            let op3 = take_byte(bytes, cursor)?;
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let _imm = take_byte(bytes, cursor)?;
            let mut gpr_reads = address_reads(&modrm);
            let mut gpr_writes = 0u16;
            let mut vec_reads = 0u32;
            let mut vec_writes = 0u32;
            if matches!(op3, 0x14..=0x17) {
                vec_reads |= vec_bit(modrm.reg_full);
                if modrm.mod_bits == 3 {
                    gpr_writes |= gpr_bit(modrm.rm_reg_full);
                }
            } else if matches!(op3, 0x20 | 0x22) {
                if modrm.mod_bits == 3 {
                    gpr_reads |= gpr_bit(modrm.rm_reg_full);
                }
                vec_reads |= vec_bit(modrm.reg_full);
                vec_writes |= vec_bit(modrm.reg_full);
            } else {
                vec_reads |= vec_bit(modrm.reg_full);
                if modrm.mod_bits == 3 {
                    vec_reads |= vec_bit(modrm.rm_reg_full);
                }
                vec_writes |= vec_bit(modrm.reg_full);
            }
            let mem = build_mem_access(
                &modrm,
                !matches!(op3, 0x14..=0x17),
                matches!(op3, 0x14..=0x17),
                false,
                Some(modrm.reg_full),
            );
            finish_insn(
                *cursor,
                X86InsnKind::VectorOrFloat,
                gpr_reads,
                gpr_writes,
                vec_reads,
                vec_writes,
                mem,
                0,
                None,
                false,
            )
        }
        0x40..=0x4F => {
            // cmovcc r, r/m
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm) | gpr_bit(modrm.reg_full);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                reads,
                gpr_bit(modrm.reg_full),
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0x80..=0x8F => {
            let disp = take_i32(bytes, cursor)?;
            finish_insn(
                *cursor,
                X86InsnKind::CondJumpRel,
                0,
                0,
                0,
                0,
                None,
                0,
                Some(disp),
                false,
            )
        }
        0x90..=0x9F => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let reads = address_reads(&modrm);
            let writes = if modrm.mod_bits == 3 {
                gpr_bit(modrm.rm_reg_full)
            } else {
                0
            };
            let mem = build_mem_access(&modrm, false, true, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xA2 => finish_insn(
            *cursor,
            X86InsnKind::FenceOrSystem,
            gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RCX),
            gpr_bit(X86_REG_RAX)
                | gpr_bit(X86_REG_RBX)
                | gpr_bit(X86_REG_RCX)
                | gpr_bit(X86_REG_RDX),
            0,
            0,
            None,
            0,
            None,
            false,
        ),
        0xA3 | 0xAB | 0xB3 | 0xBB => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm) | gpr_bit(modrm.reg_full);
            let mut writes = 0u16;
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                if opcode != 0xA3 {
                    writes |= gpr_bit(modrm.rm_reg_full);
                }
            }
            let mem = build_mem_access(&modrm, true, opcode != 0xA3, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xA4 | 0xA5 | 0xAC | 0xAD => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            if matches!(opcode, 0xA4 | 0xAC) {
                let _imm = take_byte(bytes, cursor)?;
            }
            let mut reads = address_reads(&modrm) | gpr_bit(modrm.reg_full);
            if matches!(opcode, 0xA5 | 0xAD) {
                reads |= gpr_bit(X86_REG_RCX);
            }
            let mut writes = 0u16;
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                writes |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, true, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xAE => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let reads = address_reads(&modrm);
            let mem = build_mem_access(&modrm, true, true, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::FenceOrSystem,
                reads,
                0,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xAF => {
            // imul r, r/m
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm) | gpr_bit(modrm.reg_full);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                gpr_bit(modrm.reg_full),
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xB0 | 0xB1 => {
            // cmpxchg r/m, r
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm) | gpr_bit(modrm.reg_full) | gpr_bit(X86_REG_RAX);
            let mut writes = gpr_bit(X86_REG_RAX);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                writes |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, true, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Atomic,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xB6 | 0xB7 | 0xBE | 0xBF => {
            // movzx / movsx
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Move,
                reads,
                gpr_bit(modrm.reg_full),
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xB8 | 0xBC | 0xBD => {
            // popcnt / bsf / bsr / tzcnt / lzcnt
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, false, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                gpr_bit(modrm.reg_full),
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xBA => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            if modrm.reg_field < 4 {
                return Err(X86DecodeError::UnknownOpcode {
                    map: 1,
                    opcode,
                    extension: modrm.reg_field,
                });
            }
            let _imm = take_byte(bytes, cursor)?;
            let mut reads = address_reads(&modrm);
            let mut writes = 0u16;
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                if modrm.reg_field != 4 {
                    writes |= gpr_bit(modrm.rm_reg_full);
                }
            }
            let mem = build_mem_access(&modrm, true, modrm.reg_field != 4, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xC0 | 0xC1 => {
            // xadd r/m, r
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let mut reads = address_reads(&modrm) | gpr_bit(modrm.reg_full);
            let mut writes = gpr_bit(modrm.reg_full);
            if modrm.mod_bits == 3 {
                reads |= gpr_bit(modrm.rm_reg_full);
                writes |= gpr_bit(modrm.rm_reg_full);
            }
            let mem = build_mem_access(&modrm, true, true, false, Some(modrm.reg_full));
            finish_insn(
                *cursor,
                X86InsnKind::Atomic,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xC7 => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            let reads = address_reads(&modrm)
                | gpr_bit(X86_REG_RAX)
                | gpr_bit(X86_REG_RBX)
                | gpr_bit(X86_REG_RCX)
                | gpr_bit(X86_REG_RDX);
            let writes = gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RDX);
            let mem = build_mem_access(&modrm, true, true, false, None);
            finish_insn(
                *cursor,
                X86InsnKind::Atomic,
                reads,
                writes,
                0,
                0,
                mem,
                0,
                None,
                false,
            )
        }
        0xC8..=0xCF => {
            let reg = (opcode & 7) | (prefixes.rex_b << 3);
            finish_insn(
                *cursor,
                X86InsnKind::Alu,
                gpr_bit(reg),
                gpr_bit(reg),
                0,
                0,
                None,
                0,
                None,
                false,
            )
        }
        // SSE / SSE2 instructions
        0x10..=0x17 | 0x28..=0x2F | 0x50..=0x7F | 0xC2 | 0xC4..=0xC6 | 0xD0..=0xFF => {
            let modrm = decode_modrm(
                bytes,
                cursor,
                prefixes.rex_r,
                prefixes.rex_x,
                prefixes.rex_b,
                1,
            )?;
            if matches!(
                opcode,
                0x70 | 0x71 | 0x72 | 0x73 | 0xC2 | 0xC4 | 0xC5 | 0xC6
            ) {
                let _imm = take_byte(bytes, cursor)?;
            }
            let mut gpr_reads = address_reads(&modrm);
            let mut gpr_writes = 0u16;
            let mut vec_reads = 0u32;
            let mut vec_writes = 0u32;

            // Detect XMM callee-save stores (`movups [rsp+off], xmm` / `movaps` / `movdqu` / `movdqa`).
            if matches!(
                opcode,
                0x11 | 0x13 | 0x17 | 0x29 | 0x2B | 0x7F | 0xD6 | 0xE7
            ) && modrm.mod_bits != 3
            {
                let mem = build_mem_access(&modrm, false, true, true, Some(modrm.reg_full));
                return finish_insn(
                    *cursor,
                    X86InsnKind::Move,
                    gpr_reads,
                    0,
                    vec_bit(modrm.reg_full),
                    0,
                    mem,
                    0,
                    None,
                    false,
                );
            }
            if matches!(opcode, 0x10 | 0x12 | 0x16 | 0x28 | 0x6F) && modrm.mod_bits != 3 {
                let mem = build_mem_access(&modrm, true, false, true, Some(modrm.reg_full));
                return finish_insn(
                    *cursor,
                    X86InsnKind::Move,
                    gpr_reads,
                    0,
                    0,
                    vec_bit(modrm.reg_full),
                    mem,
                    0,
                    None,
                    false,
                );
            }

            let mut is_zero = false;
            if opcode == 0x6E {
                if modrm.mod_bits == 3 {
                    gpr_reads |= gpr_bit(modrm.rm_reg_full);
                }
                vec_writes |= vec_bit(modrm.reg_full);
            } else if opcode == 0x7E && !prefixes.has_rep {
                vec_reads |= vec_bit(modrm.reg_full);
                if modrm.mod_bits == 3 {
                    gpr_writes |= gpr_bit(modrm.rm_reg_full);
                }
            } else if opcode == 0x2A {
                if modrm.mod_bits == 3 {
                    gpr_reads |= gpr_bit(modrm.rm_reg_full);
                }
                vec_writes |= vec_bit(modrm.reg_full);
            } else if matches!(opcode, 0x2C | 0x2D | 0x50 | 0xD7 | 0xC5) {
                if modrm.mod_bits == 3 {
                    vec_reads |= vec_bit(modrm.rm_reg_full);
                }
                gpr_writes |= gpr_bit(modrm.reg_full);
            } else if opcode == 0xC4 {
                if modrm.mod_bits == 3 {
                    gpr_reads |= gpr_bit(modrm.rm_reg_full);
                }
                vec_reads |= vec_bit(modrm.reg_full);
                vec_writes |= vec_bit(modrm.reg_full);
            } else if matches!(opcode, 0x71..=0x73) {
                if modrm.mod_bits == 3 {
                    vec_reads |= vec_bit(modrm.rm_reg_full);
                    vec_writes |= vec_bit(modrm.rm_reg_full);
                }
            } else if matches!(opcode, 0x2E | 0x2F) {
                vec_reads |= vec_bit(modrm.reg_full);
                if modrm.mod_bits == 3 {
                    vec_reads |= vec_bit(modrm.rm_reg_full);
                }
            } else {
                is_zero = matches!(opcode, 0xEF | 0x57)
                    && modrm.mod_bits == 3
                    && modrm.reg_full == modrm.rm_reg_full;
                if !is_zero {
                    if !matches!(opcode, 0x10 | 0x28 | 0x6F | 0x7E) {
                        vec_reads |= vec_bit(modrm.reg_full);
                    }
                    if modrm.mod_bits == 3 {
                        vec_reads |= vec_bit(modrm.rm_reg_full);
                    }
                }
                vec_writes |= vec_bit(modrm.reg_full);
            }

            let mem = build_mem_access(
                &modrm,
                true,
                opcode == 0x7E && !prefixes.has_rep,
                true,
                Some(modrm.reg_full),
            );
            finish_insn(
                *cursor,
                X86InsnKind::VectorOrFloat,
                gpr_reads,
                gpr_writes,
                vec_reads,
                vec_writes,
                mem,
                0,
                None,
                is_zero,
            )
        }
        other => Err(X86DecodeError::UnknownOpcode {
            map: 1,
            opcode: other,
            extension: 0,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decodes_count_and_scan_register_effects() {
        use iced_x86::Mnemonic;

        let samples: &[(&[u8], Mnemonic, u8, u8)] = &[
            (
                &[0xf3, 0x4d, 0x0f, 0xbd, 0xd4],
                Mnemonic::Lzcnt,
                X86_REG_R12,
                X86_REG_R10,
            ),
            (
                &[0xf3, 0x0f, 0xbd, 0xc6],
                Mnemonic::Lzcnt,
                X86_REG_RSI,
                X86_REG_RAX,
            ),
            (
                &[0x4d, 0x0f, 0xbd, 0xd4],
                Mnemonic::Bsr,
                X86_REG_R12,
                X86_REG_R10,
            ),
            (
                &[0x41, 0x83, 0xf2, 0x3f],
                Mnemonic::Xor,
                X86_REG_R10,
                X86_REG_R10,
            ),
            (&[0x0f, 0xbc, 0xc6], Mnemonic::Bsf, X86_REG_RSI, X86_REG_RAX),
        ];
        for &(bytes, mnemonic, source, destination) in samples {
            let decoded = decode_x86_64_instruction(bytes).unwrap();
            assert_eq!(decoded.kind, X86InsnKind::Alu);
            assert_eq!(decoded.gpr_reads, gpr_bit(source));
            assert_eq!(decoded.gpr_writes, gpr_bit(destination));
            assert_eq!(decoded.mem_access, None);
            assert_eq!(usize::from(decoded.len), bytes.len());
            let instruction =
                iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE).decode();
            assert_eq!(instruction.mnemonic(), mnemonic);
            assert_eq!(instruction.len(), bytes.len());
        }
    }

    #[test]
    fn decodes_core_prologue_body_trap_epilogue_and_matches_iced_x86() {
        let samples: &[(&[u8], X86InsnKind)] = &[
            (&[0x53], X86InsnKind::Push { reg: X86_REG_RBX }),
            (&[0x41, 0x54], X86InsnKind::Push { reg: X86_REG_R12 }),
            (
                &[0x48, 0x83, 0xec, 0x20],
                X86InsnKind::StackAdjust { delta: -32 },
            ),
            (&[0x80, 0x3c, 0x24, 0x00], X86InsnKind::StackProbeTouch),
            (&[0x48, 0x01, 0xf8], X86InsnKind::Alu),
            (&[0x31, 0xc0], X86InsnKind::Alu),
            (&[0x0f, 0x0b], X86InsnKind::Trap),
            (
                &[0x48, 0x83, 0xc4, 0x20],
                X86InsnKind::StackAdjust { delta: 32 },
            ),
            (&[0x41, 0x5c], X86InsnKind::Pop { reg: X86_REG_R12 }),
            (&[0x5b], X86InsnKind::Pop { reg: X86_REG_RBX }),
            (&[0xc3], X86InsnKind::Return),
            (&[0x0f, 0x1f, 0x44, 0x00, 0x00], X86InsnKind::Nop),
        ];
        for (bytes, expected_kind) in samples {
            let decoded = decode_x86_64_instruction(bytes).expect("must decode");
            assert_eq!(decoded.len as usize, bytes.len());
            assert_eq!(decoded.kind, *expected_kind);

            let mut iced = iced_x86::Decoder::new(64, bytes, iced_x86::DecoderOptions::NONE);
            let iced_insn = iced.decode();
            assert!(!iced_insn.is_invalid());
            assert_eq!(iced_insn.len(), decoded.len as usize);
        }
        // Unknown / invalid opcodes must fail closed.
        assert!(decode_x86_64_instruction(&[0x06]).is_err());
        assert!(decode_x86_64_instruction(&[0x0F, 0xFF]).is_err());
        assert!(decode_x86_64_instruction(&[0x48, 0x83]).is_err());
    }

    #[test]
    fn decodes_vzeroupper_preserving_xmm_and_vzeroall_clobbering_all_xmm() {
        let vzeroupper = decode_x86_64_instruction(&[0xc5, 0xf8, 0x77]).expect("vzeroupper");
        assert_eq!(vzeroupper.kind, X86InsnKind::VectorOrFloat);
        assert_eq!(vzeroupper.len, 3);
        assert_eq!(vzeroupper.vec_writes, 0);
        let iced_upper =
            iced_x86::Decoder::new(64, &[0xc5, 0xf8, 0x77], iced_x86::DecoderOptions::NONE)
                .decode();
        assert_eq!(iced_upper.mnemonic(), iced_x86::Mnemonic::Vzeroupper);

        let vzeroall = decode_x86_64_instruction(&[0xc5, 0xfc, 0x77]).expect("vzeroall");
        assert_eq!(vzeroall.kind, X86InsnKind::VectorOrFloat);
        assert_eq!(vzeroall.len, 3);
        assert_eq!(vzeroall.vec_writes, 0xFFFF);
        let iced_all =
            iced_x86::Decoder::new(64, &[0xc5, 0xfc, 0x77], iced_x86::DecoderOptions::NONE)
                .decode();
        assert_eq!(iced_all.mnemonic(), iced_x86::Mnemonic::Vzeroall);
    }
}
