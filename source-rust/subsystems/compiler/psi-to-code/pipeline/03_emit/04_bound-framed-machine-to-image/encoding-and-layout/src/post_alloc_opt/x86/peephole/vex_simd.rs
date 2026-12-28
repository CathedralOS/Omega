// VEX/EVEX SIMD memory classification, register liveness, and stack-lane forwarding.

use super::codec::{EncodedInsn16, MemAddr, VexPrefix, match_lea64};
use crate::post_alloc_opt::x86::decode::decode_x86_64;
use machine_code::FunctionFragmentInstructionSpan;

/// Whitelist of VEX SIMD memory-operand opcodes whose `reg` and `vvvv` fields are
/// XMM/YMM registers (never GPRs). Returns the required trailing immediate length.
pub(super) fn vex_simd_mem_op_imm_len(map: u8, pp: u8, opcode: u8) -> Option<u8> {
    match map {
        1 => match opcode {
            // Moves: vmovups/upd/ss/sd, vmovaps/apd, vmovlps/lpd/hps/hpd, vmovd/q, vmovdqa/dqu
            0x10 | 0x11 | 0x12 | 0x13 | 0x16 | 0x17 | 0x28 | 0x29 | 0x6e | 0x6f | 0x7e | 0x7f
            | 0xd6 => Some(0),
            // FP arithmetic: vadd/vmul/vsub/vmin/vdiv/vmax ps/pd/ss/sd
            0x58..=0x5f => Some(0),
            // Packed integer unpack/pack/compare/arithmetic/bitwise
            0x60..=0x6d
            | 0x74..=0x76
            | 0xd4
            | 0xd5
            | 0xd8..=0xe0
            | 0xe3..=0xeb
            | 0xec..=0xef
            | 0xf4..=0xf6
            | 0xf8..=0xfe
                if pp == 1 =>
            {
                Some(0)
            }
            0xc6 => Some(1),
            _ => None,
        },
        2 if pp == 1 => match opcode {
            // vpshufb, vpmaddubsw, vpmulhrsw, vpermps, vbroadcast*, vpabs*, vpmovzx*, vpmovsx*, vpackusdw, vpermd, vpmin*, vpmax*, vpmulld, vpbroadcast*
            0x00
            | 0x04
            | 0x0b
            | 0x16
            | 0x18..=0x1a
            | 0x1c..=0x1e
            | 0x20..=0x25
            | 0x29
            | 0x2b
            | 0x30..=0x35
            | 0x36
            | 0x37..=0x40
            | 0x58..=0x5a
            | 0x78
            | 0x79 => Some(0),
            _ => None,
        },
        3 if pp == 1 => match opcode {
            // vpermq, vpermpd, vpblendd, vpblendw, vpalignr, vinsert/extract f128/i128, vperm2i128
            0x00 | 0x01 | 0x02 | 0x0e | 0x0f | 0x18 | 0x19 | 0x38 | 0x39 | 0x46 => Some(1),
            _ => None,
        },
        _ => None,
    }
}

/// Memory-write classification for recognized VEX/EVEX SIMD instructions (which never
/// write GPRs). Used by `spill_reload` to avoid flushing cached spill slots across
/// VEX/EVEX SIMD loads, ALU ops, and non-escaping stores.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::post_alloc_opt) enum VexMemEffect {
    NoneOrLoad,
    StoreSp { offset: i64, size: u8 },
    StoreOther,
}

/// Classify a recognized VEX/EVEX SIMD instruction's memory effect (returns `None` for
/// unrecognized instructions or reg-reg `vmovd`/`vmovq` that touch GPRs).
pub(in crate::post_alloc_opt) fn classify_vex_simd_mem(bytes: &[u8]) -> Option<VexMemEffect> {
    let vex = VexPrefix::parse(bytes)?;
    let Some(addr) = vex.simd_operand(bytes)? else {
        return Some(VexMemEffect::NoneOrLoad);
    };
    let is_store = match (vex.map, vex.opcode) {
        (1, 0x11 | 0x13 | 0x17 | 0x29 | 0x7f | 0xd6) => true,
        (1, 0x7e | 0xe7) if vex.pp == 1 => true,
        (3, 0x19 | 0x39) => true,
        _ => false,
    };
    if !is_store {
        return Some(VexMemEffect::NoneOrLoad);
    }
    // Check if storing directly to `[rsp + disp]` (no index).
    if addr.rm_low == 4
        && let Some(sib) = addr.sib
        && (sib & 7) == 4
        && ((sib >> 3) & 7) == 4
        && addr.rex_b == 0
        && addr.rex_x == 0
    {
        let disp: i64 = match addr.disp_len {
            0 => 0,
            1 => i64::from(addr.disp[0] as i8),
            4 => i64::from(i32::from_le_bytes(addr.disp)),
            _ => return None,
        };
        let size = vex.vector_bytes();
        let disp = if vex.evex && addr.disp_len == 1 {
            disp * i64::from(size)
        } else {
            disp
        };
        return Some(VexMemEffect::StoreSp { offset: disp, size });
    }
    // StoreOther may preserve private frame slots. An indexed RSP store
    // has no known range and can overwrite any of them.
    if addr.gpr_reads() & (1 << 4) != 0 {
        return None;
    }
    Some(VexMemEffect::StoreOther)
}

/// Conservatively decode GPR reads for recognized VEX/EVEX SIMD instructions (which never
/// write GPRs). Returns `None` for any unrecognized or GPR-writing VEX instruction.
pub(in crate::post_alloc_opt) fn decode_vex_simd_gpr_reads(bytes: &[u8]) -> Option<u16> {
    let vex = VexPrefix::parse(bytes)?;
    Some(
        vex.simd_operand(bytes)?
            .map_or(0, |address| address.gpr_reads()),
    )
}

/// Returns `true` if XMM/YMM/ZMM register `vec_reg` (`0..31`) is provably overwritten
/// in full by a later VEX instruction in `region[start..]` before any read or barrier.
pub(super) fn is_vec_dead_from(
    region: &[FunctionFragmentInstructionSpan],
    start: usize,
    vec_register: u8,
) -> bool {
    let bit = 1u32 << vec_register;
    let simd_bit = 1u128 << (32 + u32::from(vec_register));
    for row in &region[start..] {
        if row.bytes.is_empty() {
            continue;
        }
        let decoded = decode_x86_64(&row.bytes);
        if !decoded.is_barrier {
            // Decoded instructions may be GPR-only or VEX SIMD (`32..=47`); check
            // vector read/write masks before skipping.
            if (decoded.reads & simd_bit) != 0 {
                return false;
            }
            if (decoded.writes & simd_bit) != 0 {
                return true;
            }
            continue;
        }
        if let Some((reads, writes)) = decode_vex_vec_use_def(&row.bytes) {
            if (reads & bit) != 0 {
                return false;
            }
            if (writes & bit) != 0 {
                return true;
            }
            continue;
        }
        return false;
    }
    false
}

/// Conservatively decode `(vec_reads_mask, vec_writes_mask)` for common VEX/EVEX SIMD
/// loads, stores, and 3-operand ALU ops. Returns `None` for unrecognized instructions.
pub(super) fn decode_vex_vec_use_def(bytes: &[u8]) -> Option<(u32, u32)> {
    let vex = VexPrefix::parse(bytes)?;
    let modrm = *bytes.get(vex.modrm_idx)?;
    let is_reg = (modrm >> 6) == 3;
    let register = ((modrm >> 3) & 7) | (vex.r << 3);
    let rm_reg = if is_reg { vex.rm_register(modrm) } else { 0 };
    // `vpshufd`/`vpshuflw`/`vpshufhw` (`map 1`, `0x70`, imm8): reads `rm`, writes `reg`.
    if vex.map == 1 && vex.opcode == 0x70 && vex.vvvv == 0 {
        if is_reg {
            if vex.modrm_idx + 2 == bytes.len() {
                return Some((1u32 << rm_reg, 1u32 << register));
            }
        } else if let Some((_, _, end)) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)
            && end + 1 == bytes.len()
        {
            return Some((0, 1u32 << register));
        }
        return None;
    }
    // `vpsllw/d/q`, `vpsrlw/d/q`, `vpsraw/d`, `vpslldq/rldq` (`map 1`, `pp=1`, `0x71..=0x73`, `mod=3`, imm8):
    // reads `rm_reg`, writes `vvvv`.
    if vex.map == 1
        && vex.pp == 1
        && matches!(vex.opcode, 0x71..=0x73)
        && is_reg
        && vex.modrm_idx + 2 == bytes.len()
    {
        return Some((1u32 << rm_reg, 1u32 << vex.vvvv));
    }
    let expected_imm = vex.immediate_len()?;
    if is_reg {
        if vex.modrm_idx + 1 + usize::from(expected_imm) != bytes.len() {
            return None;
        }
    } else {
        let (_, _, end) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
        if end + usize::from(expected_imm) != bytes.len() {
            return None;
        }
    }
    match (vex.map, vex.opcode) {
        _ if vex.packed_fma() => {
            let reads = (1u32 << register) | (1u32 << vex.vvvv);
            Some((
                if is_reg {
                    reads | (1u32 << rm_reg)
                } else {
                    reads
                },
                1u32 << register,
            ))
        }
        // Pure stores to memory: read `reg`, write nothing.
        (1, 0x11 | 0x13 | 0x17 | 0x29 | 0x7f | 0xd6) if !is_reg => Some((1u32 << register, 0)),
        (1, 0xe7) if !is_reg && vex.pp == 1 => Some((1u32 << register, 0)),
        // `vmovd`/`vmovq` store (`map 1, pp=1, 0x7e`) or `vextracti128`/`vextractf128` (`map 3, 0x19|0x39`):
        (1, 0x7e) if vex.pp == 1 => Some((1u32 << register, 0)),
        (3, 0x19 | 0x39) => {
            if is_reg {
                Some((1u32 << register, 1u32 << rm_reg))
            } else {
                Some((1u32 << register, 0))
            }
        }
        // `vmovd`/`vmovq` load (`map 1, pp=1, 0x6e`, `map 1, pp=2, 0x7e`): writes `reg`, reads no vec (or `rm_reg` if reg-reg `vmovq`).
        (1, 0x6e) if vex.pp == 1 && vex.vvvv == 0 => Some((0, 1u32 << register)),
        (1, 0x7e) if vex.pp == 2 && vex.vvvv == 0 => {
            Some((if is_reg { 1u32 << rm_reg } else { 0 }, 1u32 << register))
        }
        // Pure loads from memory (full XMM/YMM overwrite, zero-extending upper lane if 128-bit):
        (1, 0x10 | 0x28 | 0x6f) if !is_reg && vex.vvvv == 0 => Some((0, 1u32 << register)),
        // Reg-reg scalar merge moves (`vmovss`/`vmovsd`, `pp = 2 | 3`): read both `vvvv` and source.
        (1, 0x10) if is_reg && matches!(vex.pp, 2 | 3) => {
            Some(((1u32 << vex.vvvv) | (1u32 << rm_reg), 1u32 << register))
        }
        (1, 0x11) if is_reg && matches!(vex.pp, 2 | 3) => {
            Some(((1u32 << vex.vvvv) | (1u32 << register), 1u32 << rm_reg))
        }
        // Reg-reg full vector moves (`vmovups`/`vmovupd`/`vmovaps`/`vmovapd`/`vmovdqa`/`vmovdqu`):
        (1, 0x10 | 0x28) if is_reg && matches!(vex.pp, 0 | 1) && vex.vvvv == 0 => {
            Some((1u32 << rm_reg, 1u32 << register))
        }
        (1, 0x6f) if is_reg && matches!(vex.pp, 1 | 2) && vex.vvvv == 0 => {
            Some((1u32 << rm_reg, 1u32 << register))
        }
        (1, 0x11 | 0x29) if is_reg && matches!(vex.pp, 0 | 1) && vex.vvvv == 0 => {
            Some((1u32 << register, 1u32 << rm_reg))
        }
        (1, 0x7f) if is_reg && matches!(vex.pp, 1 | 2) && vex.vvvv == 0 => {
            Some((1u32 << register, 1u32 << rm_reg))
        }
        // `vpxor reg, reg, reg` zero-idiom: reads nothing, writes `reg`.
        (1, 0xef) if is_reg && vex.pp == 1 && vex.vvvv == rm_reg => Some((0, 1u32 << register)),
        // 2-operand unary VEX ops (`vpabsb/w/d`, `vpmovsxbw/wd/dq`, `vpmovzxbw/wd/dq`, `vpbroadcastb/w/d/q`, `vpermq`):
        (2, 0x1c..=0x1e | 0x20..=0x25 | 0x30..=0x35 | 0x58 | 0x59 | 0x78 | 0x79)
        | (3, 0x00 | 0x01)
            if vex.vvvv == 0 =>
        {
            Some((if is_reg { 1u32 << rm_reg } else { 0 }, 1u32 << register))
        }
        // 3-operand VEX ALU / pack / unpack / blend / align / permute / insert128:
        // reads `vvvv` and `rm_reg` (if reg), writes `reg`.
        (
            1,
            0x58..=0x5f
            | 0x60..=0x6d
            | 0x74..=0x76
            | 0xc6
            | 0xd4
            | 0xd5
            | 0xd8..=0xe0
            | 0xe3..=0xe6
            | 0xe8..=0xef
            | 0xf4..=0xf6
            | 0xf8..=0xfe,
        )
        | (2, 0x00 | 0x04 | 0x0b | 0x16 | 0x29 | 0x2b | 0x36 | 0x37..=0x40)
        | (3, 0x0e | 0x0f | 0x18 | 0x38 | 0x46) => {
            let mut reads = 1u32 << vex.vvvv;
            if is_reg {
                reads |= 1u32 << rm_reg;
            }
            Some((reads, 1u32 << register))
        }
        _ => None,
    }
}

pub(super) fn insert_high_lane(destination: u8, low: u8, high: u8) -> EncodedInsn16 {
    // VINSERTF128 ymm_dst, ymm_low, xmm_high, 1 (AVX, like the reload).
    let mut bytes = EncodedInsn16::empty();
    VexPrefix {
        evex: false,
        r: destination >> 3,
        x: 0,
        b: high >> 3,
        map: 3,
        w: 0,
        vvvv: low,
        l: 1,
        pp: 1,
        opcode: 0x18,
        modrm_idx: 4,
    }
    .emit(&mut bytes);
    bytes.extend_from_slice(&[0xc0 | (destination & 7) << 3 | (high & 7), 1]);
    bytes
}

pub(super) enum VectorMove {
    StoreLane(u8, i64, u8),
    StoreWide(u8, i64),
    LoadWide(u8, i64, u8),
}

pub(super) fn vector_move(bytes: &[u8]) -> Option<VectorMove> {
    let vex = VexPrefix::parse(bytes)?;
    // Lane reconstruction emits VEX only and uses byte displacements.
    if vex.evex || vex.map != 1 || vex.pp != 0 || vex.vvvv != 0 {
        return None;
    }
    let (reg, addr, end) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
    let (base, offset) = addr.base_and_offset()?;
    if end != bytes.len() {
        return None;
    }
    let reg = reg | vex.r << 3;
    match (vex.opcode, vex.l) {
        (0x11, 0) => Some(VectorMove::StoreLane(base, offset, reg)),
        (0x11, 1) => Some(VectorMove::StoreWide(base, offset)),
        (0x10, 1) => Some(VectorMove::LoadWide(base, offset, reg)),
        _ => None,
    }
}

/// Avoid a wide reload spanning multiple stores. Keep the stores observable.
/// Only walk consecutive, ascending XMM stack stores followed by unaligned
/// YMM loads through the stack address just materialized by LEA. A copy
/// may interleave stores through a second, provably disjoint stack address.
/// An unknown destination requires rereading memory instead of reusing lanes.
pub(in crate::post_alloc_opt) fn forward_stack_lanes(
    rows: &mut [FunctionFragmentInstructionSpan],
) -> bool {
    let mut changed = false;
    // Visit later addresses first. Splitting a reload creates a compound
    // span that must remain a barrier to the SIMD decoder.
    for row_index in (0..rows.len()).rev() {
        let Some((pointer_reg, addr)) = match_lea64(&rows[row_index].bytes) else {
            continue;
        };
        let Some((4, start)) = addr.base_and_offset() else {
            continue;
        };
        if pointer_reg == 4 || start < 0 {
            continue;
        }
        let mut output = None;
        let mut lanes = [0u8; 16];
        let mut count = 0usize;
        let mut overwritten = 0u32;
        let mut may_alias = false;
        for (distance, row) in rows[row_index + 1..].iter_mut().enumerate() {
            match vector_move(&row.bytes) {
                Some(VectorMove::StoreLane(4, offset, source_reg))
                    if overwritten == 0
                        && count < lanes.len()
                        && offset == start + 16 * count as i64 =>
                {
                    lanes[count] = source_reg;
                    count += 1;
                }
                Some(VectorMove::StoreWide(base, offset)) if overwritten != 0 => {
                    let Some((_, dest)) = output.filter(|(reg, _)| *reg == base) else {
                        may_alias = true;
                        continue;
                    };
                    let write = dest + offset;
                    if write < start + 16 * count as i64 && write + 32 > start {
                        break;
                    }
                }
                Some(VectorMove::LoadWide(base, offset, destination_reg))
                    if base == pointer_reg && offset >= 0 && offset % 16 == 0 =>
                {
                    let lane = (offset / 16) as usize;
                    if lane + 1 >= count {
                        break;
                    }
                    if may_alias {
                        if let Some(bytes) = split_lane_reload(&row.bytes) {
                            bytes.write_into(&mut row.bytes);
                            changed = true;
                        }
                        break;
                    }
                    let (low, high) = (lanes[lane], lanes[lane + 1]);
                    if overwritten & ((1 << low) | (1 << high)) != 0 {
                        break;
                    }
                    insert_high_lane(destination_reg, low, high).write_into(&mut row.bytes);
                    overwritten |= 1 << destination_reg;
                    changed = true;
                }
                // Before the first store only the stack pointer and the
                // materialized addresses matter. SIMD operations may change
                // lanes or memory: all forwarded bytes must still be written
                // by the subsequent uninterrupted sequence of stores.
                _ if count == 0 && distance < 12 => {
                    if let Some((reg, address)) = match_lea64(&row.bytes)
                        && let Some((4, offset)) = address.base_and_offset()
                        && reg != 4
                        && reg != pointer_reg
                    {
                        output = Some((reg, offset));
                    } else if decode_vex_simd_gpr_reads(&row.bytes).is_none() {
                        break;
                    }
                }
                _ => break,
            }
        }
    }
    changed
}

// After a potentially aliasing store, reload both halves from memory.
// Matching the width of the original stores allows hardware forwarding.
pub(super) fn split_lane_reload(bytes: &[u8]) -> Option<EncodedInsn16> {
    let mut vex = VexPrefix::parse(bytes)?;
    let (reg, mut addr, _) = MemAddr::parse(bytes, vex.modrm_idx, vex.x, vex.b)?;
    if addr.disp_len != 1 {
        return None;
    }
    let upper = i8::from_le_bytes([addr.disp[0]]).checked_add(16)?;
    let mut out = EncodedInsn16::empty();
    vex.l = 0;
    vex.emit(&mut out);
    addr.emit(reg, &mut out);
    vex.map = 3;
    vex.opcode = 0x18;
    vex.pp = 1;
    vex.w = 0;
    vex.l = 1;
    vex.vvvv = reg | vex.r << 3;
    vex.emit(&mut out);
    addr.disp[0] = upper as u8;
    addr.emit(reg, &mut out);
    out.push(1);
    Some(out)
}
