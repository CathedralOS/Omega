// Encodes packed byte-concatenation, widening-add, and 3-/4-channel planar
// RGB/RGBA deinterleave and interleave selected forms.

use super::super::request_validation::byte_loop_registers;
use super::*;

// `vpshufb` byte masks for 3-channel RGB planar conversion: deinterleave groups
// a 16-byte RGB chunk into contiguous per-channel runs of 6, 5, and 5 bytes;
// interleave is the inverse permutation from 6+5+5 channel bytes back to RGB.
const DEINTERLEAVE3_SHUF_LO: u64 = 0x0401_0f0c_0906_0300;
const DEINTERLEAVE3_SHUF_HI: u64 = 0x0e0b_0805_020d_0a07;
const INTERLEAVE3_UNSHUF_LO: u64 = 0x0802_0c07_010b_0600;
const INTERLEAVE3_UNSHUF_HI: u64 = 0x050f_0a04_0e09_030d;

const RAX_R10_XMM0_TO_5: &[MachineRegister] = &[
    MachineRegister::X86Rax,
    MachineRegister::X86R10,
    MachineRegister::X86Xmm(0),
    MachineRegister::X86Xmm(1),
    MachineRegister::X86Xmm(2),
    MachineRegister::X86Xmm(3),
    MachineRegister::X86Xmm(4),
    MachineRegister::X86Xmm(5),
];
const RAX_XMM0_TO_7: &[MachineRegister] = &[
    MachineRegister::X86Rax,
    MachineRegister::X86Xmm(0),
    MachineRegister::X86Xmm(1),
    MachineRegister::X86Xmm(2),
    MachineRegister::X86Xmm(3),
    MachineRegister::X86Xmm(4),
    MachineRegister::X86Xmm(5),
    MachineRegister::X86Xmm(6),
    MachineRegister::X86Xmm(7),
];
const RAX_R10_XMM0_TO_7: &[MachineRegister] = &[
    MachineRegister::X86Rax,
    MachineRegister::X86R10,
    MachineRegister::X86Xmm(0),
    MachineRegister::X86Xmm(1),
    MachineRegister::X86Xmm(2),
    MachineRegister::X86Xmm(3),
    MachineRegister::X86Xmm(4),
    MachineRegister::X86Xmm(5),
    MachineRegister::X86Xmm(6),
    MachineRegister::X86Xmm(7),
];

// Materializes a 128-bit shuffle mask inline through a scratch GPR so the
// encoded sequence stays self-contained with no read-only constant pool entry.
fn load_xmm_const_via_gpr(
    insns: &mut Vec<Insn>,
    scratch_gpr: u8,
    destination: u8,
    low: u64,
    high: u64,
) {
    insns.extend([
        Insn::MovabsGprImm64 {
            destination_gpr: scratch_gpr,
            immediate: low,
        },
        Insn::VmovqFromGpr {
            destination_xmm: destination,
            source_gpr: scratch_gpr,
        },
        Insn::MovabsGprImm64 {
            destination_gpr: scratch_gpr,
            immediate: high,
        },
        Insn::Vpinsrq {
            destination_xmm: destination,
            source_xmm: destination,
            source_gpr: scratch_gpr,
            lane: 1,
        },
    ]);
}

fn unpack_low_bytes(destination_xmm: u8, left_xmm: u8, right_xmm: u8) -> Insn {
    Insn::Vpunpcklbw {
        destination_xmm,
        left_xmm,
        right_xmm,
    }
}

fn unpack_high_bytes(destination_xmm: u8, left_xmm: u8, right_xmm: u8) -> Insn {
    Insn::Vpunpckhbw {
        destination_xmm,
        left_xmm,
        right_xmm,
    }
}

// Both forms separate the same 64 RGBA bytes before joining the channel
// halves. Only the final quadword unpacks and moves depend on the destination.
fn deinterleave4_channels<const N: usize>(
    base: u8,
    [first, second, third, fourth]: [u8; 4],
    [low, high]: [u8; 2],
    finish: [Insn; N],
) -> Vec<Insn> {
    let prefix = [
        vmovdqu_load(first, base, 0),
        vmovdqu_load(second, base, 16),
        vmovdqu_load(third, base, 32),
        vmovdqu_load(fourth, base, 48),
        unpack_low_bytes(low, first, second),
        unpack_high_bytes(high, first, second),
        unpack_low_bytes(first, third, fourth),
        unpack_high_bytes(second, third, fourth),
        unpack_low_bytes(third, low, high),
        unpack_high_bytes(fourth, low, high),
        unpack_low_bytes(low, third, fourth),
        unpack_high_bytes(high, third, fourth),
        unpack_low_bytes(third, first, second),
        unpack_high_bytes(fourth, first, second),
        unpack_low_bytes(first, third, fourth),
        unpack_high_bytes(second, third, fourth),
    ];
    let mut instructions = Vec::with_capacity(prefix.len() + finish.len());
    instructions.extend(prefix);
    instructions.extend(finish);
    instructions
}

fn deinterleave3_channels(
    insns: &mut Vec<Insn>,
    [p0, p1, p2]: [u8; 3],
    [o0, o1, o2]: [u8; 3],
    scratch_xmm: u8,
) {
    // Channel 0: p0[0..6], p1[11..16], p2[6..11]
    insns.extend([
        Insn::VpslldqImm {
            destination_xmm: o0,
            source_xmm: p0,
            count: 10,
        },
        Insn::VpsrldqImm {
            destination_xmm: o0,
            source_xmm: o0,
            count: 10,
        },
        Insn::VpsrldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: p1,
            count: 11,
        },
        Insn::VpslldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: scratch_xmm,
            count: 6,
        },
        Insn::Vpor {
            destination_xmm: o0,
            left_xmm: o0,
            right_xmm: scratch_xmm,
        },
        Insn::VpsrldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: p2,
            count: 6,
        },
        Insn::VpslldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: scratch_xmm,
            count: 11,
        },
        Insn::Vpor {
            destination_xmm: o0,
            left_xmm: o0,
            right_xmm: scratch_xmm,
        },
    ]);
    // Channel 1: p0[6..11], p1[0..6], p2[11..16]
    insns.extend([
        Insn::VpslldqImm {
            destination_xmm: o1,
            source_xmm: p0,
            count: 5,
        },
        Insn::VpsrldqImm {
            destination_xmm: o1,
            source_xmm: o1,
            count: 11,
        },
        Insn::VpslldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: p1,
            count: 10,
        },
        Insn::VpsrldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: scratch_xmm,
            count: 5,
        },
        Insn::Vpor {
            destination_xmm: o1,
            left_xmm: o1,
            right_xmm: scratch_xmm,
        },
        Insn::VpsrldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: p2,
            count: 11,
        },
        Insn::VpslldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: scratch_xmm,
            count: 11,
        },
        Insn::Vpor {
            destination_xmm: o1,
            left_xmm: o1,
            right_xmm: scratch_xmm,
        },
    ]);
    // Channel 2: p0[11..16], p1[6..11], p2[0..6]
    // Isolate middle slice p1[6..11] by clearing high bytes (<< 5), then low
    // bytes (>> 11), then placing at 5..10 (<< 5).
    insns.extend([
        Insn::VpsrldqImm {
            destination_xmm: o2,
            source_xmm: p0,
            count: 11,
        },
        Insn::VpslldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: p1,
            count: 5,
        },
        Insn::VpsrldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: scratch_xmm,
            count: 11,
        },
        Insn::VpslldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: scratch_xmm,
            count: 5,
        },
        Insn::Vpor {
            destination_xmm: o2,
            left_xmm: o2,
            right_xmm: scratch_xmm,
        },
        Insn::VpslldqImm {
            destination_xmm: scratch_xmm,
            source_xmm: p2,
            count: 10,
        },
        Insn::Vpor {
            destination_xmm: o2,
            left_xmm: o2,
            right_xmm: scratch_xmm,
        },
    ]);
}

fn interleave3_chunk(
    insns: &mut Vec<Insn>,
    [first, middle, last]: [u8; 3],
    [first_start, middle_start, last_start]: [u8; 3],
    interleave_mask_xmm: u8,
    accumulator_xmm: u8,
    scratch_xmm: u8,
) {
    // The shuffle expects six bytes from the first channel, then five
    // from each of the other two. Start with the last slice at byte zero
    // and prepend each preceding slice from the high end of its register.
    let mut tail = last;
    if last_start != 0 {
        insns.push(Insn::VpsrldqImm {
            destination_xmm: accumulator_xmm,
            source_xmm: last,
            count: last_start,
        });
        tail = accumulator_xmm;
    }
    for (source, start, suffix) in [(middle, middle_start, 11), (first, first_start, 10)] {
        let mut head = source;
        if start != suffix {
            insns.push(Insn::VpslldqImm {
                destination_xmm: scratch_xmm,
                source_xmm: source,
                count: suffix - start,
            });
            head = scratch_xmm;
        }
        insns.push(Insn::Vpalignr {
            destination_xmm: accumulator_xmm,
            left_xmm: tail,
            right_xmm: head,
            count: suffix,
        });
        tail = accumulator_xmm;
    }
    insns.push(Insn::Vpshufb {
        destination_xmm: accumulator_xmm,
        left_xmm: accumulator_xmm,
        right_xmm: interleave_mask_xmm,
    });
}

pub(super) fn spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<PackedSpec, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::PackedConcatU8x8 => {
            let [left, right, destination] = byte_loop_registers::<3>(
                physical,
                alternative,
                Family::PackedConcatU8x8,
                operands,
                3,
            )?;
            Ok(mem_spec(
                vec![
                    Insn::VmovqLoad {
                        destination_xmm: 0,
                        base: left,
                        disp: 0,
                    },
                    Insn::VmovqLoad {
                        destination_xmm: 1,
                        base: right,
                        disp: 0,
                    },
                    Insn::Vpunpcklqdq {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                    vmovdqu_store(destination, 0, 0),
                ],
                operands,
                XMM01,
                BINARY_MEM,
            ))
        }
        Kind::PackedWidenAddU8x8ToI16x8 => widen_add_u8_to_i16x8_spec(
            physical,
            alternative,
            operands,
            Family::PackedWidenAddU8x8ToI16x8,
            true,
            false,
        ),
        Kind::PackedWidenAddLowU8x16ToI16x8 => widen_add_u8_to_i16x8_spec(
            physical,
            alternative,
            operands,
            Family::PackedWidenAddLowU8x16ToI16x8,
            false,
            false,
        ),
        Kind::PackedWidenAddHighU8x16ToI16x8 => widen_add_u8_to_i16x8_spec(
            physical,
            alternative,
            operands,
            Family::PackedWidenAddHighU8x16ToI16x8,
            false,
            true,
        ),
        Kind::PackedDeinterleave3U8x16MemToRegs => {
            check_alt(
                physical,
                alternative,
                Family::PackedDeinterleave3U8x16MemToRegs,
            )?;
            let &[base_id, o0_id, o1_id, o2_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let outs = [
                resolve_xmm(physical, o0_id)?,
                resolve_xmm(physical, o1_id)?,
                resolve_xmm(physical, o2_id)?,
            ];
            if outs[0] == outs[1] || outs[0] == outs[2] || outs[1] == outs[2] {
                return Err(Error::EncodedFormMismatch);
            }
            let mut scratches = (0_u8..8).filter(|reg| !outs.contains(reg));
            let shuf = scratches.next().expect("eight minus three leaves five");
            let p0 = scratches.next().expect("five scratches");
            let p1 = scratches.next().expect("five scratches");
            let p2 = scratches.next().expect("five scratches");
            let scratch_xmm = scratches.next().expect("five scratches");
            let mut insns = Vec::with_capacity(34);
            // Load from `base` before loading the shuffle constant through `rax`,
            // because the allocator may place `base` in `rax`.
            for (chunk, plane_reg) in [p0, p1, p2].into_iter().enumerate() {
                insns.push(vmovdqu_load(plane_reg, base, (chunk as i32) * 16));
            }
            load_xmm_const_via_gpr(
                &mut insns,
                0,
                shuf,
                DEINTERLEAVE3_SHUF_LO,
                DEINTERLEAVE3_SHUF_HI,
            );
            for plane_reg in [p0, p1, p2] {
                insns.push(Insn::Vpshufb {
                    destination_xmm: plane_reg,
                    left_xmm: plane_reg,
                    right_xmm: shuf,
                });
            }
            deinterleave3_channels(&mut insns, [p0, p1, p2], outs, scratch_xmm);
            Ok(PackedSpec {
                instructions: insns,
                reads: vec![base_id],
                writes: vec![o0_id, o1_id, o2_id],
                ext_reads: vec![0],
                ext_writes: vec![1, 2, 3],
                clobbers: RAX_XMM0_TO_7,
                memory: MemEff::PackedVectorLoadBytesV1 {
                    pointer_operand: 0,
                    byte_count: 48,
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedDeinterleave3U8x16 => {
            let [source, destination] = byte_loop_registers::<2>(
                physical,
                alternative,
                Family::PackedDeinterleave3U8x16,
                operands,
                2,
            )?;
            // Load from `src` before loading the shuffle constant, and pick a
            // scratch GPR that does not alias `dst` (which is still live for stores).
            let scratch_gpr = if destination == 0 { 10 } else { 0 };
            let mut insns = Vec::with_capacity(37);
            for (chunk, reg) in [0_u8, 1, 2].into_iter().enumerate() {
                insns.push(vmovdqu_load(reg, source, (chunk as i32) * 16));
            }
            load_xmm_const_via_gpr(
                &mut insns,
                scratch_gpr,
                3,
                DEINTERLEAVE3_SHUF_LO,
                DEINTERLEAVE3_SHUF_HI,
            );
            for reg in [0_u8, 1, 2] {
                insns.push(Insn::Vpshufb {
                    destination_xmm: reg,
                    left_xmm: reg,
                    right_xmm: 3,
                });
            }
            deinterleave3_channels(&mut insns, [0, 1, 2], [4, 6, 7], 5);
            for (chunk, reg) in [4_u8, 6, 7].into_iter().enumerate() {
                insns.push(vmovdqu_store(destination, (chunk as i32) * 16, reg));
            }
            Ok(mem_spec(insns, operands, RAX_R10_XMM0_TO_7, UNARY_16_16))
        }
        Kind::PackedInterleave3U8x16RegsToMem => {
            check_alt(
                physical,
                alternative,
                Family::PackedInterleave3U8x16RegsToMem,
            )?;
            let &[base_id, r_id, g_id, b_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let [red, green, blue] = [
                resolve_xmm(physical, r_id)?,
                resolve_xmm(physical, g_id)?,
                resolve_xmm(physical, b_id)?,
            ];
            let mut scratches = (0_u8..6).filter(|reg| ![red, green, blue].contains(reg));
            let interleave_mask_xmm = scratches.next().expect("six minus three leaves three");
            let accumulator_xmm = scratches.next().expect("three scratches");
            let scratch_xmm = scratches.next().expect("three scratches");
            let scratch_gpr = if base == 0 { 10 } else { 0 };
            let mut insns = Vec::with_capacity(22);
            load_xmm_const_via_gpr(
                &mut insns,
                scratch_gpr,
                interleave_mask_xmm,
                INTERLEAVE3_UNSHUF_LO,
                INTERLEAVE3_UNSHUF_HI,
            );
            interleave3_chunk(
                &mut insns,
                [red, green, blue],
                [0, 0, 0],
                interleave_mask_xmm,
                accumulator_xmm,
                scratch_xmm,
            );
            insns.push(vmovdqu_store(base, 0, accumulator_xmm));
            interleave3_chunk(
                &mut insns,
                [green, blue, red],
                [5, 5, 6],
                interleave_mask_xmm,
                accumulator_xmm,
                scratch_xmm,
            );
            insns.push(vmovdqu_store(base, 16, accumulator_xmm));
            interleave3_chunk(
                &mut insns,
                [blue, red, green],
                [10, 11, 11],
                interleave_mask_xmm,
                accumulator_xmm,
                scratch_xmm,
            );
            insns.push(vmovdqu_store(base, 32, accumulator_xmm));
            Ok(PackedSpec {
                instructions: insns,
                reads: operands.to_vec(),
                writes: Vec::new(),
                ext_reads: vec![0, 1, 2, 3],
                ext_writes: Vec::new(),
                clobbers: RAX_R10_XMM0_TO_5,
                memory: MemEff::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count: 48,
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedInterleave3U8x16 => {
            let [source, destination] = byte_loop_registers::<2>(
                physical,
                alternative,
                Family::PackedInterleave3U8x16,
                operands,
                2,
            )?;
            let scratch_gpr = if destination == 0 { 10 } else { 0 };
            let mut insns = Vec::with_capacity(25);
            for (chunk, reg) in [0_u8, 1, 2].into_iter().enumerate() {
                insns.push(vmovdqu_load(reg, source, (chunk as i32) * 16));
            }
            load_xmm_const_via_gpr(
                &mut insns,
                scratch_gpr,
                3,
                INTERLEAVE3_UNSHUF_LO,
                INTERLEAVE3_UNSHUF_HI,
            );
            interleave3_chunk(&mut insns, [0, 1, 2], [0, 0, 0], 3, 6, 5);
            interleave3_chunk(&mut insns, [1, 2, 0], [5, 5, 6], 3, 7, 5);
            interleave3_chunk(&mut insns, [2, 0, 1], [10, 11, 11], 3, 4, 5);
            for (chunk, reg) in [6_u8, 7, 4].into_iter().enumerate() {
                insns.push(vmovdqu_store(destination, (chunk as i32) * 16, reg));
            }
            Ok(mem_spec(insns, operands, RAX_R10_XMM0_TO_7, UNARY_16_16))
        }
        Kind::PackedDeinterleave4U8x16MemToRegs => {
            check_alt(
                physical,
                alternative,
                Family::PackedDeinterleave4U8x16MemToRegs,
            )?;
            let &[base_id, o0_id, o1_id, o2_id, o3_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let outs = [
                resolve_xmm(physical, o0_id)?,
                resolve_xmm(physical, o1_id)?,
                resolve_xmm(physical, o2_id)?,
                resolve_xmm(physical, o3_id)?,
            ];
            let [o0, o1, o2, o3] = outs;
            if o0 == o1 || o0 == o2 || o0 == o3 || o1 == o2 || o1 == o3 || o2 == o3 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut scratches = (0_u8..6).filter(|reg| !outs.contains(reg));
            let t0 = scratches.next().expect("six minus four leaves two");
            let t1 = scratches.next().expect("two scratches");
            let insns = deinterleave4_channels(
                base,
                outs,
                [t0, t1],
                [
                    Insn::Vpunpcklqdq {
                        destination_xmm: o2,
                        left_xmm: t0,
                        right_xmm: o0,
                    },
                    Insn::Vpunpckhqdq {
                        destination_xmm: t0,
                        left_xmm: t0,
                        right_xmm: o0,
                    },
                    Insn::VmovapsReg {
                        destination_xmm: o0,
                        source_xmm: o2,
                    },
                    Insn::Vpunpcklqdq {
                        destination_xmm: o2,
                        left_xmm: t1,
                        right_xmm: o1,
                    },
                    Insn::Vpunpckhqdq {
                        destination_xmm: o3,
                        left_xmm: t1,
                        right_xmm: o1,
                    },
                    Insn::VmovapsReg {
                        destination_xmm: o1,
                        source_xmm: t0,
                    },
                ],
            );
            Ok(PackedSpec {
                instructions: insns,
                reads: vec![base_id],
                writes: vec![o0_id, o1_id, o2_id, o3_id],
                ext_reads: vec![0],
                ext_writes: vec![1, 2, 3, 4],
                clobbers: XMM0_TO_5,
                memory: MemEff::PackedVectorLoadBytesV1 {
                    pointer_operand: 0,
                    byte_count: 64,
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedDeinterleave4U8x16 => {
            let [source, destination] = byte_loop_registers::<2>(
                physical,
                alternative,
                Family::PackedDeinterleave4U8x16,
                operands,
                2,
            )?;
            let insns = deinterleave4_channels(
                source,
                [0, 1, 2, 3],
                [4, 5],
                [
                    Insn::Vpunpcklqdq {
                        destination_xmm: 2,
                        left_xmm: 4,
                        right_xmm: 0,
                    },
                    vmovdqu_store(destination, 0, 2),
                    Insn::Vpunpckhqdq {
                        destination_xmm: 2,
                        left_xmm: 4,
                        right_xmm: 0,
                    },
                    vmovdqu_store(destination, 16, 2),
                    Insn::Vpunpcklqdq {
                        destination_xmm: 2,
                        left_xmm: 5,
                        right_xmm: 1,
                    },
                    vmovdqu_store(destination, 32, 2),
                    Insn::Vpunpckhqdq {
                        destination_xmm: 2,
                        left_xmm: 5,
                        right_xmm: 1,
                    },
                    vmovdqu_store(destination, 48, 2),
                ],
            );
            Ok(mem_spec(insns, operands, XMM0_TO_5, UNARY_16_16))
        }
        Kind::PackedInterleave4U8x16RegsToMem | Kind::PackedInterleave4U8x8RegsToMem => {
            let is_u8x8 = matches!(kind, Kind::PackedInterleave4U8x8RegsToMem);
            let family = if is_u8x8 {
                Family::PackedInterleave4U8x8RegsToMem
            } else {
                Family::PackedInterleave4U8x16RegsToMem
            };
            check_alt(physical, alternative, family)?;
            let &[base_id, r_id, g_id, b_id, a_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let ins = [
                resolve_xmm(physical, r_id)?,
                resolve_xmm(physical, g_id)?,
                resolve_xmm(physical, b_id)?,
                resolve_xmm(physical, a_id)?,
            ];
            let [red, green, blue, alpha] = ins;
            let mut scratches = (0_u8..7).filter(|reg| !ins.contains(reg));
            let t0 = scratches.next().expect("seven minus four leaves three");
            let t1 = scratches.next().expect("three scratches");
            let t2 = scratches.next().expect("three scratches");
            let mut insns = Vec::with_capacity(if is_u8x8 { 6 } else { 12 });
            insns.extend([
                unpack_low_bytes(t0, red, blue),
                unpack_low_bytes(t1, green, alpha),
                unpack_low_bytes(t2, t0, t1),
                vmovdqu_store(base, 0, t2),
                unpack_high_bytes(t2, t0, t1),
                vmovdqu_store(base, 16, t2),
            ]);
            if !is_u8x8 {
                insns.extend([
                    unpack_high_bytes(t0, red, blue),
                    unpack_high_bytes(t1, green, alpha),
                    unpack_low_bytes(t2, t0, t1),
                    vmovdqu_store(base, 32, t2),
                    unpack_high_bytes(t2, t0, t1),
                    vmovdqu_store(base, 48, t2),
                ]);
            }
            Ok(PackedSpec {
                instructions: insns,
                reads: operands.to_vec(),
                writes: Vec::new(),
                ext_reads: vec![0, 1, 2, 3, 4],
                ext_writes: Vec::new(),
                clobbers: XMM0_TO_6,
                memory: MemEff::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count: if is_u8x8 { 32 } else { 64 },
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedInterleave4U8x16 => {
            let [source, destination] = byte_loop_registers::<2>(
                physical,
                alternative,
                Family::PackedInterleave4U8x16,
                operands,
                2,
            )?;
            let insns = vec![
                vmovdqu_load(0, source, 0),
                vmovdqu_load(1, source, 16),
                vmovdqu_load(2, source, 32),
                vmovdqu_load(3, source, 48),
                unpack_low_bytes(4, 0, 2),
                unpack_low_bytes(5, 1, 3),
                unpack_high_bytes(0, 0, 2),
                unpack_high_bytes(1, 1, 3),
                unpack_low_bytes(2, 4, 5),
                unpack_high_bytes(3, 4, 5),
                unpack_low_bytes(4, 0, 1),
                unpack_high_bytes(5, 0, 1),
                vmovdqu_store(destination, 0, 2),
                vmovdqu_store(destination, 16, 3),
                vmovdqu_store(destination, 32, 4),
                vmovdqu_store(destination, 48, 5),
            ];
            Ok(mem_spec(insns, operands, XMM0_TO_5, UNARY_16_16))
        }
        Kind::PackedInterleave4U8x8 => {
            let [source, destination] = byte_loop_registers::<2>(
                physical,
                alternative,
                Family::PackedInterleave4U8x8,
                operands,
                2,
            )?;
            let insns = vec![
                Insn::VmovqLoad {
                    destination_xmm: 0,
                    base: source,
                    disp: 0,
                },
                Insn::VmovqLoad {
                    destination_xmm: 1,
                    base: source,
                    disp: 8,
                },
                Insn::VmovqLoad {
                    destination_xmm: 2,
                    base: source,
                    disp: 16,
                },
                Insn::VmovqLoad {
                    destination_xmm: 3,
                    base: source,
                    disp: 24,
                },
                unpack_low_bytes(4, 0, 2),
                unpack_low_bytes(5, 1, 3),
                unpack_low_bytes(0, 4, 5),
                unpack_high_bytes(1, 4, 5),
                vmovdqu_store(destination, 0, 0),
                vmovdqu_store(destination, 16, 1),
            ];
            Ok(mem_spec(insns, operands, XMM0_TO_5, UNARY_16_16))
        }
        _ => Err(Error::EncodedFormMismatch),
    }
}

fn widen_add_u8_to_i16x8_spec(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    family: Family,
    load_quad: bool,
    extract_high: bool,
) -> Result<PackedSpec, Error> {
    let [left, right, destination] =
        byte_loop_registers::<3>(physical, alternative, family, operands, 3)?;
    let mut instructions = Vec::with_capacity(if extract_high { 8 } else { 6 });
    for (destination_xmm, base) in [(0, left), (1, right)] {
        instructions.push(if load_quad {
            Insn::VmovqLoad {
                destination_xmm,
                base,
                disp: 0,
            }
        } else {
            vmovdqu_load(destination_xmm, base, 0)
        });
        if extract_high {
            instructions.push(Insn::Vpunpckhqdq {
                destination_xmm,
                left_xmm: destination_xmm,
                right_xmm: destination_xmm,
            });
        }
        instructions.push(Insn::Vpmovzxbw {
            destination_xmm,
            source_xmm: destination_xmm,
        });
    }
    instructions.push(Insn::Vpaddw {
        destination_xmm: 0,
        left_xmm: 0,
        right_xmm: 1,
    });
    instructions.push(vmovdqu_store(destination, 0, 0));
    Ok(mem_spec(instructions, operands, XMM01, BINARY_MEM))
}
