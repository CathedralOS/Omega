use super::selected_forms::resolve_registers;
use super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use crate::aarch64_physical_register_model_ref;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Fam, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior as Trap, PackedShuffleFastPattern as Fast,
    SelectedInstructionKind as Kind,
};

pub(super) fn try_encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<Encoded, Error>> {
    if !is_packed_neon(kind) {
        return None;
    }
    Some(encode(physical, kind, alternative, operands))
}

fn is_packed_neon(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::PackedAddI16x8
            | Kind::PackedSubI16x8
            | Kind::PackedShuffleI16x8 { .. }
            | Kind::PackedShuffleGeneralI16x8 { .. }
            | Kind::PackedShiftRightArithmeticI16x8 { .. }
            | Kind::PackedWidenU8x8ToI16x8
            | Kind::PackedNarrowI16x8ToU8x8Saturating
            | Kind::PackedLoadI16x4ZeroExtend
            | Kind::PackedWidenU8x4ToI16x8
            | Kind::PackedNarrowI16x8ToU8x4Saturating
            | Kind::PackedAddU8x16
            | Kind::PackedMinI16x8
            | Kind::PackedCmpGtI16x8
            | Kind::PackedBitAndI16x8
            | Kind::PackedBitAndNotI16x8
            | Kind::PackedAbsI16x8
            | Kind::PackedAddU32x4
            | Kind::PackedUdotU8x16ToU32x4
            | Kind::PackedBitXorU64x2
            | Kind::PackedClmulStepU64x2
            | Kind::PackedAddF32x4
            | Kind::PackedSubF32x4
            | Kind::PackedMulF32x4
            | Kind::PackedFmaF32x4
            | Kind::PackedAbsDiffI16x8
            | Kind::PackedMulI16x8
            | Kind::PackedTblU8x16
            | Kind::PackedBitOrU8x16
            | Kind::PackedMulI32x4
            | Kind::PackedShiftRightArithmeticI32x4 { .. }
            | Kind::PackedWidenI16x4ToI32x4
            | Kind::PackedNarrowI32x4ToI16x4Saturating
            | Kind::PackedSubI32x4
            | Kind::PackedPackI32x4PairToI16x8Saturating
            | Kind::PackedRgb24ToRgba16
            | Kind::PackedRgbaToRgb24_16
            | Kind::PackedConcatU8x8
            | Kind::PackedInterleaveRgBToRgba32
            | Kind::PackedNarrowPairI16x8ToU8x16Saturating
            | Kind::PackedRgb24ToRgba64
            | Kind::PackedRgbaToRgb24_64
            | Kind::PackedWidenDupU8x4ToI16x8
            | Kind::PackedRoundingShiftRightArithmeticI32x4 { .. }
            | Kind::PackedWidenLowI16x8ToI32x4
            | Kind::PackedWidenHighI16x8ToI32x4
            | Kind::PackedYuv420Bt601Row16ToRgba
            | Kind::PackedYuv420Bt601Chroma32
            | Kind::PackedLoad128 { .. }
            | Kind::PackedStore128 { .. }
            | Kind::PackedLoad64ZeroExtend { .. }
            | Kind::PackedStore64 { .. }
            | Kind::PackedLoad32ZeroExtend { .. }
            | Kind::PackedStore32 { .. }
            | Kind::PackedMaterializeZero
            | Kind::PackedFromGpr64ZeroExtend
            | Kind::PackedFromGpr64Pair
            | Kind::PackedAddI16x8Reg
            | Kind::PackedSubI16x8Reg
            | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
            | Kind::PackedShuffleI16x8Reg { .. }
            | Kind::PackedWidenU8x8ToI16x8Reg
            | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
            | Kind::PackedAddU8x16Reg
            | Kind::PackedMinI16x8Reg
            | Kind::PackedCmpGtI16x8Reg
            | Kind::PackedBitAndI16x8Reg
            | Kind::PackedBitAndNotI16x8Reg
            | Kind::PackedAbsI16x8Reg
            | Kind::PackedAddU32x4Reg
            | Kind::PackedUdotU8x16ToU32x4Reg
            | Kind::PackedBitXorU64x2Reg
            | Kind::PackedClmulStepU64x2Reg
            | Kind::PackedClmulXorU64x2Reg
            | Kind::PackedAddF32x4Reg
            | Kind::PackedSubF32x4Reg
            | Kind::PackedMulF32x4Reg
            | Kind::PackedFmaF32x4Reg
            | Kind::PackedAbsDiffI16x8Reg
            | Kind::PackedBitSelectI16x8Reg
            | Kind::PackedMulI16x8Reg
            | Kind::PackedTblU8x16Reg
            | Kind::PackedBitOrU8x16Reg
            | Kind::PackedMulI32x4Reg
            | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedWidenI16x4ToI32x4Reg
            | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
            | Kind::PackedSubI32x4Reg
            | Kind::PackedPackI32x4PairToI16x8SaturatingReg
            | Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | Kind::PackedWidenDupU8x4ToI16x8Reg
            | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | Kind::PackedWidenLowI16x8ToI32x4Reg
            | Kind::PackedWidenHighI16x8ToI32x4Reg
            | Kind::PackedInterleaveRgBToRgba32Reg
            | Kind::PackedMulAddI32x4Reg
            | Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
    )
}

fn check_alt(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
) -> Result<(), Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    Ok(())
}

fn resolve_gpr(physical: &ValidatedPhysicalRegisterModel, id: RegisterViewId) -> Result<u8, Error> {
    Ok(resolve_registers(physical, &[id])?[0])
}

fn resolve_vec(physical: &ValidatedPhysicalRegisterModel, id: RegisterViewId) -> Result<u8, Error> {
    let view = physical
        .model()
        .view(id)
        .ok_or(Error::EncodedFormMismatch)?;
    view.name
        .strip_prefix('q')
        .and_then(|s| s.parse::<u8>().ok())
        .filter(|&i| i <= 31 && view.bits == 128 && view.allocatable)
        .ok_or(Error::EncodedFormMismatch)
}

fn clobber_units(names: &[&str]) -> Vec<register_model::RegisterUnitId> {
    let physical = aarch64_physical_register_model_ref();
    let mut out = Vec::new();
    for name in names {
        out.extend(physical.view_named(name).unwrap().units.iter().copied());
    }
    out.sort_unstable();
    out.dedup();
    out
}

fn make_encoded(
    words: &[u32],
    operands: &[RegisterViewId],
    read_idx: Vec<u16>,
    write_idx: Vec<u16>,
    clobbers: &[&str],
    memory: MemEff,
    trap: Trap,
) -> Encoded {
    let register_reads = read_idx.iter().map(|&i| operands[usize::from(i)]).collect();
    let register_writes = write_idx
        .iter()
        .map(|&i| operands[usize::from(i)])
        .collect();
    Encoded {
        bytes: enc::to_bytes(words),
        footprint: Footprint {
            register_reads,
            register_writes,
            writes_nzcv: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: read_idx,
                external_operand_writes: write_idx,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: clobber_units(clobbers),
                memory,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    }
}

fn neon_rrr(base: u32, vd: u8, vn: u8, vm: u8) -> u32 {
    base | (u32::from(vm) << 16) | (u32::from(vn) << 5) | u32::from(vd)
}

fn neon_rr(base: u32, vd: u8, vn: u8) -> u32 {
    base | (u32::from(vn) << 5) | u32::from(vd)
}

fn append_fast_shuffle(words: &mut Vec<u32>, pattern: Fast, vd: u8, lhs: u8, rhs: u8) {
    match pattern {
        Fast::InterleaveLowWords => words.push(neon_rrr(0x4e40_3800, vd, lhs, rhs)),
        Fast::InterleaveHighWords => words.push(neon_rrr(0x4e40_7800, vd, lhs, rhs)),
        Fast::InterleaveLowDoublewords => words.push(neon_rrr(0x4e80_3800, vd, lhs, rhs)),
        Fast::InterleaveHighDoublewords => words.push(neon_rrr(0x4e80_7800, vd, lhs, rhs)),
        Fast::InterleaveLowQuadwords => words.push(neon_rrr(0x4ec0_3800, vd, lhs, rhs)),
        Fast::InterleaveHighQuadwords => words.push(neon_rrr(0x4ec0_7800, vd, lhs, rhs)),
        Fast::LowPairDuplicateLow => {
            words.push(neon_rrr(0x4e80_3800, vd, lhs, rhs));
            words.push(neon_rr(0x4e08_0400, vd, vd));
        }
        Fast::LowPairDuplicateHigh => {
            words.push(neon_rrr(0x4e80_3800, vd, lhs, rhs));
            words.push(neon_rr(0x4e18_0400, vd, vd));
        }
        Fast::HighPairDuplicateLow => {
            words.push(neon_rrr(0x4e80_7800, vd, lhs, rhs));
            words.push(neon_rr(0x4e08_0400, vd, vd));
        }
        Fast::HighPairDuplicateHigh => {
            words.push(neon_rrr(0x4e80_7800, vd, lhs, rhs));
            words.push(neon_rr(0x4e18_0400, vd, vd));
        }
    }
}

fn encode_vector_mem_word(
    is_load: bool,
    byte_count: u16,
    base: u8,
    vec: u8,
    byte_offset: u32,
) -> Result<u32, Error> {
    let scale = u32::from(byte_count);
    let (scaled_op, unscaled_op) = match (is_load, byte_count) {
        (true, 16) => (0x3dc0_0000_u32, 0x3cc0_0000_u32),
        (false, 16) => (0x3d80_0000_u32, 0x3c80_0000_u32),
        (true, 8) => (0xfd40_0000_u32, 0xfc40_0000_u32),
        (false, 8) => (0xfd00_0000_u32, 0xfc00_0000_u32),
        (true, 4) => (0xbd40_0000_u32, 0xbc40_0000_u32),
        (false, 4) => (0xbd00_0000_u32, 0xbc00_0000_u32),
        _ => return Err(Error::EncodedFormMismatch),
    };
    if byte_offset.is_multiple_of(scale) && byte_offset / scale <= 4095 {
        Ok(enc::ldst_imm(scaled_op, vec, base, byte_offset / scale))
    } else if byte_offset <= 255 {
        Ok(unscaled_op | (byte_offset << 12) | (u32::from(base) << 5) | u32::from(vec))
    } else {
        Err(Error::EncodedFormMismatch)
    }
}

fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Encoded, Error> {
    const BINARY_MEM: MemEff = MemEff::PackedBinary16BytesV1 {
        left_pointer_operand: 0,
        right_pointer_operand: 1,
        destination_pointer_operand: 2,
    };

    match kind {
        Kind::PackedAddU8x16
        | Kind::PackedAddI16x8
        | Kind::PackedSubI16x8
        | Kind::PackedMinI16x8
        | Kind::PackedCmpGtI16x8
        | Kind::PackedBitAndI16x8
        | Kind::PackedBitAndNotI16x8
        | Kind::PackedAddU32x4
        | Kind::PackedBitXorU64x2
        | Kind::PackedAddF32x4
        | Kind::PackedSubF32x4
        | Kind::PackedMulF32x4
        | Kind::PackedAbsDiffI16x8
        | Kind::PackedMulI16x8
        | Kind::PackedTblU8x16
        | Kind::PackedBitOrU8x16
        | Kind::PackedMulI32x4
        | Kind::PackedSubI32x4 => {
            let (family, op) = match kind {
                Kind::PackedAddU8x16 => (Fam::PackedAddU8x16, 0x4e21_8400_u32),
                Kind::PackedAddI16x8 => (Fam::PackedAddI16x8, 0x4e61_8400_u32),
                Kind::PackedSubI16x8 => (Fam::PackedSubI16x8, 0x6e61_8400_u32),
                Kind::PackedMinI16x8 => (Fam::PackedMinI16x8, 0x4e61_6c00_u32),
                Kind::PackedCmpGtI16x8 => (Fam::PackedCmpGtI16x8, 0x4e61_3400_u32),
                Kind::PackedBitAndI16x8 => (Fam::PackedBitAndI16x8, 0x4e21_1c00_u32),
                Kind::PackedBitAndNotI16x8 => (Fam::PackedBitAndNotI16x8, 0x4e60_1c20_u32),
                Kind::PackedAddU32x4 => (Fam::PackedAddU32x4, 0x4ea1_8400_u32),
                Kind::PackedBitXorU64x2 => (Fam::PackedBitXorU64x2, 0x6e21_1c00_u32),
                Kind::PackedAddF32x4 => (Fam::PackedAddF32x4, 0x4e21_d400_u32),
                Kind::PackedSubF32x4 => (Fam::PackedSubF32x4, 0x4ea1_d400_u32),
                Kind::PackedMulF32x4 => (Fam::PackedMulF32x4, 0x6e21_dc00_u32),
                Kind::PackedAbsDiffI16x8 => (Fam::PackedAbsDiffI16x8, 0x4e61_7400_u32),
                Kind::PackedMulI16x8 => (Fam::PackedMulI16x8, 0x4e61_9c00_u32),
                Kind::PackedTblU8x16 => (Fam::PackedTblU8x16, 0x4e01_0000_u32),
                Kind::PackedBitOrU8x16 => (Fam::PackedBitOrU8x16, 0x4ea1_1c00_u32),
                Kind::PackedMulI32x4 => (Fam::PackedMulI32x4, 0x4ea1_9c00_u32),
                Kind::PackedSubI32x4 => (Fam::PackedSubI32x4, 0x6ea1_8400_u32),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5),
                0x3dc0_0001 | (u32::from(r[1]) << 5),
                op,
                0x3d80_0000 | (u32::from(r[2]) << 5),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedFmaF32x4 => {
            check_alt(physical, alternative, Fam::PackedFmaF32x4)?;
            let r: [u8; 4] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[2]) << 5), // ldr q0, [c]
                0x3dc0_0001 | (u32::from(r[0]) << 5), // ldr q1, [a]
                0x3dc0_0002 | (u32::from(r[1]) << 5), // ldr q2, [b]
                0x4e22_cc20,                          // fmla v0.4s, v1.4s, v2.4s
                0x3d80_0000 | (u32::from(r[3]) << 5), // str q0, [dst]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2, 3],
                Vec::new(),
                &["q0", "q1", "q2"],
                MemEff::PackedTernary16BytesV1 {
                    a_pointer_operand: 0,
                    b_pointer_operand: 1,
                    c_pointer_operand: 2,
                    destination_pointer_operand: 3,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedPackI32x4PairToI16x8Saturating => {
            check_alt(
                physical,
                alternative,
                Fam::PackedPackI32x4PairToI16x8Saturating,
            )?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [r1]
                0x0e61_4800,                          // sqxtn.4h v0, v0
                0x4e61_4820,                          // sqxtn2.8h v0, v1
                0x3d80_0000 | (u32::from(r[2]) << 5), // str q0, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedConcatU8x8 => {
            check_alt(physical, alternative, Fam::PackedConcatU8x8)?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0xfd40_0000 | (u32::from(r[0]) << 5), // ldr d0, [r0]
                0xfd40_0001 | (u32::from(r[1]) << 5), // ldr d1, [r1]
                0x6e18_0420,                          // mov.d v0[1], v1[0]
                0x3d80_0000 | (u32::from(r[2]) << 5), // str q0, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedYuv420Bt601Row16ToRgba => {
            check_alt(physical, alternative, Fam::PackedYuv420Bt601Row16ToRgba)?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0xaa00_03f0 | (u32::from(r[0]) << 16), // mov x16, r[0] (y_pair)
                0xaa00_03ee | (u32::from(r[1]) << 16), // mov x14, r[1] (cbcr128)
                0xaa00_03f1 | (u32::from(r[2]) << 16), // mov x17, r[2] (dst0)
                0x9108_022d,                           // add x13, x17, #512 (dst1)
                0xd280_010f,                           // movz x15, #8 (8 * 16 = 128 cols)
                0x4f04_e407,                           // movi.16b v7, #0x80
                0x4f01_e678,                           // movi.16b v24, #51 (cr_v)
                0x4f02_e439,                           // movi.16b v25, #65 (cb_u)
                0x4f00_e5ba,                           // movi.16b v26, #13 (-cg_u)
                0x4f00_e75b,                           // movi.16b v27, #26 (-cg_v)
                0x4f00_a45c,                           // movi.8h v28, #0x2, lsl #8 (512)
                0x4f02_961c,                           // orr.8h v28, #0x50 (592 = 16*37)
                0x4f01_e4bd,                           // movi.16b v29, #37 (cy)
                0x4f07_e7e3,                           // movi.16b v3, #255 (A16)
                // Loop body (word 14..66): compute chroma ONCE in v16..v21 for both rows
                0xfd40_01c0, // ldr d0, [x14] (U0..7)
                0xfd40_21c1, // ldr d1, [x14, #64] (V0..7)
                0x2e27_1c00, // eor.8b v0, v0, v7
                0x2e27_1c21, // eor.8b v1, v1, v7
                0x0e38_c036, // smull.8h v22, v1, v24 (51*v)
                0x0e39_c017, // smull.8h v23, v0, v25 (65*u)
                0x0e3a_c012, // smull.8h v18, v0, v26 (13*u)
                0x0e3b_8032, // smlal.8h v18, v1, v27 (+26*v)
                0x6e7c_86d6, // sub.8h v22, v22, v28 (dr-592)
                0x4e7c_8652, // add.8h v18, v18, v28 (dg+592)
                0x6e7c_86f7, // sub.8h v23, v23, v28 (db-592)
                0x4e56_3ad0, // zip1.8h v16, v22, v22 (dr0)
                0x4e56_7ad1, // zip2.8h v17, v22, v22 (dr1)
                0x4e52_3a53, // zip1.8h v19, v18, v18 (dg0)
                0x4e52_7a52, // zip2.8h v18, v18, v18 (dg1)
                0x4e57_3af4, // zip1.8h v20, v23, v23 (db0)
                0x4e57_7af5, // zip2.8h v21, v23, v23 (db1)
                // Row 0
                0x3dc0_0200, // ldr q0, [x16]
                0x2e3d_c005, // umull.8h v5, v0, v29
                0x6e3d_c006, // umull2.8h v6, v0, v29
                0x4e70_84a0, // add.8h v0, v5, v16
                0x4e71_84c1, // add.8h v1, v6, v17
                0x2f0b_8c00, // sqrshrun.8b v0, v0, #5
                0x6f0b_8c20, // sqrshrun2.16b v0, v1, #5
                0x6e73_84a2, // sub.8h v2, v5, v19
                0x6e72_84c4, // sub.8h v4, v6, v18
                0x2f0b_8c41, // sqrshrun.8b v1, v2, #5
                0x6f0b_8c81, // sqrshrun2.16b v1, v4, #5
                0x4e74_84a2, // add.8h v2, v5, v20
                0x4e75_84c4, // add.8h v4, v6, v21
                0x2f0b_8c42, // sqrshrun.8b v2, v2, #5
                0x6f0b_8c82, // sqrshrun2.16b v2, v4, #5
                0x4c9f_0220, // st4.16b {v0..v3}, [x17], #64
                // Row 1
                0x3dc0_2200, // ldr q0, [x16, #128]
                0x2e3d_c005, // umull.8h v5, v0, v29
                0x6e3d_c006, // umull2.8h v6, v0, v29
                0x4e70_84a0, // add.8h v0, v5, v16
                0x4e71_84c1, // add.8h v1, v6, v17
                0x2f0b_8c00, // sqrshrun.8b v0, v0, #5
                0x6f0b_8c20, // sqrshrun2.16b v0, v1, #5
                0x6e73_84a2, // sub.8h v2, v5, v19
                0x6e72_84c4, // sub.8h v4, v6, v18
                0x2f0b_8c41, // sqrshrun.8b v1, v2, #5
                0x6f0b_8c81, // sqrshrun2.16b v1, v4, #5
                0x4e74_84a2, // add.8h v2, v5, v20
                0x4e75_84c4, // add.8h v4, v6, v21
                0x2f0b_8c42, // sqrshrun.8b v2, v2, #5
                0x6f0b_8c82, // sqrshrun2.16b v2, v4, #5
                0x4c9f_01a0, // st4.16b {v0..v3}, [x13], #64
                // Advance
                0x9100_4210, // add x16, x16, #16
                0x9100_21ce, // add x14, x14, #8
                0xf100_05ef, // subs x15, x15, #1
                0x54ff_f981, // b.ne #-208
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &[
                    "x13", "x14", "x15", "x16", "x17", "nzcv", "q0", "q1", "q2", "q3", "q4", "q5",
                    "q6", "q7", "q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23", "q24",
                    "q25", "q26", "q27", "q28", "q29",
                ],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedYuv420Bt601Chroma32 => {
            check_alt(physical, alternative, Fam::PackedYuv420Bt601Chroma32)?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let r0 = u32::from(r[0]) << 5;
            let r1 = u32::from(r[1]) << 5;
            let r2 = u32::from(r[2]) << 5;
            let words = [
                0xad40_0400 | r0, // ldp q0, q1, [r0]
                0xad41_0c02 | r0, // ldp q2, q3, [r0, #32]
                0xad00_0400 | r2, // stp q0, q1, [r2]
                0xad01_0c02 | r2, // stp q2, q3, [r2, #32]
                0xad40_0400 | r1, // ldp q0, q1, [r1]
                0xad41_0c02 | r1, // ldp q2, q3, [r1, #32]
                0xad02_0400 | r2, // stp q0, q1, [r2, #64]
                0xad03_0c02 | r2, // stp q2, q3, [r2, #96]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1", "q2", "q3"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedInterleaveRgBToRgba32Reg => {
            check_alt(physical, alternative, Fam::PackedInterleaveRgBToRgba32Reg)?;
            let &[dst_id, rg_id, b_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let dst = resolve_registers(physical, &[dst_id])?[0];
            let rg = resolve_vec(physical, rg_id)?;
            let b = resolve_vec(physical, b_id)?;
            let mov16b = |d: u8, s: u8| -> u32 {
                0x4ea0_1c00 | (u32::from(s) << 16) | (u32::from(s) << 5) | u32::from(d)
            };
            let mut words = Vec::with_capacity(6);
            if b == 0 && rg == 2 {
                words.push(mov16b(3, 2));
                words.push(mov16b(2, 0));
                words.push(mov16b(0, 3));
            } else if b == 0 {
                words.push(mov16b(2, 0));
                if rg != 0 {
                    words.push(mov16b(0, rg));
                }
            } else if rg == 2 {
                words.push(mov16b(0, 2));
                if b != 2 {
                    words.push(mov16b(2, b));
                }
            } else {
                if rg != 0 {
                    words.push(mov16b(0, rg));
                }
                if b != 2 {
                    words.push(mov16b(2, b));
                }
            }
            words.push(0x6e00_4001); // ext.16b v1, v0, v0, #8
            words.push(0x6f07_e7e3); // movi.2d v3, #0xffffffffffffffff
            words.push(0x0c00_0000 | (u32::from(dst) << 5)); // st4.8b {v0, v1, v2, v3}, [dst]
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1", "q2", "q3"],
                MemEff::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count: 32,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedWidenLowI16x8ToI32x4 | Kind::PackedWidenHighI16x8ToI32x4 => {
            let is_high = matches!(kind, Kind::PackedWidenHighI16x8ToI32x4);
            check_alt(
                physical,
                alternative,
                if is_high {
                    Fam::PackedWidenHighI16x8ToI32x4
                } else {
                    Fam::PackedWidenLowI16x8ToI32x4
                },
            )?;
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let op = if is_high { 0x4f10_a400 } else { 0x0f10_a400 };
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                op,                                   // sshll/sshll2.4s v0, v0, #0
                0x3d80_0000 | (u32::from(r[1]) << 5), // str q0, [r1]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0"],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedInterleaveRgBToRgba32 => {
            check_alt(physical, alternative, Fam::PackedInterleaveRgBToRgba32)?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x6d40_0400 | (u32::from(r[0]) << 5), // ldp d0, d1, [r0]
                0xfd40_0002 | (u32::from(r[1]) << 5), // ldr d2, [r1]
                0x6f07_e7e3,                          // movi.2d v3, #0xffffffffffffffff
                0x0c00_0000 | (u32::from(r[2]) << 5), // st4.8b {v0, v1, v2, v3}, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1", "q2", "q3"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedRgb24ToRgba16 => {
            check_alt(physical, alternative, Fam::PackedRgb24ToRgba16)?;
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x4c40_4000 | (u32::from(r[0]) << 5), // ld3.16b {v0, v1, v2}, [r0]
                0x6f07_e7e3,                          // movi.2d v3, #0xffffffffffffffff
                0x4c00_0000 | (u32::from(r[1]) << 5), // st4.16b {v0, v1, v2, v3}, [r1]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0", "q1", "q2", "q3"],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedRgbaToRgb24_16 => {
            check_alt(physical, alternative, Fam::PackedRgbaToRgb24_16)?;
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x4c40_0000 | (u32::from(r[0]) << 5), // ld4.16b {v0, v1, v2, v3}, [r0]
                0x4c00_4000 | (u32::from(r[1]) << 5), // st3.16b {v0, v1, v2}, [r1]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0", "q1", "q2", "q3"],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedRgb24ToRgba64 => {
            check_alt(physical, alternative, Fam::PackedRgb24ToRgba64)?;
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x1400_0011, // b +68 (over 64B inline mask table)
                0xff02_0100, // m0: [0,1,2,255, 3,4,5,255, 6,7,8,255, 9,10,11,255]
                0xff05_0403,
                0xff08_0706,
                0xff0b_0a09,
                0xff0e_0d0c, // m1: [12..23]
                0xff11_100f,
                0xff14_1312,
                0xff17_1615,
                0xff0a_0908, // m2: [8..19]
                0xff0d_0c0b,
                0xff10_0f0e,
                0xff13_1211,
                0xff06_0504, // m3: [4..15]
                0xff09_0807,
                0xff0c_0b0a,
                0xff0f_0e0d,
                0x10ff_fe0e,                           // adr x14, #-64 (m0)
                0xaa00_03f0 | (u32::from(r[0]) << 16), // mov x16, r0
                0xaa00_03f1 | (u32::from(r[1]) << 16), // mov x17, r1
                0xd280_400f,                           // movz x15, #512 (512 * 32 = 16384 px)
                0xad40_45d0,                           // ldp q16, q17, [x14]
                0xad41_4dd2,                           // ldp q18, q19, [x14, #32]
                0x4f07_67f4,                           // movi.4s v20, #0xff, lsl #24
                0xad40_0600,                           // ldp q0, q1, [x16]
                0xad41_0e02,                           // ldp q2, q3, [x16, #32]
                0xad42_1604,                           // ldp q4, q5, [x16, #64]
                0x4e10_0015,                           // tbl.16b v21, {v0}, v16
                0x4e11_2016,                           // tbl.16b v22, {v0, v1}, v17
                0x4e12_2037,                           // tbl.16b v23, {v1, v2}, v18
                0x4e13_0058,                           // tbl.16b v24, {v2}, v19
                0x4eb4_1eb5,                           // orr.16b v21, v21, v20
                0x4eb4_1ed6,                           // orr.16b v22, v22, v20
                0x4eb4_1ef7,                           // orr.16b v23, v23, v20
                0x4eb4_1f18,                           // orr.16b v24, v24, v20
                0x4e10_0079,                           // tbl.16b v25, {v3}, v16
                0x4e11_207a,                           // tbl.16b v26, {v3, v4}, v17
                0x4e12_209b,                           // tbl.16b v27, {v4, v5}, v18
                0x4e13_00bc,                           // tbl.16b v28, {v5}, v19
                0x4eb4_1f39,                           // orr.16b v25, v25, v20
                0x4eb4_1f5a,                           // orr.16b v26, v26, v20
                0x4eb4_1f7b,                           // orr.16b v27, v27, v20
                0x4eb4_1f9c,                           // orr.16b v28, v28, v20
                0xad00_5a35,                           // stp q21, q22, [x17]
                0xad01_6237,                           // stp q23, q24, [x17, #32]
                0xad02_6a39,                           // stp q25, q26, [x17, #64]
                0xad03_723b,                           // stp q27, q28, [x17, #96]
                0x9101_8210,                           // add x16, x16, #96
                0x9102_0231,                           // add x17, x17, #128
                0xf100_05ef,                           // subs x15, x15, #1
                0x54ff_fcc1,                           // b.ne #-104
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &[
                    "x14", "x15", "x16", "x17", "nzcv", "q0", "q1", "q2", "q3", "q4", "q5", "q16",
                    "q17", "q18", "q19", "q20", "q21", "q22", "q23", "q24", "q25", "q26", "q27",
                    "q28",
                ],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedRgbaToRgb24_64 => {
            check_alt(physical, alternative, Fam::PackedRgbaToRgb24_64)?;
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x1400_000d, // b +52 (over 48B inline mask table)
                0x0402_0100, // m0
                0x0908_0605,
                0x0e0d_0c0a,
                0x1412_1110,
                0x0908_0605, // m1
                0x0e0d_0c0a,
                0x1412_1110,
                0x1918_1615,
                0x0e0d_0c0a, // m2
                0x1412_1110,
                0x1918_1615,
                0x1e1d_1c1a,
                0x10ff_fe8e,                           // adr x14, #-48 (m0)
                0xaa00_03f0 | (u32::from(r[0]) << 16), // mov x16, r0
                0xaa00_03f1 | (u32::from(r[1]) << 16), // mov x17, r1
                0xd280_400f,                           // movz x15, #512 (512 * 32 = 16384 px)
                0xad40_45d0,                           // ldp q16, q17, [x14]
                0x3dc0_09d2,                           // ldr q18, [x14, #32]
                0xad40_0600,                           // ldp q0, q1, [x16]
                0xad41_0e02,                           // ldp q2, q3, [x16, #32]
                0xad42_5614,                           // ldp q20, q21, [x16, #64]
                0xad43_5e16,                           // ldp q22, q23, [x16, #96]
                0x4e10_2004,                           // tbl.16b v4, {v0, v1}, v16
                0x4e11_2025,                           // tbl.16b v5, {v1, v2}, v17
                0x4e12_2046,                           // tbl.16b v6, {v2, v3}, v18
                0x4e10_2287,                           // tbl.16b v7, {v20, v21}, v16
                0x4e11_22b8,                           // tbl.16b v24, {v21, v22}, v17
                0x4e12_22d9,                           // tbl.16b v25, {v22, v23}, v18
                0xad00_1624,                           // stp q4, q5, [x17]
                0xad01_1e26,                           // stp q6, q7, [x17, #32]
                0xad02_6638,                           // stp q24, q25, [x17, #64]
                0x9102_0210,                           // add x16, x16, #128
                0x9101_8231,                           // add x17, x17, #96
                0xf100_05ef,                           // subs x15, x15, #1
                0x54ff_fe01,                           // b.ne #-64
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &[
                    "x14", "x15", "x16", "x17", "nzcv", "q0", "q1", "q2", "q3", "q4", "q5", "q6",
                    "q7", "q16", "q17", "q18", "q20", "q21", "q22", "q23", "q24", "q25",
                ],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedNarrowPairI16x8ToU8x16Saturating => {
            check_alt(
                physical,
                alternative,
                Fam::PackedNarrowPairI16x8ToU8x16Saturating,
            )?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [r1]
                0x2e21_2800,                          // sqxtun.8b v0, v0
                0x6e21_2820,                          // sqxtun2.16b v0, v1
                0x3d80_0000 | (u32::from(r[2]) << 5), // str q0, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedWidenDupU8x4ToI16x8 => {
            check_alt(physical, alternative, Fam::PackedWidenDupU8x4ToI16x8)?;
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0xbd40_0000 | (u32::from(r[0]) << 5), // ldr s0, [r0]
                0x0e00_3800,                          // zip1.8b v0, v0, v0
                0x2f08_a400,                          // ushll.8h v0, v0, #0
                0x3d80_0000 | (u32::from(r[1]) << 5), // str q0, [r1]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0"],
                MemEff::PackedUnary4To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedRoundingShiftRightArithmeticI32x4 { count } => {
            if count >= 32 {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(
                physical,
                alternative,
                Fam::PackedRoundingShiftRightArithmeticI32x4,
            )?;
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let op = if count == 0 {
                0x4ea0_1c00 // mov.16b v0, v0
            } else {
                0x4f20_2400 | (u32::from(32 - count) << 16) // srshr.4s v0, v0, #count
            };
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                op,
                0x3d80_0000 | (u32::from(r[1]) << 5), // str q0, [r1]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0"],
                MemEff::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedUdotU8x16ToU32x4 => {
            check_alt(physical, alternative, Fam::PackedUdotU8x16ToU32x4)?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [r1]
                0x4f00_0402,                          // movi.4s v2, #0
                0x6e81_9402,                          // udot.4s v2, v0, v1
                0x3d80_0002 | (u32::from(r[2]) << 5), // str q2, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1", "q2"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedClmulStepU64x2 => {
            check_alt(physical, alternative, Fam::PackedClmulStepU64x2)?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let words = [
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                0x3dc0_0001 | (u32::from(r[1]) << 5), // ldr q1, [r1]
                0x0ee1_e002,                          // pmull.1q v2, v0, v1
                0x4ee1_e000,                          // pmull2.1q v0, v0, v1
                0x6e22_1c00,                          // eor.16b v0, v0, v2
                0x3d80_0000 | (u32::from(r[2]) << 5), // str q0, [r2]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1", "q2"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedShuffleI16x8 { lanes } => {
            let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
            check_alt(physical, alternative, Fam::PackedShuffleI16x8)?;
            let r: [u8; 3] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let mut words = Vec::with_capacity(5);
            words.push(0x3dc0_0000 | (u32::from(r[0]) << 5)); // ldr q0, [r0]
            words.push(0x3dc0_0001 | (u32::from(r[1]) << 5)); // ldr q1, [r1]
            append_fast_shuffle(&mut words, pattern, 0, 0, 1);
            words.push(0x3d80_0000 | (u32::from(r[2]) << 5)); // str q0, [r2]
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                Vec::new(),
                &["q0", "q1"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedShuffleGeneralI16x8 { lanes } => {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, Fam::PackedShuffleGeneralI16x8)?;
            let r: [u8; 4] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            if r[..3].contains(&r[3]) {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = Vec::with_capacity(11);
            words.push(0x3dc0_0000 | (u32::from(r[0]) << 5)); // ldr q0, [r0]
            words.push(0x3dc0_0001 | (u32::from(r[1]) << 5)); // ldr q1, [r1]
            for (dst_lane, &src_lane) in lanes.iter().enumerate() {
                let src_vec = u32::from(src_lane >= 8);
                let src_idx = u32::from(src_lane & 7);
                let dst_idx = dst_lane as u32;
                // ins v2.h[dst_idx], v(src_vec).h[src_idx]
                words.push(0x6e02_0402 | (dst_idx << 18) | (src_idx << 12) | (src_vec << 5));
            }
            words.push(0x3d80_0002 | (u32::from(r[2]) << 5)); // str q2, [r2]
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                &["q0", "q1", "q2"],
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedAbsI16x8
        | Kind::PackedShiftRightArithmeticI16x8 { .. }
        | Kind::PackedWidenU8x8ToI16x8
        | Kind::PackedNarrowI16x8ToU8x8Saturating
        | Kind::PackedLoadI16x4ZeroExtend
        | Kind::PackedWidenU8x4ToI16x8
        | Kind::PackedNarrowI16x8ToU8x4Saturating
        | Kind::PackedShiftRightArithmeticI32x4 { .. }
        | Kind::PackedWidenI16x4ToI32x4
        | Kind::PackedNarrowI32x4ToI16x4Saturating => {
            let (family, memory) = match kind {
                Kind::PackedAbsI16x8 => (
                    Fam::PackedAbsI16x8,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftRightArithmeticI16x8 { .. } => (
                    Fam::PackedShiftRightArithmeticI16x8,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedShiftRightArithmeticI32x4 { .. } => (
                    Fam::PackedShiftRightArithmeticI32x4,
                    MemEff::PackedUnary16To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedWidenI16x4ToI32x4 => (
                    Fam::PackedWidenI16x4ToI32x4,
                    MemEff::PackedUnary8To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedNarrowI32x4ToI16x4Saturating => (
                    Fam::PackedNarrowI32x4ToI16x4Saturating,
                    MemEff::PackedUnary16To8BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedWidenU8x8ToI16x8 => (
                    Fam::PackedWidenU8x8ToI16x8,
                    MemEff::PackedUnary8To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedLoadI16x4ZeroExtend => (
                    Fam::PackedLoadI16x4ZeroExtend,
                    MemEff::PackedUnary8To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedNarrowI16x8ToU8x8Saturating => (
                    Fam::PackedNarrowI16x8ToU8x8Saturating,
                    MemEff::PackedUnary16To8BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedWidenU8x4ToI16x8 => (
                    Fam::PackedWidenU8x4ToI16x8,
                    MemEff::PackedUnary4To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedNarrowI16x8ToU8x4Saturating => (
                    Fam::PackedNarrowI16x8ToU8x4Saturating,
                    MemEff::PackedUnary16To4BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let r: [u8; 2] = resolve_registers(physical, operands)?
                .try_into()
                .map_err(|_| Error::OperandCountMismatch)?;
            let mut words = Vec::with_capacity(3);
            match kind {
                Kind::PackedAbsI16x8 => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x4e60_b800,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedShiftRightArithmeticI16x8 { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        0x4f10_0400 | (u32::from(16 - count) << 16)
                    };
                    words.extend([
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedShiftRightArithmeticI32x4 { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    let shift_op = if count == 0 {
                        0xd503_201f_u32
                    } else {
                        0x4f20_0400 | (u32::from(32 - count) << 16)
                    };
                    words.extend([
                        0x3dc0_0000 | (u32::from(r[0]) << 5),
                        shift_op,
                        0x3d80_0000 | (u32::from(r[1]) << 5),
                    ]);
                }
                Kind::PackedWidenI16x4ToI32x4 => words.extend([
                    0xfd40_0000 | (u32::from(r[0]) << 5),
                    0x0f10_a400,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNarrowI32x4ToI16x4Saturating => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x0e61_4800,
                    0xfd00_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedWidenU8x8ToI16x8 => words.extend([
                    0xfd40_0000 | (u32::from(r[0]) << 5),
                    0x2f08_a400,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNarrowI16x8ToU8x8Saturating => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x2e21_2800,
                    0xfd00_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedLoadI16x4ZeroExtend => words.extend([
                    0xfd40_0000 | (u32::from(r[0]) << 5),
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedWidenU8x4ToI16x8 => words.extend([
                    0xbd40_0000 | (u32::from(r[0]) << 5),
                    0x2f08_a400,
                    0x3d80_0000 | (u32::from(r[1]) << 5),
                ]),
                Kind::PackedNarrowI16x8ToU8x4Saturating => words.extend([
                    0x3dc0_0000 | (u32::from(r[0]) << 5),
                    0x2e21_2800,
                    0xbd00_0000 | (u32::from(r[1]) << 5),
                ]),
                _ => unreachable!(),
            }
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                &["q0"],
                memory,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedLoad128 { byte_offset }
        | Kind::PackedLoad64ZeroExtend { byte_offset }
        | Kind::PackedLoad32ZeroExtend { byte_offset }
        | Kind::PackedStore128 { byte_offset }
        | Kind::PackedStore64 { byte_offset }
        | Kind::PackedStore32 { byte_offset } => {
            let (family, byte_count, is_load) = match kind {
                Kind::PackedLoad128 { .. } => (Fam::PackedLoad128, 16_u16, true),
                Kind::PackedLoad64ZeroExtend { .. } => (Fam::PackedLoad64ZeroExtend, 8_u16, true),
                Kind::PackedLoad32ZeroExtend { .. } => (Fam::PackedLoad32ZeroExtend, 4_u16, true),
                Kind::PackedStore128 { .. } => (Fam::PackedStore128, 16_u16, false),
                Kind::PackedStore64 { .. } => (Fam::PackedStore64, 8_u16, false),
                _ => (Fam::PackedStore32, 4_u16, false),
            };
            check_alt(physical, alternative, family)?;
            let &[base_id, vec_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let vec = resolve_vec(physical, vec_id)?;
            let word = encode_vector_mem_word(is_load, byte_count, base, vec, byte_offset)?;
            let (reads, writes, mem) = if is_load {
                (
                    vec![0],
                    vec![1],
                    MemEff::PackedVectorLoadBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    },
                )
            } else {
                (
                    vec![0, 1],
                    Vec::new(),
                    MemEff::PackedVectorStoreBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    },
                )
            };
            Ok(make_encoded(
                &[word],
                operands,
                reads,
                writes,
                &[],
                mem,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedMaterializeZero => {
            check_alt(physical, alternative, Fam::PackedMaterializeZero)?;
            let &[dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let d = resolve_vec(physical, dst_id)?;
            // movi v(d).2d, #0
            Ok(make_encoded(
                &[0x6f00_e400 | u32::from(d)],
                operands,
                Vec::new(),
                vec![0],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedFromGpr64ZeroExtend => {
            check_alt(physical, alternative, Fam::PackedFromGpr64ZeroExtend)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_gpr(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            // fmov d(d), x(s) — writes low 64 bits and zeroes upper 64 bits
            Ok(make_encoded(
                &[neon_rr(0x9e67_0000, d, s)],
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedFromGpr64Pair => {
            check_alt(physical, alternative, Fam::PackedFromGpr64Pair)?;
            let &[lo_id, hi_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let lo = resolve_gpr(physical, lo_id)?;
            let hi = resolve_gpr(physical, hi_id)?;
            let d = resolve_vec(physical, dst_id)?;
            // fmov d(d), x(lo); ins v(d).d[1], x(hi)
            Ok(make_encoded(
                &[neon_rr(0x9e67_0000, d, lo), neon_rr(0x4e18_1c00, d, hi)],
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedAddI16x8Reg
        | Kind::PackedSubI16x8Reg
        | Kind::PackedAddU8x16Reg
        | Kind::PackedMinI16x8Reg
        | Kind::PackedCmpGtI16x8Reg
        | Kind::PackedBitAndI16x8Reg
        | Kind::PackedBitAndNotI16x8Reg
        | Kind::PackedAddU32x4Reg
        | Kind::PackedBitXorU64x2Reg
        | Kind::PackedAddF32x4Reg
        | Kind::PackedSubF32x4Reg
        | Kind::PackedMulF32x4Reg
        | Kind::PackedAbsDiffI16x8Reg
        | Kind::PackedMulI16x8Reg
        | Kind::PackedTblU8x16Reg
        | Kind::PackedBitOrU8x16Reg
        | Kind::PackedMulI32x4Reg
        | Kind::PackedSubI32x4Reg => {
            let family = match kind {
                Kind::PackedAddI16x8Reg => Fam::PackedAddI16x8Reg,
                Kind::PackedSubI16x8Reg => Fam::PackedSubI16x8Reg,
                Kind::PackedAddU8x16Reg => Fam::PackedAddU8x16Reg,
                Kind::PackedMinI16x8Reg => Fam::PackedMinI16x8Reg,
                Kind::PackedCmpGtI16x8Reg => Fam::PackedCmpGtI16x8Reg,
                Kind::PackedBitAndI16x8Reg => Fam::PackedBitAndI16x8Reg,
                Kind::PackedAddU32x4Reg => Fam::PackedAddU32x4Reg,
                Kind::PackedBitXorU64x2Reg => Fam::PackedBitXorU64x2Reg,
                Kind::PackedAddF32x4Reg => Fam::PackedAddF32x4Reg,
                Kind::PackedSubF32x4Reg => Fam::PackedSubF32x4Reg,
                Kind::PackedMulF32x4Reg => Fam::PackedMulF32x4Reg,
                Kind::PackedAbsDiffI16x8Reg => Fam::PackedAbsDiffI16x8Reg,
                Kind::PackedMulI16x8Reg => Fam::PackedMulI16x8Reg,
                Kind::PackedTblU8x16Reg => Fam::PackedTblU8x16Reg,
                Kind::PackedBitOrU8x16Reg => Fam::PackedBitOrU8x16Reg,
                Kind::PackedMulI32x4Reg => Fam::PackedMulI32x4Reg,
                Kind::PackedSubI32x4Reg => Fam::PackedSubI32x4Reg,
                _ => Fam::PackedBitAndNotI16x8Reg,
            };
            check_alt(physical, alternative, family)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let word = match kind {
                Kind::PackedAddU8x16Reg => neon_rrr(0x4e20_8400, d, l, r),
                Kind::PackedAddI16x8Reg => neon_rrr(0x4e60_8400, d, l, r),
                Kind::PackedSubI16x8Reg => neon_rrr(0x6e60_8400, d, l, r),
                Kind::PackedMinI16x8Reg => neon_rrr(0x4e60_6c00, d, l, r),
                Kind::PackedCmpGtI16x8Reg => neon_rrr(0x4e60_3400, d, l, r),
                Kind::PackedBitAndI16x8Reg => neon_rrr(0x4e20_1c00, d, l, r),
                // pandn(lhs, rhs) = (~lhs) & rhs = bic(rhs, lhs)
                Kind::PackedBitAndNotI16x8Reg => neon_rrr(0x4e60_1c00, d, r, l),
                Kind::PackedAddU32x4Reg => neon_rrr(0x4ea0_8400, d, l, r),
                Kind::PackedBitXorU64x2Reg => neon_rrr(0x6e20_1c00, d, l, r),
                Kind::PackedAddF32x4Reg => neon_rrr(0x4e20_d400, d, l, r),
                Kind::PackedSubF32x4Reg => neon_rrr(0x4ea0_d400, d, l, r),
                Kind::PackedMulF32x4Reg => neon_rrr(0x6e20_dc00, d, l, r),
                Kind::PackedAbsDiffI16x8Reg => neon_rrr(0x4e60_7400, d, l, r),
                Kind::PackedMulI16x8Reg => neon_rrr(0x4e60_9c00, d, l, r),
                Kind::PackedTblU8x16Reg => neon_rrr(0x4e00_0000, d, l, r),
                Kind::PackedBitOrU8x16Reg => neon_rrr(0x4ea0_1c00, d, l, r),
                Kind::PackedMulI32x4Reg => neon_rrr(0x4ea0_9c00, d, l, r),
                Kind::PackedSubI32x4Reg => neon_rrr(0x6ea0_8400, d, l, r),
                _ => unreachable!(),
            };
            Ok(make_encoded(
                &[word],
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedFmaF32x4Reg | Kind::PackedMulAddI32x4Reg => {
            let is_int = matches!(kind, Kind::PackedMulAddI32x4Reg);
            check_alt(
                physical,
                alternative,
                if is_int {
                    Fam::PackedMulAddI32x4Reg
                } else {
                    Fam::PackedFmaF32x4Reg
                },
            )?;
            let &[a_id, b_id, c_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let a = resolve_vec(physical, a_id)?;
            let b = resolve_vec(physical, b_id)?;
            let c = resolve_vec(physical, c_id)?;
            let d = resolve_vec(physical, dst_id)?;
            if d == a || d == b {
                return Err(Error::EncodedFormMismatch);
            }
            let acc_op = if is_int {
                0x4ea0_9400 // mla vd.4s, va.4s, vb.4s
            } else {
                0x4e20_cc00 // fmla vd.4s, va.4s, vb.4s
            };
            let words = [
                neon_rrr(0x4ea0_1c00, d, c, c), // orr vd.16b, vc.16b, vc.16b
                neon_rrr(acc_op, d, a, b),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count } => {
            check_alt(
                physical,
                alternative,
                Fam::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
            )?;
            if count == 0 || count > 16 {
                return Err(Error::EncodedFormMismatch);
            }
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, left_id)?;
            let r = resolve_vec(physical, right_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let imm = u32::from(32 - count) << 16;
            let lo = 0x0f00_9c00 | imm | (u32::from(l) << 5) | u32::from(d);
            let words: Vec<u32> = if d != r {
                let hi = 0x4f00_9c00 | imm | (u32::from(r) << 5) | u32::from(d);
                vec![lo, hi]
            } else {
                let hi = 0x4f00_9c00 | imm | (31u32 << 5) | u32::from(d);
                vec![
                    neon_rrr(0x4ea0_1c00, 31, r, r), // mov.16b v31, vr
                    lo,                              // sqrshrn.4h vd, vl, #count
                    hi,                              // sqrshrn2.8h vd, v31, #count
                ]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedPackI32x4PairToI16x8SaturatingReg => {
            check_alt(
                physical,
                alternative,
                Fam::PackedPackI32x4PairToI16x8SaturatingReg,
            )?;
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, left_id)?;
            let r = resolve_vec(physical, right_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let words: Vec<u32> = if d != r {
                vec![neon_rr(0x0e61_4800, d, l), neon_rr(0x4e61_4800, d, r)]
            } else {
                vec![
                    neon_rrr(0x4ea0_1c00, 31, r, r), // mov.16b v31, vr
                    neon_rr(0x0e61_4800, d, l),      // sqxtn.4h vd, vl
                    neon_rr(0x4e61_4800, d, 31),     // sqxtn2.8h vd, v31
                ]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedBitSelectI16x8Reg => {
            check_alt(physical, alternative, Fam::PackedBitSelectI16x8Reg)?;
            let &[mask_id, if_true_id, if_false_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let m = resolve_vec(physical, mask_id)?;
            let t = resolve_vec(physical, if_true_id)?;
            let f = resolve_vec(physical, if_false_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let mut words = Vec::with_capacity(2);
            if d == m {
                words.push(neon_rrr(0x6e60_1c00, d, t, f)); // bsl.16b vd, vt, vf
            } else if d == t {
                words.push(neon_rrr(0x6ee0_1c00, d, f, m)); // bif.16b vd, vf, vm
            } else if d == f {
                words.push(neon_rrr(0x6ea0_1c00, d, t, m)); // bit.16b vd, vt, vm
            } else {
                words.push(neon_rrr(0x4ea0_1c00, d, m, m)); // mov.16b vd, vm
                words.push(neon_rrr(0x6e60_1c00, d, t, f)); // bsl.16b vd, vt, vf
            }
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedUdotU8x16ToU32x4Reg => {
            check_alt(physical, alternative, Fam::PackedUdotU8x16ToU32x4Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let words = [
                0x4f00_0400 | u32::from(d),     // movi.4s vd, #0
                neon_rrr(0x6e80_9400, d, l, r), // udot.4s vd, vl, vr
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedClmulStepU64x2Reg => {
            check_alt(physical, alternative, Fam::PackedClmulStepU64x2Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let tmp = 16 + (l & 7);
            let words = [
                neon_rrr(0x0ee0_e000, tmp, l, r), // pmull.1q  v_tmp, vl, vr
                neon_rrr(0x4ee0_e000, d, l, r),   // pmull2.1q vd,    vl, vr
                neon_rrr(0x6e20_1c00, d, d, tmp), // eor.16b   vd,    vd, v_tmp
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedClmulXorU64x2Reg => {
            check_alt(physical, alternative, Fam::PackedClmulXorU64x2Reg)?;
            let &[lhs_id, rhs_id, xor_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let x = resolve_vec(physical, xor_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let tmp = 16 + (l & 7);
            let eor3 = 0xce00_0000
                | (u32::from(tmp & 31) << 16)
                | (u32::from(x & 31) << 10)
                | (u32::from(d & 31) << 5)
                | u32::from(d & 31);
            let words = [
                neon_rrr(0x0ee0_e000, tmp, l, r), // pmull.1q  v_tmp, vl, vr
                neon_rrr(0x4ee0_e000, d, l, r),   // pmull2.1q vd,    vl, vr
                eor3,                             // eor3.16b  vd,    vd, v_tmp, vx
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                &["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShuffleI16x8Reg { lanes } => {
            let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
            check_alt(physical, alternative, Fam::PackedShuffleI16x8Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let mut words = Vec::with_capacity(2);
            append_fast_shuffle(&mut words, pattern, d, l, r);
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
            check_alt(
                physical,
                alternative,
                Fam::PackedNarrowPairI16x8ToU8x16SaturatingReg,
            )?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let l = resolve_vec(physical, lhs_id)?;
            let r = resolve_vec(physical, rhs_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let words: Vec<u32> = if d != r {
                vec![neon_rr(0x2e21_2800, d, l), neon_rr(0x6e21_2800, d, r)]
            } else {
                vec![
                    neon_rrr(0x4ea0_1c00, 31, r, r), // mov.16b v31, vr
                    neon_rr(0x2e21_2800, d, l),      // sqxtun.8b vd, vl
                    neon_rr(0x6e21_2800, d, 31),     // sqxtun2.16b vd, v31
                ]
            };
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                &["q31"],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedWidenDupU8x4ToI16x8Reg => {
            check_alt(physical, alternative, Fam::PackedWidenDupU8x4ToI16x8Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let words = [
                neon_rrr(0x0e00_3800, d, s, s), // zip1.8b vd, vs, vs
                neon_rr(0x2f08_a400, d, d),     // ushll.8h vd, vd, #0
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedAbsI16x8Reg
        | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
        | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedWidenU8x8ToI16x8Reg
        | Kind::PackedWidenI16x4ToI32x4Reg
        | Kind::PackedWidenLowI16x8ToI32x4Reg
        | Kind::PackedWidenHighI16x8ToI32x4Reg
        | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
        | Kind::PackedNarrowI32x4ToI16x4SaturatingReg => {
            let family = match kind {
                Kind::PackedAbsI16x8Reg => Fam::PackedAbsI16x8Reg,
                Kind::PackedShiftRightArithmeticI16x8Reg { .. } => {
                    Fam::PackedShiftRightArithmeticI16x8Reg
                }
                Kind::PackedShiftRightArithmeticI32x4Reg { .. } => {
                    Fam::PackedShiftRightArithmeticI32x4Reg
                }
                Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. } => {
                    Fam::PackedRoundingShiftRightArithmeticI32x4Reg
                }
                Kind::PackedWidenU8x8ToI16x8Reg => Fam::PackedWidenU8x8ToI16x8Reg,
                Kind::PackedWidenI16x4ToI32x4Reg => Fam::PackedWidenI16x4ToI32x4Reg,
                Kind::PackedWidenLowI16x8ToI32x4Reg => Fam::PackedWidenLowI16x8ToI32x4Reg,
                Kind::PackedWidenHighI16x8ToI32x4Reg => Fam::PackedWidenHighI16x8ToI32x4Reg,
                Kind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                    Fam::PackedNarrowI16x8ToU8x8SaturatingReg
                }
                _ => Fam::PackedNarrowI32x4ToI16x4SaturatingReg,
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let s = resolve_vec(physical, src_id)?;
            let d = resolve_vec(physical, dst_id)?;
            let word = match kind {
                Kind::PackedAbsI16x8Reg => neon_rr(0x4e60_b800, d, s),
                Kind::PackedShiftRightArithmeticI16x8Reg { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        // orr v(d).16b, v(s).16b, v(s).16b (mov v(d).16b, v(s).16b)
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // sshr v(d).8h, v(s).8h, #count
                        0x4f10_0400
                            | (u32::from(16 - count) << 16)
                            | (u32::from(s) << 5)
                            | u32::from(d)
                    }
                }
                Kind::PackedShiftRightArithmeticI32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // sshr v(d).4s, v(s).4s, #count
                        0x4f20_0400
                            | (u32::from(32 - count) << 16)
                            | (u32::from(s) << 5)
                            | u32::from(d)
                    }
                }
                Kind::PackedRoundingShiftRightArithmeticI32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, d, s, s)
                    } else {
                        // srshr v(d).4s, v(s).4s, #count
                        0x4f20_2400
                            | (u32::from(32 - count) << 16)
                            | (u32::from(s) << 5)
                            | u32::from(d)
                    }
                }
                Kind::PackedWidenU8x8ToI16x8Reg => neon_rr(0x2f08_a400, d, s),
                Kind::PackedWidenI16x4ToI32x4Reg | Kind::PackedWidenLowI16x8ToI32x4Reg => {
                    neon_rr(0x0f10_a400, d, s)
                }
                Kind::PackedWidenHighI16x8ToI32x4Reg => neon_rr(0x4f10_a400, d, s),
                Kind::PackedNarrowI16x8ToU8x8SaturatingReg => neon_rr(0x2e21_2800, d, s),
                Kind::PackedNarrowI32x4ToI16x4SaturatingReg => neon_rr(0x0e61_4800, d, s),
                _ => unreachable!(),
            };
            Ok(make_encoded(
                &[word],
                operands,
                vec![0],
                vec![1],
                &[],
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        _ => Err(Error::EncodedFormMismatch),
    }
}
