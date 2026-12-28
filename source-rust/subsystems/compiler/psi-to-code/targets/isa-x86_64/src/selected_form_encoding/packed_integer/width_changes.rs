// Encodes 128-bit packed widening, saturating narrowing, rounding right-shift,
// and unary register-to-register XMM selected forms.

use super::super::request_validation::byte_loop_registers;
use super::*;

pub(super) fn saturating_f32x4_to_i32x4_insns(destination_xmm: u8) -> Vec<Insn> {
    vec![
        xmm2!(Vcvttps2dq, 1, 0),
        xmm3!(Vcmpps, 2, 0, 0, predicate = 0),
        xmm3!(Vpand, 1, 1, 2),
        // After NaNs are cleared, a negative result from a nonnegative input
        // can only be the INT_MIN sentinel for positive overflow. Invert those
        // lanes to INT_MAX, leaving negative overflow and exact INT_MIN alone.
        xmm3!(Vpandn, 2, 0, 1),
        xmm2!(VpsradImm, 2, 2, count = 31),
        xmm3!(Vpxor, destination_xmm, 1, 2),
    ]
}

#[derive(Clone, Copy)]
enum Unary {
    Widen,
    WidenHigh,
    DuplicateBytes,
    Narrow,
    Round(u8),
}

fn unary(family: Family, kind: Kind) -> Result<Unary, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let unary_op = match family {
        Family::PackedWidenI16x4ToI32x4
        | Family::PackedWidenI16x4ToI32x4Reg
        | Family::PackedWidenLowI16x8ToI32x4
        | Family::PackedWidenLowI16x8ToI32x4Reg => Unary::Widen,
        Family::PackedWidenHighI16x8ToI32x4 | Family::PackedWidenHighI16x8ToI32x4Reg => {
            Unary::WidenHigh
        }
        Family::PackedWidenDupU8x4ToI16x8 | Family::PackedWidenDupU8x4ToI16x8Reg => {
            Unary::DuplicateBytes
        }
        Family::PackedNarrowI32x4ToI16x4Saturating
        | Family::PackedNarrowI32x4ToI16x4SaturatingReg => Unary::Narrow,
        _ => match kind {
            Kind::PackedRoundingShiftRightArithmeticI32x4 { count: n @ 0..=31 }
            | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { count: n @ 0..=31 } => {
                Unary::Round(n)
            }
            _ => return Err(Error::EncodedFormMismatch),
        },
    };
    Ok(unary_op)
}

fn push_unary_instructions(
    unary_op: Unary,
    source: u8,
    destination: u8,
    scratch: u8,
    ops: &mut Vec<Insn>,
) {
    match unary_op {
        Unary::Widen => ops.push(xmm2!(Vpmovsxwd, destination, source)),
        Unary::WidenHigh => ops.extend([
            xmm3!(Vpunpckhqdq, destination, source, source),
            xmm2!(Vpmovsxwd, destination, destination),
        ]),
        Unary::DuplicateBytes => ops.extend([
            xmm2!(Vpmovzxbw, destination, source),
            xmm3!(Vpunpcklwd, destination, destination, destination),
        ]),
        Unary::Narrow => ops.push(xmm3!(Vpackssdw, destination, source, source)),
        Unary::Round(0) => ops.push(xmm2!(VmovapsReg, destination, source)),
        Unary::Round(count) => {
            // Rounding adds the highest discarded bit to the signed quotient.
            // Biasing the input first would wrap at i32::MAX.
            let quotient = xmm2!(VpsradImm, destination, source, count = count);
            let extract = xmm2!(VpslldImm, scratch, source, count = 32 - count);
            let bit = xmm2!(VpsrldImm, scratch, scratch, count = 31);
            let sum = xmm3!(Vpaddd, destination, destination, scratch);
            if destination == source {
                ops.extend([extract, bit, quotient, sum]);
            } else {
                ops.extend([quotient, extract, bit, sum]);
            }
        }
    }
}

fn unary_instruction_count(unary_op: Unary) -> usize {
    match unary_op {
        Unary::Widen | Unary::Narrow | Unary::Round(0) => 1,
        Unary::WidenHigh | Unary::DuplicateBytes => 2,
        Unary::Round(_) => 4,
    }
}

fn instructions(unary_op: Unary, source: u8, destination: u8, scratch: u8) -> Vec<Insn> {
    let mut ops = Vec::with_capacity(unary_instruction_count(unary_op));
    push_unary_instructions(unary_op, source, destination, scratch, &mut ops);
    ops
}

fn pack(family: Family, destination: u8, left: u8, right: u8) -> Insn {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match family {
        Family::PackedPackI32x4PairToI16x8Saturating
        | Family::PackedPackI32x4PairToI16x8SaturatingReg => {
            xmm3!(Vpackssdw, destination, left, right)
        }
        _ => xmm3!(Vpackuswb, destination, left, right),
    }
}

pub(super) fn memory(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<PackedSpec, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let family = match kind {
        Kind::PackedWidenI16x4ToI32x4 => Family::PackedWidenI16x4ToI32x4,
        Kind::PackedWidenLowI16x8ToI32x4 => Family::PackedWidenLowI16x8ToI32x4,
        Kind::PackedWidenHighI16x8ToI32x4 => Family::PackedWidenHighI16x8ToI32x4,
        Kind::PackedWidenDupU8x4ToI16x8 => Family::PackedWidenDupU8x4ToI16x8,
        Kind::PackedNarrowI32x4ToI16x4Saturating => Family::PackedNarrowI32x4ToI16x4Saturating,
        Kind::PackedRoundingShiftRightArithmeticI32x4 { .. } => {
            Family::PackedRoundingShiftRightArithmeticI32x4
        }
        Kind::PackedPackI32x4PairToI16x8Saturating
        | Kind::PackedNarrowPairI16x8ToU8x16Saturating => {
            let family = if kind == Kind::PackedPackI32x4PairToI16x8Saturating {
                Family::PackedPackI32x4PairToI16x8Saturating
            } else {
                Family::PackedNarrowPairI16x8ToU8x16Saturating
            };
            let [left, right, destination] =
                byte_loop_registers::<3>(physical, alternative, family, operands, 3)?;
            return Ok(mem_spec(
                vec![
                    vmovdqu_load(0, left, 0),
                    vmovdqu_load(1, right, 0),
                    pack(family, 0, 0, 1),
                    vmovdqu_store(destination, 0, 0),
                ],
                operands,
                XMM01,
                BINARY_MEM,
            ));
        }
        _ => return Err(Error::EncodedFormMismatch),
    };
    let [source, destination] =
        byte_loop_registers::<2>(physical, alternative, family, operands, 2)?;
    let unary_op = unary(family, kind)?;
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (load, eff) = match kind {
        Kind::PackedWidenI16x4ToI32x4 => (
            Insn::VmovqLoad {
                destination_xmm: 0,
                base: source,
                disp: 0,
            },
            MemEff::PackedUnary8To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
        ),
        Kind::PackedWidenDupU8x4ToI16x8 => (
            Insn::VmovdLoad {
                destination_xmm: 0,
                base: source,
                disp: 0,
            },
            MemEff::PackedUnary4To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
        ),
        Kind::PackedNarrowI32x4ToI16x4Saturating => (
            vmovdqu_load(0, source, 0),
            MemEff::PackedUnary16To8BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
        ),
        _ => (vmovdqu_load(0, source, 0), UNARY_16_16),
    };
    let mut ops = Vec::with_capacity(2 + unary_instruction_count(unary_op));
    ops.push(load);
    push_unary_instructions(unary_op, 0, 0, 1, &mut ops);
    ops.push(if matches!(unary_op, Unary::Narrow) {
        Insn::VmovqStore {
            base: destination,
            disp: 0,
            source_xmm: 0,
        }
    } else {
        vmovdqu_store(destination, 0, 0)
    });
    Ok(mem_spec(
        ops,
        operands,
        if matches!(unary_op, Unary::Round(_)) {
            XMM01
        } else {
            XMM0
        },
        eff,
    ))
}

fn round_and_pack(left: u8, right: u8, destination: u8, count: u8) -> Vec<Insn> {
    // At count >= 18 the first shift puts every lane in [-16384, 16383].
    // Packing is exact, and adding one in i16 cannot overflow. Dividing
    // the biased intermediate by two gives the original rounded quotient.
    let scratch = u8::from(destination == 0);
    let (first, second, packed_left, packed_right) = if left == right {
        (left, None, scratch, scratch)
    } else if scratch == left {
        (left, Some(right), scratch, destination)
    } else {
        (right, Some(left), destination, scratch)
    };
    // Read a source that aliases scratch before the first shift overwrites it.
    let mut ops = Vec::with_capacity(if second.is_some() { 6 } else { 5 });
    ops.push(xmm2!(VpsradImm, scratch, first, count = count - 1));
    if let Some(second) = second {
        ops.push(xmm2!(VpsradImm, destination, second, count = count - 1));
    }
    ops.extend([
        xmm3!(Vpackssdw, destination, packed_left, packed_right),
        xmm3!(Vpcmpeqw, scratch, scratch, scratch),
        xmm3!(Vpsubw, destination, destination, scratch),
        xmm2!(VpsrawImm, destination, destination, count = 1),
    ]);
    ops
}

pub(super) fn register(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<PackedSpec, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let family = match kind {
        Kind::PackedWidenI16x4ToI32x4Reg => Family::PackedWidenI16x4ToI32x4Reg,
        Kind::PackedWidenLowI16x8ToI32x4Reg => Family::PackedWidenLowI16x8ToI32x4Reg,
        Kind::PackedWidenHighI16x8ToI32x4Reg => Family::PackedWidenHighI16x8ToI32x4Reg,
        Kind::PackedWidenDupU8x4ToI16x8Reg => Family::PackedWidenDupU8x4ToI16x8Reg,
        Kind::PackedNarrowI32x4ToI16x4SaturatingReg => {
            Family::PackedNarrowI32x4ToI16x4SaturatingReg
        }
        Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. } => {
            Family::PackedRoundingShiftRightArithmeticI32x4Reg
        }
        Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg {
            count: count @ 18..=31,
        } => {
            check_alt(
                physical,
                alternative,
                Family::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
            )?;
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let ops = round_and_pack(
                resolve_xmm(physical, left)?,
                resolve_xmm(physical, right)?,
                resolve_xmm(physical, destination)?,
                count,
            );
            let mut spec = pure_spec(ops, operands, 2);
            spec.clobbers = XMM01;
            return Ok(spec);
        }
        Kind::PackedPackI32x4PairToI16x8SaturatingReg
        | Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
            let family = if kind == Kind::PackedPackI32x4PairToI16x8SaturatingReg {
                Family::PackedPackI32x4PairToI16x8SaturatingReg
            } else {
                Family::PackedNarrowPairI16x8ToU8x16SaturatingReg
            };
            check_alt(physical, alternative, family)?;
            let &[l, r, destination_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            return Ok(pure_spec(
                vec![pack(
                    family,
                    resolve_xmm(physical, destination_id)?,
                    resolve_xmm(physical, l)?,
                    resolve_xmm(physical, r)?,
                )],
                operands,
                2,
            ));
        }
        _ => return Err(Error::EncodedFormMismatch),
    };
    check_alt(physical, alternative, family)?;
    let &[source_id, destination_id] = operands else {
        return Err(Error::OperandCountMismatch);
    };
    let (source, destination) = (
        resolve_xmm(physical, source_id)?,
        resolve_xmm(physical, destination_id)?,
    );
    let unary_op = unary(family, kind)?;
    if matches!(unary_op, Unary::Narrow) {
        // Zero `destination` first and pack `(source, destination)` so the upper 64 bits are
        // deterministically zeroed rather than duplicating the low 4 lanes;
        // `source` must not alias `destination` or `vpxor` would wipe the input.
        if source == destination {
            return Err(Error::EncodedFormMismatch);
        }
        return Ok(pure_spec(
            vec![
                xmm3!(Vpxor, destination, source, source),
                xmm3!(Vpackssdw, destination, source, destination),
            ],
            operands,
            1,
        ));
    }
    // Keep the result allocatable even across overlapping rounded live ranges.
    let scratch = u8::from(destination == 0);
    let mut spec = pure_spec(
        instructions(unary_op, source, destination, scratch),
        operands,
        1,
    );
    if matches!(unary_op, Unary::Round(_)) {
        spec.clobbers = XMM01;
    }
    Ok(spec)
}

pub(super) fn unary_reg_spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<PackedSpec, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let family = match kind {
        Kind::PackedAbsI16x8Reg => Family::PackedAbsI16x8Reg,
        Kind::PackedAbsI8x16Reg => Family::PackedAbsI8x16Reg,
        Kind::PackedAbsI32x4Reg => Family::PackedAbsI32x4Reg,
        Kind::PackedSqrtF32x4Reg => Family::PackedSqrtF32x4Reg,
        Kind::PackedSqrtF64x2Reg => Family::PackedSqrtF64x2Reg,
        Kind::PackedConvertI32x4ToF32x4Reg => Family::PackedConvertI32x4ToF32x4Reg,
        Kind::PackedConvertF16x4ToF32x4Reg => Family::PackedConvertF16x4ToF32x4Reg,
        Kind::PackedConvertF32x4ToF16x4Reg => Family::PackedConvertF32x4ToF16x4Reg,
        Kind::PackedShiftRightArithmeticI16x8Reg { count } if count < 16 => {
            Family::PackedShiftRightArithmeticI16x8Reg
        }
        Kind::PackedShiftLeftI16x8Reg { count } if count < 16 => Family::PackedShiftLeftI16x8Reg,
        Kind::PackedShiftRightLogicalI16x8Reg { count } if count < 16 => {
            Family::PackedShiftRightLogicalI16x8Reg
        }
        Kind::PackedShiftLeftBytesU8x16Reg { count } if count < 16 => {
            Family::PackedShiftLeftBytesU8x16Reg
        }
        Kind::PackedShiftRightBytesU8x16Reg { count } if count < 16 => {
            Family::PackedShiftRightBytesU8x16Reg
        }
        Kind::PackedVexShiftLeftU32x4Reg { count } | Kind::PackedShiftLeftU32x4Reg { count }
            if count < 32 =>
        {
            Family::PackedShiftLeftU32x4Reg
        }
        Kind::PackedVexShiftRightArithmeticI32x4Reg { count }
        | Kind::PackedShiftRightArithmeticI32x4Reg { count }
            if count < 32 =>
        {
            Family::PackedShiftRightArithmeticI32x4Reg
        }
        Kind::PackedShiftRightLogicalU32x4Reg { count } if count < 32 => {
            Family::PackedShiftRightLogicalU32x4Reg
        }
        Kind::PackedShiftLeftU64x2Reg { count } if count < 64 => Family::PackedShiftLeftU64x2Reg,
        Kind::PackedShiftRightLogicalU64x2Reg { count } if count < 64 => {
            Family::PackedShiftRightLogicalU64x2Reg
        }
        Kind::PackedShiftRightArithmeticI16x8Reg { .. }
        | Kind::PackedShiftLeftI16x8Reg { .. }
        | Kind::PackedShiftRightLogicalI16x8Reg { .. }
        | Kind::PackedShiftLeftBytesU8x16Reg { .. }
        | Kind::PackedShiftRightBytesU8x16Reg { .. }
        | Kind::PackedVexShiftLeftU32x4Reg { .. }
        | Kind::PackedShiftLeftU32x4Reg { .. }
        | Kind::PackedVexShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedShiftRightLogicalU32x4Reg { .. }
        | Kind::PackedShiftLeftU64x2Reg { .. }
        | Kind::PackedShiftRightLogicalU64x2Reg { .. } => return Err(Error::EncodedFormMismatch),
        Kind::PackedShuffleU32x4Reg { .. } => Family::PackedShuffleU32x4Reg,
        Kind::PackedWidenU8x8ToI16x8Reg => Family::PackedWidenU8x8ToI16x8Reg,
        _ => Family::PackedNarrowI16x8ToU8x8SaturatingReg,
    };
    check_alt(physical, alternative, family)?;
    let &[src_id, dst_id] = operands else {
        return Err(Error::OperandCountMismatch);
    };
    let (source, destination) = (
        resolve_xmm(physical, src_id)?,
        resolve_xmm(physical, dst_id)?,
    );
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let instruction = match kind {
        Kind::PackedAbsI16x8Reg => xmm2!(Vpabsw, destination, source),
        Kind::PackedAbsI8x16Reg => xmm2!(Vpabsb, destination, source),
        Kind::PackedAbsI32x4Reg => xmm2!(Vpabsd, destination, source),
        Kind::PackedSqrtF32x4Reg => xmm2!(Vsqrtps, destination, source),
        Kind::PackedSqrtF64x2Reg => xmm2!(Vsqrtpd, destination, source),
        Kind::PackedConvertF16x4ToF32x4Reg => xmm2!(Vcvtph2ps, destination, source),
        Kind::PackedConvertF32x4ToF16x4Reg => xmm2!(Vcvtps2ph, destination, source),
        Kind::PackedConvertI32x4ToF32x4Reg => xmm2!(Vcvtdq2ps, destination, source),
        Kind::PackedShiftRightArithmeticI16x8Reg { count } => {
            xmm2!(VpsrawImm, destination, source, count = count)
        }
        Kind::PackedVexShiftLeftU32x4Reg { count } => {
            xmm2!(VpslldImm, destination, source, count = count)
        }
        Kind::PackedVexShiftRightArithmeticI32x4Reg { count } => {
            xmm2!(VpsradImm, destination, source, count = count)
        }
        Kind::PackedShiftLeftU32x4Reg { count } => Insn::ShiftLeftDoublewords {
            xmm: destination,
            count,
        },
        Kind::PackedShiftRightArithmeticI32x4Reg { count } => {
            Insn::ShiftRightArithmeticDoublewords {
                xmm: destination,
                count,
            }
        }
        Kind::PackedShiftRightLogicalU32x4Reg { count } => {
            xmm2!(VpsrldImm, destination, source, count = count)
        }
        Kind::PackedShiftLeftI16x8Reg { count } => {
            xmm2!(VpsllwImm, destination, source, count = count)
        }
        Kind::PackedShiftRightLogicalI16x8Reg { count } => {
            xmm2!(VpsrlwImm, destination, source, count = count)
        }
        Kind::PackedShiftLeftU64x2Reg { count } => {
            xmm2!(VpsllqImm, destination, source, count = count)
        }
        Kind::PackedShiftRightLogicalU64x2Reg { count } => {
            xmm2!(VpsrlqImm, destination, source, count = count)
        }
        Kind::PackedShiftLeftBytesU8x16Reg { count } => {
            xmm2!(VpslldqImm, destination, source, count = count)
        }
        Kind::PackedShiftRightBytesU8x16Reg { count } => {
            xmm2!(VpsrldqImm, destination, source, count = count)
        }
        Kind::PackedShuffleU32x4Reg { control } => {
            xmm2!(Vpshufd, destination, source, control = control)
        }
        Kind::PackedWidenU8x8ToI16x8Reg => xmm2!(Vpmovzxbw, destination, source),
        _ => xmm3!(Vpackuswb, destination, source, source),
    };
    // SSE immediate shifts overwrite their input. If allocation tied the
    // last use to the result, the shift is already in place.
    let instructions = if source != destination
        && matches!(
            instruction,
            Insn::ShiftLeftDoublewords { .. } | Insn::ShiftRightArithmeticDoublewords { .. }
        ) {
        vec![xmm2!(CopyPacked, destination, source), instruction]
    } else {
        vec![instruction]
    };
    Ok(pure_spec(instructions, operands, 1))
}
