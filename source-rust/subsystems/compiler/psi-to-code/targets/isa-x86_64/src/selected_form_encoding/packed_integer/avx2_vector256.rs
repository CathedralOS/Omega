// Encodes and validates 256-bit AVX2 (`ymm`), 512-bit AVX-512 (`zmm`), and
// `vzeroupper` packed SIMD selected forms.

use super::{
    Clobbers, Error, Family, FloatLanes, Insn, Kind, MINMAX_LEN, MachineAlternativeKey, PackedSpec,
    RegisterViewId, ValidatedPhysicalRegisterModel, XMM01, check_alt, float_minmax_num_insns,
    pick_xmm_scratches, pure_spec, resolve_gpr, resolve_xmm, resolve_ymm, resolve_ymms,
    resolve_zmm, resolve_zmms, vector_mem_spec,
};
use crate::x86_64_encoding::packed_integer::{ZmmBinary, ZmmCompare, ZmmLane, ZmmShift, ZmmUnary};

fn integer_lane(lane_bytes: u8) -> Result<ZmmLane, Error> {
    match lane_bytes {
        1 => Ok(ZmmLane::Byte),
        2 => Ok(ZmmLane::Word),
        4 => Ok(ZmmLane::Dword),
        8 => Ok(ZmmLane::Qword),
        _ => Err(Error::EncodedFormMismatch),
    }
}

pub(super) fn try_spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    try_binary_ymm_op(physical, kind, alternative, operands)
        .or_else(|| try_unary_ymm_op(physical, kind, alternative, operands))
        .or_else(|| spec_other(physical, kind, alternative, operands).transpose())
}

fn spec_other(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Option<PackedSpec>, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let spec = 'handled: {
        Some(match kind {
            Kind::VZeroUpper => {
                check_alt(physical, alternative, Family::VZeroUpper)?;
                if !operands.is_empty() {
                    return Err(Error::OperandCountMismatch);
                }
                pure_spec(vec![Insn::Vzeroupper], operands, 0).with_clobbers(Clobbers::YmmHigh)
            }
            Kind::PackedLoad512 { .. }
            | Kind::PackedLoadInteger512 { .. }
            | Kind::PackedStore512 { .. }
            | Kind::PackedStoreInteger512 { .. } => {
                let is_load = matches!(
                    kind,
                    Kind::PackedLoad512 { .. } | Kind::PackedLoadInteger512 { .. }
                );
                check_alt(
                    physical,
                    alternative,
                    if is_load {
                        Family::PackedLoad512
                    } else {
                        Family::PackedStore512
                    },
                )?;
                let &[pointer, vector_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let displacement = match kind {
                    Kind::PackedLoad512 { byte_offset } | Kind::PackedStore512 { byte_offset } => {
                        i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?
                    }
                    _ => 0,
                };
                let lane = match kind {
                    Kind::PackedLoadInteger512 { lane_bytes }
                    | Kind::PackedStoreInteger512 { lane_bytes } => integer_lane(lane_bytes)?,
                    _ => ZmmLane::Qword,
                };
                let base = resolve_gpr(physical, pointer)?;
                let vector_zmm = resolve_zmm(physical, vector_operand)?;
                let instruction = if is_load {
                    Insn::LoadIntegerZmm {
                        lane,
                        destination_zmm: vector_zmm,
                        base,
                        displacement,
                    }
                } else {
                    Insn::StoreIntegerZmm {
                        lane,
                        source_zmm: vector_zmm,
                        base,
                        displacement,
                    }
                };
                vector_mem_spec(vec![instruction], operands, is_load, 64)
            }
            Kind::PackedCopy512Reg => {
                check_alt(physical, alternative, Family::PackedCopy512Reg)?;
                let [source_zmm, destination_zmm] = resolve_zmms::<2>(physical, operands)?;
                let instructions = if operands[0] == operands[1] {
                    Vec::new()
                } else {
                    vec![Insn::VmovupsZmm {
                        source_zmm,
                        destination_zmm,
                    }]
                };
                pure_spec(instructions, operands, 1)
            }
            Kind::PackedBroadcastGpr512 { lane_bytes } => {
                check_alt(physical, alternative, Family::PackedBroadcastGpr512)?;
                let &[source, destination] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let instruction = Insn::BroadcastGprZmm {
                    lane: integer_lane(lane_bytes)?,
                    source_gpr: resolve_gpr(physical, source)?,
                    destination_zmm: resolve_zmm(physical, destination)?,
                };
                pure_spec(vec![instruction], operands, 1)
            }
            Kind::PackedInsertHigh256Of512Reg => {
                check_alt(physical, alternative, Family::PackedInsertHigh256Of512Reg)?;
                let &[low, high, destination] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                // The high half of the first source is replaced. Only its YMM view is read.
                let instruction = Insn::InsertI64x4 {
                    destination_zmm: resolve_zmm(physical, destination)?,
                    low_zmm: resolve_ymm(physical, low)?,
                    high_ymm: resolve_ymm(physical, high)?,
                };
                pure_spec(vec![instruction], operands, 2)
            }
            Kind::PackedExtract256Of512Reg { high, linear_pack } => {
                check_alt(physical, alternative, Family::PackedExtract256Of512Reg)?;
                let &[source, destination] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let destination_ymm = resolve_ymm(physical, destination)?;
                let source_zmm = resolve_zmm(physical, source)?;
                // The low half is already available through the aliasing YMM view.
                let mut instructions = Vec::new();
                if high || destination_ymm != source_zmm {
                    instructions.push(Insn::ExtractI64x4 {
                        destination_ymm,
                        source_zmm,
                        high,
                    });
                }
                if linear_pack {
                    instructions.push(ymm2!(
                        VpermqYmm,
                        destination_ymm,
                        destination_ymm,
                        imm = 0xd8
                    ));
                }
                pure_spec(instructions, operands, 1)
            }
            Kind::PackedWidenU8x32ToI16x32Reg => {
                check_alt(physical, alternative, Family::PackedWidenU8x32ToI16x32Reg)?;
                let &[source, destination] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let instruction = Insn::UnaryZmm {
                    operation: ZmmUnary::WidenUnsignedBytes,
                    destination_zmm: resolve_zmm(physical, destination)?,
                    source: resolve_ymm(physical, source)?,
                };
                pure_spec(vec![instruction], operands, 1)
            }
            Kind::PackedIntegerUnary512 { operation } => {
                use selected_instructions::instructions::IntegerUnary512 as Unary;
                check_alt(physical, alternative, Family::PackedIntegerUnary512)?;
                let [source_zmm, destination_zmm] = resolve_zmms::<2>(physical, operands)?;
                let shift = |operation, count| Insn::ShiftZmm {
                    operation,
                    destination_zmm,
                    source_zmm,
                    count,
                };
                let absolute = |operation| Insn::UnaryZmm {
                    operation,
                    destination_zmm,
                    source: source_zmm,
                };
                let instruction = match operation {
                    Unary::AbsByte => absolute(ZmmUnary::AbsByte),
                    Unary::AbsWord => absolute(ZmmUnary::AbsWord),
                    Unary::AbsDword => absolute(ZmmUnary::AbsDword),
                    Unary::LeftWord(count) => shift(ZmmShift::LeftWord, count),
                    Unary::RightWord(count) => shift(ZmmShift::RightWord, count),
                    Unary::RightArithmeticWord(count) => {
                        shift(ZmmShift::RightArithmeticWord, count)
                    }
                    Unary::LeftDword(count) => shift(ZmmShift::LeftDword, count),
                    Unary::RightDword(count) => shift(ZmmShift::RightDword, count),
                    Unary::RightArithmeticDword(count) => {
                        shift(ZmmShift::RightArithmeticDword, count)
                    }
                };
                pure_spec(vec![instruction], operands, 1)
            }
            Kind::PackedIntegerBinary512 { operation } => {
                use selected_instructions::instructions::IntegerBinary512 as Binary;
                check_alt(physical, alternative, Family::PackedIntegerBinary512)?;
                let [left_zmm, right_zmm, destination_zmm] = resolve_zmms::<3>(physical, operands)?;
                macro_rules! map_zmm_binary {
                (
                    bin: [$($bin:ident),+ $(,)?],
                    cmp: [$($cmp:ident => ($zcmp:ident, $lane:ident)),+ $(,)?]
                ) => {
                    match operation {
                        $(
                            Binary::$bin => vec![Insn::BinaryZmm {
                                operation: ZmmBinary::$bin,
                                left_zmm,
                                right_zmm,
                                destination_zmm,
                            }],
                        )+
                        $(
                            Binary::$cmp => vec![
                                Insn::CompareZmmToMask {
                                    operation: ZmmCompare::$zcmp,
                                    destination_k: 1,
                                    left_zmm,
                                    right_zmm,
                                },
                                Insn::MaskToZmm {
                                    lane: ZmmLane::$lane,
                                    destination_zmm,
                                    source_k: 1,
                                },
                            ],
                        )+
                    }
                };
            }
                let instructions = map_zmm_binary! {
                    bin: [
                        AddByte, SubByte, AddWord, SubWord, AddDword, SubDword,
                        AddUnsignedWordSaturating, SubUnsignedWordSaturating,
                        MinUnsignedWord, MaxUnsignedWord, AddQword, SubQword,
                        AddSignedByteSaturating, SubSignedByteSaturating,
                        MinSignedByte, MaxSignedByte,
                        AddUnsignedByteSaturating, SubUnsignedByteSaturating,
                        AddSignedWordSaturating, SubSignedWordSaturating,
                        MinUnsignedByte, MaxUnsignedByte, AverageUnsignedByte,
                        MinSignedWord, MaxSignedWord, MinSignedDword, MaxSignedDword,
                        MulLowWord, MulLowDword, MulHighRoundScaleWord,
                        MulAddWords, MulAddBytesSaturating,
                        PackUnsignedBytes, PackSignedWords,
                        And, AndNot, Or, Xor,
                    ],
                    cmp: [
                        CmpEqByte => (EqualByte, Byte),
                        CmpGtSignedByte => (GreaterSignedByte, Byte),
                        CmpEqWord => (EqualWord, Word),
                        CmpGtSignedWord => (GreaterSignedWord, Word),
                        CmpEqDword => (EqualDword, Dword),
                        CmpGtSignedDword => (GreaterSignedDword, Dword),
                        CmpEqQword => (EqualQword, Qword),
                        CmpGtSignedQword => (GreaterSignedQword, Qword),
                    ]
                };
                pure_spec(instructions, operands, 2)
            }
            Kind::PackedAddF32x16 | Kind::PackedMulF32x16 => {
                let [left_zmm, right_zmm, destination_zmm] = resolve_zmms::<3>(physical, operands)?;
                let instruction = if kind == Kind::PackedAddF32x16 {
                    check_alt(physical, alternative, Family::PackedAddF32x16)?;
                    Insn::VaddpsZmm {
                        destination_zmm,
                        left_zmm,
                        right_zmm,
                    }
                } else {
                    check_alt(physical, alternative, Family::PackedMulF32x16)?;
                    Insn::VmulpsZmm {
                        destination_zmm,
                        left_zmm,
                        right_zmm,
                    }
                };
                pure_spec(vec![instruction], operands, 2)
            }
            Kind::Vpternlogd128 { imm8 }
            | Kind::Vpternlogd256 { imm8 }
            | Kind::Vpternlogd512 { imm8 } => {
                let &[left, right, accumulator, destination] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let (family, length_code, bank) = if matches!(kind, Kind::Vpternlogd128 { .. }) {
                    (Family::Vpternlogd128, 0, target_x86_64::X86VectorBank::Xmm)
                } else if matches!(kind, Kind::Vpternlogd256 { .. }) {
                    (Family::Vpternlogd256, 1, target_x86_64::X86VectorBank::Ymm)
                } else {
                    (Family::Vpternlogd512, 2, target_x86_64::X86VectorBank::Zmm)
                };
                check_alt(physical, alternative, family)?;
                if length_code != 0 && destination != accumulator {
                    return Err(Error::EncodedFormMismatch);
                }
                let resolve = |view| {
                    bank.encoding(physical, view)
                        .ok_or(Error::EncodedFormMismatch)
                };
                let mut sources = [resolve(accumulator)?, resolve(left)?, resolve(right)?];
                let output = resolve(destination)?;
                let mut instructions = Vec::new();
                let mut table = imm8;
                if let Some(index) = sources.iter().position(|&source| source == output) {
                    sources.swap(0, index);
                    if index != 0 {
                        table = 0;
                        for row in 0..8 {
                            let mut bits = [row >> 2, (row >> 1) & 1, row & 1];
                            bits.swap(0, index);
                            let original = bits[0] * 4 + bits[1] * 2 + bits[2];
                            table |= ((imm8 >> original) & 1) << row;
                        }
                    }
                } else {
                    instructions.push(xmm2!(CopyPacked, output, sources[0]));
                }
                instructions.push(Insn::Vpternlogd {
                    length_code,
                    destination: output,
                    left: sources[1],
                    right: sources[2],
                    imm8: table,
                });
                pure_spec(instructions, operands, 3)
            }
            Kind::PackedFmaF32x16 | Kind::PackedUsdotAddU8I8x64ToI32x16 => {
                let &[_, _, accumulator, destination] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                if accumulator != destination {
                    return Err(Error::EncodedFormMismatch);
                }
                let [left_zmm, right_zmm, accumulator_zmm, _] =
                    resolve_zmms::<4>(physical, operands)?;
                let instruction = if kind == Kind::PackedFmaF32x16 {
                    check_alt(physical, alternative, Family::PackedFmaF32x16)?;
                    Insn::Vfmadd231psZmm {
                        accumulator_zmm,
                        left_zmm,
                        right_zmm,
                    }
                } else {
                    check_alt(physical, alternative, Family::PackedUsdotAddU8I8x64ToI32x16)?;
                    Insn::VpdpbusdZmm {
                        accumulator_zmm,
                        unsigned_bytes_zmm: left_zmm,
                        signed_bytes_zmm: right_zmm,
                    }
                };
                pure_spec(vec![instruction], operands, 3)
            }
            Kind::PackedLoad256 { byte_offset } | Kind::PackedStore256 { byte_offset } => {
                let is_load = matches!(kind, Kind::PackedLoad256 { .. });
                check_alt(
                    physical,
                    alternative,
                    if is_load {
                        Family::PackedLoad256
                    } else {
                        Family::PackedStore256
                    },
                )?;
                let &[pointer_operand, vector_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let disp = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
                let base = resolve_gpr(physical, pointer_operand)?;
                let vector_ymm = resolve_ymm(physical, vector_operand)?;
                let instruction = if is_load {
                    Insn::VmovupsYmmLoad {
                        destination_ymm: vector_ymm,
                        base,
                        disp,
                    }
                } else {
                    Insn::VmovupsYmmStore {
                        base,
                        disp,
                        source_ymm: vector_ymm,
                    }
                };
                vector_mem_spec(vec![instruction], operands, is_load, 32)
            }
            Kind::PackedMaterializeZero512 => {
                check_alt(physical, alternative, Family::PackedMaterializeZero512)?;
                let [destination_zmm] = resolve_zmms::<1>(physical, operands)?;
                let instruction = Insn::BinaryZmm {
                    operation: ZmmBinary::Xor,
                    left_zmm: destination_zmm,
                    right_zmm: destination_zmm,
                    destination_zmm,
                };
                pure_spec(vec![instruction], operands, 0)
            }
            Kind::PackedMaterializeZero256 => {
                check_alt(physical, alternative, Family::PackedMaterializeZero256)?;
                let [destination] = resolve_ymms::<1>(physical, operands)?;
                pure_spec(
                    vec![ymm3!(VpxorYmm, destination, destination, destination)],
                    operands,
                    0,
                )
            }
            Kind::PackedBroadcastGpr256 { lane_bytes } => {
                check_alt(physical, alternative, Family::PackedBroadcastGpr256)?;
                let &[source_operand, destination_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let source = resolve_gpr(physical, source_operand)?;
                let destination = resolve_ymm(physical, destination_operand)?;
                let broadcast = match lane_bytes {
                    1 => Insn::VpbroadcastbYmmXmm {
                        destination_ymm: destination,
                        source_xmm: destination,
                    },
                    2 => Insn::VpbroadcastwYmmXmm {
                        destination_ymm: destination,
                        source_xmm: destination,
                    },
                    4 => Insn::VpbroadcastdYmmXmm {
                        destination_ymm: destination,
                        source_xmm: destination,
                    },
                    8 => Insn::VpbroadcastqYmmXmm {
                        destination_ymm: destination,
                        source_xmm: destination,
                    },
                    _ => return Err(Error::EncodedFormMismatch),
                };
                pure_spec(
                    vec![
                        Insn::VmovqFromGpr {
                            destination_xmm: destination,
                            source_gpr: source,
                        },
                        broadcast,
                    ],
                    operands,
                    1,
                )
            }
            Kind::PackedBroadcastLoad64To256 { byte_offset }
            | Kind::PackedBroadcastLoad128To256 { byte_offset } => {
                let is_qword = matches!(kind, Kind::PackedBroadcastLoad64To256 { .. });
                let (family, byte_count) = if is_qword {
                    (Family::PackedBroadcastLoad64To256, 8)
                } else {
                    (Family::PackedBroadcastLoad128To256, 16)
                };
                check_alt(physical, alternative, family)?;
                let &[pointer_operand, destination_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let disp = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
                let base = resolve_gpr(physical, pointer_operand)?;
                let destination_ymm = resolve_ymm(physical, destination_operand)?;
                let instruction = if is_qword {
                    Insn::VpbroadcastqYmmLoad {
                        destination_ymm,
                        base,
                        disp,
                    }
                } else {
                    Insn::Vbroadcasti128Load {
                        destination_ymm,
                        base,
                        disp,
                    }
                };
                vector_mem_spec(vec![instruction], operands, true, byte_count)
            }
            Kind::PackedExtractLow128Of256Reg | Kind::PackedExtractHigh128Of256Reg => {
                let is_low = matches!(kind, Kind::PackedExtractLow128Of256Reg);
                check_alt(
                    physical,
                    alternative,
                    if is_low {
                        Family::PackedExtractLow128Of256Reg
                    } else {
                        Family::PackedExtractHigh128Of256Reg
                    },
                )?;
                let &[source_operand, destination_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let source_ymm = resolve_ymm(physical, source_operand)?;
                let destination_xmm = resolve_xmm(physical, destination_operand)?;
                let instructions = if is_low {
                    // The low lane already is the `xmm` view of the source register.
                    if destination_xmm == source_ymm {
                        Vec::new()
                    } else {
                        vec![xmm2!(VmovapsReg, destination_xmm, source_ymm)]
                    }
                } else {
                    vec![Insn::Vextractf128Hi {
                        destination_xmm,
                        source_ymm,
                    }]
                };
                pure_spec(instructions, operands, 1)
            }
            Kind::PackedBlendHalvesI256Reg => {
                check_alt(physical, alternative, Family::PackedBlendHalvesI256Reg)?;
                let [left_ymm, right_ymm, destination_ymm] = resolve_ymms::<3>(physical, operands)?;
                // Dwords 0..3 (the low lane) come from `left`, dwords 4..7 from `right`.
                pure_spec(
                    vec![ymm3!(
                        VpblenddYmm,
                        destination_ymm,
                        left_ymm,
                        right_ymm,
                        imm = 0xf0
                    )],
                    operands,
                    2,
                )
            }
            Kind::PackedInsertHigh128Of256Reg => {
                check_alt(physical, alternative, Family::PackedInsertHigh128Of256Reg)?;
                let &[low_operand, high_operand, destination_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let instruction = Insn::Vinserti128Hi {
                    destination_ymm: resolve_ymm(physical, destination_operand)?,
                    low_ymm: resolve_xmm(physical, low_operand)?,
                    high_xmm: resolve_xmm(physical, high_operand)?,
                };
                pure_spec(vec![instruction], operands, 2)
            }
            Kind::PackedWidenLowInLanesU8x32Reg | Kind::PackedWidenHighInLanesU8x32Reg => {
                let is_low = matches!(kind, Kind::PackedWidenLowInLanesU8x32Reg);
                check_alt(
                    physical,
                    alternative,
                    if is_low {
                        Family::PackedWidenLowInLanesU8x32Reg
                    } else {
                        Family::PackedWidenHighInLanesU8x32Reg
                    },
                )?;
                let [source_ymm, destination_ymm] = resolve_ymms::<2>(physical, operands)?;
                // Interleaving each byte with itself and shifting every word right by
                // eight zero-extends the selected half of each lane without a zero
                // register, so the source and destination may share a register.
                let unpack = if is_low {
                    ymm3!(VpunpcklbwYmm, destination_ymm, source_ymm, source_ymm)
                } else {
                    ymm3!(VpunpckhbwYmm, destination_ymm, source_ymm, source_ymm)
                };
                pure_spec(
                    vec![
                        unpack,
                        ymm2!(VpsrlwImmYmm, destination_ymm, destination_ymm, count = 8),
                    ],
                    operands,
                    1,
                )
            }
            Kind::PackedCopy256Reg => {
                check_alt(physical, alternative, Family::PackedCopy256Reg)?;
                let [source_ymm, destination_ymm] = resolve_ymms::<2>(physical, operands)?;
                let instructions = if destination_ymm == source_ymm {
                    Vec::new()
                } else {
                    vec![ymm2!(VmovapsYmmReg, destination_ymm, source_ymm)]
                };
                pure_spec(instructions, operands, 1)
            }
            Kind::PackedSplatF32x8Reg => {
                check_alt(physical, alternative, Family::PackedSplatF32x8Reg)?;
                let &[source_operand, destination_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                pure_spec(
                    vec![Insn::VbroadcastssYmm {
                        destination_ymm: resolve_ymm(physical, destination_operand)?,
                        source_xmm: resolve_xmm(physical, source_operand)?,
                    }],
                    operands,
                    1,
                )
            }
            Kind::PackedAbsDiffI16x16Reg | Kind::PackedMulHighRoundScaleI16x16Reg => {
                let is_abs_diff = matches!(kind, Kind::PackedAbsDiffI16x16Reg);
                check_alt(
                    physical,
                    alternative,
                    if is_abs_diff {
                        Family::PackedAbsDiffI16x16Reg
                    } else {
                        Family::PackedMulHighRoundScaleI16x16Reg
                    },
                )?;
                let [left_ymm, right_ymm, destination_ymm] = resolve_ymms::<3>(physical, operands)?;
                let [scratch] = pick_xmm_scratches::<1>(4, &[left_ymm, right_ymm, destination_ymm]);
                let instructions = if is_abs_diff {
                    // Compute max(l, r) - min(l, r) wrapping mod 2^16, which equals
                    // |l - r| mod 2^16 for every signed i16 pair. Compute max into
                    // `scratch` first so `destination_ymm` may alias either input.
                    vec![
                        ymm3!(VpmaxswYmm, scratch, left_ymm, right_ymm),
                        ymm3!(VpminswYmm, destination_ymm, left_ymm, right_ymm),
                        ymm3!(VpsubwYmm, destination_ymm, scratch, destination_ymm),
                    ]
                } else {
                    vec![
                        ymm3!(VpmulhrswYmm, destination_ymm, left_ymm, right_ymm),
                        ymm3!(VpcmpeqwYmm, scratch, scratch, scratch),
                        ymm2!(VpsllwImmYmm, scratch, scratch, count = 15),
                        ymm3!(VpcmpeqwYmm, scratch, destination_ymm, scratch),
                        ymm3!(VpxorYmm, destination_ymm, destination_ymm, scratch),
                    ]
                };
                pure_spec(instructions, operands, 2).with_clobbers(Clobbers::Ymm0To3)
            }
            Kind::PackedPackI32x8ToI16x16Reg | Kind::PackedNarrowI16x16ToU8x32Reg => {
                let narrow = matches!(kind, Kind::PackedNarrowI16x16ToU8x32Reg);
                check_alt(
                    physical,
                    alternative,
                    if narrow {
                        Family::PackedNarrowI16x16ToU8x32Reg
                    } else {
                        Family::PackedPackI32x8ToI16x16Reg
                    },
                )?;
                let [left_ymm, right_ymm, destination_ymm] = resolve_ymms::<3>(physical, operands)?;
                let pack = if narrow {
                    ymm3!(VpackuswbYmm, destination_ymm, left_ymm, right_ymm)
                } else {
                    ymm3!(VpackssdwYmm, destination_ymm, left_ymm, right_ymm)
                };
                // AVX2 vpackssdw/vpackuswb pack within each 128-bit lane:
                // [lo_a, lo_b, hi_a, hi_b]. vpermq with 0xD8 (3,1,2,0) restores
                // linear order [lo_a, hi_a, lo_b, hi_b] in place.
                let perm = ymm2!(VpermqYmm, destination_ymm, destination_ymm, imm = 0xd8);
                pure_spec(vec![pack, perm], operands, 2)
            }
            Kind::PackedMovemaskU8x32Reg => {
                check_alt(physical, alternative, Family::PackedMovemaskU8x32Reg)?;
                let &[source_operand, destination_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                pure_spec(
                    vec![Insn::VpmovmskbYmm {
                        destination_gpr: resolve_gpr(physical, destination_operand)?,
                        source_ymm: resolve_ymm(physical, source_operand)?,
                    }],
                    operands,
                    1,
                )
            }
            Kind::PackedAvxVnniDotAddU8I8x32Reg { encoding } => {
                check_alt(physical, alternative, Family::PackedAvxVnniDotAddU8I8x32Reg)?;
                let &[_, _, accumulator, destination] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                if accumulator != destination {
                    return Err(Error::EncodedFormMismatch);
                }
                let [unsigned_ymm, signed_ymm, accumulator_ymm, _] =
                    resolve_ymms::<4>(physical, operands)?;
                pure_spec(
                    vec![byte_dot_instruction(
                        encoding,
                        accumulator_ymm,
                        unsigned_ymm,
                        signed_ymm,
                    )],
                    operands,
                    3,
                )
            }
            Kind::PackedSdotAddI8x32ToI32x8Reg { .. } | Kind::PackedUsdotAddU8I8x32ToI32x8Reg => {
                let signed = matches!(kind, Kind::PackedSdotAddI8x32ToI32x8Reg { .. });
                check_alt(
                    physical,
                    alternative,
                    if signed {
                        Family::PackedSdotAddI8x32ToI32x8Reg
                    } else {
                        Family::PackedUsdotAddU8I8x32ToI32x8Reg
                    },
                )?;
                let [
                    left,
                    right,
                    accumulator,
                    destination,
                    first_scratch,
                    second_scratch,
                ] = resolve_ymms::<6>(physical, operands)?;
                let instructions = if let Kind::PackedSdotAddI8x32ToI32x8Reg {
                    vnni_encoding: Some(encoding),
                } = kind
                {
                    signed_avx_vnni_dot(
                        encoding,
                        left,
                        right,
                        accumulator,
                        destination,
                        first_scratch,
                        second_scratch,
                    )
                } else {
                    // Each adjacent pair fits i16, even 2 * 128 * -128. The high-bit
                    // contribution is negative only when the left input is signed.
                    let combine = if signed {
                        ymm3!(VpsubdYmm, first_scratch, first_scratch, second_scratch)
                    } else {
                        ymm3!(VpadddYmm, first_scratch, first_scratch, second_scratch)
                    };
                    vec![
                        ymm3!(VpcmpeqwYmm, destination, destination, destination),
                        ymm2!(VpsrlwImmYmm, first_scratch, destination, count = 9),
                        ymm3!(VpackuswbYmm, first_scratch, first_scratch, first_scratch),
                        ymm3!(VpandYmm, first_scratch, left, first_scratch),
                        ymm3!(VpxorYmm, second_scratch, left, first_scratch),
                        ymm3!(VpmaddubswYmm, first_scratch, first_scratch, right),
                        ymm3!(VpmaddubswYmm, second_scratch, second_scratch, right),
                        ymm2!(VpsrlwImmYmm, destination, destination, count = 15),
                        ymm3!(VpmaddwdYmm, first_scratch, first_scratch, destination),
                        ymm3!(VpmaddwdYmm, second_scratch, second_scratch, destination),
                        combine,
                        ymm3!(VpadddYmm, destination, accumulator, first_scratch),
                    ]
                };
                pure_spec(instructions, operands, 3)
            }
            Kind::PackedConvertF16x8ToF32x8Reg | Kind::PackedConvertF32x8ToF16x8Reg => {
                let &[source_operand, destination_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let instruction = if kind == Kind::PackedConvertF16x8ToF32x8Reg {
                    check_alt(physical, alternative, Family::PackedConvertF16x8ToF32x8Reg)?;
                    Insn::Vcvtph2psYmm {
                        destination_ymm: resolve_ymm(physical, destination_operand)?,
                        source_xmm: resolve_xmm(physical, source_operand)?,
                    }
                } else {
                    check_alt(physical, alternative, Family::PackedConvertF32x8ToF16x8Reg)?;
                    Insn::Vcvtps2phYmm {
                        destination_xmm: resolve_xmm(physical, destination_operand)?,
                        source_ymm: resolve_ymm(physical, source_operand)?,
                    }
                };
                pure_spec(vec![instruction], operands, 1)
            }
            Kind::PackedFmaF32x8Reg => {
                check_alt(physical, alternative, Family::PackedFmaF32x8Reg)?;
                let [accumulator, first, second, destination] =
                    resolve_ymms::<4>(physical, operands)?;
                // Select the FMA operand permutation (`231` vs `132`) that writes
                // directly into an aliased input so we only emit a move when `d` is
                // distinct from all three sources.
                let instructions = if destination == accumulator {
                    vec![Insn::Vfmadd231psYmm {
                        destination_ymm: destination,
                        a_ymm: first,
                        b_ymm: second,
                    }]
                } else if destination == first {
                    vec![Insn::Vfmadd132psYmm {
                        destination_ymm: destination,
                        c_ymm: accumulator,
                        b_ymm: second,
                    }]
                } else if destination == second {
                    vec![Insn::Vfmadd132psYmm {
                        destination_ymm: destination,
                        c_ymm: accumulator,
                        b_ymm: first,
                    }]
                } else {
                    vec![
                        ymm2!(VmovapsYmmReg, destination, accumulator),
                        Insn::Vfmadd231psYmm {
                            destination_ymm: destination,
                            a_ymm: first,
                            b_ymm: second,
                        },
                    ]
                };
                pure_spec(instructions, operands, 3)
            }
            Kind::PackedConvertI32x8ToF32x8Reg => {
                check_alt(physical, alternative, Family::PackedConvertI32x8ToF32x8Reg)?;
                let [source_ymm, destination_ymm] = resolve_ymms::<2>(physical, operands)?;
                pure_spec(
                    vec![ymm2!(Vcvtdq2psYmm, destination_ymm, source_ymm)],
                    operands,
                    1,
                )
            }
            Kind::PackedConvertF32x8ToI32x8SaturatingReg => {
                check_alt(
                    physical,
                    alternative,
                    Family::PackedConvertF32x8ToI32x8SaturatingReg,
                )?;
                let [source, destination] = resolve_ymms::<2>(physical, operands)?;
                let mut instructions = Vec::with_capacity(if source != 0 { 7 } else { 6 });
                if source != 0 {
                    instructions.push(ymm2!(VmovapsYmmReg, 0, source));
                }
                instructions.extend([
                    ymm2!(Vcvttps2dqYmm, 1, 0),
                    ymm3!(VcmppsYmm, 2, 0, 0, predicate = 0),
                    ymm3!(VpandYmm, 1, 1, 2),
                    // After NaNs are cleared, a negative result from a nonnegative input
                    // can only be the INT_MIN sentinel for positive overflow. Invert those
                    // lanes to INT_MAX, leaving negative overflow and exact INT_MIN alone.
                    ymm3!(VpandnYmm, 2, 0, 1),
                    ymm2!(VpsradImmYmm, 2, 2, count = 31),
                    ymm3!(VpxorYmm, destination, 1, 2),
                ]);
                pure_spec(instructions, operands, 1).with_clobbers(Clobbers::Ymm0To3)
            }
            Kind::PackedMinF32x8Reg | Kind::PackedMaxF32x8Reg => {
                let is_max = matches!(kind, Kind::PackedMaxF32x8Reg);
                check_alt(
                    physical,
                    alternative,
                    if is_max {
                        Family::PackedMaxF32x8Reg
                    } else {
                        Family::PackedMinF32x8Reg
                    },
                )?;
                let [left, right, destination] = resolve_ymms::<3>(physical, operands)?;
                let mut instructions = Vec::with_capacity(3 + MINMAX_LEN);
                let mut push_mov = |destination_ymm, source_ymm| {
                    instructions.push(ymm2!(VmovapsYmmReg, destination_ymm, source_ymm));
                };
                if left == 1 && right == 0 {
                    push_mov(2, 0);
                    push_mov(0, 1);
                    push_mov(1, 2);
                } else if right == 0 {
                    push_mov(1, 0);
                    if left != 0 {
                        push_mov(0, left);
                    }
                } else {
                    if left != 0 {
                        push_mov(0, left);
                    }
                    if right != 1 {
                        push_mov(1, right);
                    }
                }
                instructions.extend(float_minmax_num_insns(
                    is_max,
                    FloatLanes::F32x8,
                    destination,
                ));
                pure_spec(instructions, operands, 2).with_clobbers(Clobbers::Ymm0To3)
            }
            Kind::PackedHsumF32x8ToF32Reg => {
                check_alt(physical, alternative, Family::PackedHsumF32x8ToF32Reg)?;
                let &[source_operand, destination_operand] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let source = resolve_ymm(physical, source_operand)?;
                let destination = resolve_xmm(physical, destination_operand)?;
                let high_half = if destination != source {
                    destination
                } else {
                    u8::from(source == 0)
                };
                let instructions = vec![
                    Insn::Vextractf128Hi {
                        destination_xmm: high_half,
                        source_ymm: source,
                    },
                    xmm3!(Vaddps, destination, source, high_half),
                    xmm3!(Vhaddps, destination, destination, destination),
                    xmm3!(Vhaddps, destination, destination, destination),
                ];
                pure_spec(instructions, operands, 1).with_regs(XMM01)
            }
            _ => break 'handled None,
        })
    };
    Ok(spec)
}

fn finish_binary_ymm_reg(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    family: Family,
    reject_immediate: bool,
    make_instruction: impl FnOnce(u8, u8, u8) -> Insn,
) -> Result<PackedSpec, Error> {
    check_alt(physical, alternative, family)?;
    if operands.len() != 3 {
        return Err(Error::OperandCountMismatch);
    }
    if reject_immediate {
        return Err(Error::EncodedFormMismatch);
    }
    let [left_ymm, right_ymm, destination_ymm] = resolve_ymms::<3>(physical, operands)?;
    Ok(pure_spec(
        vec![make_instruction(left_ymm, right_ymm, destination_ymm)],
        operands,
        2,
    ))
}

fn try_binary_ymm_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    macro_rules! binary_ymm_ops {
        (plain: { $($plain_kind:ident => $plain_insn:ident),+ $(,)? }) => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            match kind {
                $(
                    Kind::$plain_kind => Some(finish_binary_ymm_reg(
                        physical,
                        alternative,
                        operands,
                        Family::$plain_kind,
                        false,
                        |left_ymm, right_ymm, destination_ymm| Insn::$plain_insn {
                            destination_ymm,
                            left_ymm,
                            right_ymm,
                        },
                    )),
                )+
                Kind::PackedAlignRightBytesU8x32Reg { count } => Some(finish_binary_ymm_reg(
                    physical,
                    alternative,
                    operands,
                    Family::PackedAlignRightBytesU8x32Reg,
                    count >= 16,
                    |left_ymm, right_ymm, destination_ymm| Insn::VpalignrYmm {
                        destination_ymm,
                        left_ymm,
                        right_ymm,
                        count,
                    },
                )),
                Kind::PackedPermute2x128I16x16Reg { imm } => Some(finish_binary_ymm_reg(
                    physical,
                    alternative,
                    operands,
                    Family::PackedPermute2x128I16x16Reg,
                    false,
                    |left_ymm, right_ymm, destination_ymm| Insn::Vperm2i128Ymm {
                        destination_ymm,
                        left_ymm,
                        right_ymm,
                        imm,
                    },
                )),
                Kind::PackedPermuteVarI32x8Reg => Some(finish_binary_ymm_reg(
                    physical,
                    alternative,
                    operands,
                    Family::PackedPermuteVarI32x8Reg,
                    false,
                    |left_ymm, right_ymm, destination_ymm| Insn::VpermdYmm {
                        destination_ymm,
                        indices_ymm: right_ymm,
                        values_ymm: left_ymm,
                    },
                )),
                Kind::PackedCmpF32x8Reg { predicate } => Some(finish_binary_ymm_reg(
                    physical,
                    alternative,
                    operands,
                    Family::PackedCmpF32x8Reg,
                    false,
                    |left_ymm, right_ymm, destination_ymm| Insn::VcmppsYmm {
                        destination_ymm,
                        left_ymm,
                        right_ymm,
                        predicate,
                    },
                )),
                _ => None,
            }
        };
    }

    binary_ymm_ops! {
        plain: {
            PackedAddF32x8Reg => VaddpsYmm,
            PackedSubF32x8Reg => VsubpsYmm,
            PackedMulF32x8Reg => VmulpsYmm,
            PackedAddI16x16Reg => VpaddwYmm,
            PackedSubI16x16Reg => VpsubwYmm,
            PackedMulI16x16Reg => VpmullwYmm,
            PackedMulHighI16x16Reg => VpmulhwYmm,
            PackedMulAddBytesU8I8SatToI16x16Reg => VpmaddubswYmm,
            PackedMaddI16x16ToI32x8Reg => VpmaddwdYmm,
            PackedAddI32x8Reg => VpadddYmm,
            PackedSubI32x8Reg => VpsubdYmm,
            PackedMulI32x8Reg => VpmulldYmm,
            PackedMinI32x8Reg => VpminsdYmm,
            PackedMaxI32x8Reg => VpmaxsdYmm,
            PackedMinI16x16Reg => VpminswYmm,
            PackedMaxI16x16Reg => VpmaxswYmm,
            PackedMinU16x16Reg => VpminuwYmm,
            PackedMaxU16x16Reg => VpmaxuwYmm,
            PackedMinU32x8Reg => VpminudYmm,
            PackedMaxU32x8Reg => VpmaxudYmm,
            PackedSadU8x32Reg => VpsadbwYmm,
            PackedCmpGtI16x16Reg => VpcmpgtwYmm,
            PackedAndNotU8x32Reg => VpandnYmm,
            PackedAddU8x32Reg => VpaddbYmm,
            PackedSubU8x32Reg => VpsubbYmm,
            PackedSaturatingAddU8x32Reg => VpaddusbYmm,
            PackedSaturatingSubU8x32Reg => VpsubusbYmm,
            PackedSaturatingAddI16x16Reg => VpaddswYmm,
            PackedSaturatingSubI16x16Reg => VpsubswYmm,
            PackedMulHighRoundScaleI16x16RawReg => VpmulhrswYmm,
            PackedXorU8x32Reg => VpxorYmm,
            PackedAndU8x32Reg => VpandYmm,
            PackedOrU8x32Reg => VporYmm,
            PackedSaturatingAddI8x32Reg => VpaddsbYmm,
            PackedSaturatingAddU16x16Reg => VpadduswYmm,
            PackedSaturatingSubU16x16Reg => VpsubuswYmm,
            PackedCmpEqI16x16Reg => VpcmpeqwYmm,
            PackedAddI64x4Reg => VpaddqYmm,
            PackedSubI64x4Reg => VpsubqYmm,
            PackedCmpEqI64x4Reg => VpcmpeqqYmm,
            PackedCmpGtI64x4Reg => VpcmpgtqYmm,
            PackedSaturatingSubI8x32Reg => VpsubsbYmm,
            PackedMinI8x32Reg => VpminsbYmm,
            PackedMaxI8x32Reg => VpmaxsbYmm,
            PackedCmpGtI8x32Reg => VpcmpgtbYmm,
            PackedMinU8x32Reg => VpminubYmm,
            PackedShuffleBytesU8x32Reg => VpshufbYmm,
            PackedMaxU8x32Reg => VpmaxubYmm,
            PackedEqualU8x32Reg => VpcmpeqbYmm,
            PackedUnpackLowWordsI16x16Reg => VpunpcklwdYmm,
            PackedUnpackHighWordsI16x16Reg => VpunpckhwdYmm,
            PackedUnpackLowBytesU8x32Reg => VpunpcklbwYmm,
            PackedUnpackHighBytesU8x32Reg => VpunpckhbwYmm,
            PackedPackInLanesI32x8ToI16x16Reg => VpackssdwYmm,
            PackedUnpackLowDoublewordsI16x16Reg => VpunpckldqYmm,
            PackedUnpackHighDoublewordsI16x16Reg => VpunpckhdqYmm,
            PackedUnpackLowQuadwordsI16x16Reg => VpunpcklqdqYmm,
            PackedUnpackHighQuadwordsI16x16Reg => VpunpckhqdqYmm,
            PackedNarrowPairInLanesI16x16ToU8x32Reg => VpackuswbYmm,
        }
    }
}

fn finish_unary_ymm_reg(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    family: Family,
    source_is_xmm: bool,
    check_alt_first: bool,
    make_instruction: impl FnOnce(u8, u8) -> Insn,
) -> Result<PackedSpec, Error> {
    if check_alt_first {
        check_alt(physical, alternative, family)?;
    }
    let &[source_operand, destination_operand] = operands else {
        return Err(Error::OperandCountMismatch);
    };
    let source = if source_is_xmm {
        resolve_xmm(physical, source_operand)?
    } else {
        resolve_ymm(physical, source_operand)?
    };
    let destination = resolve_ymm(physical, destination_operand)?;
    if !check_alt_first {
        check_alt(physical, alternative, family)?;
    }
    Ok(pure_spec(
        vec![make_instruction(destination, source)],
        operands,
        1,
    ))
}

fn try_unary_ymm_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    macro_rules! unary_ymm_ops {
        (
            abs: { $($abs_kind:ident => $abs_insn:ident),+ $(,)? },
            shift: { $($shift_kind:ident => $shift_insn:ident),+ $(,)? },
            widen: { $($widen_kind:ident => $widen_insn:ident),+ $(,)? }
        ) => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            match kind {
                $(
                    Kind::$abs_kind => Some(finish_unary_ymm_reg(
                        physical,
                        alternative,
                        operands,
                        Family::$abs_kind,
                        false,
                        false,
                        |destination_ymm, source_ymm| Insn::$abs_insn { destination_ymm, source_ymm },
                    )),
                )+
                $(
                    Kind::$shift_kind { count } => Some(finish_unary_ymm_reg(
                        physical,
                        alternative,
                        operands,
                        Family::$shift_kind,
                        false,
                        true,
                        |destination_ymm, source_ymm| Insn::$shift_insn {
                            destination_ymm,
                            source_ymm,
                            count,
                        },
                    )),
                )+
                $(
                    Kind::$widen_kind => Some(finish_unary_ymm_reg(
                        physical,
                        alternative,
                        operands,
                        Family::$widen_kind,
                        true,
                        true,
                        |destination_ymm, source_xmm| Insn::$widen_insn { destination_ymm, source_xmm },
                    )),
                )+
                _ => None,
            }
        };
    }

    unary_ymm_ops! {
        abs: {
            PackedAbsI8x32Reg => VpabsbYmm,
            PackedAbsI16x16Reg => VpabswYmm,
            PackedAbsI32x8Reg => VpabsdYmm,
        },
        shift: {
            PackedSraI16x16Reg => VpsrawImmYmm,
            PackedSllI16x16Reg => VpsllwImmYmm,
            PackedSrlI16x16Reg => VpsrlwImmYmm,
            PackedSraI32x8Reg => VpsradImmYmm,
            PackedSllI32x8Reg => VpslldImmYmm,
            PackedSrlI32x8Reg => VpsrldImmYmm,
        },
        widen: {
            PackedWidenU8x16ToI16x16Reg => VpmovzxbwYmm,
            PackedWidenI16x8ToI32x8Reg => VpmovsxwdYmm,
            PackedWidenU8x8ToI32x8Reg => VpmovzxbdYmm,
        }
    }
}

fn signed_avx_vnni_dot(
    encoding: selected_instructions::instructions::VnniEncoding,
    left: u8,
    right: u8,
    accumulator: u8,
    destination: u8,
    magnitude: u8,
    negative: u8,
) -> Vec<Insn> {
    // Sign-adjusting the right operand would wrap when it is -128. Instead
    // form |left| as unsigned bytes (including 128), and subtract twice the
    // products contributed by negative left lanes. All dword math wraps.
    vec![
        Insn::VpsignbYmm {
            destination_ymm: magnitude,
            magnitude_ymm: left,
            sign_ymm: left,
        },
        ymm3!(VpxorYmm, destination, destination, destination),
        ymm3!(VpcmpgtbYmm, negative, destination, left),
        ymm3!(VpandYmm, negative, negative, magnitude),
        byte_dot_instruction(encoding, destination, negative, right),
        ymm3!(VpadddYmm, destination, destination, destination),
        ymm3!(VpsubdYmm, destination, accumulator, destination),
        byte_dot_instruction(encoding, destination, magnitude, right),
    ]
}

fn byte_dot_instruction(
    encoding: selected_instructions::instructions::VnniEncoding,
    accumulator_ymm: u8,
    unsigned_bytes_ymm: u8,
    signed_bytes_ymm: u8,
) -> Insn {
    use selected_instructions::instructions::VnniEncoding;
    match encoding {
        VnniEncoding::Vex => Insn::VpdpbusdYmm {
            accumulator_ymm,
            unsigned_bytes_ymm,
            signed_bytes_ymm,
        },
        VnniEncoding::Evex => Insn::EvexVpdpbusdYmm {
            accumulator_ymm,
            unsigned_bytes_ymm,
            signed_bytes_ymm,
        },
    }
}
