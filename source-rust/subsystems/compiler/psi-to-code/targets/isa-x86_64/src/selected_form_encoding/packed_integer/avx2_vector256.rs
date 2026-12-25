// Encodes and validates 256-bit AVX2 (`ymm`), 512-bit AVX-512 (`zmm`), and
// `vzeroupper` packed SIMD selected forms.

use super::{
    Error, Family, FloatLanes, Insn, Kind, MINMAX_LEN, MachineAlternativeKey,
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedStackEffect, MemEff,
    RegisterViewId, Trap, ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormFootprint, check_alt, float_minmax_num_insns, resolve_gpr, resolve_xmm,
};
use register_model::RegisterUnitId;

fn integer_lane(lane_bytes: u8) -> Result<crate::x86_64_encoding::packed_integer::ZmmLane, Error> {
    use crate::x86_64_encoding::packed_integer::ZmmLane;
    match lane_bytes {
        1 => Ok(ZmmLane::Byte),
        2 => Ok(ZmmLane::Word),
        4 => Ok(ZmmLane::Dword),
        8 => Ok(ZmmLane::Qword),
        _ => Err(Error::EncodedFormMismatch),
    }
}

fn resolve_zmm(
    physical: &ValidatedPhysicalRegisterModel,
    register: RegisterViewId,
) -> Result<u8, Error> {
    target_x86_64::X86VectorBank::Zmm
        .encoding(physical, register)
        .ok_or(Error::EncodedFormMismatch)
}

pub(super) fn resolve_ymm(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    target_x86_64::X86VectorBank::Ymm
        .encoding(physical, view_id)
        .ok_or(Error::EncodedFormMismatch)
}

// Only registers 0..15 lose bits 128..511. High EVEX registers survive.
pub(super) fn ymm_high_units(
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<Vec<RegisterUnitId>, Error> {
    if physical.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    Ok(target_x86_64::register_model::ymm_high_units())
}

fn ymm0_to_3_units(
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<Vec<RegisterUnitId>, Error> {
    if physical.identity() == crate::canonical_x86_64_physical_register_model_identity() {
        static CANONICAL_YMM0_TO_3_UNITS: std::sync::OnceLock<Vec<RegisterUnitId>> =
            std::sync::OnceLock::new();
        let units = CANONICAL_YMM0_TO_3_UNITS.get_or_init(|| {
            let mut out = Vec::with_capacity(8);
            for name in ["ymm0", "ymm1", "ymm2", "ymm3"] {
                let view = physical
                    .model()
                    .view_named(name)
                    .expect("canonical x86-64 ymm view");
                out.extend(view.units.iter().copied());
            }
            register_model::sorted_units(out)
        });
        return Ok(units.clone());
    }
    let mut clobbers = Vec::with_capacity(8);
    for name in ["ymm0", "ymm1", "ymm2", "ymm3"] {
        let view = physical
            .model()
            .view_named(name)
            .ok_or(Error::NonCanonicalPhysicalModel)?;
        clobbers.extend(view.units.iter().copied());
    }
    Ok(register_model::sorted_units(clobbers))
}

fn xmm0_to_1_units(
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<Vec<RegisterUnitId>, Error> {
    super::resolve_clobber_units(
        physical,
        &[
            calling_conventions::MachineRegister::X86Xmm(0),
            calling_conventions::MachineRegister::X86Xmm(1),
        ],
    )
}

pub(super) fn handles(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::VZeroUpper
            | Kind::PackedLoad512 { .. }
            | Kind::PackedLoadInteger512 { .. }
            | Kind::PackedStore512 { .. }
            | Kind::PackedStoreInteger512 { .. }
            | Kind::PackedCopy512Reg
            | Kind::PackedIntegerBinary512 { .. }
            | Kind::PackedIntegerUnary512 { .. }
            | Kind::PackedInsertHigh256Of512Reg
            | Kind::PackedExtract256Of512Reg { .. }
            | Kind::PackedWidenU8x32ToI16x32Reg
            | Kind::PackedBroadcastGpr512 { .. }
            | Kind::PackedAddF32x16
            | Kind::PackedMulF32x16
            | Kind::Vpternlogd128 { .. }
            | Kind::Vpternlogd256 { .. }
            | Kind::Vpternlogd512 { .. }
            | Kind::PackedFmaF32x16
            | Kind::PackedUsdotAddU8I8x64ToI32x16
            | Kind::PackedLoad256 { .. }
            | Kind::PackedStore256 { .. }
            | Kind::PackedMaterializeZero256
            | Kind::PackedMaterializeZero512
            | Kind::PackedBroadcastGpr256 { .. }
            | Kind::PackedCopy256Reg
            | Kind::PackedSplatF32x8Reg
            | Kind::PackedAddF32x8Reg
            | Kind::PackedSubF32x8Reg
            | Kind::PackedMulF32x8Reg
            | Kind::PackedFmaF32x8Reg
            | Kind::PackedSdotAddI8x32ToI32x8Reg { .. }
            | Kind::PackedUsdotAddU8I8x32ToI32x8Reg
            | Kind::PackedAvxVnniDotAddU8I8x32Reg { .. }
            | Kind::PackedConvertF16x8ToF32x8Reg
            | Kind::PackedConvertF32x8ToF16x8Reg
            | Kind::PackedHsumF32x8ToF32Reg
            | Kind::PackedMinF32x8Reg
            | Kind::PackedMaxF32x8Reg
            | Kind::PackedConvertF32x8ToI32x8SaturatingReg
            | Kind::PackedConvertI32x8ToF32x8Reg
            | Kind::PackedAddI16x16Reg
            | Kind::PackedSubI16x16Reg
            | Kind::PackedMulI16x16Reg
            | Kind::PackedMulHighI16x16Reg
            | Kind::PackedMulHighRoundScaleI16x16Reg
            | Kind::PackedMulHighRoundScaleI16x16RawReg
            | Kind::PackedMulAddBytesU8I8SatToI16x16Reg
            | Kind::PackedAlignRightBytesU8x32Reg { .. }
            | Kind::PackedPermute2x128I16x16Reg { .. }
            | Kind::PackedMaddI16x16ToI32x8Reg
            | Kind::PackedAddI32x8Reg
            | Kind::PackedSubI32x8Reg
            | Kind::PackedMulI32x8Reg
            | Kind::PackedPackI32x8ToI16x16Reg
            | Kind::PackedNarrowI16x16ToU8x32Reg
            | Kind::PackedSraI16x16Reg { .. }
            | Kind::PackedSraI32x8Reg { .. }
            | Kind::PackedSllI32x8Reg { .. }
            | Kind::PackedMinI32x8Reg
            | Kind::PackedMaxI32x8Reg
            | Kind::PackedSrlI32x8Reg { .. }
            | Kind::PackedPermuteVarI32x8Reg
            | Kind::PackedMinI16x16Reg
            | Kind::PackedMaxI16x16Reg
            | Kind::PackedMinU16x16Reg
            | Kind::PackedMaxU16x16Reg
            | Kind::PackedMinU32x8Reg
            | Kind::PackedMaxU32x8Reg
            | Kind::PackedSadU8x32Reg
            | Kind::PackedAbsI8x32Reg
            | Kind::PackedAbsI16x16Reg
            | Kind::PackedAbsI32x8Reg
            | Kind::PackedSllI16x16Reg { .. }
            | Kind::PackedSrlI16x16Reg { .. }
            | Kind::PackedMovemaskU8x32Reg
            | Kind::PackedCmpGtI16x16Reg
            | Kind::PackedCmpF32x8Reg { .. }
            | Kind::PackedAndNotU8x32Reg
            | Kind::PackedAbsDiffI16x16Reg
            | Kind::PackedWidenU8x16ToI16x16Reg
            | Kind::PackedWidenI16x8ToI32x8Reg
            | Kind::PackedWidenU8x8ToI32x8Reg
            | Kind::PackedUnpackLowBytesU8x32Reg
            | Kind::PackedUnpackHighBytesU8x32Reg
            | Kind::PackedAddU8x32Reg
            | Kind::PackedSubU8x32Reg
            | Kind::PackedSaturatingAddU8x32Reg
            | Kind::PackedSaturatingSubU8x32Reg
            | Kind::PackedSaturatingAddI16x16Reg
            | Kind::PackedSaturatingSubI16x16Reg
            | Kind::PackedXorU8x32Reg
            | Kind::PackedAndU8x32Reg
            | Kind::PackedOrU8x32Reg
            | Kind::PackedSaturatingAddI8x32Reg
            | Kind::PackedSaturatingAddU16x16Reg
            | Kind::PackedSaturatingSubU16x16Reg
            | Kind::PackedCmpEqI16x16Reg
            | Kind::PackedAddI64x4Reg
            | Kind::PackedSubI64x4Reg
            | Kind::PackedCmpEqI64x4Reg
            | Kind::PackedCmpGtI64x4Reg
            | Kind::PackedSaturatingSubI8x32Reg
            | Kind::PackedMinI8x32Reg
            | Kind::PackedMaxI8x32Reg
            | Kind::PackedCmpGtI8x32Reg
            | Kind::PackedMinU8x32Reg
            | Kind::PackedShuffleBytesU8x32Reg
            | Kind::PackedMaxU8x32Reg
            | Kind::PackedEqualU8x32Reg
            | Kind::PackedUnpackLowWordsI16x16Reg
            | Kind::PackedUnpackHighWordsI16x16Reg
            | Kind::PackedPackInLanesI32x8ToI16x16Reg
            | Kind::PackedUnpackLowDoublewordsI16x16Reg
            | Kind::PackedUnpackHighDoublewordsI16x16Reg
            | Kind::PackedUnpackLowQuadwordsI16x16Reg
            | Kind::PackedUnpackHighQuadwordsI16x16Reg
            | Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | Kind::PackedBroadcastLoad64To256 { .. }
            | Kind::PackedBroadcastLoad128To256 { .. }
            | Kind::PackedExtractLow128Of256Reg
            | Kind::PackedExtractHigh128Of256Reg
            | Kind::PackedBlendHalvesI256Reg
            | Kind::PackedInsertHigh128Of256Reg
            | Kind::PackedWidenLowInLanesU8x32Reg
            | Kind::PackedWidenHighInLanesU8x32Reg
    )
}

struct Vector256Spec {
    instructions: Vec<Insn>,     // Ordered AVX/AVX2/AVX-512 instructions to emit.
    reads: Vec<RegisterViewId>,  // Explicit operand views read.
    writes: Vec<RegisterViewId>, // Explicit operand views written.
    ext_reads: Vec<u16>,         // Operand-list indices corresponding to `reads`.
    ext_writes: Vec<u16>,        // Operand-list indices corresponding to `writes`.
    clobbers: Vec<RegisterUnitId>, // Pre-resolved physical register units clobbered implicitly.
    memory: MemEff,              // Memory access effect (`NoneV1` for register-only forms).
    trap: Trap, // Architectural fault behavior (`NeverV1` for register-only forms).
}

fn pure(
    instructions: Vec<Insn>,
    reads: Vec<RegisterViewId>,
    writes: Vec<RegisterViewId>,
    ext_reads: Vec<u16>,
    ext_writes: Vec<u16>,
) -> Vector256Spec {
    Vector256Spec {
        instructions,
        reads,
        writes,
        ext_reads,
        ext_writes,
        clobbers: Vec::new(),
        memory: MemEff::NoneV1,
        trap: Trap::NeverV1,
    }
}

fn spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Vector256Spec, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::VZeroUpper => {
            check_alt(physical, alternative, Family::VZeroUpper)?;
            if !operands.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            Ok(Vector256Spec {
                instructions: vec![Insn::Vzeroupper],
                reads: Vec::new(),
                writes: Vec::new(),
                ext_reads: Vec::new(),
                ext_writes: Vec::new(),
                clobbers: ymm_high_units(physical)?,
                memory: MemEff::NoneV1,
                trap: Trap::NeverV1,
            })
        }
        Kind::PackedLoad512 { .. } | Kind::PackedLoadInteger512 { .. } => {
            check_alt(physical, alternative, Family::PackedLoad512)?;
            let &[pointer, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let displacement = if let Kind::PackedLoad512 { byte_offset } = kind {
                i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?
            } else {
                0
            };
            let base = resolve_gpr(physical, pointer)?;
            let destination_zmm = resolve_zmm(physical, destination)?;
            Ok(Vector256Spec {
                instructions: vec![Insn::LoadIntegerZmm {
                    lane: if let Kind::PackedLoadInteger512 { lane_bytes } = kind {
                        integer_lane(lane_bytes)?
                    } else {
                        crate::x86_64_encoding::packed_integer::ZmmLane::Qword
                    },
                    destination_zmm,
                    base,
                    displacement,
                }],
                reads: vec![pointer],
                writes: vec![destination],
                ext_reads: vec![0],
                ext_writes: vec![1],
                clobbers: Vec::new(),
                memory: MemEff::PackedVectorLoadBytesV1 {
                    pointer_operand: 0,
                    byte_count: 64,
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedStore512 { .. } | Kind::PackedStoreInteger512 { .. } => {
            check_alt(physical, alternative, Family::PackedStore512)?;
            let &[pointer, source] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let displacement = if let Kind::PackedStore512 { byte_offset } = kind {
                i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?
            } else {
                0
            };
            let base = resolve_gpr(physical, pointer)?;
            let source_zmm = resolve_zmm(physical, source)?;
            Ok(Vector256Spec {
                instructions: vec![Insn::StoreIntegerZmm {
                    lane: if let Kind::PackedStoreInteger512 { lane_bytes } = kind {
                        integer_lane(lane_bytes)?
                    } else {
                        crate::x86_64_encoding::packed_integer::ZmmLane::Qword
                    },
                    source_zmm,
                    base,
                    displacement,
                }],
                reads: vec![pointer, source],
                writes: Vec::new(),
                ext_reads: vec![0, 1],
                ext_writes: Vec::new(),
                clobbers: Vec::new(),
                memory: MemEff::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count: 64,
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedCopy512Reg => {
            check_alt(physical, alternative, Family::PackedCopy512Reg)?;
            let &[source, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_zmm = resolve_zmm(physical, source)?;
            let destination_zmm = resolve_zmm(physical, destination)?;
            let instructions = if source == destination {
                Vec::new()
            } else {
                vec![Insn::VmovupsZmm {
                    source_zmm,
                    destination_zmm,
                }]
            };
            Ok(pure(
                instructions,
                vec![source],
                vec![destination],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedBroadcastGpr512 { lane_bytes } => {
            check_alt(physical, alternative, Family::PackedBroadcastGpr512)?;
            let &[source, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let lane = integer_lane(lane_bytes)?;
            let instruction = Insn::BroadcastGprZmm {
                lane,
                source_gpr: resolve_gpr(physical, source)?,
                destination_zmm: resolve_zmm(physical, destination)?,
            };
            Ok(pure(
                vec![instruction],
                vec![source],
                vec![destination],
                vec![0],
                vec![1],
            ))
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
            Ok(pure(
                vec![instruction],
                vec![low, high],
                vec![destination],
                vec![0, 1],
                vec![2],
            ))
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
                instructions.push(Insn::VpermqYmm {
                    destination_ymm,
                    source_ymm: destination_ymm,
                    imm: 0xd8,
                });
            }
            Ok(pure(
                instructions,
                vec![source],
                vec![destination],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedWidenU8x32ToI16x32Reg => {
            check_alt(physical, alternative, Family::PackedWidenU8x32ToI16x32Reg)?;
            let &[source, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let instruction = Insn::UnaryZmm {
                operation: crate::x86_64_encoding::packed_integer::ZmmUnary::WidenUnsignedBytes,
                destination_zmm: resolve_zmm(physical, destination)?,
                source: resolve_ymm(physical, source)?,
            };
            Ok(pure(
                vec![instruction],
                vec![source],
                vec![destination],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedIntegerUnary512 { operation } => {
            use crate::x86_64_encoding::packed_integer::{ZmmShift, ZmmUnary};
            use selected_instructions::instructions::IntegerUnary512 as Unary;
            check_alt(physical, alternative, Family::PackedIntegerUnary512)?;
            let &[source, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_zmm = resolve_zmm(physical, source)?;
            let destination_zmm = resolve_zmm(physical, destination)?;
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
                Unary::RightArithmeticWord(count) => shift(ZmmShift::RightArithmeticWord, count),
                Unary::LeftDword(count) => shift(ZmmShift::LeftDword, count),
                Unary::RightDword(count) => shift(ZmmShift::RightDword, count),
                Unary::RightArithmeticDword(count) => shift(ZmmShift::RightArithmeticDword, count),
            };
            Ok(pure(
                vec![instruction],
                vec![source],
                vec![destination],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedIntegerBinary512 { operation } => {
            use crate::x86_64_encoding::packed_integer::{ZmmBinary, ZmmCompare, ZmmLane};
            use selected_instructions::instructions::IntegerBinary512 as Binary;
            check_alt(physical, alternative, Family::PackedIntegerBinary512)?;
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left_zmm = resolve_zmm(physical, left)?;
            let right_zmm = resolve_zmm(physical, right)?;
            let destination_zmm = resolve_zmm(physical, destination)?;
            let binary = |operation| {
                vec![Insn::BinaryZmm {
                    operation,
                    left_zmm,
                    right_zmm,
                    destination_zmm,
                }]
            };
            let compare = |operation, lane| {
                vec![
                    Insn::CompareZmmToMask {
                        operation,
                        destination_k: 1,
                        left_zmm,
                        right_zmm,
                    },
                    Insn::MaskToZmm {
                        lane,
                        destination_zmm,
                        source_k: 1,
                    },
                ]
            };
            let instructions = match operation {
                Binary::AddByte => binary(ZmmBinary::AddByte),
                Binary::SubByte => binary(ZmmBinary::SubByte),
                Binary::AddWord => binary(ZmmBinary::AddWord),
                Binary::SubWord => binary(ZmmBinary::SubWord),
                Binary::AddDword => binary(ZmmBinary::AddDword),
                Binary::SubDword => binary(ZmmBinary::SubDword),
                Binary::AddUnsignedWordSaturating => binary(ZmmBinary::AddUnsignedWordSaturating),
                Binary::SubUnsignedWordSaturating => binary(ZmmBinary::SubUnsignedWordSaturating),
                Binary::MinUnsignedWord => binary(ZmmBinary::MinUnsignedWord),
                Binary::MaxUnsignedWord => binary(ZmmBinary::MaxUnsignedWord),
                Binary::AddQword => binary(ZmmBinary::AddQword),
                Binary::SubQword => binary(ZmmBinary::SubQword),
                Binary::AddSignedByteSaturating => binary(ZmmBinary::AddSignedByteSaturating),
                Binary::SubSignedByteSaturating => binary(ZmmBinary::SubSignedByteSaturating),
                Binary::MinSignedByte => binary(ZmmBinary::MinSignedByte),
                Binary::MaxSignedByte => binary(ZmmBinary::MaxSignedByte),
                Binary::AddUnsignedByteSaturating => binary(ZmmBinary::AddUnsignedByteSaturating),
                Binary::SubUnsignedByteSaturating => binary(ZmmBinary::SubUnsignedByteSaturating),
                Binary::AddSignedWordSaturating => binary(ZmmBinary::AddSignedWordSaturating),
                Binary::SubSignedWordSaturating => binary(ZmmBinary::SubSignedWordSaturating),
                Binary::MinUnsignedByte => binary(ZmmBinary::MinUnsignedByte),
                Binary::MaxUnsignedByte => binary(ZmmBinary::MaxUnsignedByte),
                Binary::AverageUnsignedByte => binary(ZmmBinary::AverageUnsignedByte),
                Binary::MinSignedWord => binary(ZmmBinary::MinSignedWord),
                Binary::MaxSignedWord => binary(ZmmBinary::MaxSignedWord),
                Binary::MinSignedDword => binary(ZmmBinary::MinSignedDword),
                Binary::MaxSignedDword => binary(ZmmBinary::MaxSignedDword),
                Binary::MulLowWord => binary(ZmmBinary::MulLowWord),
                Binary::MulLowDword => binary(ZmmBinary::MulLowDword),
                Binary::MulHighRoundScaleWord => binary(ZmmBinary::MulHighRoundScaleWord),
                Binary::MulAddWords => binary(ZmmBinary::MulAddWords),
                Binary::MulAddBytesSaturating => binary(ZmmBinary::MulAddBytesSaturating),
                Binary::PackUnsignedBytes => binary(ZmmBinary::PackUnsignedBytes),
                Binary::PackSignedWords => binary(ZmmBinary::PackSignedWords),
                Binary::And => binary(ZmmBinary::And),
                Binary::AndNot => binary(ZmmBinary::AndNot),
                Binary::Or => binary(ZmmBinary::Or),
                Binary::Xor => binary(ZmmBinary::Xor),
                Binary::CmpEqByte => compare(ZmmCompare::EqualByte, ZmmLane::Byte),
                Binary::CmpGtSignedByte => compare(ZmmCompare::GreaterSignedByte, ZmmLane::Byte),
                Binary::CmpEqWord => compare(ZmmCompare::EqualWord, ZmmLane::Word),
                Binary::CmpGtSignedWord => compare(ZmmCompare::GreaterSignedWord, ZmmLane::Word),
                Binary::CmpEqDword => compare(ZmmCompare::EqualDword, ZmmLane::Dword),
                Binary::CmpGtSignedDword => compare(ZmmCompare::GreaterSignedDword, ZmmLane::Dword),
                Binary::CmpEqQword => compare(ZmmCompare::EqualQword, ZmmLane::Qword),
                Binary::CmpGtSignedQword => compare(ZmmCompare::GreaterSignedQword, ZmmLane::Qword),
            };
            Ok(pure(
                instructions,
                vec![left, right],
                vec![destination],
                vec![0, 1],
                vec![2],
            ))
        }
        Kind::PackedAddF32x16 | Kind::PackedMulF32x16 => {
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left_zmm = resolve_zmm(physical, left)?;
            let right_zmm = resolve_zmm(physical, right)?;
            let destination_zmm = resolve_zmm(physical, destination)?;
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
            Ok(pure(
                vec![instruction],
                vec![left, right],
                vec![destination],
                vec![0, 1],
                vec![2],
            ))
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
                instructions.push(Insn::CopyPacked {
                    destination_xmm: output,
                    source_xmm: sources[0],
                });
            }
            instructions.push(Insn::Vpternlogd {
                length_code,
                destination: output,
                left: sources[1],
                right: sources[2],
                imm8: table,
            });
            Ok(pure(
                instructions,
                vec![left, right, accumulator],
                vec![destination],
                vec![0, 1, 2],
                vec![3],
            ))
        }
        Kind::PackedFmaF32x16 | Kind::PackedUsdotAddU8I8x64ToI32x16 => {
            let &[left, right, accumulator, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            if accumulator != destination {
                return Err(Error::EncodedFormMismatch);
            }
            let left_zmm = resolve_zmm(physical, left)?;
            let right_zmm = resolve_zmm(physical, right)?;
            let accumulator_zmm = resolve_zmm(physical, accumulator)?;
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
            Ok(pure(
                vec![instruction],
                vec![left, right, accumulator],
                vec![destination],
                vec![0, 1, 2],
                vec![3],
            ))
        }
        Kind::PackedLoad256 { byte_offset } => {
            check_alt(physical, alternative, Family::PackedLoad256)?;
            let &[ptr_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let disp = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
            let base = resolve_gpr(physical, ptr_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            Ok(Vector256Spec {
                instructions: vec![Insn::VmovupsYmmLoad {
                    destination_ymm,
                    base,
                    disp,
                }],
                reads: vec![ptr_id],
                writes: vec![dst_id],
                ext_reads: vec![0],
                ext_writes: vec![1],
                clobbers: Vec::new(),
                memory: MemEff::PackedVectorLoadBytesV1 {
                    pointer_operand: 0,
                    byte_count: 32,
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedStore256 { byte_offset } => {
            check_alt(physical, alternative, Family::PackedStore256)?;
            let &[ptr_id, src_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let disp = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
            let base = resolve_gpr(physical, ptr_id)?;
            let source_ymm = resolve_ymm(physical, src_id)?;
            Ok(Vector256Spec {
                instructions: vec![Insn::VmovupsYmmStore {
                    base,
                    disp,
                    source_ymm,
                }],
                reads: vec![ptr_id, src_id],
                writes: Vec::new(),
                ext_reads: vec![0, 1],
                ext_writes: Vec::new(),
                clobbers: Vec::new(),
                memory: MemEff::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count: 32,
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedMaterializeZero512 => {
            use crate::x86_64_encoding::packed_integer::ZmmBinary;
            check_alt(physical, alternative, Family::PackedMaterializeZero512)?;
            let &[destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let destination_zmm = resolve_zmm(physical, destination)?;
            let instruction = Insn::BinaryZmm {
                operation: ZmmBinary::Xor,
                left_zmm: destination_zmm,
                right_zmm: destination_zmm,
                destination_zmm,
            };
            Ok(pure(
                vec![instruction],
                vec![],
                vec![destination],
                vec![],
                vec![0],
            ))
        }
        Kind::PackedMaterializeZero256 => {
            check_alt(physical, alternative, Family::PackedMaterializeZero256)?;
            let &[dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let destination = resolve_ymm(physical, dst_id)?;
            Ok(Vector256Spec {
                instructions: vec![Insn::VpxorYmm {
                    destination_ymm: destination,
                    left_ymm: destination,
                    right_ymm: destination,
                }],
                reads: Vec::new(),
                writes: vec![dst_id],
                ext_reads: Vec::new(),
                ext_writes: vec![0],
                clobbers: Vec::new(),
                memory: MemEff::NoneV1,
                trap: Trap::NeverV1,
            })
        }
        Kind::PackedBroadcastGpr256 { lane_bytes } => {
            check_alt(physical, alternative, Family::PackedBroadcastGpr256)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_gpr(physical, src_id)?;
            let destination = resolve_ymm(physical, dst_id)?;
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
            Ok(Vector256Spec {
                instructions: vec![
                    Insn::VmovqFromGpr {
                        destination_xmm: destination,
                        source_gpr: source,
                    },
                    broadcast,
                ],
                reads: vec![src_id],
                writes: vec![dst_id],
                ext_reads: vec![0],
                ext_writes: vec![1],
                clobbers: Vec::new(),
                memory: MemEff::NoneV1,
                trap: Trap::NeverV1,
            })
        }
        Kind::PackedBroadcastLoad64To256 { byte_offset }
        | Kind::PackedBroadcastLoad128To256 { byte_offset } => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, byte_count) = match kind {
                Kind::PackedBroadcastLoad64To256 { .. } => (Family::PackedBroadcastLoad64To256, 8),
                _ => (Family::PackedBroadcastLoad128To256, 16),
            };
            check_alt(physical, alternative, family)?;
            let &[ptr_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let disp = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
            let base = resolve_gpr(physical, ptr_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            let instruction = if byte_count == 8 {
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
            Ok(Vector256Spec {
                instructions: vec![instruction],
                reads: vec![ptr_id],
                writes: vec![dst_id],
                ext_reads: vec![0],
                ext_writes: vec![1],
                clobbers: Vec::new(),
                memory: MemEff::PackedVectorLoadBytesV1 {
                    pointer_operand: 0,
                    byte_count,
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedExtractLow128Of256Reg | Kind::PackedExtractHigh128Of256Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedExtractLow128Of256Reg => Family::PackedExtractLow128Of256Reg,
                _ => Family::PackedExtractHigh128Of256Reg,
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_ymm = resolve_ymm(physical, src_id)?;
            let destination_xmm = resolve_xmm(physical, dst_id)?;
            let insns = match kind {
                // The low lane already is the `xmm` view of the source register.
                Kind::PackedExtractLow128Of256Reg if destination_xmm == source_ymm => Vec::new(),
                Kind::PackedExtractLow128Of256Reg => vec![Insn::VmovapsReg {
                    destination_xmm,
                    source_xmm: source_ymm,
                }],
                // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
                #[allow(clippy::wildcard_enum_match_arm)]
                _ => vec![Insn::Vextractf128Hi {
                    destination_xmm,
                    source_ymm,
                }],
            };
            Ok(pure(insns, vec![src_id], vec![dst_id], vec![0], vec![1]))
        }
        Kind::PackedBlendHalvesI256Reg => {
            check_alt(physical, alternative, Family::PackedBlendHalvesI256Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left_ymm = resolve_ymm(physical, lhs_id)?;
            let right_ymm = resolve_ymm(physical, rhs_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            // Dwords 0..3 (the low lane) come from `left`, dwords 4..7 from `right`.
            Ok(pure(
                vec![Insn::VpblenddYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                    imm: 0xf0,
                }],
                vec![lhs_id, rhs_id],
                vec![dst_id],
                vec![0, 1],
                vec![2],
            ))
        }
        Kind::PackedInsertHigh128Of256Reg => {
            check_alt(physical, alternative, Family::PackedInsertHigh128Of256Reg)?;
            let &[lo_id, hi_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let low_ymm = resolve_xmm(physical, lo_id)?;
            let high_xmm = resolve_xmm(physical, hi_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            Ok(pure(
                vec![Insn::Vinserti128Hi {
                    destination_ymm,
                    low_ymm,
                    high_xmm,
                }],
                vec![lo_id, hi_id],
                vec![dst_id],
                vec![0, 1],
                vec![2],
            ))
        }
        Kind::PackedWidenLowInLanesU8x32Reg | Kind::PackedWidenHighInLanesU8x32Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedWidenLowInLanesU8x32Reg => Family::PackedWidenLowInLanesU8x32Reg,
                _ => Family::PackedWidenHighInLanesU8x32Reg,
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_ymm = resolve_ymm(physical, src_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            // Interleaving each byte with itself and shifting every word right by
            // eight zero-extends the selected half of each lane without a zero
            // register, so the source and destination may share a register.
            let unpack = match kind {
                Kind::PackedWidenLowInLanesU8x32Reg => Insn::VpunpcklbwYmm {
                    destination_ymm,
                    left_ymm: source_ymm,
                    right_ymm: source_ymm,
                },
                // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
                #[allow(clippy::wildcard_enum_match_arm)]
                _ => Insn::VpunpckhbwYmm {
                    destination_ymm,
                    left_ymm: source_ymm,
                    right_ymm: source_ymm,
                },
            };
            Ok(pure(
                vec![
                    unpack,
                    Insn::VpsrlwImmYmm {
                        destination_ymm,
                        source_ymm: destination_ymm,
                        count: 8,
                    },
                ],
                vec![src_id],
                vec![dst_id],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedCopy256Reg => {
            check_alt(physical, alternative, Family::PackedCopy256Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_ymm = resolve_ymm(physical, src_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            let insns = if destination_ymm == source_ymm {
                Vec::new()
            } else {
                vec![Insn::VmovapsYmmReg {
                    destination_ymm,
                    source_ymm,
                }]
            };
            Ok(pure(insns, vec![src_id], vec![dst_id], vec![0], vec![1]))
        }
        Kind::PackedSplatF32x8Reg => {
            check_alt(physical, alternative, Family::PackedSplatF32x8Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_xmm = resolve_xmm(physical, src_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            Ok(pure(
                vec![Insn::VbroadcastssYmm {
                    destination_ymm,
                    source_xmm,
                }],
                vec![src_id],
                vec![dst_id],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedAddF32x8Reg
        | Kind::PackedSubF32x8Reg
        | Kind::PackedMulF32x8Reg
        | Kind::PackedAddI16x16Reg
        | Kind::PackedSubI16x16Reg
        | Kind::PackedMulI16x16Reg
        | Kind::PackedMulHighI16x16Reg
        | Kind::PackedMulAddBytesU8I8SatToI16x16Reg
        | Kind::PackedAlignRightBytesU8x32Reg { .. }
        | Kind::PackedPermute2x128I16x16Reg { .. }
        | Kind::PackedMaddI16x16ToI32x8Reg
        | Kind::PackedAddI32x8Reg
        | Kind::PackedSubI32x8Reg
        | Kind::PackedMulI32x8Reg
        | Kind::PackedMinI32x8Reg
        | Kind::PackedMaxI32x8Reg
        | Kind::PackedPermuteVarI32x8Reg
        | Kind::PackedMinI16x16Reg
        | Kind::PackedMaxI16x16Reg
        | Kind::PackedMinU16x16Reg
        | Kind::PackedMaxU16x16Reg
        | Kind::PackedMinU32x8Reg
        | Kind::PackedMaxU32x8Reg
        | Kind::PackedSadU8x32Reg
        | Kind::PackedCmpGtI16x16Reg
        | Kind::PackedCmpF32x8Reg { .. }
        | Kind::PackedAndNotU8x32Reg
        | Kind::PackedAddU8x32Reg
        | Kind::PackedSubU8x32Reg
        | Kind::PackedSaturatingAddU8x32Reg
        | Kind::PackedSaturatingSubU8x32Reg
        | Kind::PackedSaturatingAddI16x16Reg
        | Kind::PackedSaturatingSubI16x16Reg
        | Kind::PackedMulHighRoundScaleI16x16RawReg
        | Kind::PackedXorU8x32Reg
        | Kind::PackedAndU8x32Reg
        | Kind::PackedOrU8x32Reg
        | Kind::PackedSaturatingAddI8x32Reg
        | Kind::PackedSaturatingAddU16x16Reg
        | Kind::PackedSaturatingSubU16x16Reg
        | Kind::PackedCmpEqI16x16Reg
        | Kind::PackedAddI64x4Reg
        | Kind::PackedSubI64x4Reg
        | Kind::PackedCmpEqI64x4Reg
        | Kind::PackedCmpGtI64x4Reg
        | Kind::PackedSaturatingSubI8x32Reg
        | Kind::PackedMinI8x32Reg
        | Kind::PackedMaxI8x32Reg
        | Kind::PackedCmpGtI8x32Reg
        | Kind::PackedMinU8x32Reg
        | Kind::PackedShuffleBytesU8x32Reg
        | Kind::PackedMaxU8x32Reg
        | Kind::PackedEqualU8x32Reg
        | Kind::PackedUnpackLowWordsI16x16Reg
        | Kind::PackedUnpackHighWordsI16x16Reg
        | Kind::PackedUnpackLowBytesU8x32Reg
        | Kind::PackedUnpackHighBytesU8x32Reg
        | Kind::PackedPackInLanesI32x8ToI16x16Reg
        | Kind::PackedUnpackLowDoublewordsI16x16Reg
        | Kind::PackedUnpackHighDoublewordsI16x16Reg
        | Kind::PackedUnpackLowQuadwordsI16x16Reg
        | Kind::PackedUnpackHighQuadwordsI16x16Reg
        | Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedAddF32x8Reg => Family::PackedAddF32x8Reg,
                Kind::PackedSubF32x8Reg => Family::PackedSubF32x8Reg,
                Kind::PackedMulF32x8Reg => Family::PackedMulF32x8Reg,
                Kind::PackedAddI16x16Reg => Family::PackedAddI16x16Reg,
                Kind::PackedSubI16x16Reg => Family::PackedSubI16x16Reg,
                Kind::PackedMulI16x16Reg => Family::PackedMulI16x16Reg,
                Kind::PackedMulHighI16x16Reg => Family::PackedMulHighI16x16Reg,
                Kind::PackedMulAddBytesU8I8SatToI16x16Reg => {
                    Family::PackedMulAddBytesU8I8SatToI16x16Reg
                }
                Kind::PackedAlignRightBytesU8x32Reg { .. } => Family::PackedAlignRightBytesU8x32Reg,
                Kind::PackedPermute2x128I16x16Reg { .. } => Family::PackedPermute2x128I16x16Reg,
                Kind::PackedMaddI16x16ToI32x8Reg => Family::PackedMaddI16x16ToI32x8Reg,
                Kind::PackedAddI32x8Reg => Family::PackedAddI32x8Reg,
                Kind::PackedSubI32x8Reg => Family::PackedSubI32x8Reg,
                Kind::PackedMulI32x8Reg => Family::PackedMulI32x8Reg,
                Kind::PackedMinI32x8Reg => Family::PackedMinI32x8Reg,
                Kind::PackedMaxI32x8Reg => Family::PackedMaxI32x8Reg,
                Kind::PackedPermuteVarI32x8Reg => Family::PackedPermuteVarI32x8Reg,
                Kind::PackedMinI16x16Reg => Family::PackedMinI16x16Reg,
                Kind::PackedMaxI16x16Reg => Family::PackedMaxI16x16Reg,
                Kind::PackedMinU16x16Reg => Family::PackedMinU16x16Reg,
                Kind::PackedMaxU16x16Reg => Family::PackedMaxU16x16Reg,
                Kind::PackedMinU32x8Reg => Family::PackedMinU32x8Reg,
                Kind::PackedMaxU32x8Reg => Family::PackedMaxU32x8Reg,
                Kind::PackedSadU8x32Reg => Family::PackedSadU8x32Reg,
                Kind::PackedCmpGtI16x16Reg => Family::PackedCmpGtI16x16Reg,
                Kind::PackedCmpF32x8Reg { .. } => Family::PackedCmpF32x8Reg,
                Kind::PackedAndNotU8x32Reg => Family::PackedAndNotU8x32Reg,
                Kind::PackedAddU8x32Reg => Family::PackedAddU8x32Reg,
                Kind::PackedSubU8x32Reg => Family::PackedSubU8x32Reg,
                Kind::PackedSaturatingAddU8x32Reg => Family::PackedSaturatingAddU8x32Reg,
                Kind::PackedSaturatingSubU8x32Reg => Family::PackedSaturatingSubU8x32Reg,
                Kind::PackedSaturatingAddI16x16Reg => Family::PackedSaturatingAddI16x16Reg,
                Kind::PackedSaturatingSubI16x16Reg => Family::PackedSaturatingSubI16x16Reg,
                Kind::PackedMulHighRoundScaleI16x16RawReg => {
                    Family::PackedMulHighRoundScaleI16x16RawReg
                }
                Kind::PackedXorU8x32Reg => Family::PackedXorU8x32Reg,
                Kind::PackedAndU8x32Reg => Family::PackedAndU8x32Reg,
                Kind::PackedOrU8x32Reg => Family::PackedOrU8x32Reg,
                Kind::PackedSaturatingAddI8x32Reg => Family::PackedSaturatingAddI8x32Reg,
                Kind::PackedSaturatingAddU16x16Reg => Family::PackedSaturatingAddU16x16Reg,
                Kind::PackedSaturatingSubU16x16Reg => Family::PackedSaturatingSubU16x16Reg,
                Kind::PackedCmpEqI16x16Reg => Family::PackedCmpEqI16x16Reg,
                Kind::PackedAddI64x4Reg => Family::PackedAddI64x4Reg,
                Kind::PackedSubI64x4Reg => Family::PackedSubI64x4Reg,
                Kind::PackedCmpEqI64x4Reg => Family::PackedCmpEqI64x4Reg,
                Kind::PackedCmpGtI64x4Reg => Family::PackedCmpGtI64x4Reg,
                Kind::PackedSaturatingSubI8x32Reg => Family::PackedSaturatingSubI8x32Reg,
                Kind::PackedMinI8x32Reg => Family::PackedMinI8x32Reg,
                Kind::PackedMaxI8x32Reg => Family::PackedMaxI8x32Reg,
                Kind::PackedCmpGtI8x32Reg => Family::PackedCmpGtI8x32Reg,
                Kind::PackedMinU8x32Reg => Family::PackedMinU8x32Reg,
                Kind::PackedShuffleBytesU8x32Reg => Family::PackedShuffleBytesU8x32Reg,
                Kind::PackedMaxU8x32Reg => Family::PackedMaxU8x32Reg,
                Kind::PackedEqualU8x32Reg => Family::PackedEqualU8x32Reg,
                Kind::PackedUnpackLowWordsI16x16Reg => Family::PackedUnpackLowWordsI16x16Reg,
                Kind::PackedUnpackHighWordsI16x16Reg => Family::PackedUnpackHighWordsI16x16Reg,
                Kind::PackedUnpackLowBytesU8x32Reg => Family::PackedUnpackLowBytesU8x32Reg,
                Kind::PackedUnpackHighBytesU8x32Reg => Family::PackedUnpackHighBytesU8x32Reg,
                Kind::PackedPackInLanesI32x8ToI16x16Reg => {
                    Family::PackedPackInLanesI32x8ToI16x16Reg
                }
                Kind::PackedUnpackLowDoublewordsI16x16Reg => {
                    Family::PackedUnpackLowDoublewordsI16x16Reg
                }
                Kind::PackedUnpackHighDoublewordsI16x16Reg => {
                    Family::PackedUnpackHighDoublewordsI16x16Reg
                }
                Kind::PackedUnpackLowQuadwordsI16x16Reg => {
                    Family::PackedUnpackLowQuadwordsI16x16Reg
                }
                Kind::PackedUnpackHighQuadwordsI16x16Reg => {
                    Family::PackedUnpackHighQuadwordsI16x16Reg
                }
                Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg => {
                    Family::PackedNarrowPairInLanesI16x16ToU8x32Reg
                }
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            if matches!(kind, Kind::PackedAlignRightBytesU8x32Reg { count } if count >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            let left_ymm = resolve_ymm(physical, lhs_id)?;
            let right_ymm = resolve_ymm(physical, rhs_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let insn = match kind {
                Kind::PackedAddF32x8Reg => Insn::VaddpsYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSubF32x8Reg => Insn::VsubpsYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMulF32x8Reg => Insn::VmulpsYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedAddI16x16Reg => Insn::VpaddwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSubI16x16Reg => Insn::VpsubwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMulI16x16Reg => Insn::VpmullwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMulHighI16x16Reg => Insn::VpmulhwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMulAddBytesU8I8SatToI16x16Reg => Insn::VpmaddubswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedAlignRightBytesU8x32Reg { count } => Insn::VpalignrYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                    count,
                },
                Kind::PackedPermute2x128I16x16Reg { imm } => Insn::Vperm2i128Ymm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                    imm,
                },
                Kind::PackedMaddI16x16ToI32x8Reg => Insn::VpmaddwdYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedAddI32x8Reg => Insn::VpadddYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSubI32x8Reg => Insn::VpsubdYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMulI32x8Reg => Insn::VpmulldYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMinI32x8Reg => Insn::VpminsdYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMaxI32x8Reg => Insn::VpmaxsdYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedPermuteVarI32x8Reg => Insn::VpermdYmm {
                    destination_ymm,
                    indices_ymm: right_ymm,
                    values_ymm: left_ymm,
                },
                Kind::PackedMinI16x16Reg => Insn::VpminswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMaxI16x16Reg => Insn::VpmaxswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMinU16x16Reg => Insn::VpminuwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMaxU16x16Reg => Insn::VpmaxuwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMinU32x8Reg => Insn::VpminudYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMaxU32x8Reg => Insn::VpmaxudYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSadU8x32Reg => Insn::VpsadbwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedCmpGtI16x16Reg => Insn::VpcmpgtwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedCmpF32x8Reg { predicate } => Insn::VcmppsYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                    predicate,
                },
                Kind::PackedAndNotU8x32Reg => Insn::VpandnYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedAddU8x32Reg => Insn::VpaddbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSubU8x32Reg => Insn::VpsubbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSaturatingAddU8x32Reg => Insn::VpaddusbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSaturatingSubU8x32Reg => Insn::VpsubusbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSaturatingAddI16x16Reg => Insn::VpaddswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSaturatingSubI16x16Reg => Insn::VpsubswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMulHighRoundScaleI16x16RawReg => Insn::VpmulhrswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedXorU8x32Reg => Insn::VpxorYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedAndU8x32Reg => Insn::VpandYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedOrU8x32Reg => Insn::VporYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSaturatingAddI8x32Reg => Insn::VpaddsbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSaturatingAddU16x16Reg => Insn::VpadduswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSaturatingSubU16x16Reg => Insn::VpsubuswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedCmpEqI16x16Reg => Insn::VpcmpeqwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedAddI64x4Reg => Insn::VpaddqYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSubI64x4Reg => Insn::VpsubqYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedCmpEqI64x4Reg => Insn::VpcmpeqqYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedCmpGtI64x4Reg => Insn::VpcmpgtqYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedSaturatingSubI8x32Reg => Insn::VpsubsbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMinI8x32Reg => Insn::VpminsbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMaxI8x32Reg => Insn::VpmaxsbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedCmpGtI8x32Reg => Insn::VpcmpgtbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMinU8x32Reg => Insn::VpminubYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedShuffleBytesU8x32Reg => Insn::VpshufbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedMaxU8x32Reg => Insn::VpmaxubYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedEqualU8x32Reg => Insn::VpcmpeqbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedUnpackLowWordsI16x16Reg => Insn::VpunpcklwdYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedUnpackHighWordsI16x16Reg => Insn::VpunpckhwdYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedUnpackLowBytesU8x32Reg => Insn::VpunpcklbwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedUnpackHighBytesU8x32Reg => Insn::VpunpckhbwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedPackInLanesI32x8ToI16x16Reg => Insn::VpackssdwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedUnpackLowDoublewordsI16x16Reg => Insn::VpunpckldqYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedUnpackHighDoublewordsI16x16Reg => Insn::VpunpckhdqYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedUnpackLowQuadwordsI16x16Reg => Insn::VpunpcklqdqYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedUnpackHighQuadwordsI16x16Reg => Insn::VpunpckhqdqYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg => Insn::VpackuswbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                _ => unreachable!(),
            };
            Ok(pure(
                vec![insn],
                vec![lhs_id, rhs_id],
                vec![dst_id],
                vec![0, 1],
                vec![2],
            ))
        }
        Kind::PackedAbsDiffI16x16Reg => {
            check_alt(physical, alternative, Family::PackedAbsDiffI16x16Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left_ymm = resolve_ymm(physical, lhs_id)?;
            let right_ymm = resolve_ymm(physical, rhs_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            let scratch = (0..4)
                .find(|&candidate| {
                    candidate != left_ymm && candidate != right_ymm && candidate != destination_ymm
                })
                .expect("four candidates minus at most three operands");
            // Compute max(l, r) - min(l, r) wrapping mod 2^16, which equals
            // |l - r| mod 2^16 for every signed i16 pair. Compute max into
            // `scratch` first so `destination_ymm` may alias either input.
            let insns = vec![
                Insn::VpmaxswYmm {
                    destination_ymm: scratch,
                    left_ymm,
                    right_ymm,
                },
                Insn::VpminswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Insn::VpsubwYmm {
                    destination_ymm,
                    left_ymm: scratch,
                    right_ymm: destination_ymm,
                },
            ];
            Ok(Vector256Spec {
                instructions: insns,
                reads: vec![lhs_id, rhs_id],
                writes: vec![dst_id],
                ext_reads: vec![0, 1],
                ext_writes: vec![2],
                clobbers: ymm0_to_3_units(physical)?,
                memory: MemEff::NoneV1,
                trap: Trap::NeverV1,
            })
        }
        Kind::PackedMulHighRoundScaleI16x16Reg => {
            check_alt(
                physical,
                alternative,
                Family::PackedMulHighRoundScaleI16x16Reg,
            )?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left_ymm = resolve_ymm(physical, lhs_id)?;
            let right_ymm = resolve_ymm(physical, rhs_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            let scratch = (0..4)
                .find(|&candidate| {
                    candidate != left_ymm && candidate != right_ymm && candidate != destination_ymm
                })
                .expect("four candidates minus at most three operands");
            let insns = vec![
                Insn::VpmulhrswYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Insn::VpcmpeqwYmm {
                    destination_ymm: scratch,
                    left_ymm: scratch,
                    right_ymm: scratch,
                },
                Insn::VpsllwImmYmm {
                    destination_ymm: scratch,
                    source_ymm: scratch,
                    count: 15,
                },
                Insn::VpcmpeqwYmm {
                    destination_ymm: scratch,
                    left_ymm: destination_ymm,
                    right_ymm: scratch,
                },
                Insn::VpxorYmm {
                    destination_ymm,
                    left_ymm: destination_ymm,
                    right_ymm: scratch,
                },
            ];
            Ok(Vector256Spec {
                instructions: insns,
                reads: vec![lhs_id, rhs_id],
                writes: vec![dst_id],
                ext_reads: vec![0, 1],
                ext_writes: vec![2],
                clobbers: ymm0_to_3_units(physical)?,
                memory: MemEff::NoneV1,
                trap: Trap::NeverV1,
            })
        }
        Kind::PackedPackI32x8ToI16x16Reg | Kind::PackedNarrowI16x16ToU8x32Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedPackI32x8ToI16x16Reg => Family::PackedPackI32x8ToI16x16Reg,
                Kind::PackedNarrowI16x16ToU8x32Reg => Family::PackedNarrowI16x16ToU8x32Reg,
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            if matches!(kind, Kind::PackedAlignRightBytesU8x32Reg { count } if count >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            let left_ymm = resolve_ymm(physical, lhs_id)?;
            let right_ymm = resolve_ymm(physical, rhs_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let pack = match kind {
                Kind::PackedPackI32x8ToI16x16Reg => Insn::VpackssdwYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                Kind::PackedNarrowI16x16ToU8x32Reg => Insn::VpackuswbYmm {
                    destination_ymm,
                    left_ymm,
                    right_ymm,
                },
                _ => unreachable!(),
            };
            // AVX2 vpackssdw/vpackuswb pack within each 128-bit lane:
            // [lo_a, lo_b, hi_a, hi_b]. vpermq with 0xD8 (3,1,2,0) restores
            // linear order [lo_a, hi_a, lo_b, hi_b] in place.
            let perm = Insn::VpermqYmm {
                destination_ymm,
                source_ymm: destination_ymm,
                imm: 0xd8,
            };
            Ok(pure(
                vec![pack, perm],
                vec![lhs_id, rhs_id],
                vec![dst_id],
                vec![0, 1],
                vec![2],
            ))
        }
        Kind::PackedAbsI8x32Reg | Kind::PackedAbsI16x16Reg | Kind::PackedAbsI32x8Reg => {
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_ymm = resolve_ymm(physical, src_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "the outer match selects the three packed absolute value widths"
            )]
            let (family, insn) = match kind {
                Kind::PackedAbsI8x32Reg => (
                    Family::PackedAbsI8x32Reg,
                    Insn::VpabsbYmm {
                        destination_ymm,
                        source_ymm,
                    },
                ),
                Kind::PackedAbsI16x16Reg => (
                    Family::PackedAbsI16x16Reg,
                    Insn::VpabswYmm {
                        destination_ymm,
                        source_ymm,
                    },
                ),
                Kind::PackedAbsI32x8Reg => (
                    Family::PackedAbsI32x8Reg,
                    Insn::VpabsdYmm {
                        destination_ymm,
                        source_ymm,
                    },
                ),
                _ => return Err(Error::EncodedFormMismatch),
            };
            check_alt(physical, alternative, family)?;
            Ok(pure(
                vec![insn],
                vec![src_id],
                vec![dst_id],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedMovemaskU8x32Reg => {
            check_alt(physical, alternative, Family::PackedMovemaskU8x32Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_ymm = resolve_ymm(physical, src_id)?;
            let destination_gpr = resolve_gpr(physical, dst_id)?;
            Ok(pure(
                vec![Insn::VpmovmskbYmm {
                    destination_gpr,
                    source_ymm,
                }],
                vec![src_id],
                vec![dst_id],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedSraI16x16Reg { count }
        | Kind::PackedSllI16x16Reg { count }
        | Kind::PackedSrlI16x16Reg { count }
        | Kind::PackedSraI32x8Reg { count }
        | Kind::PackedSllI32x8Reg { count }
        | Kind::PackedSrlI32x8Reg { count } => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedSraI16x16Reg { .. } => Family::PackedSraI16x16Reg,
                Kind::PackedSllI16x16Reg { .. } => Family::PackedSllI16x16Reg,
                Kind::PackedSrlI16x16Reg { .. } => Family::PackedSrlI16x16Reg,
                Kind::PackedSraI32x8Reg { .. } => Family::PackedSraI32x8Reg,
                Kind::PackedSllI32x8Reg { .. } => Family::PackedSllI32x8Reg,
                Kind::PackedSrlI32x8Reg { .. } => Family::PackedSrlI32x8Reg,
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_ymm = resolve_ymm(physical, src_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let insn = match kind {
                Kind::PackedSraI16x16Reg { .. } => Insn::VpsrawImmYmm {
                    destination_ymm,
                    source_ymm,
                    count,
                },
                Kind::PackedSllI16x16Reg { .. } => Insn::VpsllwImmYmm {
                    destination_ymm,
                    source_ymm,
                    count,
                },
                Kind::PackedSrlI16x16Reg { .. } => Insn::VpsrlwImmYmm {
                    destination_ymm,
                    source_ymm,
                    count,
                },
                Kind::PackedSraI32x8Reg { .. } => Insn::VpsradImmYmm {
                    destination_ymm,
                    source_ymm,
                    count,
                },
                Kind::PackedSllI32x8Reg { .. } => Insn::VpslldImmYmm {
                    destination_ymm,
                    source_ymm,
                    count,
                },
                Kind::PackedSrlI32x8Reg { .. } => Insn::VpsrldImmYmm {
                    destination_ymm,
                    source_ymm,
                    count,
                },
                _ => unreachable!(),
            };
            Ok(pure(
                vec![insn],
                vec![src_id],
                vec![dst_id],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedWidenU8x16ToI16x16Reg
        | Kind::PackedWidenI16x8ToI32x8Reg
        | Kind::PackedWidenU8x8ToI32x8Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedWidenU8x16ToI16x16Reg => Family::PackedWidenU8x16ToI16x16Reg,
                Kind::PackedWidenI16x8ToI32x8Reg => Family::PackedWidenI16x8ToI32x8Reg,
                Kind::PackedWidenU8x8ToI32x8Reg => Family::PackedWidenU8x8ToI32x8Reg,
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_xmm = resolve_xmm(physical, src_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let insn = match kind {
                Kind::PackedWidenU8x16ToI16x16Reg => Insn::VpmovzxbwYmm {
                    destination_ymm,
                    source_xmm,
                },
                Kind::PackedWidenI16x8ToI32x8Reg => Insn::VpmovsxwdYmm {
                    destination_ymm,
                    source_xmm,
                },
                Kind::PackedWidenU8x8ToI32x8Reg => Insn::VpmovzxbdYmm {
                    destination_ymm,
                    source_xmm,
                },
                _ => unreachable!(),
            };
            Ok(pure(
                vec![insn],
                vec![src_id],
                vec![dst_id],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedAvxVnniDotAddU8I8x32Reg { encoding } => {
            check_alt(physical, alternative, Family::PackedAvxVnniDotAddU8I8x32Reg)?;
            let &[unsigned_bytes, signed_bytes, accumulator, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            if accumulator != destination {
                return Err(Error::EncodedFormMismatch);
            }
            Ok(pure(
                vec![byte_dot_instruction(
                    encoding,
                    resolve_ymm(physical, accumulator)?,
                    resolve_ymm(physical, unsigned_bytes)?,
                    resolve_ymm(physical, signed_bytes)?,
                )],
                vec![unsigned_bytes, signed_bytes, accumulator],
                vec![destination],
                vec![0, 1, 2],
                vec![3],
            ))
        }
        Kind::PackedSdotAddI8x32ToI32x8Reg { .. } | Kind::PackedUsdotAddU8I8x32ToI32x8Reg => {
            let signed = matches!(kind, Kind::PackedSdotAddI8x32ToI32x8Reg { .. });
            let family = if signed {
                Family::PackedSdotAddI8x32ToI32x8Reg
            } else {
                Family::PackedUsdotAddU8I8x32ToI32x8Reg
            };
            check_alt(physical, alternative, family)?;
            let &[
                left_register,
                right_register,
                accumulator_register,
                destination_register,
                first_scratch_register,
                second_scratch_register,
            ] = operands
            else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_ymm(physical, left_register)?;
            let right = resolve_ymm(physical, right_register)?;
            let accumulator = resolve_ymm(physical, accumulator_register)?;
            let destination = resolve_ymm(physical, destination_register)?;
            let first_scratch = resolve_ymm(physical, first_scratch_register)?;
            let second_scratch = resolve_ymm(physical, second_scratch_register)?;
            if let Kind::PackedSdotAddI8x32ToI32x8Reg {
                vnni_encoding: Some(encoding),
            } = kind
            {
                return Ok(pure(
                    signed_avx_vnni_dot(
                        encoding,
                        left,
                        right,
                        accumulator,
                        destination,
                        first_scratch,
                        second_scratch,
                    ),
                    vec![left_register, right_register, accumulator_register],
                    vec![
                        destination_register,
                        first_scratch_register,
                        second_scratch_register,
                    ],
                    vec![0, 1, 2],
                    vec![3, 4, 5],
                ));
            }
            // Each adjacent pair fits i16, even 2 * 128 * -128. The high-bit
            // contribution is negative only when the left input is signed.
            let combine = if signed {
                Insn::VpsubdYmm {
                    destination_ymm: first_scratch,
                    left_ymm: first_scratch,
                    right_ymm: second_scratch,
                }
            } else {
                Insn::VpadddYmm {
                    destination_ymm: first_scratch,
                    left_ymm: first_scratch,
                    right_ymm: second_scratch,
                }
            };
            let instructions = vec![
                Insn::VpcmpeqwYmm {
                    destination_ymm: destination,
                    left_ymm: destination,
                    right_ymm: destination,
                },
                Insn::VpsrlwImmYmm {
                    destination_ymm: first_scratch,
                    source_ymm: destination,
                    count: 9,
                },
                Insn::VpackuswbYmm {
                    destination_ymm: first_scratch,
                    left_ymm: first_scratch,
                    right_ymm: first_scratch,
                },
                Insn::VpandYmm {
                    destination_ymm: first_scratch,
                    left_ymm: left,
                    right_ymm: first_scratch,
                },
                Insn::VpxorYmm {
                    destination_ymm: second_scratch,
                    left_ymm: left,
                    right_ymm: first_scratch,
                },
                Insn::VpmaddubswYmm {
                    destination_ymm: first_scratch,
                    left_ymm: first_scratch,
                    right_ymm: right,
                },
                Insn::VpmaddubswYmm {
                    destination_ymm: second_scratch,
                    left_ymm: second_scratch,
                    right_ymm: right,
                },
                Insn::VpsrlwImmYmm {
                    destination_ymm: destination,
                    source_ymm: destination,
                    count: 15,
                },
                Insn::VpmaddwdYmm {
                    destination_ymm: first_scratch,
                    left_ymm: first_scratch,
                    right_ymm: destination,
                },
                Insn::VpmaddwdYmm {
                    destination_ymm: second_scratch,
                    left_ymm: second_scratch,
                    right_ymm: destination,
                },
                combine,
                Insn::VpadddYmm {
                    destination_ymm: destination,
                    left_ymm: accumulator,
                    right_ymm: first_scratch,
                },
            ];
            Ok(pure(
                instructions,
                vec![left_register, right_register, accumulator_register],
                vec![
                    destination_register,
                    first_scratch_register,
                    second_scratch_register,
                ],
                vec![0, 1, 2],
                vec![3, 4, 5],
            ))
        }
        Kind::PackedConvertF16x8ToF32x8Reg | Kind::PackedConvertF32x8ToF16x8Reg => {
            let &[src, dst] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let insn = if kind == Kind::PackedConvertF16x8ToF32x8Reg {
                check_alt(physical, alternative, Family::PackedConvertF16x8ToF32x8Reg)?;
                Insn::Vcvtph2psYmm {
                    destination_ymm: resolve_ymm(physical, dst)?,
                    source_xmm: resolve_xmm(physical, src)?,
                }
            } else {
                check_alt(physical, alternative, Family::PackedConvertF32x8ToF16x8Reg)?;
                Insn::Vcvtps2phYmm {
                    destination_xmm: resolve_xmm(physical, dst)?,
                    source_ymm: resolve_ymm(physical, src)?,
                }
            };
            Ok(pure(vec![insn], vec![src], vec![dst], vec![0], vec![1]))
        }
        Kind::PackedFmaF32x8Reg => {
            check_alt(physical, alternative, Family::PackedFmaF32x8Reg)?;
            let &[acc_id, a_id, b_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let accumulator = resolve_ymm(physical, acc_id)?;
            let first = resolve_ymm(physical, a_id)?;
            let second = resolve_ymm(physical, b_id)?;
            let destination = resolve_ymm(physical, dst_id)?;
            // Select the FMA operand permutation (`231` vs `132`) that writes
            // directly into an aliased input so we only emit a move when `d` is
            // distinct from all three sources.
            let insns = if destination == accumulator {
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
                    Insn::VmovapsYmmReg {
                        destination_ymm: destination,
                        source_ymm: accumulator,
                    },
                    Insn::Vfmadd231psYmm {
                        destination_ymm: destination,
                        a_ymm: first,
                        b_ymm: second,
                    },
                ]
            };
            Ok(pure(
                insns,
                vec![acc_id, a_id, b_id],
                vec![dst_id],
                vec![0, 1, 2],
                vec![3],
            ))
        }
        Kind::PackedConvertI32x8ToF32x8Reg => {
            check_alt(physical, alternative, Family::PackedConvertI32x8ToF32x8Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source_ymm = resolve_ymm(physical, src_id)?;
            let destination_ymm = resolve_ymm(physical, dst_id)?;
            Ok(pure(
                vec![Insn::Vcvtdq2psYmm {
                    destination_ymm,
                    source_ymm,
                }],
                vec![src_id],
                vec![dst_id],
                vec![0],
                vec![1],
            ))
        }
        Kind::PackedConvertF32x8ToI32x8SaturatingReg => {
            check_alt(
                physical,
                alternative,
                Family::PackedConvertF32x8ToI32x8SaturatingReg,
            )?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_ymm(physical, src_id)?;
            let destination = resolve_ymm(physical, dst_id)?;
            let mut insns = Vec::with_capacity(if source != 0 { 7 } else { 6 });
            if source != 0 {
                insns.push(Insn::VmovapsYmmReg {
                    destination_ymm: 0,
                    source_ymm: source,
                });
            }
            insns.extend([
                Insn::Vcvttps2dqYmm {
                    destination_ymm: 1,
                    source_ymm: 0,
                },
                Insn::VcmppsYmm {
                    destination_ymm: 2,
                    left_ymm: 0,
                    right_ymm: 0,
                    predicate: 0,
                },
                Insn::VpandYmm {
                    destination_ymm: 1,
                    left_ymm: 1,
                    right_ymm: 2,
                },
                // After NaNs are cleared, a negative result from a nonnegative input
                // can only be the INT_MIN sentinel for positive overflow. Invert those
                // lanes to INT_MAX, leaving negative overflow and exact INT_MIN alone.
                Insn::VpandnYmm {
                    destination_ymm: 2,
                    left_ymm: 0,
                    right_ymm: 1,
                },
                Insn::VpsradImmYmm {
                    destination_ymm: 2,
                    source_ymm: 2,
                    count: 31,
                },
                Insn::VpxorYmm {
                    destination_ymm: destination,
                    left_ymm: 1,
                    right_ymm: 2,
                },
            ]);
            Ok(Vector256Spec {
                instructions: insns,
                reads: vec![src_id],
                writes: vec![dst_id],
                ext_reads: vec![0],
                ext_writes: vec![1],
                clobbers: ymm0_to_3_units(physical)?,
                memory: MemEff::NoneV1,
                trap: Trap::NeverV1,
            })
        }
        Kind::PackedMinF32x8Reg | Kind::PackedMaxF32x8Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, is_max) = match kind {
                Kind::PackedMinF32x8Reg => (Family::PackedMinF32x8Reg, false),
                Kind::PackedMaxF32x8Reg => (Family::PackedMaxF32x8Reg, true),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_ymm(physical, lhs_id)?;
            let right = resolve_ymm(physical, rhs_id)?;
            let destination = resolve_ymm(physical, dst_id)?;
            let prefix_len = if left == 1 && right == 0 {
                3
            } else if right == 0 {
                1 + usize::from(left != 0)
            } else {
                usize::from(left != 0) + usize::from(right != 1)
            };
            let mut insns = Vec::with_capacity(prefix_len + MINMAX_LEN);
            if left == 1 && right == 0 {
                insns.push(Insn::VmovapsYmmReg {
                    destination_ymm: 2,
                    source_ymm: 0,
                });
                insns.push(Insn::VmovapsYmmReg {
                    destination_ymm: 0,
                    source_ymm: 1,
                });
                insns.push(Insn::VmovapsYmmReg {
                    destination_ymm: 1,
                    source_ymm: 2,
                });
            } else if right == 0 {
                insns.push(Insn::VmovapsYmmReg {
                    destination_ymm: 1,
                    source_ymm: 0,
                });
                if left != 0 {
                    insns.push(Insn::VmovapsYmmReg {
                        destination_ymm: 0,
                        source_ymm: left,
                    });
                }
            } else {
                if left != 0 {
                    insns.push(Insn::VmovapsYmmReg {
                        destination_ymm: 0,
                        source_ymm: left,
                    });
                }
                if right != 1 {
                    insns.push(Insn::VmovapsYmmReg {
                        destination_ymm: 1,
                        source_ymm: right,
                    });
                }
            }
            insns.extend(float_minmax_num_insns(
                is_max,
                FloatLanes::F32x8,
                destination,
            ));
            Ok(Vector256Spec {
                instructions: insns,
                reads: vec![lhs_id, rhs_id],
                writes: vec![dst_id],
                ext_reads: vec![0, 1],
                ext_writes: vec![2],
                clobbers: ymm0_to_3_units(physical)?,
                memory: MemEff::NoneV1,
                trap: Trap::NeverV1,
            })
        }
        Kind::PackedHsumF32x8ToF32Reg => {
            check_alt(physical, alternative, Family::PackedHsumF32x8ToF32Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_ymm(physical, src_id)?;
            let destination = resolve_xmm(physical, dst_id)?;
            let high_half = if destination != source {
                destination
            } else {
                u8::from(source == 0)
            };
            let insns = vec![
                Insn::Vextractf128Hi {
                    destination_xmm: high_half,
                    source_ymm: source,
                },
                Insn::Vaddps {
                    destination_xmm: destination,
                    left_xmm: source,
                    right_xmm: high_half,
                },
                Insn::Vhaddps {
                    destination_xmm: destination,
                    left_xmm: destination,
                    right_xmm: destination,
                },
                Insn::Vhaddps {
                    destination_xmm: destination,
                    left_xmm: destination,
                    right_xmm: destination,
                },
            ];
            Ok(Vector256Spec {
                instructions: insns,
                reads: vec![src_id],
                writes: vec![dst_id],
                ext_reads: vec![0],
                ext_writes: vec![1],
                clobbers: xmm0_to_1_units(physical)?,
                memory: MemEff::NoneV1,
                trap: Trap::NeverV1,
            })
        }
        _ => Err(Error::EncodedFormMismatch),
    }
}

fn encode_spec(spec: &Vector256Spec) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::with_capacity(spec.instructions.len() * 6);
    for instruction in &spec.instructions {
        instruction
            .encode(&mut bytes)
            .ok_or(Error::EncodedFormMismatch)?;
    }
    Ok(bytes)
}

fn build_validated(spec: Vector256Spec, bytes: Vec<u8>) -> ValidatedX86_64SelectedFormEncoding {
    ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: spec.reads,
            register_writes: spec.writes,
            writes_rflags: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: spec.ext_reads,
                external_operand_writes: spec.ext_writes,
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: spec.clobbers,
                memory: spec.memory,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: spec.trap,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    }
}

pub(super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let spec = spec(physical, kind, alternative, operands)?;
    let bytes = encode_spec(&spec)?;
    Ok(build_validated(spec, bytes))
}

pub(super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let spec = spec(physical, kind, alternative, operands)?;
    let expected = encode_spec(&spec)?;
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(build_validated(spec, expected))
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
        Insn::VpxorYmm {
            destination_ymm: destination,
            left_ymm: destination,
            right_ymm: destination,
        },
        Insn::VpcmpgtbYmm {
            destination_ymm: negative,
            left_ymm: destination,
            right_ymm: left,
        },
        Insn::VpandYmm {
            destination_ymm: negative,
            left_ymm: negative,
            right_ymm: magnitude,
        },
        byte_dot_instruction(encoding, destination, negative, right),
        Insn::VpadddYmm {
            destination_ymm: destination,
            left_ymm: destination,
            right_ymm: destination,
        },
        Insn::VpsubdYmm {
            destination_ymm: destination,
            left_ymm: accumulator,
            right_ymm: destination,
        },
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
