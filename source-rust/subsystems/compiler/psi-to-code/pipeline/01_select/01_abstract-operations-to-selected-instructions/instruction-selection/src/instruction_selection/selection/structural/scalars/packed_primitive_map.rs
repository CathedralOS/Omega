// Select packed SIMD forms and check their operand widths and target features.

use super::super::*;
use selected_instructions::{PackedShuffleFastPattern, instructions::machine_semantic_kind};
use semantic_vocabulary::{PackedIntegerBinaryOperation, PackedIntegerUnaryOperation};

macro_rules! map_identity_variants {
    (
        $value:expr, $source:ident => $destination:ident;
        identity: [ $( $variant:ident ),* $(,)? ]
        $( , struct_identity: [ $( $struct_variant:ident ),* $(,)? ] )?
        $( , extra: { $( $pattern:pat => $target:expr $(,)? )* } )?
    ) => {
        match $value {
            $( $source::$variant => $destination::$variant, )*
            $( $( $source::$struct_variant { .. } => $destination::$struct_variant, )* )?
            $( $( $pattern => $target, )* )?
        }
    };
}

macro_rules! map_register_kinds {
    (
        $value:expr, $source:ident => $destination:ident;
        pairs: [ $( $src_variant:ident => $dst_variant:ident ),* $(,)? ]
        $( , rounds: $round_kind:ident::$round_enum:ident [ $( $round_variant:ident ),* $(,)? ] )?
        $( , count_pairs: [ $( $count_src:ident => $count_dst:ident ),* $(,)? ] )?
        $( , extra: { $( $pattern:pat => $target:expr $(,)? )* } )?
    ) => {
        match $value {
            $( $source::$src_variant => $destination::$dst_variant, )*
            $( $( $source::$round_variant => $destination::$round_kind {
                round: $round_enum::$round_variant,
            }, )* )?
            $( $( $source::$count_src { count } => (16, $destination::$count_dst { count: *count }), )* )?
            $( $( $pattern => $target, )* )?
        }
    };
}

pub(super) fn packed_instruction_primitive(
    kind: &LegalizedScalarInstructionKind,
) -> Option<language_core::sealed_intrinsics::PackedIntegerPrimitive> {
    use language_core::sealed_intrinsics::PackedIntegerPrimitive as Primitive;
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FloatBinary, PackedFloatTernaryOperation as FloatTernary,
        PackedFloatUnaryOperation as FloatUnary, PackedIntegerBinaryOperation as IntegerBinary,
        PackedIntegerTernaryOperation as IntegerTernary,
        PackedIntegerUnaryOperation as IntegerUnary,
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match kind {
        LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
            Some(map_identity_variants!(
                operation, IntegerBinary => Primitive;
                identity: [
                    WrappingAddI16x8, WrappingSubI16x8, WrappingAddU8x16, MinI16x8, CmpGtI16x8,
                    BitAndI16x8, BitAndNotI16x8, WrappingAddU32x4, WrappingAddI32x4,
                    UdotU8x16ToU32x4, BitXorU64x2, ClmulStepU64x2, AesEncryptRound,
                    AesEncryptLastRound, AesDecryptRound, AesDecryptLastRound, AesEncryptAfterKey,
                    AesDecryptAfterKey, Sha256Message1, Sha256Message2, RotateAndExclusiveOr1,
                    AbsDiffI16x8, WrappingMulI16x8, MulHighI16x8, MulHighRoundScaleI16x8,
                    WrappingAddU64x2, WrappingSubU64x2, MaxI16x8, CmpEqI16x8, ShuffleBytesU8x16,
                    BitOrU8x16, CmpEqU8x16, CmpGtI8x16, BitAndU8x16, BitAndU32x4, BitAndNotU32x4,
                    BitXorU32x4, BitOrU32x4, BitAndI32x4, BitAndNotI32x4, BitOrI32x4, BitXorI32x4,
                    BitOrI16x8, BitXorI16x8, BitAndU16x8, BitAndNotU16x8, BitOrU16x8, BitXorU16x8,
                    BitAndI8x16, BitAndNotI8x16, BitOrI8x16, BitXorI8x16, BitAndNotU8x16,
                    WrappingSubU8x16, MinU8x16, MaxU8x16, CmpEqU32x4, CmpGtI32x4,
                    UnpackLowDoublewordsU32x4, UnpackHighDoublewordsU32x4,
                    UnpackLowQuadwordsU32x4, UnpackHighQuadwordsU32x4, UnpackLowBytesU8x16,
                    UnpackHighBytesU8x16, UnpackLowWordsU8x16, UnpackHighWordsU8x16,
                    UnpackLowDoublewordsU8x16, UnpackHighDoublewordsU8x16,
                    UnpackLowQuadwordsU8x16, UnpackHighQuadwordsU8x16, WrappingMulI32x4,
                    WrappingSubI32x4, WrappingSubU32x4, PackI32x4PairToI16x8Saturating,
                    ConcatU8x8, WidenAddU8x8ToI16x8, WidenAddLowU8x16ToI16x8,
                    WidenAddHighU8x16ToI16x8, WidenMulU8x8ToU16x8,
                    NarrowPairI16x8ToU8x16Saturating, SaturatingAddU8x16, SaturatingSubU8x16,
                    SaturatingAddI8x16, SaturatingSubI8x16, SaturatingAddI16x8,
                    SaturatingSubI16x8, SaturatingAddU16x8, SaturatingSubU16x8, MinI8x16,
                    MaxI8x16, MinU16x8, MaxU16x8, MinI32x4, MaxI32x4, MinU32x4, MaxU32x4,
                    AvgU16x8, MulHighU16x8, MulAddWordsToI32x4, CmpEqU64x2, CmpGtI64x2,
                    UnpackLowDoublewordsI32x4, UnpackHighDoublewordsI32x4,
                    UnpackLowQuadwordsI32x4, UnpackHighQuadwordsI32x4, WrappingAddI16x16,
                    WrappingSubI16x16, MulAddWordsI16x16ToI32x8, WrappingAddI32x8,
                    WrappingSubI32x8, WrappingMulI32x8, PackI32x8PairToI16x16Saturating,
                    NarrowPairI16x16ToU8x32Saturating, WrappingAddU8x32, WrappingSubU8x32,
                    SaturatingAddU8x32, SaturatingAddI8x32, WrappingAddU16x16, WrappingSubU16x16,
                    WrappingMulU16x16, SaturatingAddU16x16, SaturatingSubU16x16, MinU16x16,
                    MaxU16x16, CmpEqU16x16, BitAndU16x16, BitOrU16x16, BitXorU16x16,
                    WrappingAddI64x4, WrappingSubI64x4, CmpEqI64x4, CmpGtI64x4, BitAndI64x4,
                    BitOrI64x4, BitXorI64x4, WrappingAddU16x32, WrappingSubU16x32,
                    WrappingMulU16x32, SaturatingAddU16x32, SaturatingSubU16x32, MinU16x32,
                    MaxU16x32, BitAndU16x32, BitOrU16x32, BitXorU16x32, WrappingAddI64x8,
                    WrappingSubI64x8, BitAndI64x8, BitOrI64x8, BitXorI64x8, WrappingAddI8x64,
                    WrappingSubI8x64, SaturatingAddI8x64, SaturatingSubI8x64, MinI8x64, MaxI8x64,
                    BitAndI8x64, BitOrI8x64, BitXorI8x64, SaturatingSubI8x32, MinI8x32, MaxI8x32,
                    CmpGtI8x32, BitAndNotU8x32, SaturatingSubU8x32, BitXorU8x32, BitAndU8x32,
                    BitOrU8x32, MinU8x32, ShuffleBytesU8x32, MaxU8x32, EqualU8x32,
                    UnpackLowWordsInLanesI16x16, UnpackHighWordsInLanesI16x16,
                    PackI32x8PairInLanesToI16x16Saturating, UnpackLowDoublewordsInLanesI16x16,
                    UnpackHighDoublewordsInLanesI16x16, UnpackLowQuadwordsInLanesI16x16,
                    UnpackHighQuadwordsInLanesI16x16, NarrowPairInLanesI16x16ToU8x32Saturating,
                    CmpGeU16x8, CmpGtU16x8, SubHalvingU16x8, ShiftLanesI16x8, ShiftLanesU16x8,
                    BroadcastPairI16x4ToI16x16, ConcatPairU8x16ToU8x32, ConcatPairI16x8ToI16x16,
                    ConcatPairI32x4ToI32x8, WrappingMulI16x16, MulHighI16x16,
                    MulHighRoundScaleI16x16, MulAddBytesU8x16I8x16SaturatingToI16x8,
                    MulAddBytesU8x32I8x32SaturatingToI16x16, UnpackLowDwordsInLanesI32x8,
                    UnpackHighDwordsInLanesI32x8, UnpackLowBytesInLanesU8x32,
                    UnpackHighBytesInLanesU8x32, UnpackLowWordsInLanesU8x32,
                    UnpackHighWordsInLanesU8x32, MinI32x8, MaxI32x8, BitAndI32x8, BitOrI32x8,
                    PermuteVarI32x8, MinI16x16, MaxI16x16, BitOrI16x16, CmpGtI16x16, BitAndI16x16,
                    BitAndNotI16x16, AbsDiffI16x16,
                ],
                struct_identity: [
                    AlignRightBytesU8x16, AlignRightBytesU8x32, Permute2x128I16x16,
                ],
                extra: {
                    IntegerBinary::ShuffleI16x8 { .. } => Primitive::UnpackLowWords,
                    IntegerBinary::ClmulProductU64x2 { .. } => Primitive::Pclmulqdq,
                    IntegerBinary::AvgU8x16 | IntegerBinary::AvgU8x8 => Primitive::AvgU8x16,
                }
            ))
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => {
            Some(map_identity_variants!(
                operation, IntegerUnary => Primitive;
                identity: [
                    WidenU8x8ToI16x8, NarrowI16x8ToU8x8Saturating, WidenU8x4ToI16x8,
                    NarrowI16x8ToU8x4Saturating, AbsI16x8, WidenI16x4ToI32x4,
                    NarrowI32x4ToI16x4Saturating, WidenDupU8x4ToI16x8, WidenLowI16x8ToI32x4,
                    WidenHighI16x8ToI32x4, AbsI8x16, AbsI32x4, LoadLeU32x4, LoadI16x4ZeroExtend,
                    Deinterleave3U8x16, Interleave3U8x16, Deinterleave4U8x16, Interleave4U8x16,
                    Interleave4U8x8, MovemaskU8x16, MovemaskU32x4, MovemaskU64x2,
                    WidenU8x16ToI16x16, WidenI16x8ToI32x8, WidenU8x8ToI32x8, ReduceAddU8x16,
                    ReduceMinU8x16, ReduceMaxU8x16, ReduceAddI16x8, ReduceMinI16x8,
                    ReduceMaxI16x8, ReduceMinU16x8, ReduceMaxU16x8, ReduceAddI32x4,
                    ReduceMinI32x4, ReduceMaxI32x4, ReduceMinU32x4, ReduceMaxU32x4, LoadLeI16x8,
                    StoreLeI16x8, LoadLeU16x8, StoreLeU16x8, LoadLeI32x4, StoreLeI32x4,
                    StoreLeU32x4, CastU16x8ToI16x8, CastI16x8ToU16x8, CastU32x4ToI32x4,
                    CastI32x4ToU32x4, CastU64x2ToU8x16, CastU8x16ToU64x2,
                    WidenLowInLanesU8x32ToI16x16, WidenHighInLanesU8x32ToI16x16, LowHalfU8x32,
                    HighHalfU8x32, LowHalfI16x16, HighHalfI16x16, LowHalfI32x8, HighHalfI32x8,
                    LoadLeI32x8, BitcastI32x8ToU8x32, BitcastI16x16ToU8x32, AesMixColumns,
                    AesInverseMixColumns, BitcastU8x32ToI16x16, MovemaskU8x32, AbsI8x32,
                    BitcastI8x32ToU8x32, BitcastU8x32ToI8x32,
                ],
                struct_identity: [
                    ShiftLeftU32x4, ShiftRightLogicalU32x4, ShiftLeftI32x4, ShiftRightLogicalI32x4,
                    RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating, ShiftLeftI16x8,
                    ShiftRightLogicalI16x8, ShiftLeftU64x2, ShiftRightLogicalU64x2,
                    ShiftLeftBytesU8x16, ShiftRightBytesU8x16, ShuffleU32x4,
                    RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating, ShiftRightLogicalI32x8,
                    ShiftLeftI16x16, ShiftRightLogicalI16x16,
                ],
                extra: {
                    IntegerUnary::ShiftRightArithmeticI16x8 { .. } => Primitive::ShiftRightI16x8,
                    IntegerUnary::ShiftRightArithmeticI32x4 { .. } => Primitive::ShiftRightI32x4,
                    IntegerUnary::RoundingShiftRightArithmeticI32x4 { .. } => {
                        Primitive::RoundingShiftRightI32x4
                    }
                    IntegerUnary::ShiftRightArithmeticI16x16 { .. } => Primitive::ShiftRightI16x16,
                    IntegerUnary::ShiftRightArithmeticI32x8 { .. } => Primitive::ShiftRightI32x8,
                }
            ))
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
            Some(map_identity_variants!(
                operation, IntegerTernary => Primitive;
                identity: [
                    Sha256Rounds2, Sha256HashUpper, Sha256HashLower, Sha256Schedule1,
                    ExclusiveOr3, BitClearExclusiveOr, TableLookup2U8x16, MulAddI16x8,
                    MulSubI16x8, WidenMulAddU8x8ToU16x8, UdotAddU8x16ToU32x4,
                    SdotAddI8x16ToI32x4, SdotAddI8x32ToI32x8, UsdotAddU8I8x32ToI32x8,
                    UsdotAddU8I8x64ToI32x16, UsdotAddU8I8x16ToI32x4,
                ]
            ))
        }
        LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
            Some(map_identity_variants!(
                operation, FloatBinary => Primitive;
                identity: [
                    AddF32x4, SubF32x4, MulF32x4, DivF32x4, AddF64x2, SubF64x2, MulF64x2, DivF64x2,
                    CmpEqF32x4, CmpLtF32x4, CmpLeF32x4, CmpEqF64x2, CmpLtF64x2, CmpLeF64x2,
                    MinF32x4, MaxF32x4, MinF64x2, MaxF64x2, AddF32x8, AddF32x16, SubF32x8,
                    MulF32x8, MulF32x16, MinF32x8, MaxF32x8, ConcatPairF32x4ToF32x8, CmpEqF32x8,
                    CmpLtF32x8, CmpLeF32x8,
                ]
            ))
        }
        LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
            Some(map_identity_variants!(
                operation, FloatUnary => Primitive;
                identity: [
                    SqrtF32x4, NegF32x4, SqrtF64x2, ConvertI32x4ToF32x4, ConvertF16x4ToF32x4,
                    ConvertF32x4ToF16x4, ConvertF16x8ToF32x8, ConvertF32x8ToF16x8,
                    ConvertF32x4ToI32x4Saturating, SplatF32x8, HsumF32x8, AbsF32x4, AbsF64x2,
                    NegF64x2, HsumF32x4, HminF32x4, HmaxF32x4, HsumF64x2, HminF64x2, HmaxF64x2,
                    LoadLeF32x4, StoreLeF32x4, LoadLeF64x2, StoreLeF64x2,
                    ConvertF32x8ToI32x8Saturating, ConvertI32x8ToF32x8, LowHalfF32x8,
                    HighHalfF32x8, NegF32x8,
                ],
                struct_identity: [ShuffleF32x4]
            ))
        }
        LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => {
            Some(map_identity_variants!(
                operation, FloatTernary => Primitive;
                identity: [
                    FmaF32x4, FmaF64x2, BitSelectF32x4, FmaF32x8, FmaF32x16, BitSelectF32x8,
                ]
            ))
        }
        _ => None,
    }
}

// Reports whether the target can lower this packed operation through the
// register-form path given the guaranteed/proved x86-64 feature set at the site.
pub(crate) fn packed_register_path_supported(
    target_env: target::NativeTarget,
    x86_features: target::X86FeatureSet,
    kind: &LegalizedScalarInstructionKind,
) -> bool {
    match target_env.architecture {
        target::Architecture::Aarch64 => true,
        target::Architecture::X86_64 => {
            let available = x86_features
                .with_implied()
                .union(target::X86FeatureSet::BASELINE_X86_64);
            packed_instruction_primitive(kind).is_some_and(|primitive| {
                // Explicit binary16 assembly has only F16C register forms.
                matches!(
                    primitive,
                    language_core::sealed_intrinsics::PackedIntegerPrimitive::ConvertF16x4ToF32x4
                        | language_core::sealed_intrinsics::PackedIntegerPrimitive::ConvertF32x4ToF16x4
                ) || target::check_packed_primitive_for_x86(primitive, available).is_ok()
            })
        }
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => false,
    }
}

pub(super) struct PackedOperation<'a> {
    pub(super) result: &'a terminal_psi::StructuralOperationResult,
    pub(super) inputs: [Option<(&'a terminal_psi::StructuralArgument, u32)>; 3],
    pub(super) kind: SelectedInstructionKind,
    pub(super) key: register_model::RegisterConstraintKey,
}

// Decide the instruction and the exact input extents once for both selection and
// vector-consumer admission. The target catalog owns constraint aliases.
pub(super) fn packed_operation<'a>(
    instruction: &'a LegalizedScalarInstructionKind,
    keys: &selected_instructions::SelectedConstraintKeys,
) -> Option<PackedOperation<'a>> {
    use PackedIntegerBinaryOperation as IntegerBinary;
    use PackedIntegerUnaryOperation as IntegerUnary;
    use SelectedInstructionKind as Kind;
    use selected_instructions::{
        PackedBinaryRound as BinaryRound, PackedTernaryRound as TernaryRound,
        PackedUnaryRound as UnaryRound,
    };
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FloatBinary, PackedFloatTernaryOperation as FloatTernary,
        PackedFloatUnaryOperation as FloatUnary, PackedIntegerTernaryOperation as IntegerTernary,
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (result, inputs, kind) = match instruction {
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result,
            operation,
            left,
            right,
        } => {
            let kind = map_register_kinds!(
                operation, IntegerBinary => Kind;
                pairs: [
                    WrappingAddI16x8 => PackedAddI16x8Reg,
                    WrappingSubI16x8 => PackedSubI16x8Reg,
                    WrappingAddU8x16 => PackedAddU8x16Reg,
                    MinI16x8 => PackedMinI16x8Reg,
                    CmpGtI16x8 => PackedCmpGtI16x8Reg,
                    BitAndI16x8 => PackedBitAndI16x8Reg,
                    BitAndNotI16x8 => PackedBitAndNotI16x8Reg,
                    WrappingAddU32x4 => PackedAddU32x4Reg,
                    UdotU8x16ToU32x4 => PackedUdotU8x16ToU32x4Reg,
                    BitXorU64x2 => PackedBitXorU64x2Reg,
                    ClmulStepU64x2 => PackedClmulStepU64x2Reg,
                    AbsDiffI16x8 => PackedAbsDiffI16x8Reg,
                    WrappingMulI16x8 => PackedMulI16x8Reg,
                    MulHighI16x8 => PackedMulHighI16x8Reg,
                    MulHighRoundScaleI16x8 => PackedMulHighRoundScaleI16x8Reg,
                    WrappingAddU64x2 => PackedAddU64x2Reg,
                    WrappingSubU64x2 => PackedSubU64x2Reg,
                    MaxI16x8 => PackedMaxI16x8Reg,
                    CmpEqI16x8 => PackedCmpEqI16x8Reg,
                    SaturatingAddU8x16 => PackedSaturatingAddU8x16Reg,
                    SaturatingSubU8x16 => PackedSaturatingSubU8x16Reg,
                    SaturatingAddI8x16 => PackedSaturatingAddI8x16Reg,
                    SaturatingSubI8x16 => PackedSaturatingSubI8x16Reg,
                    SaturatingAddI16x8 => PackedSaturatingAddI16x8Reg,
                    SaturatingSubI16x8 => PackedSaturatingSubI16x8Reg,
                    SaturatingAddU16x8 => PackedSaturatingAddU16x8Reg,
                    SaturatingSubU16x8 => PackedSaturatingSubU16x8Reg,
                    MinI8x16 => PackedMinI8x16Reg,
                    MaxI8x16 => PackedMaxI8x16Reg,
                    MinU16x8 => PackedMinU16x8Reg,
                    MaxU16x8 => PackedMaxU16x8Reg,
                    MinI32x4 => PackedMinI32x4Reg,
                    MaxI32x4 => PackedMaxI32x4Reg,
                    MinU32x4 => PackedMinU32x4Reg,
                    MaxU32x4 => PackedMaxU32x4Reg,
                    AvgU16x8 => PackedAvgU16x8Reg,
                    MulHighU16x8 => PackedMulHighU16x8Reg,
                    MulAddWordsToI32x4 => PackedMulAddWordsToI32x4Reg,
                    MulAddBytesU8x16I8x16SaturatingToI16x8 => PackedMulAddBytesU8I8SatToI16x8Reg,
                    CmpEqU64x2 => PackedCmpEqU64x2Reg,
                    CmpGtI64x2 => PackedCmpGtI64x2Reg,
                    ShuffleBytesU8x16 => PackedTblU8x16Reg,
                    BitOrU8x16 => PackedBitOrU8x16Reg,
                    CmpEqU8x16 => PackedCmpEqU8x16Reg,
                    CmpGtI8x16 => PackedCmpGtI8x16Reg,
                    BitAndU8x16 => PackedBitAndU8x16Reg,
                    WrappingSubU8x16 => PackedSubU8x16Reg,
                    MinU8x16 => PackedMinU8x16Reg,
                    MaxU8x16 => PackedMaxU8x16Reg,
                    CmpEqU32x4 => PackedCmpEqU32x4Reg,
                    CmpGtI32x4 => PackedCmpGtI32x4Reg,
                    UnpackLowBytesU8x16 => PackedUnpackLowBytesU8x16Reg,
                    UnpackHighBytesU8x16 => PackedUnpackHighBytesU8x16Reg,
                    WrappingAddI32x4 => PackedAddU32x4Reg,
                    WrappingMulI32x4 => PackedMulI32x4Reg,
                    PackI32x4PairToI16x8Saturating => PackedPackI32x4PairToI16x8SaturatingReg,
                    ConcatU8x8 => PackedConcatU8x8Reg,
                    WidenAddHighU8x16ToI16x8 => PackedWidenAddHighU8x16ToI16x8Reg,
                    WidenMulU8x8ToU16x8 => PackedWidenMulU8x8ToU16x8Reg,
                    CmpGeU16x8 => PackedCmpGeU16x8Reg,
                    CmpGtU16x8 => PackedCmpGtU16x8Reg,
                    SubHalvingU16x8 => PackedSubHalvingU16x8Reg,
                    ShiftLanesI16x8 => PackedShiftLanesI16x8Reg,
                    ShiftLanesU16x8 => PackedShiftLanesU16x8Reg,
                    NarrowPairI16x8ToU8x16Saturating => PackedNarrowPairI16x8ToU8x16SaturatingReg,
                ],
                rounds: PackedBinaryRoundReg::BinaryRound [
                    AesEncryptRound, AesEncryptLastRound, AesDecryptRound, AesDecryptLastRound,
                    AesEncryptAfterKey, AesDecryptAfterKey, Sha256Message1, Sha256Message2,
                    RotateAndExclusiveOr1,
                ],
                extra: {
                    IntegerBinary::ShuffleI16x8 { lanes } => {
                        if PackedShuffleFastPattern::from_lanes(*lanes).is_some() {
                            Kind::PackedShuffleI16x8Reg { lanes: *lanes }
                        } else {
                            Kind::PackedShuffleGeneralI16x8Reg { lanes: *lanes }
                        }
                    }
                    IntegerBinary::ClmulProductU64x2 { lanes } => {
                        Kind::PackedClmulProductU64x2Reg { lanes: *lanes }
                    }
                    IntegerBinary::AvgU8x16 | IntegerBinary::AvgU8x8 => Kind::PackedAvgU8x16Reg,
                    IntegerBinary::AlignRightBytesU8x16 { count } => {
                        Kind::PackedAlignRightBytesU8x16Reg { count: *count }
                    }
                    IntegerBinary::BitAndU32x4
                    | IntegerBinary::BitAndI32x4
                    | IntegerBinary::BitAndU16x8
                    | IntegerBinary::BitAndI8x16 => Kind::PackedBitAndU32x4Reg,
                    IntegerBinary::BitAndNotU32x4
                    | IntegerBinary::BitAndNotI32x4
                    | IntegerBinary::BitAndNotU16x8
                    | IntegerBinary::BitAndNotI8x16
                    | IntegerBinary::BitAndNotU8x16 => Kind::PackedBitAndNotU32x4Reg,
                    IntegerBinary::BitXorU32x4
                    | IntegerBinary::BitXorI32x4
                    | IntegerBinary::BitXorI16x8
                    | IntegerBinary::BitXorU16x8
                    | IntegerBinary::BitXorI8x16 => Kind::PackedBitXorU32x4Reg,
                    IntegerBinary::BitOrU32x4
                    | IntegerBinary::BitOrI32x4
                    | IntegerBinary::BitOrI16x8
                    | IntegerBinary::BitOrU16x8
                    | IntegerBinary::BitOrI8x16 => Kind::PackedBitOrU32x4Reg,
                    IntegerBinary::UnpackLowWordsU8x16 => Kind::PackedShuffleI16x8Reg {
                        lanes: [0, 8, 1, 9, 2, 10, 3, 11],
                    },
                    IntegerBinary::UnpackHighWordsU8x16 => Kind::PackedShuffleI16x8Reg {
                        lanes: [4, 12, 5, 13, 6, 14, 7, 15],
                    },
                    IntegerBinary::UnpackLowDoublewordsU32x4
                    | IntegerBinary::UnpackLowDoublewordsI32x4
                    | IntegerBinary::UnpackLowDoublewordsU8x16 => Kind::PackedShuffleI16x8Reg {
                        lanes: [0, 1, 8, 9, 2, 3, 10, 11],
                    },
                    IntegerBinary::UnpackHighDoublewordsU32x4
                    | IntegerBinary::UnpackHighDoublewordsI32x4
                    | IntegerBinary::UnpackHighDoublewordsU8x16 => Kind::PackedShuffleI16x8Reg {
                        lanes: [4, 5, 12, 13, 6, 7, 14, 15],
                    },
                    IntegerBinary::UnpackLowQuadwordsU32x4
                    | IntegerBinary::UnpackLowQuadwordsI32x4
                    | IntegerBinary::UnpackLowQuadwordsU8x16 => Kind::PackedShuffleI16x8Reg {
                        lanes: [0, 1, 2, 3, 8, 9, 10, 11],
                    },
                    IntegerBinary::UnpackHighQuadwordsU32x4
                    | IntegerBinary::UnpackHighQuadwordsI32x4
                    | IntegerBinary::UnpackHighQuadwordsU8x16 => Kind::PackedShuffleI16x8Reg {
                        lanes: [4, 5, 6, 7, 12, 13, 14, 15],
                    },
                    IntegerBinary::WrappingSubI32x4 | IntegerBinary::WrappingSubU32x4 => {
                        Kind::PackedSubI32x4Reg
                    }
                    IntegerBinary::WidenAddU8x8ToI16x8 | IntegerBinary::WidenAddLowU8x16ToI16x8 => {
                        Kind::PackedWidenAddU8x8ToI16x8Reg
                    }
                    IntegerBinary::WrappingAddI16x16
                    | IntegerBinary::WrappingSubI16x16
                    | IntegerBinary::MulAddWordsI16x16ToI32x8
                    | IntegerBinary::WrappingAddI32x8
                    | IntegerBinary::WrappingSubI32x8
                    | IntegerBinary::WrappingMulI32x8
                    | IntegerBinary::PackI32x8PairToI16x16Saturating
                    | IntegerBinary::NarrowPairI16x16ToU8x32Saturating
                    | IntegerBinary::WrappingAddU8x32
                    | IntegerBinary::WrappingSubU8x32
                    | IntegerBinary::SaturatingAddU8x32
                    | IntegerBinary::SaturatingAddI8x32
                    | IntegerBinary::WrappingAddU16x16
                    | IntegerBinary::WrappingSubU16x16
                    | IntegerBinary::WrappingMulU16x16
                    | IntegerBinary::SaturatingAddU16x16
                    | IntegerBinary::SaturatingSubU16x16
                    | IntegerBinary::MinU16x16
                    | IntegerBinary::MaxU16x16
                    | IntegerBinary::CmpEqU16x16
                    | IntegerBinary::BitAndU16x16
                    | IntegerBinary::BitOrU16x16
                    | IntegerBinary::BitXorU16x16
                    | IntegerBinary::WrappingAddI64x4
                    | IntegerBinary::WrappingSubI64x4
                    | IntegerBinary::CmpEqI64x4
                    | IntegerBinary::CmpGtI64x4
                    | IntegerBinary::BitAndI64x4
                    | IntegerBinary::BitOrI64x4
                    | IntegerBinary::BitXorI64x4
                    | IntegerBinary::WrappingAddU16x32
                    | IntegerBinary::WrappingSubU16x32
                    | IntegerBinary::WrappingMulU16x32
                    | IntegerBinary::SaturatingAddU16x32
                    | IntegerBinary::SaturatingSubU16x32
                    | IntegerBinary::MinU16x32
                    | IntegerBinary::MaxU16x32
                    | IntegerBinary::BitAndU16x32
                    | IntegerBinary::BitOrU16x32
                    | IntegerBinary::BitXorU16x32
                    | IntegerBinary::WrappingAddI64x8
                    | IntegerBinary::WrappingSubI64x8
                    | IntegerBinary::BitAndI64x8
                    | IntegerBinary::BitOrI64x8
                    | IntegerBinary::BitXorI64x8
                    | IntegerBinary::WrappingAddI8x64
                    | IntegerBinary::WrappingSubI8x64
                    | IntegerBinary::SaturatingAddI8x64
                    | IntegerBinary::SaturatingSubI8x64
                    | IntegerBinary::MinI8x64
                    | IntegerBinary::MaxI8x64
                    | IntegerBinary::BitAndI8x64
                    | IntegerBinary::BitOrI8x64
                    | IntegerBinary::BitXorI8x64
                    | IntegerBinary::SaturatingSubI8x32
                    | IntegerBinary::MinI8x32
                    | IntegerBinary::MaxI8x32
                    | IntegerBinary::CmpGtI8x32
                    | IntegerBinary::BitAndNotU8x32
                    | IntegerBinary::SaturatingSubU8x32
                    | IntegerBinary::BitXorU8x32
                    | IntegerBinary::BitAndU8x32
                    | IntegerBinary::BitOrU8x32
                    | IntegerBinary::MinU8x32
                    | IntegerBinary::ShuffleBytesU8x32
                    | IntegerBinary::MaxU8x32
                    | IntegerBinary::EqualU8x32
                    | IntegerBinary::UnpackLowWordsInLanesI16x16
                    | IntegerBinary::UnpackHighWordsInLanesI16x16
                    | IntegerBinary::PackI32x8PairInLanesToI16x16Saturating
                    | IntegerBinary::UnpackLowDoublewordsInLanesI16x16
                    | IntegerBinary::UnpackHighDoublewordsInLanesI16x16
                    | IntegerBinary::UnpackLowQuadwordsInLanesI16x16
                    | IntegerBinary::UnpackHighQuadwordsInLanesI16x16
                    | IntegerBinary::NarrowPairInLanesI16x16ToU8x32Saturating
                    | IntegerBinary::BroadcastPairI16x4ToI16x16
                    | IntegerBinary::ConcatPairU8x16ToU8x32
                    | IntegerBinary::ConcatPairI16x8ToI16x16
                    | IntegerBinary::ConcatPairI32x4ToI32x8
                    | IntegerBinary::WrappingMulI16x16
                    | IntegerBinary::MulHighI16x16
                    | IntegerBinary::MulHighRoundScaleI16x16
                    | IntegerBinary::MulAddBytesU8x32I8x32SaturatingToI16x16
                    | IntegerBinary::AlignRightBytesU8x32 { .. }
                    | IntegerBinary::Permute2x128I16x16 { .. }
                    | IntegerBinary::UnpackLowDwordsInLanesI32x8
                    | IntegerBinary::UnpackHighDwordsInLanesI32x8
                    | IntegerBinary::UnpackLowBytesInLanesU8x32
                    | IntegerBinary::UnpackHighBytesInLanesU8x32
                    | IntegerBinary::UnpackLowWordsInLanesU8x32
                    | IntegerBinary::UnpackHighWordsInLanesU8x32
                    | IntegerBinary::MinI32x8
                    | IntegerBinary::MaxI32x8
                    | IntegerBinary::BitAndI32x8
                    | IntegerBinary::BitOrI32x8
                    | IntegerBinary::PermuteVarI32x8
                    | IntegerBinary::MinI16x16
                    | IntegerBinary::MaxI16x16
                    | IntegerBinary::BitOrI16x16
                    | IntegerBinary::CmpGtI16x16
                    | IntegerBinary::BitAndI16x16
                    | IntegerBinary::BitAndNotI16x16
                    | IntegerBinary::AbsDiffI16x16 => return None,
                }
            );
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            let input_bytes = match operation {
                IntegerBinary::ConcatU8x8
                | IntegerBinary::AvgU8x8
                | IntegerBinary::WidenAddU8x8ToI16x8
                | IntegerBinary::WidenMulU8x8ToU16x8 => 8,
                _ => 16,
            };
            (
                result,
                [Some((left, input_bytes)), Some((right, input_bytes)), None],
                kind,
            )
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            result,
            operation,
            source: argument,
        } => {
            let (input_bytes, kind) = map_register_kinds!(
                operation, IntegerUnary => Kind;
                pairs: [],
                count_pairs: [
                    ShiftRightArithmeticI16x8 => PackedShiftRightArithmeticI16x8Reg,
                    ShiftRightArithmeticI32x4 => PackedShiftRightArithmeticI32x4Reg,
                    RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating =>
                        PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
                    RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating =>
                        PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
                    ShiftLeftI16x8 => PackedShiftLeftI16x8Reg,
                    ShiftRightLogicalI16x8 => PackedShiftRightLogicalI16x8Reg,
                    ShiftLeftU64x2 => PackedShiftLeftU64x2Reg,
                    ShiftRightLogicalU64x2 => PackedShiftRightLogicalU64x2Reg,
                    ShiftLeftBytesU8x16 => PackedShiftLeftBytesU8x16Reg,
                    ShiftRightBytesU8x16 => PackedShiftRightBytesU8x16Reg,
                    RoundingShiftRightArithmeticI32x4 => PackedRoundingShiftRightArithmeticI32x4Reg,
                ],
                extra: {
                    IntegerUnary::AesMixColumns => (
                        16,
                        Kind::PackedUnaryRoundReg {
                            round: UnaryRound::AesMixColumns,
                        },
                    ),
                    IntegerUnary::AesInverseMixColumns => (
                        16,
                        Kind::PackedUnaryRoundReg {
                            round: UnaryRound::AesInverseMixColumns,
                        },
                    ),
                    IntegerUnary::WidenU8x8ToI16x8 => (8, Kind::PackedWidenU8x8ToI16x8Reg),
                    IntegerUnary::NarrowI16x8ToU8x8Saturating => {
                        (16, Kind::PackedNarrowI16x8ToU8x8SaturatingReg)
                    }
                    IntegerUnary::LoadI16x4ZeroExtend => (8, Kind::PackedCopy128Reg),
                    IntegerUnary::WidenU8x4ToI16x8 => (4, Kind::PackedWidenU8x8ToI16x8Reg),
                    IntegerUnary::NarrowI16x8ToU8x4Saturating => {
                        (16, Kind::PackedNarrowI16x8ToU8x8SaturatingReg)
                    }
                    IntegerUnary::AbsI16x8 => (16, Kind::PackedAbsI16x8Reg),
                    IntegerUnary::AbsI8x16 => (16, Kind::PackedAbsI8x16Reg),
                    IntegerUnary::AbsI32x4 => (16, Kind::PackedAbsI32x4Reg),
                    IntegerUnary::ShiftLeftU32x4 { count }
                    | IntegerUnary::ShiftLeftI32x4 { count } => {
                        (16, Kind::PackedShiftLeftU32x4Reg { count: *count })
                    }
                    IntegerUnary::ShiftRightLogicalU32x4 { count }
                    | IntegerUnary::ShiftRightLogicalI32x4 { count } => {
                        (16, Kind::PackedShiftRightLogicalU32x4Reg { count: *count })
                    }
                    IntegerUnary::ShuffleU32x4 { control } => {
                        (16, Kind::PackedShuffleU32x4Reg { control: *control })
                    }
                    IntegerUnary::WidenI16x4ToI32x4 => (8, Kind::PackedWidenI16x4ToI32x4Reg),
                    IntegerUnary::NarrowI32x4ToI16x4Saturating => {
                        (16, Kind::PackedNarrowI32x4ToI16x4SaturatingReg)
                    }
                    IntegerUnary::Deinterleave3U8x16 => (48, Kind::PackedDeinterleave3U8x16),
                    IntegerUnary::Interleave3U8x16 => (48, Kind::PackedInterleave3U8x16),
                    IntegerUnary::Deinterleave4U8x16 => (64, Kind::PackedDeinterleave4U8x16),
                    IntegerUnary::Interleave4U8x16 => (64, Kind::PackedInterleave4U8x16),
                    IntegerUnary::Interleave4U8x8 => (32, Kind::PackedInterleave4U8x8),
                    IntegerUnary::WidenDupU8x4ToI16x8 => (4, Kind::PackedWidenDupU8x4ToI16x8Reg),
                    IntegerUnary::WidenLowI16x8ToI32x4 => (16, Kind::PackedWidenLowI16x8ToI32x4Reg),
                    IntegerUnary::WidenHighI16x8ToI32x4 => {
                        (16, Kind::PackedWidenHighI16x8ToI32x4Reg)
                    }
                    IntegerUnary::MovemaskU8x16 => (16, Kind::PackedMovemaskU8x16Reg),
                    IntegerUnary::MovemaskU32x4 => (16, Kind::PackedMovemaskU32x4Reg),
                    IntegerUnary::MovemaskU64x2 => (16, Kind::PackedMovemaskU64x2Reg),
                    IntegerUnary::LoadLeU32x4
                    | IntegerUnary::LoadLeI16x8
                    | IntegerUnary::StoreLeI16x8
                    | IntegerUnary::LoadLeU16x8
                    | IntegerUnary::StoreLeU16x8
                    | IntegerUnary::LoadLeI32x4
                    | IntegerUnary::StoreLeI32x4
                    | IntegerUnary::StoreLeU32x4
                    | IntegerUnary::CastU16x8ToI16x8
                    | IntegerUnary::CastI16x8ToU16x8
                    | IntegerUnary::CastU32x4ToI32x4
                    | IntegerUnary::CastI32x4ToU32x4
                    | IntegerUnary::CastU64x2ToU8x16
                    | IntegerUnary::CastU8x16ToU64x2 => (16, Kind::PackedCopy128Reg),
                    IntegerUnary::ReduceAddU8x16
                    | IntegerUnary::ReduceMinU8x16
                    | IntegerUnary::ReduceMaxU8x16
                    | IntegerUnary::ReduceAddI16x8
                    | IntegerUnary::ReduceMinI16x8
                    | IntegerUnary::ReduceMaxI16x8
                    | IntegerUnary::ReduceMinU16x8
                    | IntegerUnary::ReduceMaxU16x8
                    | IntegerUnary::ReduceAddI32x4
                    | IntegerUnary::ReduceMinI32x4
                    | IntegerUnary::ReduceMaxI32x4
                    | IntegerUnary::ReduceMinU32x4
                    | IntegerUnary::ReduceMaxU32x4 => (
                        16,
                        Kind::PackedReduceIntReg {
                            op: packed_int_reduce_op(*operation)?,
                        },
                    ),
                    IntegerUnary::ShiftRightArithmeticI16x16 { .. }
                    | IntegerUnary::ShiftRightArithmeticI32x8 { .. }
                    | IntegerUnary::WidenU8x16ToI16x16
                    | IntegerUnary::WidenI16x8ToI32x8
                    | IntegerUnary::WidenU8x8ToI32x8
                    | IntegerUnary::WidenLowInLanesU8x32ToI16x16
                    | IntegerUnary::WidenHighInLanesU8x32ToI16x16
                    | IntegerUnary::LowHalfU8x32
                    | IntegerUnary::HighHalfU8x32
                    | IntegerUnary::LowHalfI16x16
                    | IntegerUnary::HighHalfI16x16
                    | IntegerUnary::LowHalfI32x8
                    | IntegerUnary::HighHalfI32x8
                    | IntegerUnary::ShiftRightLogicalI32x8 { .. }
                    | IntegerUnary::LoadLeI32x8
                    | IntegerUnary::BitcastI32x8ToU8x32
                    | IntegerUnary::ShiftLeftI16x16 { .. }
                    | IntegerUnary::ShiftRightLogicalI16x16 { .. }
                    | IntegerUnary::BitcastI16x16ToU8x32
                    | IntegerUnary::BitcastU8x32ToI16x16
                    | IntegerUnary::MovemaskU8x32
                    | IntegerUnary::AbsI8x32
                    | IntegerUnary::BitcastI8x32ToU8x32
                    | IntegerUnary::BitcastU8x32ToI8x32 => return None,
                }
            );
            (result, [Some((argument, input_bytes)), None, None], kind)
        }
        LegalizedScalarInstructionKind::PackedFloatBinary {
            result,
            operation,
            left,
            right,
        } => {
            let kind = map_register_kinds!(
                operation, FloatBinary => Kind;
                pairs: [
                    AddF32x4 => PackedAddF32x4Reg,
                    SubF32x4 => PackedSubF32x4Reg,
                    MulF32x4 => PackedMulF32x4Reg,
                    DivF32x4 => PackedDivF32x4Reg,
                    AddF64x2 => PackedAddF64x2Reg,
                    SubF64x2 => PackedSubF64x2Reg,
                    MulF64x2 => PackedMulF64x2Reg,
                    DivF64x2 => PackedDivF64x2Reg,
                    MinF32x4 => PackedMinF32x4Reg,
                    MaxF32x4 => PackedMaxF32x4Reg,
                    MinF64x2 => PackedMinF64x2Reg,
                    MaxF64x2 => PackedMaxF64x2Reg,
                    CmpEqF32x4 => PackedCmpEqF32x4Reg,
                    CmpLtF32x4 => PackedCmpLtF32x4Reg,
                    CmpLeF32x4 => PackedCmpLeF32x4Reg,
                    CmpEqF64x2 => PackedCmpEqF64x2Reg,
                    CmpLtF64x2 => PackedCmpLtF64x2Reg,
                    CmpLeF64x2 => PackedCmpLeF64x2Reg,
                ],
                extra: {
                    FloatBinary::AddF32x16
                    | FloatBinary::MulF32x16
                    | FloatBinary::AddF32x8
                    | FloatBinary::SubF32x8
                    | FloatBinary::MulF32x8
                    | FloatBinary::MinF32x8
                    | FloatBinary::MaxF32x8
                    | FloatBinary::ConcatPairF32x4ToF32x8
                    | FloatBinary::CmpEqF32x8
                    | FloatBinary::CmpLtF32x8
                    | FloatBinary::CmpLeF32x8 => return None,
                }
            );
            (result, [Some((left, 16)), Some((right, 16)), None], kind)
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            operation,
            source: argument,
        } => {
            let kind = map_register_kinds!(
                operation, FloatUnary => Kind;
                pairs: [
                    SqrtF32x4 => PackedSqrtF32x4Reg,
                    NegF32x4 => PackedNegF32x4Reg,
                    SqrtF64x2 => PackedSqrtF64x2Reg,
                    ConvertI32x4ToF32x4 => PackedConvertI32x4ToF32x4Reg,
                    ConvertF16x4ToF32x4 => PackedConvertF16x4ToF32x4Reg,
                    ConvertF32x4ToF16x4 => PackedConvertF32x4ToF16x4Reg,
                    ConvertF32x4ToI32x4Saturating => PackedConvertF32x4ToI32x4SaturatingReg,
                    AbsF32x4 => PackedAbsF32x4Reg,
                    AbsF64x2 => PackedAbsF64x2Reg,
                    NegF64x2 => PackedNegF64x2Reg,
                ],
                extra: {
                    FloatUnary::ShuffleF32x4 { control } => {
                        Kind::PackedShuffleU32x4Reg { control: *control }
                    }
                    FloatUnary::HsumF32x4
                    | FloatUnary::HminF32x4
                    | FloatUnary::HmaxF32x4
                    | FloatUnary::HsumF64x2
                    | FloatUnary::HminF64x2
                    | FloatUnary::HmaxF64x2 => Kind::PackedReduceFloatReg {
                        op: packed_float_reduce_op(*operation)?,
                    },
                    FloatUnary::LoadLeF32x4
                    | FloatUnary::StoreLeF32x4
                    | FloatUnary::LoadLeF64x2
                    | FloatUnary::StoreLeF64x2 => Kind::PackedCopy128Reg,
                    FloatUnary::ConvertF16x8ToF32x8
                    | FloatUnary::ConvertF32x8ToF16x8
                    | FloatUnary::SplatF32x8
                    | FloatUnary::HsumF32x8
                    | FloatUnary::ConvertF32x8ToI32x8Saturating
                    | FloatUnary::ConvertI32x8ToF32x8
                    | FloatUnary::LowHalfF32x8
                    | FloatUnary::HighHalfF32x8
                    | FloatUnary::NegF32x8 => return None,
                }
            );
            let bytes = if *operation == FloatUnary::ConvertF16x4ToF32x4 {
                8
            } else {
                16
            };
            (result, [Some((argument, bytes)), None, None], kind)
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            let kind = map_register_kinds!(
                operation, IntegerTernary => Kind;
                pairs: [
                    TableLookup2U8x16 => PackedTableLookup2U8x16Reg,
                    MulAddI16x8 => PackedMulAddI16x8Reg,
                    MulSubI16x8 => PackedMulSubI16x8Reg,
                    WidenMulAddU8x8ToU16x8 => PackedWidenMulAddU8x8ToU16x8Reg,
                    UdotAddU8x16ToU32x4 => PackedUdotAddU8x16ToU32x4Reg,
                    SdotAddI8x16ToI32x4 => PackedSdotAddI8x16ToI32x4Reg,
                    UsdotAddU8I8x16ToI32x4 => PackedUsdotAddU8I8x16ToI32x4Reg,
                ],
                rounds: PackedTernaryRoundReg::TernaryRound [
                    Sha256Rounds2, Sha256HashUpper, Sha256HashLower, Sha256Schedule1,
                    ExclusiveOr3, BitClearExclusiveOr,
                ],
                extra: {
                    IntegerTernary::SdotAddI8x32ToI32x8
                    | IntegerTernary::UsdotAddU8I8x64ToI32x16
                    | IntegerTernary::UsdotAddU8I8x32ToI32x8 => return None,
                }
            );
            let input_bytes = if *operation == IntegerTernary::WidenMulAddU8x8ToU16x8 {
                8
            } else {
                16
            };
            let inputs = [
                Some((first_operand, input_bytes)),
                Some((second_operand, input_bytes)),
                Some((third_operand, 16)),
            ];
            (result, inputs, kind)
        }
        LegalizedScalarInstructionKind::PackedFloatTernary {
            result,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            let kind = map_register_kinds!(
                operation, FloatTernary => Kind;
                pairs: [
                    FmaF32x4 => PackedFmaF32x4Reg,
                    FmaF64x2 => PackedFmaF64x2Reg,
                    BitSelectF32x4 => PackedBitSelectF32x4Reg,
                ],
                extra: {
                    FloatTernary::FmaF32x16
                    | FloatTernary::FmaF32x8
                    | FloatTernary::BitSelectF32x8 => return None,
                }
            );
            let inputs = [
                Some((first_operand, 16)),
                Some((second_operand, 16)),
                Some((third_operand, 16)),
            ];
            (result, inputs, kind)
        }
        _ => return None,
    };
    let key = keys.for_semantic(machine_semantic_kind(kind))?;
    Some(PackedOperation {
        result,
        inputs,
        kind,
        key,
    })
}

pub(super) fn is_structure_transpose(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::PackedDeinterleave3U8x16
            | SelectedInstructionKind::PackedInterleave3U8x16
            | SelectedInstructionKind::PackedDeinterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x8
    )
}

// A shared borrow can consume a resident vector when its complete extent
// matches the operand, including a projection onto a single vector chunk.
pub(crate) fn packed_consumer_admits_vector<'op>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    instruction: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
    target: semantic_vocabulary::PlaceId,
    target_bytes: u32,
    keys: &selected_instructions::SelectedConstraintKeys,
    target_env: target::NativeTarget,
    x86_features: target::X86FeatureSet,
) -> bool {
    let instruction = instruction.into();
    let Some(kind) = instruction.structural() else {
        return false;
    };
    // An eight-byte resident value need not have zeroes in the upper half.
    // Require the zero-extending load when those bits are part of the result.
    if matches!(
        *kind,
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: PackedIntegerUnaryOperation::LoadI16x4ZeroExtend,
            ..
        }
    ) || !packed_register_path_supported(target_env, x86_features, kind)
    {
        return false;
    }
    let check_arg = |arg: &terminal_psi::StructuralArgument, expected_bytes: u32| -> bool {
        if arg.place != target {
            return true;
        }
        arg.access == StructuralAccess::SharedBorrow
            && expected_bytes == target_bytes
            && (arg.path.is_empty()
                || super::super::vector_ssa::argument_projects_vector_chunk_bytes(
                    source,
                    arg,
                    expected_bytes,
                ))
    };
    let Some(operation) = packed_operation(kind, keys) else {
        return false;
    };
    operation.result.place != target
        && !is_structure_transpose(operation.kind)
        && operation
            .inputs
            .into_iter()
            .flatten()
            .all(|(argument, bytes)| check_arg(argument, bytes))
}

fn packed_int_reduce_op(
    operation: PackedIntegerUnaryOperation,
) -> Option<selected_instructions::PackedIntReduceOp> {
    use selected_instructions::PackedIntReduceOp as R;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over packed integer binary/unary operation catalog"
    )]
    Some(match operation {
        PackedIntegerUnaryOperation::ReduceAddU8x16 => R::AddU8x16,
        PackedIntegerUnaryOperation::ReduceMinU8x16 => R::MinU8x16,
        PackedIntegerUnaryOperation::ReduceMaxU8x16 => R::MaxU8x16,
        PackedIntegerUnaryOperation::ReduceAddI16x8 => R::AddI16x8,
        PackedIntegerUnaryOperation::ReduceMinI16x8 => R::MinI16x8,
        PackedIntegerUnaryOperation::ReduceMaxI16x8 => R::MaxI16x8,
        PackedIntegerUnaryOperation::ReduceMinU16x8 => R::MinU16x8,
        PackedIntegerUnaryOperation::ReduceMaxU16x8 => R::MaxU16x8,
        PackedIntegerUnaryOperation::ReduceAddI32x4 => R::AddI32x4,
        PackedIntegerUnaryOperation::ReduceMinI32x4 => R::MinI32x4,
        PackedIntegerUnaryOperation::ReduceMaxI32x4 => R::MaxI32x4,
        PackedIntegerUnaryOperation::ReduceMinU32x4 => R::MinU32x4,
        PackedIntegerUnaryOperation::ReduceMaxU32x4 => R::MaxU32x4,
        _ => return None,
    })
}

fn packed_float_reduce_op(
    operation: semantic_vocabulary::PackedFloatUnaryOperation,
) -> Option<selected_instructions::PackedFloatReduceOp> {
    use selected_instructions::PackedFloatReduceOp as R;
    use semantic_vocabulary::PackedFloatUnaryOperation as F;
    Some(match operation {
        F::HsumF32x4 => R::SumF32x4,
        F::HminF32x4 => R::MinF32x4,
        F::HmaxF32x4 => R::MaxF32x4,
        F::HsumF64x2 => R::SumF64x2,
        F::HminF64x2 => R::MinF64x2,
        F::HmaxF64x2 => R::MaxF64x2,
        F::SplatF32x8
        | F::HsumF32x8
        | F::SqrtF32x4
        | F::SqrtF64x2
        | F::ConvertI32x4ToF32x4
        | F::ConvertF16x4ToF32x4
        | F::ConvertF16x8ToF32x8
        | F::ConvertF32x4ToF16x4
        | F::ConvertF32x8ToF16x8
        | F::ConvertF32x4ToI32x4Saturating
        | F::NegF32x4
        | F::ShuffleF32x4 { .. }
        | F::AbsF32x4
        | F::AbsF64x2
        | F::NegF64x2
        | F::LoadLeF32x4
        | F::StoreLeF32x4
        | F::LoadLeF64x2
        | F::StoreLeF64x2
        | F::ConvertF32x8ToI32x8Saturating
        | F::ConvertI32x8ToF32x8
        | F::LowHalfF32x8
        | F::HighHalfF32x8
        | F::NegF32x8 => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::packed_register_path_supported;
    use legalized_operations::LegalizedScalarInstructionKind;
    use semantic_vocabulary::{
        PackedFloatTernaryOperation, PackedIntegerBinaryOperation, PlaceId, StructuralTypeId,
    };
    use target::{NativeTarget, X86FeatureSet, X86TargetFeature};
    use terminal_psi::{
        StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
    };

    fn dummy_result() -> StructuralOperationResult {
        StructuralOperationResult {
            place: PlaceId::new(1).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            claims: Vec::new().into(),
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
        }
    }

    fn dummy_arg(id: u64) -> StructuralArgument {
        StructuralArgument {
            place: PlaceId::new(id).unwrap(),
            access: StructuralAccess::SharedBorrow,
            path: Vec::new().into(),
        }
    }

    #[test]
    fn x86_packed_register_path_gates_on_available_features() {
        let min_i32x4 = LegalizedScalarInstructionKind::PackedIntegerBinary {
            result: dummy_result(),
            operation: PackedIntegerBinaryOperation::MinI32x4,
            left: dummy_arg(2),
            right: dummy_arg(3),
        };
        let fma_f32x4 = LegalizedScalarInstructionKind::PackedFloatTernary {
            result: dummy_result(),
            operation: PackedFloatTernaryOperation::FmaF32x4,
            a: dummy_arg(2),
            b: dummy_arg(3),
            c: dummy_arg(4),
        };
        let add_i16x8 = LegalizedScalarInstructionKind::PackedIntegerBinary {
            result: dummy_result(),
            operation: PackedIntegerBinaryOperation::WrappingAddI16x8,
            left: dummy_arg(2),
            right: dummy_arg(3),
        };
        let x64 = NativeTarget::windows_x64();
        let baseline = X86FeatureSet::EMPTY;
        let sse41 = X86FeatureSet::from_feature(X86TargetFeature::Sse4_1);
        let fma3 = X86FeatureSet::from_feature(X86TargetFeature::Fma3);
        let avx2 = X86FeatureSet::from_feature(X86TargetFeature::Avx2);

        // SSE2 baseline op is always admitted on x86-64.
        assert!(packed_register_path_supported(x64, baseline, &add_i16x8));
        // SSE4.1 `pminsd` requires SSE4.1 (or implying AVX2), never baseline SSE2.
        assert!(!packed_register_path_supported(x64, baseline, &min_i32x4));
        assert!(packed_register_path_supported(x64, sse41, &min_i32x4));
        assert!(packed_register_path_supported(x64, avx2, &min_i32x4));
        // FMA3 `vfmadd213ps` requires FMA3 specifically (not merely AVX2).
        assert!(!packed_register_path_supported(x64, baseline, &fma_f32x4));
        assert!(!packed_register_path_supported(x64, avx2, &fma_f32x4));
        assert!(packed_register_path_supported(x64, fma3, &fma_f32x4));
        // AArch64 NEON admits all packed register forms unconditionally.
        assert!(packed_register_path_supported(
            NativeTarget::macos_arm64(),
            baseline,
            &min_i32x4
        ));
    }

    #[test]
    fn selection_uses_register_forms_and_preserves_input_extents() {
        use selected_instructions::SelectedInstructionKind as Kind;
        use semantic_vocabulary::PackedIntegerUnaryOperation as Unary;
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment =
                register_environment::baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            for (operation, kind, bytes) in [
                (Unary::WidenU8x4ToI16x8, Kind::PackedWidenU8x8ToI16x8Reg, 4),
                (Unary::WidenU8x8ToI16x8, Kind::PackedWidenU8x8ToI16x8Reg, 8),
                (
                    Unary::NarrowI16x8ToU8x4Saturating,
                    Kind::PackedNarrowI16x8ToU8x8SaturatingReg,
                    16,
                ),
                (Unary::MovemaskU8x16, Kind::PackedMovemaskU8x16Reg, 16),
                (Unary::LoadLeU32x4, Kind::PackedCopy128Reg, 16),
                (
                    Unary::ShiftRightArithmeticI16x8 { count: 3 },
                    Kind::PackedShiftRightArithmeticI16x8Reg { count: 3 },
                    16,
                ),
            ] {
                let instruction = LegalizedScalarInstructionKind::PackedIntegerUnary {
                    result: dummy_result(),
                    operation,
                    source: dummy_arg(2),
                };
                let selected = super::packed_operation(&instruction, &keys).unwrap();
                assert_eq!(selected.kind, kind);
                assert!(matches!(selected.inputs, [Some((_, size)), None, None] if size == bytes));
            }
            for (operation, kind, bytes) in [
                (
                    PackedIntegerBinaryOperation::WrappingAddI16x8,
                    Kind::PackedAddI16x8Reg,
                    16,
                ),
                (
                    PackedIntegerBinaryOperation::CmpEqU8x16,
                    Kind::PackedCmpEqU8x16Reg,
                    16,
                ),
                (
                    PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8,
                    Kind::PackedWidenAddU8x8ToI16x8Reg,
                    8,
                ),
                (
                    PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8,
                    Kind::PackedWidenAddU8x8ToI16x8Reg,
                    16,
                ),
            ] {
                let instruction = LegalizedScalarInstructionKind::PackedIntegerBinary {
                    result: dummy_result(),
                    operation,
                    left: dummy_arg(2),
                    right: dummy_arg(3),
                };
                let selected = super::packed_operation(&instruction, &keys).unwrap();
                assert_eq!(selected.kind, kind);
                assert!(
                    matches!(selected.inputs, [Some((_, left)), Some((_, right)), None] if left == bytes && right == bytes)
                );
            }
        }
    }
}
