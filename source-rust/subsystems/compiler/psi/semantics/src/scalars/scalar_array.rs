// Classifies packed SIMD integer/float fixed-array operand and result types and resolves multi-dimensional scalar-array leaf paths and shapes.

use semantic_vocabulary::{ScalarType, StructuralTypeId};
use terminal_psi::{StructuralTypeDeclaration, StructuralTypeShape};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PackedArrayRole {
    Input,
    RightInput,
    ThirdInput,
    Result,
}

pub fn packed_integer_array_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    operation: semantic_vocabulary::PackedIntegerBinaryOperation,
    role: PackedArrayRole,
) -> Option<semantic_vocabulary::IntegerType> {
    use semantic_vocabulary::{IntegerSign, PackedIntegerBinaryOperation::*};
    let (sign, bits, lanes) = match (operation, role) {
        (
            AesEncryptRound | AesEncryptLastRound | AesDecryptRound | AesDecryptLastRound
            | AesEncryptAfterKey | AesDecryptAfterKey,
            _,
        ) => (IntegerSign::Unsigned, 8, 16),
        (Sha256Message1 | Sha256Message2, _) => (IntegerSign::Unsigned, 32, 4),
        (RotateAndExclusiveOr1, _) => (IntegerSign::Unsigned, 64, 2),
        (ClmulProductU64x2 { lanes: 4.. }, _) => return None,
        (
            WrappingAddU8x16
            | UnpackLowBytesU8x16
            | UnpackHighBytesU8x16
            | UnpackLowWordsU8x16
            | UnpackHighWordsU8x16
            | UnpackLowDoublewordsU8x16
            | UnpackHighDoublewordsU8x16
            | UnpackLowQuadwordsU8x16
            | UnpackHighQuadwordsU8x16
            | WrappingSubU8x16
            | MinU8x16
            | MaxU8x16
            | BitXorU64x2
            | ClmulStepU64x2
            | ClmulProductU64x2 { lanes: 0..=3 }
            | ShuffleBytesU8x16
            | BitOrU8x16
            | CmpEqU8x16
            | CmpGtI8x16
            | BitAndU8x16
            | BitAndNotU8x16
            | SaturatingAddU8x16
            | SaturatingSubU8x16
            | SaturatingAddI8x16
            | SaturatingSubI8x16
            | MinI8x16
            | MaxI8x16
            | AvgU8x16
            | AlignRightBytesU8x16 { count: 0..=15 },
            _,
        )
        | (
            UdotU8x16ToU32x4 | WidenAddLowU8x16ToI16x8 | WidenAddHighU8x16ToI16x8,
            PackedArrayRole::Input | PackedArrayRole::RightInput,
        )
        | (MulAddBytesU8x16I8x16SaturatingToI16x8, PackedArrayRole::Input)
        | (ConcatU8x8 | NarrowPairI16x8ToU8x16Saturating, PackedArrayRole::Result) => {
            (IntegerSign::Unsigned, 8, 16)
        }
        (
            ConcatU8x8 | WidenAddU8x8ToI16x8 | WidenMulU8x8ToU16x8,
            PackedArrayRole::Input | PackedArrayRole::RightInput,
        )
        | (AvgU8x8, _) => (IntegerSign::Unsigned, 8, 8),
        (
            WrappingAddU32x4
            | BitAndU32x4
            | BitAndNotU32x4
            | BitXorU32x4
            | BitOrU32x4
            | UnpackLowDoublewordsU32x4
            | UnpackHighDoublewordsU32x4
            | UnpackLowQuadwordsU32x4
            | UnpackHighQuadwordsU32x4
            | CmpEqU32x4
            | WrappingSubU32x4
            | MinU32x4
            | MaxU32x4,
            _,
        )
        | (UdotU8x16ToU32x4, PackedArrayRole::Result) => (IntegerSign::Unsigned, 32, 4),
        (WrappingAddU64x2 | WrappingSubU64x2 | CmpEqU64x2 | CmpGtI64x2, _) => {
            (IntegerSign::Unsigned, 64, 2)
        }
        (
            WrappingAddI32x4
            | WrappingMulI32x4
            | WrappingSubI32x4
            | CmpGtI32x4
            | MinI32x4
            | MaxI32x4
            | UnpackLowDoublewordsI32x4
            | UnpackHighDoublewordsI32x4
            | UnpackLowQuadwordsI32x4
            | UnpackHighQuadwordsI32x4
            | BitAndI32x4
            | BitAndNotI32x4
            | BitOrI32x4
            | BitXorI32x4,
            _,
        )
        | (MulAddWordsToI32x4, PackedArrayRole::Result)
        | (PackI32x4PairToI16x8Saturating, PackedArrayRole::Input | PackedArrayRole::RightInput) => {
            (IntegerSign::Signed, 32, 4)
        }
        (
            WrappingAddI16x8
            | WrappingSubI16x8
            | MinI16x8
            | CmpGtI16x8
            | BitAndI16x8
            | BitAndNotI16x8
            | BitOrI16x8
            | BitXorI16x8
            | AbsDiffI16x8
            | WrappingMulI16x8
            | MulHighI16x8
            | MulHighRoundScaleI16x8
            | MaxI16x8
            | CmpEqI16x8
            | SaturatingAddI16x8
            | SaturatingSubI16x8
            | SaturatingAddU16x8
            | SaturatingSubU16x8
            | MinU16x8
            | MaxU16x8
            | AvgU16x8
            | MulHighU16x8
            | ShiftLanesI16x8,
            _,
        )
        | (ShiftLanesU16x8, PackedArrayRole::RightInput)
        | (
            NarrowPairI16x8ToU8x16Saturating | MulAddWordsToI32x4,
            PackedArrayRole::Input | PackedArrayRole::RightInput,
        )
        | (
            PackI32x4PairToI16x8Saturating
            | WidenAddU8x8ToI16x8
            | WidenAddLowU8x16ToI16x8
            | WidenAddHighU8x16ToI16x8
            | MulAddBytesU8x16I8x16SaturatingToI16x8,
            PackedArrayRole::Result,
        ) => (IntegerSign::Signed, 16, 8),
        (ShuffleI16x8 { lanes }, _) if lanes.iter().all(|&index| index < 16) => {
            (IntegerSign::Signed, 16, 8)
        }
        (
            BitAndU16x8 | BitAndNotU16x8 | BitOrU16x8 | BitXorU16x8 | CmpGeU16x8 | CmpGtU16x8
            | SubHalvingU16x8,
            _,
        )
        | (ShiftLanesU16x8, PackedArrayRole::Input | PackedArrayRole::Result)
        | (WidenMulU8x8ToU16x8, PackedArrayRole::Result) => (IntegerSign::Unsigned, 16, 8),
        (BitAndI8x16 | BitAndNotI8x16 | BitOrI8x16 | BitXorI8x16, _)
        | (MulAddBytesU8x16I8x16SaturatingToI16x8, PackedArrayRole::RightInput) => {
            (IntegerSign::Signed, 8, 16)
        }
        (MulAddBytesU8x32I8x32SaturatingToI16x16, PackedArrayRole::RightInput) => {
            (IntegerSign::Signed, 8, 32)
        }
        (MulAddBytesU8x32I8x32SaturatingToI16x16, PackedArrayRole::Input) => {
            (IntegerSign::Unsigned, 8, 32)
        }
        (
            WrappingAddI16x16
            | WrappingSubI16x16
            | WrappingMulI16x16
            | MulHighI16x16
            | MulHighRoundScaleI16x16
            | UnpackLowWordsInLanesI16x16
            | UnpackHighWordsInLanesI16x16
            | UnpackLowDoublewordsInLanesI16x16
            | UnpackHighDoublewordsInLanesI16x16
            | UnpackLowQuadwordsInLanesI16x16
            | UnpackHighQuadwordsInLanesI16x16,
            _,
        )
        | (
            MulAddWordsI16x16ToI32x8
            | NarrowPairI16x16ToU8x32Saturating
            | NarrowPairInLanesI16x16ToU8x32Saturating,
            PackedArrayRole::Input | PackedArrayRole::RightInput,
        )
        | (
            PackI32x8PairToI16x16Saturating
            | PackI32x8PairInLanesToI16x16Saturating
            | BroadcastPairI16x4ToI16x16
            | MulAddBytesU8x32I8x32SaturatingToI16x16,
            PackedArrayRole::Result,
        )
        | (
            MinI16x16
            | MaxI16x16
            | BitOrI16x16
            | CmpGtI16x16
            | BitAndI16x16
            | BitAndNotI16x16
            | AbsDiffI16x16
            | Permute2x128I16x16 { .. },
            _,
        ) => (IntegerSign::Signed, 16, 16),
        (BroadcastPairI16x4ToI16x16, PackedArrayRole::Input | PackedArrayRole::RightInput) => {
            (IntegerSign::Signed, 16, 4)
        }
        (ConcatPairI16x8ToI16x16, PackedArrayRole::Input | PackedArrayRole::RightInput) => {
            (IntegerSign::Signed, 16, 8)
        }
        (ConcatPairI16x8ToI16x16, PackedArrayRole::Result) => (IntegerSign::Signed, 16, 16),
        (ConcatPairI32x4ToI32x8, PackedArrayRole::Input | PackedArrayRole::RightInput) => {
            (IntegerSign::Signed, 32, 4)
        }
        (ConcatPairI32x4ToI32x8, PackedArrayRole::Result) => (IntegerSign::Signed, 32, 8),
        (ConcatPairU8x16ToU8x32, PackedArrayRole::Input | PackedArrayRole::RightInput) => {
            (IntegerSign::Unsigned, 8, 16)
        }
        (
            WrappingAddI32x8
            | WrappingSubI32x8
            | WrappingMulI32x8
            | UnpackLowDwordsInLanesI32x8
            | UnpackHighDwordsInLanesI32x8
            | MinI32x8
            | MaxI32x8
            | BitAndI32x8
            | BitOrI32x8
            | PermuteVarI32x8,
            _,
        )
        | (MulAddWordsI16x16ToI32x8, PackedArrayRole::Result)
        | (
            PackI32x8PairToI16x16Saturating | PackI32x8PairInLanesToI16x16Saturating,
            PackedArrayRole::Input | PackedArrayRole::RightInput,
        ) => (IntegerSign::Signed, 32, 8),
        (
            NarrowPairI16x16ToU8x32Saturating
            | NarrowPairInLanesI16x16ToU8x32Saturating
            | ConcatPairU8x16ToU8x32,
            PackedArrayRole::Result,
        )
        | (
            WrappingAddU8x32
            | WrappingSubU8x32
            | SaturatingAddU8x32
            | SaturatingAddI8x32
            | SaturatingSubI8x32
            | MinI8x32
            | MaxI8x32
            | CmpGtI8x32
            | BitAndNotU8x32
            | SaturatingSubU8x32
            | BitXorU8x32
            | BitAndU8x32
            | BitOrU8x32
            | MinU8x32
            | MaxU8x32
            | ShuffleBytesU8x32
            | EqualU8x32
            | UnpackLowBytesInLanesU8x32
            | UnpackHighBytesInLanesU8x32
            | UnpackLowWordsInLanesU8x32
            | UnpackHighWordsInLanesU8x32
            | AlignRightBytesU8x32 { count: 0..=15 },
            _,
        ) => (IntegerSign::Unsigned, 8, 32),
        (
            WrappingAddU16x16 | WrappingSubU16x16 | WrappingMulU16x16 | SaturatingAddU16x16
            | SaturatingSubU16x16 | MinU16x16 | MaxU16x16 | CmpEqU16x16 | BitAndU16x16
            | BitOrU16x16 | BitXorU16x16,
            PackedArrayRole::Input | PackedArrayRole::RightInput | PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 16, 16),
        (CmpEqI64x4 | CmpGtI64x4, PackedArrayRole::Result) => (IntegerSign::Unsigned, 64, 4),
        (
            WrappingAddI64x4 | WrappingSubI64x4 | CmpEqI64x4 | CmpGtI64x4 | BitAndI64x4
            | BitOrI64x4 | BitXorI64x4,
            PackedArrayRole::Input | PackedArrayRole::RightInput,
        )
        | (
            WrappingAddI64x4 | WrappingSubI64x4 | BitAndI64x4 | BitOrI64x4 | BitXorI64x4,
            PackedArrayRole::Result,
        ) => (IntegerSign::Signed, 64, 4),
        (
            WrappingAddU16x32 | WrappingSubU16x32 | WrappingMulU16x32 | SaturatingAddU16x32
            | SaturatingSubU16x32 | MinU16x32 | MaxU16x32 | BitAndU16x32 | BitOrU16x32
            | BitXorU16x32,
            PackedArrayRole::Input | PackedArrayRole::RightInput | PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 16, 32),
        (
            WrappingAddI64x8 | WrappingSubI64x8 | BitAndI64x8 | BitOrI64x8 | BitXorI64x8,
            PackedArrayRole::Input | PackedArrayRole::RightInput | PackedArrayRole::Result,
        ) => (IntegerSign::Signed, 64, 8),
        (
            WrappingAddI8x64 | WrappingSubI8x64 | SaturatingAddI8x64 | SaturatingSubI8x64
            | MinI8x64 | MaxI8x64 | BitAndI8x64 | BitOrI8x64 | BitXorI8x64,
            PackedArrayRole::Input | PackedArrayRole::RightInput | PackedArrayRole::Result,
        ) => (IntegerSign::Signed, 8, 64),
        (ShuffleI16x8 { .. } | AlignRightBytesU8x16 { .. } | AlignRightBytesU8x32 { .. }, _)
        | (_, PackedArrayRole::ThirdInput) => return None,
    };
    packed_array_lane_type(types, root, sign, bits, lanes)
}

pub fn packed_integer_ternary_array_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    operation: semantic_vocabulary::PackedIntegerTernaryOperation,
    role: PackedArrayRole,
) -> Option<semantic_vocabulary::IntegerType> {
    use semantic_vocabulary::{IntegerSign, PackedIntegerTernaryOperation::*};
    let (sign, bits, lanes) = match (operation, role) {
        (Sha256Rounds2 | Sha256HashUpper | Sha256HashLower | Sha256Schedule1, _) => {
            (IntegerSign::Unsigned, 32, 4)
        }
        (ExclusiveOr3 | BitClearExclusiveOr, _) => (IntegerSign::Unsigned, 8, 16),
        (TableLookup2U8x16, _) => (IntegerSign::Unsigned, 8, 16),
        (MulAddI16x8 | MulSubI16x8, _) => (IntegerSign::Signed, 16, 8),
        (WidenMulAddU8x8ToU16x8, PackedArrayRole::Input | PackedArrayRole::RightInput) => {
            (IntegerSign::Unsigned, 8, 8)
        }
        (WidenMulAddU8x8ToU16x8, PackedArrayRole::ThirdInput | PackedArrayRole::Result) => {
            (IntegerSign::Unsigned, 16, 8)
        }
        (UdotAddU8x16ToU32x4, PackedArrayRole::Input | PackedArrayRole::RightInput) => {
            (IntegerSign::Unsigned, 8, 16)
        }
        (UdotAddU8x16ToU32x4, PackedArrayRole::ThirdInput | PackedArrayRole::Result) => {
            (IntegerSign::Unsigned, 32, 4)
        }
        (SdotAddI8x16ToI32x4, PackedArrayRole::Input | PackedArrayRole::RightInput) => {
            (IntegerSign::Signed, 8, 16)
        }
        (SdotAddI8x16ToI32x4, PackedArrayRole::ThirdInput | PackedArrayRole::Result) => {
            (IntegerSign::Signed, 32, 4)
        }
        (UsdotAddU8I8x16ToI32x4, PackedArrayRole::Input) => (IntegerSign::Unsigned, 8, 16),
        (UsdotAddU8I8x16ToI32x4, PackedArrayRole::RightInput) => (IntegerSign::Signed, 8, 16),
        (UsdotAddU8I8x16ToI32x4, PackedArrayRole::ThirdInput | PackedArrayRole::Result) => {
            (IntegerSign::Signed, 32, 4)
        }
        (SdotAddI8x32ToI32x8, PackedArrayRole::Input | PackedArrayRole::RightInput)
        | (UsdotAddU8I8x32ToI32x8, PackedArrayRole::RightInput) => (IntegerSign::Signed, 8, 32),
        (UsdotAddU8I8x64ToI32x16, PackedArrayRole::Input) => (IntegerSign::Unsigned, 8, 64),
        (UsdotAddU8I8x64ToI32x16, PackedArrayRole::RightInput) => (IntegerSign::Signed, 8, 64),
        (UsdotAddU8I8x64ToI32x16, PackedArrayRole::ThirdInput | PackedArrayRole::Result) => {
            (IntegerSign::Signed, 32, 16)
        }
        (UsdotAddU8I8x32ToI32x8, PackedArrayRole::Input) => (IntegerSign::Unsigned, 8, 32),
        (
            SdotAddI8x32ToI32x8 | UsdotAddU8I8x32ToI32x8,
            PackedArrayRole::ThirdInput | PackedArrayRole::Result,
        ) => (IntegerSign::Signed, 32, 8),
    };
    packed_array_lane_type(types, root, sign, bits, lanes)
}

pub fn packed_integer_unary_array_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    operation: semantic_vocabulary::PackedIntegerUnaryOperation,
    role: PackedArrayRole,
) -> Option<semantic_vocabulary::IntegerType> {
    use semantic_vocabulary::{IntegerSign, PackedIntegerUnaryOperation::*};
    let (sign, bits, lanes) = match (operation, role) {
        (AesMixColumns | AesInverseMixColumns, _) => (IntegerSign::Unsigned, 8, 16),
        (ShiftRightArithmeticI16x8 { count: 0..=15 } | AbsI16x8, _)
        | (
            LoadI16x4ZeroExtend | WidenU8x8ToI16x8 | WidenU8x4ToI16x8 | WidenDupU8x4ToI16x8
            | LoadLeI16x8 | CastU16x8ToI16x8,
            PackedArrayRole::Result,
        )
        | (
            NarrowI16x8ToU8x8Saturating
            | NarrowI16x8ToU8x4Saturating
            | WidenLowI16x8ToI32x4
            | WidenHighI16x8ToI32x4
            | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count: 0..=8 }
            | ReduceAddI16x8
            | ReduceMinI16x8
            | ReduceMaxI16x8
            | StoreLeI16x8
            | CastI16x8ToU16x8,
            PackedArrayRole::Input,
        ) => (IntegerSign::Signed, 16, 8),
        (LoadI16x4ZeroExtend | WidenI16x4ToI32x4, PackedArrayRole::Input)
        | (NarrowI32x4ToI16x4Saturating, PackedArrayRole::Result) => (IntegerSign::Signed, 16, 4),
        (
            ShiftRightArithmeticI32x4 { count: 0..=31 }
            | RoundingShiftRightArithmeticI32x4 { count: 0..=31 }
            | AbsI32x4,
            _,
        )
        | (
            WidenI16x4ToI32x4
            | WidenLowI16x8ToI32x4
            | WidenHighI16x8ToI32x4
            | LoadLeI32x4
            | CastU32x4ToI32x4,
            PackedArrayRole::Result,
        )
        | (
            NarrowI32x4ToI16x4Saturating
            | ReduceAddI32x4
            | ReduceMinI32x4
            | ReduceMaxI32x4
            | StoreLeI32x4
            | CastI32x4ToU32x4,
            PackedArrayRole::Input,
        ) => (IntegerSign::Signed, 32, 4),
        (AbsI8x16, PackedArrayRole::Input | PackedArrayRole::Result) => {
            (IntegerSign::Unsigned, 8, 16)
        }
        (WidenU8x8ToI16x8, PackedArrayRole::Input)
        | (
            NarrowI16x8ToU8x8Saturating
            | RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count: 0..=8 }
            | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count: 0..=8 },
            PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 8, 8),
        (
            RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count: 0..=8 }
            | ReduceMinU16x8
            | ReduceMaxU16x8
            | StoreLeU16x8
            | CastU16x8ToI16x8,
            PackedArrayRole::Input,
        )
        | (LoadLeU16x8 | CastI16x8ToU16x8, PackedArrayRole::Result) => {
            (IntegerSign::Unsigned, 16, 8)
        }
        (WidenU8x4ToI16x8 | WidenDupU8x4ToI16x8, PackedArrayRole::Input)
        | (NarrowI16x8ToU8x4Saturating, PackedArrayRole::Result) => (IntegerSign::Unsigned, 8, 4),
        (
            Deinterleave3U8x16 | Interleave3U8x16,
            PackedArrayRole::Input | PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 8, 48),
        (
            Deinterleave4U8x16 | Interleave4U8x16,
            PackedArrayRole::Input | PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 8, 64),
        (Interleave4U8x8, PackedArrayRole::Input | PackedArrayRole::Result) => {
            (IntegerSign::Unsigned, 8, 32)
        }
        (
            MovemaskU8x16 | LoadLeU32x4 | ReduceAddU8x16 | ReduceMinU8x16 | ReduceMaxU8x16
            | LoadLeI16x8 | LoadLeU16x8 | LoadLeI32x4 | CastU8x16ToU64x2,
            PackedArrayRole::Input,
        )
        | (
            StoreLeI16x8 | StoreLeU16x8 | StoreLeI32x4 | StoreLeU32x4 | CastU64x2ToU8x16,
            PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 8, 16),
        (
            MovemaskU32x4 | ReduceMinU32x4 | ReduceMaxU32x4 | StoreLeU32x4 | CastU32x4ToI32x4,
            PackedArrayRole::Input,
        ) => (IntegerSign::Unsigned, 32, 4),
        (MovemaskU64x2 | CastU64x2ToU8x16, PackedArrayRole::Input)
        | (CastU8x16ToU64x2, PackedArrayRole::Result) => (IntegerSign::Unsigned, 64, 2),
        (
            MovemaskU8x16 | MovemaskU8x32 | MovemaskU32x4 | MovemaskU64x2 | ReduceAddU8x16
            | ReduceMinU8x16 | ReduceMaxU8x16 | ReduceAddI16x8 | ReduceMinI16x8 | ReduceMaxI16x8
            | ReduceMinU16x8 | ReduceMaxU16x8 | ReduceAddI32x4 | ReduceMinI32x4 | ReduceMaxI32x4
            | ReduceMinU32x4 | ReduceMaxU32x4,
            PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 32, 1),
        (LoadLeU32x4 | CastI32x4ToU32x4, PackedArrayRole::Result) => (IntegerSign::Unsigned, 32, 4),
        (
            ShiftLeftU32x4 { count: 0..=31 }
            | ShiftRightLogicalU32x4 { count: 0..=31 }
            | ShuffleU32x4 { .. },
            PackedArrayRole::Input | PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 32, 4),
        (
            ShiftLeftI16x8 { count: 0..=15 } | ShiftRightLogicalI16x8 { count: 0..=15 },
            PackedArrayRole::Input | PackedArrayRole::Result,
        ) => (IntegerSign::Signed, 16, 8),
        (
            ShiftLeftU64x2 { count: 0..=63 } | ShiftRightLogicalU64x2 { count: 0..=63 },
            PackedArrayRole::Input | PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 64, 2),
        (
            ShiftLeftBytesU8x16 { count: 0..=15 } | ShiftRightBytesU8x16 { count: 0..=15 },
            PackedArrayRole::Input | PackedArrayRole::Result,
        ) => (IntegerSign::Unsigned, 8, 16),
        (
            ShiftLeftI32x4 { count: 0..=31 } | ShiftRightLogicalI32x4 { count: 0..=31 },
            PackedArrayRole::Input | PackedArrayRole::Result,
        ) => (IntegerSign::Signed, 32, 4),
        (
            ShiftRightArithmeticI16x16 { count: 0..=15 }
            | ShiftLeftI16x16 { count: 0..=15 }
            | ShiftRightLogicalI16x16 { count: 0..=15 },
            PackedArrayRole::Input | PackedArrayRole::Result,
        )
        | (
            WidenU8x16ToI16x16
            | WidenLowInLanesU8x32ToI16x16
            | WidenHighInLanesU8x32ToI16x16
            | BitcastU8x32ToI16x16,
            PackedArrayRole::Result,
        )
        | (BitcastI16x16ToU8x32 | LowHalfI16x16 | HighHalfI16x16, PackedArrayRole::Input) => {
            (IntegerSign::Signed, 16, 16)
        }
        (
            WidenLowInLanesU8x32ToI16x16
            | WidenHighInLanesU8x32ToI16x16
            | BitcastU8x32ToI16x16
            | MovemaskU8x32
            | LowHalfU8x32
            | HighHalfU8x32,
            PackedArrayRole::Input,
        )
        | (AbsI8x32, PackedArrayRole::Input | PackedArrayRole::Result)
        | (BitcastU8x32ToI8x32, PackedArrayRole::Input)
        | (BitcastI8x32ToU8x32, PackedArrayRole::Result)
        | (LoadLeI32x8, PackedArrayRole::Input)
        | (BitcastI32x8ToU8x32 | BitcastI16x16ToU8x32, PackedArrayRole::Result) => {
            (IntegerSign::Unsigned, 8, 32)
        }
        (BitcastI8x32ToU8x32, PackedArrayRole::Input)
        | (BitcastU8x32ToI8x32, PackedArrayRole::Result) => (IntegerSign::Signed, 8, 32),
        (LowHalfU8x32 | HighHalfU8x32, PackedArrayRole::Result) => (IntegerSign::Unsigned, 8, 16),
        (LowHalfI16x16 | HighHalfI16x16, PackedArrayRole::Result) => (IntegerSign::Signed, 16, 8),
        (LowHalfI32x8 | HighHalfI32x8, PackedArrayRole::Result) => (IntegerSign::Signed, 32, 4),
        (
            ShiftRightArithmeticI32x8 { count: 0..=31 } | ShiftRightLogicalI32x8 { count: 0..=31 },
            PackedArrayRole::Input | PackedArrayRole::Result,
        )
        | (WidenI16x8ToI32x8 | WidenU8x8ToI32x8, PackedArrayRole::Result)
        | (LoadLeI32x8, PackedArrayRole::Result)
        | (BitcastI32x8ToU8x32 | LowHalfI32x8 | HighHalfI32x8, PackedArrayRole::Input) => {
            (IntegerSign::Signed, 32, 8)
        }
        (WidenU8x16ToI16x16, PackedArrayRole::Input) => (IntegerSign::Unsigned, 8, 16),
        (WidenI16x8ToI32x8, PackedArrayRole::Input) => (IntegerSign::Signed, 16, 8),
        (WidenU8x8ToI32x8, PackedArrayRole::Input) => (IntegerSign::Unsigned, 8, 8),
        (
            ShiftRightArithmeticI16x8 { .. }
            | ShiftRightArithmeticI32x4 { .. }
            | RoundingShiftRightArithmeticI32x4 { .. }
            | ShiftLeftU32x4 { .. }
            | ShiftRightLogicalU32x4 { .. }
            | ShiftLeftI16x8 { .. }
            | ShiftRightLogicalI16x8 { .. }
            | ShiftLeftU64x2 { .. }
            | ShiftRightLogicalU64x2 { .. }
            | ShiftLeftBytesU8x16 { .. }
            | ShiftRightBytesU8x16 { .. }
            | ShiftLeftI32x4 { .. }
            | ShiftRightLogicalI32x4 { .. }
            | RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. }
            | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
            | ShiftRightArithmeticI16x16 { .. }
            | ShiftLeftI16x16 { .. }
            | ShiftRightLogicalI16x16 { .. }
            | ShiftRightArithmeticI32x8 { .. }
            | ShiftRightLogicalI32x8 { .. },
            _,
        )
        | (_, PackedArrayRole::RightInput | PackedArrayRole::ThirdInput) => return None,
    };
    packed_array_lane_type(types, root, sign, bits, lanes)
}

fn is_plain_packed_type(value_type: &StructuralTypeDeclaration) -> bool {
    value_type.is_copyable()
        && !value_type.owns_linear_claim
        && value_type.scalar_restriction.is_none()
        && value_type.requires.is_empty()
        && value_type.quotient_carrier.is_none()
        && value_type.nominal_cleanup.is_none()
}

/// Packed arithmetic constructs every bit in an unrestricted, one-dimensional array.
fn packed_array_lane_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    sign: semantic_vocabulary::IntegerSign,
    bits: u16,
    expected_lanes: u64,
) -> Option<semantic_vocabulary::IntegerType> {
    let array = crate::structural_declaration(types.clone(), root)?;
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = array.shape
    else {
        return None;
    };
    if length != expected_lanes || !is_plain_packed_type(array) {
        return None;
    }
    let leaf = crate::structural_declaration(types, element)?;
    let StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer)) = leaf.shape else {
        return None;
    };
    (integer.sign() == sign && integer.bits() == Some(bits) && is_plain_packed_type(leaf))
        .then_some(integer)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PackedFloatRole {
    FirstInput,
    SecondInput,
    ThirdInput,
    Result,
}

fn plain_float_array_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    expected_format: semantic_vocabulary::IeeeFloatFormat,
    expected_lanes: u64,
) -> Option<semantic_vocabulary::IeeeFloatFormat> {
    let array = crate::structural_declaration(types.clone(), root)?;
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = array.shape
    else {
        return None;
    };
    if length != expected_lanes || !is_plain_packed_type(array) {
        return None;
    }
    let leaf = crate::structural_declaration(types, element)?;
    let StructuralTypeShape::PrimitiveScalar(ScalarType::IeeeFloat(format)) = leaf.shape else {
        return None;
    };
    (format == expected_format && is_plain_packed_type(leaf)).then_some(format)
}

fn plain_f32_array_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    expected_lanes: u64,
) -> Option<semantic_vocabulary::IeeeFloatFormat> {
    plain_float_array_type(
        types,
        root,
        semantic_vocabulary::IeeeFloatFormat::Binary32,
        expected_lanes,
    )
}

fn plain_f64_array_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    expected_lanes: u64,
) -> Option<semantic_vocabulary::IeeeFloatFormat> {
    plain_float_array_type(
        types,
        root,
        semantic_vocabulary::IeeeFloatFormat::Binary64,
        expected_lanes,
    )
}

pub fn packed_float_array_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
) -> Option<semantic_vocabulary::IeeeFloatFormat> {
    plain_f32_array_type(types, root, 4)
}

pub fn packed_float_unary_operand_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    operation: semantic_vocabulary::PackedFloatUnaryOperation,
    role: PackedFloatRole,
) -> Option<ScalarType> {
    use semantic_vocabulary::PackedFloatUnaryOperation::*;
    match (operation, role) {
        (SplatF32x8, PackedFloatRole::FirstInput) => {
            plain_f32_array_type(types, root, 1).map(ScalarType::IeeeFloat)
        }
        (SplatF32x8, PackedFloatRole::Result) => {
            plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat)
        }
        (HsumF32x8, PackedFloatRole::FirstInput) => {
            plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat)
        }
        (HsumF32x8, PackedFloatRole::Result) => {
            plain_f32_array_type(types, root, 1).map(ScalarType::IeeeFloat)
        }
        (LowHalfF32x8 | HighHalfF32x8, PackedFloatRole::FirstInput) => {
            plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat)
        }
        (LowHalfF32x8 | HighHalfF32x8, PackedFloatRole::Result) => {
            plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat)
        }
        (NegF32x8, PackedFloatRole::FirstInput | PackedFloatRole::Result) => {
            plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat)
        }
        (
            SqrtF32x4 | NegF32x4 | AbsF32x4 | ShuffleF32x4 { .. },
            PackedFloatRole::FirstInput | PackedFloatRole::Result,
        ) => plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat),
        (
            SqrtF64x2 | AbsF64x2 | NegF64x2,
            PackedFloatRole::FirstInput | PackedFloatRole::Result,
        ) => plain_f64_array_type(types, root, 2).map(ScalarType::IeeeFloat),
        (HsumF32x4 | HminF32x4 | HmaxF32x4, PackedFloatRole::FirstInput) => {
            plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat)
        }
        (HsumF32x4 | HminF32x4 | HmaxF32x4, PackedFloatRole::Result) => {
            plain_f32_array_type(types, root, 1).map(ScalarType::IeeeFloat)
        }
        (HsumF64x2 | HminF64x2 | HmaxF64x2, PackedFloatRole::FirstInput) => {
            plain_f64_array_type(types, root, 2).map(ScalarType::IeeeFloat)
        }
        (HsumF64x2 | HminF64x2 | HmaxF64x2, PackedFloatRole::Result) => {
            plain_f64_array_type(types, root, 1).map(ScalarType::IeeeFloat)
        }
        (LoadLeF32x4 | LoadLeF64x2, PackedFloatRole::FirstInput)
        | (StoreLeF32x4 | StoreLeF64x2, PackedFloatRole::Result) => packed_array_lane_type(
            types,
            root,
            semantic_vocabulary::IntegerSign::Unsigned,
            8,
            16,
        )
        .map(ScalarType::Integer),
        (LoadLeF32x4, PackedFloatRole::Result) | (StoreLeF32x4, PackedFloatRole::FirstInput) => {
            plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat)
        }
        (LoadLeF64x2, PackedFloatRole::Result) | (StoreLeF64x2, PackedFloatRole::FirstInput) => {
            plain_f64_array_type(types, root, 2).map(ScalarType::IeeeFloat)
        }
        (ConvertF16x4ToF32x4, PackedFloatRole::FirstInput)
        | (ConvertF32x4ToF16x4, PackedFloatRole::Result) => packed_array_lane_type(
            types,
            root,
            semantic_vocabulary::IntegerSign::Unsigned,
            16,
            4,
        )
        .map(ScalarType::Integer),
        (ConvertF16x4ToF32x4, PackedFloatRole::Result)
        | (ConvertF32x4ToF16x4, PackedFloatRole::FirstInput) => {
            plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat)
        }
        (ConvertF16x8ToF32x8, PackedFloatRole::FirstInput)
        | (ConvertF32x8ToF16x8, PackedFloatRole::Result) => packed_array_lane_type(
            types,
            root,
            semantic_vocabulary::IntegerSign::Unsigned,
            16,
            8,
        )
        .map(ScalarType::Integer),
        (ConvertF16x8ToF32x8, PackedFloatRole::Result)
        | (ConvertF32x8ToF16x8, PackedFloatRole::FirstInput) => {
            plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat)
        }
        (ConvertI32x4ToF32x4, PackedFloatRole::FirstInput)
        | (ConvertF32x4ToI32x4Saturating, PackedFloatRole::Result) => {
            packed_array_lane_type(types, root, semantic_vocabulary::IntegerSign::Signed, 32, 4)
                .map(ScalarType::Integer)
        }
        (ConvertI32x8ToF32x8, PackedFloatRole::FirstInput)
        | (ConvertF32x8ToI32x8Saturating, PackedFloatRole::Result) => {
            packed_array_lane_type(types, root, semantic_vocabulary::IntegerSign::Signed, 32, 8)
                .map(ScalarType::Integer)
        }
        (ConvertI32x8ToF32x8, PackedFloatRole::Result)
        | (ConvertF32x8ToI32x8Saturating, PackedFloatRole::FirstInput) => {
            plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat)
        }
        (ConvertI32x4ToF32x4, PackedFloatRole::Result)
        | (ConvertF32x4ToI32x4Saturating, PackedFloatRole::FirstInput) => {
            plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat)
        }
        (_, PackedFloatRole::SecondInput | PackedFloatRole::ThirdInput) => None,
    }
}

pub fn packed_float_binary_operand_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    operation: semantic_vocabulary::PackedFloatBinaryOperation,
    role: PackedFloatRole,
) -> Option<ScalarType> {
    use semantic_vocabulary::PackedFloatBinaryOperation::*;
    match (operation, role) {
        (
            AddF32x4 | SubF32x4 | MulF32x4 | DivF32x4 | MinF32x4 | MaxF32x4,
            PackedFloatRole::FirstInput | PackedFloatRole::SecondInput | PackedFloatRole::Result,
        ) => plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat),
        (
            AddF64x2 | SubF64x2 | MulF64x2 | DivF64x2 | MinF64x2 | MaxF64x2,
            PackedFloatRole::FirstInput | PackedFloatRole::SecondInput | PackedFloatRole::Result,
        ) => plain_f64_array_type(types, root, 2).map(ScalarType::IeeeFloat),
        (
            AddF32x16 | MulF32x16,
            PackedFloatRole::FirstInput | PackedFloatRole::SecondInput | PackedFloatRole::Result,
        ) => plain_f32_array_type(types, root, 16).map(ScalarType::IeeeFloat),
        (
            AddF32x8 | SubF32x8 | MulF32x8 | MinF32x8 | MaxF32x8,
            PackedFloatRole::FirstInput | PackedFloatRole::SecondInput | PackedFloatRole::Result,
        ) => plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat),
        (ConcatPairF32x4ToF32x8, PackedFloatRole::FirstInput | PackedFloatRole::SecondInput) => {
            plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat)
        }
        (ConcatPairF32x4ToF32x8, PackedFloatRole::Result) => {
            plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat)
        }
        (
            CmpEqF32x8 | CmpLtF32x8 | CmpLeF32x8,
            PackedFloatRole::FirstInput | PackedFloatRole::SecondInput,
        ) => plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat),
        (CmpEqF32x8 | CmpLtF32x8 | CmpLeF32x8, PackedFloatRole::Result) => packed_array_lane_type(
            types,
            root,
            semantic_vocabulary::IntegerSign::Unsigned,
            32,
            8,
        )
        .map(ScalarType::Integer),
        (
            CmpEqF32x4 | CmpLtF32x4 | CmpLeF32x4,
            PackedFloatRole::FirstInput | PackedFloatRole::SecondInput,
        ) => plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat),
        (CmpEqF32x4 | CmpLtF32x4 | CmpLeF32x4, PackedFloatRole::Result) => packed_array_lane_type(
            types,
            root,
            semantic_vocabulary::IntegerSign::Unsigned,
            32,
            4,
        )
        .map(ScalarType::Integer),
        (
            CmpEqF64x2 | CmpLtF64x2 | CmpLeF64x2,
            PackedFloatRole::FirstInput | PackedFloatRole::SecondInput,
        ) => plain_f64_array_type(types, root, 2).map(ScalarType::IeeeFloat),
        (CmpEqF64x2 | CmpLtF64x2 | CmpLeF64x2, PackedFloatRole::Result) => packed_array_lane_type(
            types,
            root,
            semantic_vocabulary::IntegerSign::Unsigned,
            64,
            2,
        )
        .map(ScalarType::Integer),
        (_, PackedFloatRole::ThirdInput) => None,
    }
}

pub fn packed_float_ternary_operand_type<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    operation: semantic_vocabulary::PackedFloatTernaryOperation,
    role: PackedFloatRole,
) -> Option<ScalarType> {
    use semantic_vocabulary::PackedFloatTernaryOperation::*;
    match (operation, role) {
        (FmaF32x4, _) => plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat),
        (FmaF32x16, _) => plain_f32_array_type(types, root, 16).map(ScalarType::IeeeFloat),
        (FmaF32x8, _) => plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat),
        (FmaF64x2, _) => plain_f64_array_type(types, root, 2).map(ScalarType::IeeeFloat),
        (BitSelectF32x4, PackedFloatRole::FirstInput) => packed_array_lane_type(
            types,
            root,
            semantic_vocabulary::IntegerSign::Unsigned,
            32,
            4,
        )
        .map(ScalarType::Integer),
        (
            BitSelectF32x4,
            PackedFloatRole::SecondInput | PackedFloatRole::ThirdInput | PackedFloatRole::Result,
        ) => plain_f32_array_type(types, root, 4).map(ScalarType::IeeeFloat),
        (BitSelectF32x8, PackedFloatRole::FirstInput) => packed_array_lane_type(
            types,
            root,
            semantic_vocabulary::IntegerSign::Unsigned,
            32,
            8,
        )
        .map(ScalarType::Integer),
        (
            BitSelectF32x8,
            PackedFloatRole::SecondInput | PackedFloatRole::ThirdInput | PackedFloatRole::Result,
        ) => plain_f32_array_type(types, root, 8).map(ScalarType::IeeeFloat),
    }
}

pub fn scalar_array_leaf_path<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    ordinal: u64,
) -> Option<Vec<terminal_psi::StructuralPathSegment>> {
    let limit = types.clone().count();
    scalar_array_leaf_path_with(types, limit, root, ordinal)
}

pub(crate) fn scalar_array_leaf_path_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    ordinal: u64,
) -> Option<Vec<terminal_psi::StructuralPathSegment>> {
    scalar_array_leaf_path_with(types, types.len(), root, ordinal)
}

pub fn scalar_array_leaf_path_with<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    limit: usize,
    root: StructuralTypeId,
    mut ordinal: u64,
) -> Option<Vec<terminal_psi::StructuralPathSegment>> {
    let mut dimensions = Vec::new();
    let mut current = root;
    let mut leaf_count = Some(1_u64);
    let mut empty = false;
    let mut reached_leaf = false;
    for _ in 0..limit {
        match types.unique(current)?.shape {
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                dimensions.push(length);
                empty |= length == 0;
                leaf_count = leaf_count.and_then(|count| count.checked_mul(length));
                current = element;
            }
            StructuralTypeShape::PrimitiveScalar(_) if !dimensions.is_empty() => {
                reached_leaf = true;
                break;
            }
            _ => return None,
        }
    }
    if !reached_leaf {
        return None;
    }
    let count = if empty { 0 } else { leaf_count? };
    if ordinal >= count {
        return None;
    }
    if dimensions.len() == 1 {
        return Some(vec![terminal_psi::StructuralPathSegment::FixedIndex(
            ordinal,
        )]);
    }
    // Decompose the flat row-major `ordinal` from the innermost dimension outward,
    // then reverse to produce the outer-to-inner fixed-index path.
    let mut path = Vec::with_capacity(dimensions.len());
    for length in dimensions.into_iter().rev() {
        path.push(terminal_psi::StructuralPathSegment::FixedIndex(
            ordinal.checked_rem(length)?,
        ));
        ordinal = ordinal.checked_div(length)?;
    }
    path.reverse();
    Some(path)
}

pub fn scalar_array_leaf_shape<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
) -> Option<(ScalarType, u64)> {
    scalar_array_leaf_declaration(types, root).map(|(declaration, count)| {
        let StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape else {
            unreachable!()
        };
        (scalar, count)
    })
}

pub fn scalar_array_leaf_shape_indexed(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
) -> Option<(ScalarType, u64)> {
    scalar_array_leaf_declaration_with(types, types.types().len(), root).map(
        |(declaration, count)| {
            let StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape else {
                unreachable!()
            };
            (scalar, count)
        },
    )
}

pub fn scalar_array_leaf_declaration_indexed<'types>(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'types>,
    root: StructuralTypeId,
) -> Option<(&'types StructuralTypeDeclaration, u64)> {
    scalar_array_leaf_declaration_with(types, types.types().len(), root)
}

pub fn scalar_array_leaf_declaration<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
) -> Option<(&'types StructuralTypeDeclaration, u64)> {
    let limit = types.clone().count();
    scalar_array_leaf_declaration_with(types, limit, root)
}

pub(crate) fn scalar_array_leaf_declaration_with<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    limit: usize,
    root: StructuralTypeId,
) -> Option<(&'types StructuralTypeDeclaration, u64)> {
    let mut current = root;
    let mut leaf_count = Some(1_u64);
    let mut empty = false;
    let mut array = false;
    for _ in 0..limit {
        let declaration = types.unique(current)?;
        match declaration.shape {
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                array = true;
                empty |= length == 0;
                leaf_count = leaf_count.and_then(|count| count.checked_mul(length));
                current = element;
            }
            StructuralTypeShape::PrimitiveScalar(_) if array => {
                return Some((declaration, if empty { 0 } else { leaf_count? }));
            }
            _ => return None,
        }
    }
    None
}

/// Returns the primitive leaf declaration and extent application of a
/// one-dimensional fixed array whose length is a target-dependent scalar
/// application.
pub fn scalar_array_application_leaf<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
) -> Option<(
    &'types StructuralTypeDeclaration,
    semantic_vocabulary::ScalarApplicationId,
)> {
    let declaration = types.unique(root)?;
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Application(application),
    } = declaration.shape
    else {
        return None;
    };
    let leaf = types.unique(element)?;
    matches!(leaf.shape, StructuralTypeShape::PrimitiveScalar(_)).then_some((leaf, application))
}
