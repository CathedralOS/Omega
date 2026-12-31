// Select packed SIMD forms and check their operand widths and target features.

use super::super::*;
use selected_instructions::{PackedShuffleFastPattern, instructions::machine_semantic_kind};
use semantic_vocabulary::{PackedIntegerBinaryOperation, PackedIntegerUnaryOperation};

pub(super) fn packed_instruction_primitive(
    kind: &LegalizedScalarInstructionKind,
) -> Option<language_core::sealed_intrinsics::PackedIntegerPrimitive> {
    use language_core::sealed_intrinsics::PackedIntegerPrimitive as P;
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FB, PackedFloatTernaryOperation as FT,
        PackedFloatUnaryOperation as FU,
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match kind {
        LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
            Some(match operation {
                PackedIntegerBinaryOperation::WrappingAddI16x8 => P::WrappingAddI16x8,
                PackedIntegerBinaryOperation::WrappingSubI16x8 => P::WrappingSubI16x8,
                PackedIntegerBinaryOperation::ShuffleI16x8 { .. } => P::UnpackLowWords,
                PackedIntegerBinaryOperation::WrappingAddU8x16 => P::WrappingAddU8x16,
                PackedIntegerBinaryOperation::MinI16x8 => P::MinI16x8,
                PackedIntegerBinaryOperation::CmpGtI16x8 => P::CmpGtI16x8,
                PackedIntegerBinaryOperation::BitAndI16x8 => P::BitAndI16x8,
                PackedIntegerBinaryOperation::BitAndNotI16x8 => P::BitAndNotI16x8,
                PackedIntegerBinaryOperation::WrappingAddU32x4 => P::WrappingAddU32x4,
                PackedIntegerBinaryOperation::WrappingAddI32x4 => P::WrappingAddI32x4,
                PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => P::UdotU8x16ToU32x4,
                PackedIntegerBinaryOperation::BitXorU64x2 => P::BitXorU64x2,
                PackedIntegerBinaryOperation::ClmulStepU64x2 => P::ClmulStepU64x2,
                PackedIntegerBinaryOperation::AesEncryptRound => P::AesEncryptRound,
                PackedIntegerBinaryOperation::AesEncryptLastRound => P::AesEncryptLastRound,
                PackedIntegerBinaryOperation::AesDecryptRound => P::AesDecryptRound,
                PackedIntegerBinaryOperation::AesDecryptLastRound => P::AesDecryptLastRound,
                PackedIntegerBinaryOperation::AesEncryptAfterKey => P::AesEncryptAfterKey,
                PackedIntegerBinaryOperation::AesDecryptAfterKey => P::AesDecryptAfterKey,
                PackedIntegerBinaryOperation::Sha256Message1 => P::Sha256Message1,
                PackedIntegerBinaryOperation::Sha256Message2 => P::Sha256Message2,
                PackedIntegerBinaryOperation::RotateAndExclusiveOr1 => P::RotateAndExclusiveOr1,
                PackedIntegerBinaryOperation::ClmulProductU64x2 { .. } => P::Pclmulqdq,
                PackedIntegerBinaryOperation::AbsDiffI16x8 => P::AbsDiffI16x8,
                PackedIntegerBinaryOperation::WrappingMulI16x8 => P::WrappingMulI16x8,
                PackedIntegerBinaryOperation::MulHighI16x8 => P::MulHighI16x8,
                PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 => P::MulHighRoundScaleI16x8,
                PackedIntegerBinaryOperation::WrappingAddU64x2 => P::WrappingAddU64x2,
                PackedIntegerBinaryOperation::WrappingSubU64x2 => P::WrappingSubU64x2,
                PackedIntegerBinaryOperation::MaxI16x8 => P::MaxI16x8,
                PackedIntegerBinaryOperation::CmpEqI16x8 => P::CmpEqI16x8,
                PackedIntegerBinaryOperation::ShuffleBytesU8x16 => P::ShuffleBytesU8x16,
                PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. } => {
                    P::AlignRightBytesU8x16
                }
                PackedIntegerBinaryOperation::BitOrU8x16 => P::BitOrU8x16,
                PackedIntegerBinaryOperation::CmpEqU8x16 => P::CmpEqU8x16,
                PackedIntegerBinaryOperation::CmpGtI8x16 => P::CmpGtI8x16,
                PackedIntegerBinaryOperation::BitAndU8x16 => P::BitAndU8x16,
                PackedIntegerBinaryOperation::BitAndU32x4 => P::BitAndU32x4,
                PackedIntegerBinaryOperation::BitAndNotU32x4 => P::BitAndNotU32x4,
                PackedIntegerBinaryOperation::BitXorU32x4 => P::BitXorU32x4,
                PackedIntegerBinaryOperation::BitOrU32x4 => P::BitOrU32x4,
                PackedIntegerBinaryOperation::BitAndI32x4 => P::BitAndI32x4,
                PackedIntegerBinaryOperation::BitAndNotI32x4 => P::BitAndNotI32x4,
                PackedIntegerBinaryOperation::BitOrI32x4 => P::BitOrI32x4,
                PackedIntegerBinaryOperation::BitXorI32x4 => P::BitXorI32x4,
                PackedIntegerBinaryOperation::BitOrI16x8 => P::BitOrI16x8,
                PackedIntegerBinaryOperation::BitXorI16x8 => P::BitXorI16x8,
                PackedIntegerBinaryOperation::BitAndU16x8 => P::BitAndU16x8,
                PackedIntegerBinaryOperation::BitAndNotU16x8 => P::BitAndNotU16x8,
                PackedIntegerBinaryOperation::BitOrU16x8 => P::BitOrU16x8,
                PackedIntegerBinaryOperation::BitXorU16x8 => P::BitXorU16x8,
                PackedIntegerBinaryOperation::BitAndI8x16 => P::BitAndI8x16,
                PackedIntegerBinaryOperation::BitAndNotI8x16 => P::BitAndNotI8x16,
                PackedIntegerBinaryOperation::BitOrI8x16 => P::BitOrI8x16,
                PackedIntegerBinaryOperation::BitXorI8x16 => P::BitXorI8x16,
                PackedIntegerBinaryOperation::BitAndNotU8x16 => P::BitAndNotU8x16,
                PackedIntegerBinaryOperation::WrappingSubU8x16 => P::WrappingSubU8x16,
                PackedIntegerBinaryOperation::MinU8x16 => P::MinU8x16,
                PackedIntegerBinaryOperation::MaxU8x16 => P::MaxU8x16,
                PackedIntegerBinaryOperation::CmpEqU32x4 => P::CmpEqU32x4,
                PackedIntegerBinaryOperation::CmpGtI32x4 => P::CmpGtI32x4,
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 => {
                    P::UnpackLowDoublewordsU32x4
                }
                PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 => {
                    P::UnpackHighDoublewordsU32x4
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 => P::UnpackLowQuadwordsU32x4,
                PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 => {
                    P::UnpackHighQuadwordsU32x4
                }
                PackedIntegerBinaryOperation::UnpackLowBytesU8x16 => P::UnpackLowBytesU8x16,
                PackedIntegerBinaryOperation::UnpackHighBytesU8x16 => P::UnpackHighBytesU8x16,
                PackedIntegerBinaryOperation::UnpackLowWordsU8x16 => P::UnpackLowWordsU8x16,
                PackedIntegerBinaryOperation::UnpackHighWordsU8x16 => P::UnpackHighWordsU8x16,
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 => {
                    P::UnpackLowDoublewordsU8x16
                }
                PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 => {
                    P::UnpackHighDoublewordsU8x16
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 => P::UnpackLowQuadwordsU8x16,
                PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => {
                    P::UnpackHighQuadwordsU8x16
                }
                PackedIntegerBinaryOperation::WrappingMulI32x4 => P::WrappingMulI32x4,
                PackedIntegerBinaryOperation::WrappingSubI32x4 => P::WrappingSubI32x4,
                PackedIntegerBinaryOperation::WrappingSubU32x4 => P::WrappingSubU32x4,
                PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating => {
                    P::PackI32x4PairToI16x8Saturating
                }
                PackedIntegerBinaryOperation::ConcatU8x8 => P::ConcatU8x8,
                PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => P::WidenAddU8x8ToI16x8,
                PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => P::WidenAddLowU8x16ToI16x8,
                PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => {
                    P::WidenAddHighU8x16ToI16x8
                }
                PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 => P::WidenMulU8x8ToU16x8,
                PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating => {
                    P::NarrowPairI16x8ToU8x16Saturating
                }
                PackedIntegerBinaryOperation::SaturatingAddU8x16 => P::SaturatingAddU8x16,
                PackedIntegerBinaryOperation::SaturatingSubU8x16 => P::SaturatingSubU8x16,
                PackedIntegerBinaryOperation::SaturatingAddI8x16 => P::SaturatingAddI8x16,
                PackedIntegerBinaryOperation::SaturatingSubI8x16 => P::SaturatingSubI8x16,
                PackedIntegerBinaryOperation::SaturatingAddI16x8 => P::SaturatingAddI16x8,
                PackedIntegerBinaryOperation::SaturatingSubI16x8 => P::SaturatingSubI16x8,
                PackedIntegerBinaryOperation::SaturatingAddU16x8 => P::SaturatingAddU16x8,
                PackedIntegerBinaryOperation::SaturatingSubU16x8 => P::SaturatingSubU16x8,
                PackedIntegerBinaryOperation::MinI8x16 => P::MinI8x16,
                PackedIntegerBinaryOperation::MaxI8x16 => P::MaxI8x16,
                PackedIntegerBinaryOperation::MinU16x8 => P::MinU16x8,
                PackedIntegerBinaryOperation::MaxU16x8 => P::MaxU16x8,
                PackedIntegerBinaryOperation::MinI32x4 => P::MinI32x4,
                PackedIntegerBinaryOperation::MaxI32x4 => P::MaxI32x4,
                PackedIntegerBinaryOperation::MinU32x4 => P::MinU32x4,
                PackedIntegerBinaryOperation::MaxU32x4 => P::MaxU32x4,
                PackedIntegerBinaryOperation::AvgU8x16 | PackedIntegerBinaryOperation::AvgU8x8 => {
                    P::AvgU8x16
                }
                PackedIntegerBinaryOperation::AvgU16x8 => P::AvgU16x8,
                PackedIntegerBinaryOperation::MulHighU16x8 => P::MulHighU16x8,
                PackedIntegerBinaryOperation::MulAddWordsToI32x4 => P::MulAddWordsToI32x4,
                PackedIntegerBinaryOperation::CmpEqU64x2 => P::CmpEqU64x2,
                PackedIntegerBinaryOperation::CmpGtI64x2 => P::CmpGtI64x2,
                PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 => {
                    P::UnpackLowDoublewordsI32x4
                }
                PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 => {
                    P::UnpackHighDoublewordsI32x4
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 => P::UnpackLowQuadwordsI32x4,
                PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 => {
                    P::UnpackHighQuadwordsI32x4
                }
                PackedIntegerBinaryOperation::WrappingAddI16x16 => P::WrappingAddI16x16,
                PackedIntegerBinaryOperation::WrappingSubI16x16 => P::WrappingSubI16x16,
                PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 => {
                    P::MulAddWordsI16x16ToI32x8
                }
                PackedIntegerBinaryOperation::WrappingAddI32x8 => P::WrappingAddI32x8,
                PackedIntegerBinaryOperation::WrappingSubI32x8 => P::WrappingSubI32x8,
                PackedIntegerBinaryOperation::WrappingMulI32x8 => P::WrappingMulI32x8,
                PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating => {
                    P::PackI32x8PairToI16x16Saturating
                }
                PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating => {
                    P::NarrowPairI16x16ToU8x32Saturating
                }
                PackedIntegerBinaryOperation::WrappingAddU8x32 => P::WrappingAddU8x32,
                PackedIntegerBinaryOperation::WrappingSubU8x32 => P::WrappingSubU8x32,
                PackedIntegerBinaryOperation::SaturatingAddU8x32 => P::SaturatingAddU8x32,
                PackedIntegerBinaryOperation::SaturatingAddI8x32 => P::SaturatingAddI8x32,
                PackedIntegerBinaryOperation::WrappingAddU16x16 => P::WrappingAddU16x16,
                PackedIntegerBinaryOperation::WrappingSubU16x16 => P::WrappingSubU16x16,
                PackedIntegerBinaryOperation::WrappingMulU16x16 => P::WrappingMulU16x16,
                PackedIntegerBinaryOperation::SaturatingAddU16x16 => P::SaturatingAddU16x16,
                PackedIntegerBinaryOperation::SaturatingSubU16x16 => P::SaturatingSubU16x16,
                PackedIntegerBinaryOperation::MinU16x16 => P::MinU16x16,
                PackedIntegerBinaryOperation::MaxU16x16 => P::MaxU16x16,
                PackedIntegerBinaryOperation::CmpEqU16x16 => P::CmpEqU16x16,
                PackedIntegerBinaryOperation::BitAndU16x16 => P::BitAndU16x16,
                PackedIntegerBinaryOperation::BitOrU16x16 => P::BitOrU16x16,
                PackedIntegerBinaryOperation::BitXorU16x16 => P::BitXorU16x16,
                PackedIntegerBinaryOperation::WrappingAddI64x4 => P::WrappingAddI64x4,
                PackedIntegerBinaryOperation::WrappingSubI64x4 => P::WrappingSubI64x4,
                PackedIntegerBinaryOperation::CmpEqI64x4 => P::CmpEqI64x4,
                PackedIntegerBinaryOperation::CmpGtI64x4 => P::CmpGtI64x4,
                PackedIntegerBinaryOperation::BitAndI64x4 => P::BitAndI64x4,
                PackedIntegerBinaryOperation::BitOrI64x4 => P::BitOrI64x4,
                PackedIntegerBinaryOperation::BitXorI64x4 => P::BitXorI64x4,
                PackedIntegerBinaryOperation::WrappingAddU16x32 => P::WrappingAddU16x32,
                PackedIntegerBinaryOperation::WrappingSubU16x32 => P::WrappingSubU16x32,
                PackedIntegerBinaryOperation::WrappingMulU16x32 => P::WrappingMulU16x32,
                PackedIntegerBinaryOperation::SaturatingAddU16x32 => P::SaturatingAddU16x32,
                PackedIntegerBinaryOperation::SaturatingSubU16x32 => P::SaturatingSubU16x32,
                PackedIntegerBinaryOperation::MinU16x32 => P::MinU16x32,
                PackedIntegerBinaryOperation::MaxU16x32 => P::MaxU16x32,
                PackedIntegerBinaryOperation::BitAndU16x32 => P::BitAndU16x32,
                PackedIntegerBinaryOperation::BitOrU16x32 => P::BitOrU16x32,
                PackedIntegerBinaryOperation::BitXorU16x32 => P::BitXorU16x32,
                PackedIntegerBinaryOperation::WrappingAddI64x8 => P::WrappingAddI64x8,
                PackedIntegerBinaryOperation::WrappingSubI64x8 => P::WrappingSubI64x8,
                PackedIntegerBinaryOperation::BitAndI64x8 => P::BitAndI64x8,
                PackedIntegerBinaryOperation::BitOrI64x8 => P::BitOrI64x8,
                PackedIntegerBinaryOperation::BitXorI64x8 => P::BitXorI64x8,
                PackedIntegerBinaryOperation::WrappingAddI8x64 => P::WrappingAddI8x64,
                PackedIntegerBinaryOperation::WrappingSubI8x64 => P::WrappingSubI8x64,
                PackedIntegerBinaryOperation::SaturatingAddI8x64 => P::SaturatingAddI8x64,
                PackedIntegerBinaryOperation::SaturatingSubI8x64 => P::SaturatingSubI8x64,
                PackedIntegerBinaryOperation::MinI8x64 => P::MinI8x64,
                PackedIntegerBinaryOperation::MaxI8x64 => P::MaxI8x64,
                PackedIntegerBinaryOperation::BitAndI8x64 => P::BitAndI8x64,
                PackedIntegerBinaryOperation::BitOrI8x64 => P::BitOrI8x64,
                PackedIntegerBinaryOperation::BitXorI8x64 => P::BitXorI8x64,
                PackedIntegerBinaryOperation::SaturatingSubI8x32 => P::SaturatingSubI8x32,
                PackedIntegerBinaryOperation::MinI8x32 => P::MinI8x32,
                PackedIntegerBinaryOperation::MaxI8x32 => P::MaxI8x32,
                PackedIntegerBinaryOperation::CmpGtI8x32 => P::CmpGtI8x32,
                PackedIntegerBinaryOperation::BitAndNotU8x32 => P::BitAndNotU8x32,
                PackedIntegerBinaryOperation::SaturatingSubU8x32 => P::SaturatingSubU8x32,
                PackedIntegerBinaryOperation::BitXorU8x32 => P::BitXorU8x32,
                PackedIntegerBinaryOperation::BitAndU8x32 => P::BitAndU8x32,
                PackedIntegerBinaryOperation::BitOrU8x32 => P::BitOrU8x32,
                PackedIntegerBinaryOperation::MinU8x32 => P::MinU8x32,
                PackedIntegerBinaryOperation::ShuffleBytesU8x32 => P::ShuffleBytesU8x32,
                PackedIntegerBinaryOperation::MaxU8x32 => P::MaxU8x32,
                PackedIntegerBinaryOperation::EqualU8x32 => P::EqualU8x32,
                PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16 => {
                    P::UnpackLowWordsInLanesI16x16
                }
                PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16 => {
                    P::UnpackHighWordsInLanesI16x16
                }
                PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating => {
                    P::PackI32x8PairInLanesToI16x16Saturating
                }
                PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16 => {
                    P::UnpackLowDoublewordsInLanesI16x16
                }
                PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16 => {
                    P::UnpackHighDoublewordsInLanesI16x16
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16 => {
                    P::UnpackLowQuadwordsInLanesI16x16
                }
                PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 => {
                    P::UnpackHighQuadwordsInLanesI16x16
                }
                PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating => {
                    P::NarrowPairInLanesI16x16ToU8x32Saturating
                }
                PackedIntegerBinaryOperation::CmpGeU16x8 => P::CmpGeU16x8,
                PackedIntegerBinaryOperation::CmpGtU16x8 => P::CmpGtU16x8,
                PackedIntegerBinaryOperation::SubHalvingU16x8 => P::SubHalvingU16x8,
                PackedIntegerBinaryOperation::ShiftLanesI16x8 => P::ShiftLanesI16x8,
                PackedIntegerBinaryOperation::ShiftLanesU16x8 => P::ShiftLanesU16x8,
                PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 => {
                    P::BroadcastPairI16x4ToI16x16
                }
                PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32 => P::ConcatPairU8x16ToU8x32,
                PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16 => P::ConcatPairI16x8ToI16x16,
                PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 => P::ConcatPairI32x4ToI32x8,
                PackedIntegerBinaryOperation::WrappingMulI16x16 => P::WrappingMulI16x16,
                PackedIntegerBinaryOperation::MulHighI16x16 => P::MulHighI16x16,
                PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 => P::MulHighRoundScaleI16x16,
                PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 => {
                    P::MulAddBytesU8x16I8x16SaturatingToI16x8
                }
                PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
                    P::MulAddBytesU8x32I8x32SaturatingToI16x16
                }
                PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. } => {
                    P::AlignRightBytesU8x32
                }
                PackedIntegerBinaryOperation::Permute2x128I16x16 { .. } => P::Permute2x128I16x16,
                PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8 => {
                    P::UnpackLowDwordsInLanesI32x8
                }
                PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 => {
                    P::UnpackHighDwordsInLanesI32x8
                }
                PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32 => {
                    P::UnpackLowBytesInLanesU8x32
                }
                PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 => {
                    P::UnpackHighBytesInLanesU8x32
                }
                PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32 => {
                    P::UnpackLowWordsInLanesU8x32
                }
                PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 => {
                    P::UnpackHighWordsInLanesU8x32
                }
                PackedIntegerBinaryOperation::MinI32x8 => P::MinI32x8,
                PackedIntegerBinaryOperation::MaxI32x8 => P::MaxI32x8,
                PackedIntegerBinaryOperation::BitAndI32x8 => P::BitAndI32x8,
                PackedIntegerBinaryOperation::BitOrI32x8 => P::BitOrI32x8,
                PackedIntegerBinaryOperation::PermuteVarI32x8 => P::PermuteVarI32x8,
                PackedIntegerBinaryOperation::MinI16x16 => P::MinI16x16,
                PackedIntegerBinaryOperation::MaxI16x16 => P::MaxI16x16,
                PackedIntegerBinaryOperation::BitOrI16x16 => P::BitOrI16x16,
                PackedIntegerBinaryOperation::CmpGtI16x16 => P::CmpGtI16x16,
                PackedIntegerBinaryOperation::BitAndI16x16 => P::BitAndI16x16,
                PackedIntegerBinaryOperation::BitAndNotI16x16 => P::BitAndNotI16x16,
                PackedIntegerBinaryOperation::AbsDiffI16x16 => P::AbsDiffI16x16,
            })
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => {
            Some(match operation {
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } => P::ShiftRightI16x8,
                PackedIntegerUnaryOperation::WidenU8x8ToI16x8 => P::WidenU8x8ToI16x8,
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating => {
                    P::NarrowI16x8ToU8x8Saturating
                }
                PackedIntegerUnaryOperation::WidenU8x4ToI16x8 => P::WidenU8x4ToI16x8,
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating => {
                    P::NarrowI16x8ToU8x4Saturating
                }
                PackedIntegerUnaryOperation::AbsI16x8 => P::AbsI16x8,
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } => P::ShiftRightI32x4,
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } => P::ShiftLeftU32x4,
                PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } => {
                    P::ShiftRightLogicalU32x4
                }
                PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } => P::ShiftLeftI32x4,
                PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } => {
                    P::ShiftRightLogicalI32x4
                }
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                    ..
                } => P::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating,
                PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } => P::ShiftLeftI16x8,
                PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } => {
                    P::ShiftRightLogicalI16x8
                }
                PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } => P::ShiftLeftU64x2,
                PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } => {
                    P::ShiftRightLogicalU64x2
                }
                PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } => P::ShiftLeftBytesU8x16,
                PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } => P::ShiftRightBytesU8x16,
                PackedIntegerUnaryOperation::ShuffleU32x4 { .. } => P::ShuffleU32x4,
                PackedIntegerUnaryOperation::WidenI16x4ToI32x4 => P::WidenI16x4ToI32x4,
                PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => {
                    P::NarrowI32x4ToI16x4Saturating
                }
                PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 => P::WidenDupU8x4ToI16x8,
                PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } => {
                    P::RoundingShiftRightI32x4
                }
                PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 => P::WidenLowI16x8ToI32x4,
                PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 => P::WidenHighI16x8ToI32x4,
                PackedIntegerUnaryOperation::AbsI8x16 => P::AbsI8x16,
                PackedIntegerUnaryOperation::AbsI32x4 => P::AbsI32x4,
                PackedIntegerUnaryOperation::LoadLeU32x4 => P::LoadLeU32x4,
                PackedIntegerUnaryOperation::LoadI16x4ZeroExtend => P::LoadI16x4ZeroExtend,
                PackedIntegerUnaryOperation::Deinterleave3U8x16 => P::Deinterleave3U8x16,
                PackedIntegerUnaryOperation::Interleave3U8x16 => P::Interleave3U8x16,
                PackedIntegerUnaryOperation::Deinterleave4U8x16 => P::Deinterleave4U8x16,
                PackedIntegerUnaryOperation::Interleave4U8x16 => P::Interleave4U8x16,
                PackedIntegerUnaryOperation::Interleave4U8x8 => P::Interleave4U8x8,
                PackedIntegerUnaryOperation::MovemaskU8x16 => P::MovemaskU8x16,
                PackedIntegerUnaryOperation::MovemaskU32x4 => P::MovemaskU32x4,
                PackedIntegerUnaryOperation::MovemaskU64x2 => P::MovemaskU64x2,
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } => {
                    P::ShiftRightI16x16
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } => P::ShiftRightI32x8,
                PackedIntegerUnaryOperation::WidenU8x16ToI16x16 => P::WidenU8x16ToI16x16,
                PackedIntegerUnaryOperation::WidenI16x8ToI32x8 => P::WidenI16x8ToI32x8,
                PackedIntegerUnaryOperation::WidenU8x8ToI32x8 => P::WidenU8x8ToI32x8,
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating {
                    ..
                } => P::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating,
                PackedIntegerUnaryOperation::ReduceAddU8x16 => P::ReduceAddU8x16,
                PackedIntegerUnaryOperation::ReduceMinU8x16 => P::ReduceMinU8x16,
                PackedIntegerUnaryOperation::ReduceMaxU8x16 => P::ReduceMaxU8x16,
                PackedIntegerUnaryOperation::ReduceAddI16x8 => P::ReduceAddI16x8,
                PackedIntegerUnaryOperation::ReduceMinI16x8 => P::ReduceMinI16x8,
                PackedIntegerUnaryOperation::ReduceMaxI16x8 => P::ReduceMaxI16x8,
                PackedIntegerUnaryOperation::ReduceMinU16x8 => P::ReduceMinU16x8,
                PackedIntegerUnaryOperation::ReduceMaxU16x8 => P::ReduceMaxU16x8,
                PackedIntegerUnaryOperation::ReduceAddI32x4 => P::ReduceAddI32x4,
                PackedIntegerUnaryOperation::ReduceMinI32x4 => P::ReduceMinI32x4,
                PackedIntegerUnaryOperation::ReduceMaxI32x4 => P::ReduceMaxI32x4,
                PackedIntegerUnaryOperation::ReduceMinU32x4 => P::ReduceMinU32x4,
                PackedIntegerUnaryOperation::ReduceMaxU32x4 => P::ReduceMaxU32x4,
                PackedIntegerUnaryOperation::LoadLeI16x8 => P::LoadLeI16x8,
                PackedIntegerUnaryOperation::StoreLeI16x8 => P::StoreLeI16x8,
                PackedIntegerUnaryOperation::LoadLeU16x8 => P::LoadLeU16x8,
                PackedIntegerUnaryOperation::StoreLeU16x8 => P::StoreLeU16x8,
                PackedIntegerUnaryOperation::LoadLeI32x4 => P::LoadLeI32x4,
                PackedIntegerUnaryOperation::StoreLeI32x4 => P::StoreLeI32x4,
                PackedIntegerUnaryOperation::StoreLeU32x4 => P::StoreLeU32x4,
                PackedIntegerUnaryOperation::CastU16x8ToI16x8 => P::CastU16x8ToI16x8,
                PackedIntegerUnaryOperation::CastI16x8ToU16x8 => P::CastI16x8ToU16x8,
                PackedIntegerUnaryOperation::CastU32x4ToI32x4 => P::CastU32x4ToI32x4,
                PackedIntegerUnaryOperation::CastI32x4ToU32x4 => P::CastI32x4ToU32x4,
                PackedIntegerUnaryOperation::CastU64x2ToU8x16 => P::CastU64x2ToU8x16,
                PackedIntegerUnaryOperation::CastU8x16ToU64x2 => P::CastU8x16ToU64x2,
                PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 => {
                    P::WidenLowInLanesU8x32ToI16x16
                }
                PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 => {
                    P::WidenHighInLanesU8x32ToI16x16
                }
                PackedIntegerUnaryOperation::LowHalfU8x32 => P::LowHalfU8x32,
                PackedIntegerUnaryOperation::HighHalfU8x32 => P::HighHalfU8x32,
                PackedIntegerUnaryOperation::LowHalfI16x16 => P::LowHalfI16x16,
                PackedIntegerUnaryOperation::HighHalfI16x16 => P::HighHalfI16x16,
                PackedIntegerUnaryOperation::LowHalfI32x8 => P::LowHalfI32x8,
                PackedIntegerUnaryOperation::HighHalfI32x8 => P::HighHalfI32x8,
                PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } => {
                    P::ShiftRightLogicalI32x8
                }
                PackedIntegerUnaryOperation::LoadLeI32x8 => P::LoadLeI32x8,
                PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 => P::BitcastI32x8ToU8x32,
                PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } => P::ShiftLeftI16x16,
                PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } => {
                    P::ShiftRightLogicalI16x16
                }
                PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 => P::BitcastI16x16ToU8x32,
                PackedIntegerUnaryOperation::AesMixColumns => P::AesMixColumns,
                PackedIntegerUnaryOperation::AesInverseMixColumns => P::AesInverseMixColumns,
                PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 => P::BitcastU8x32ToI16x16,
                PackedIntegerUnaryOperation::MovemaskU8x32 => P::MovemaskU8x32,
                PackedIntegerUnaryOperation::AbsI8x32 => P::AbsI8x32,
                PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 => P::BitcastI8x32ToU8x32,
                PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 => P::BitcastU8x32ToI8x32,
            })
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
            Some(match operation {
                semantic_vocabulary::PackedIntegerTernaryOperation::Sha256Rounds2 => P::Sha256Rounds2,
                semantic_vocabulary::PackedIntegerTernaryOperation::Sha256HashUpper => P::Sha256HashUpper,
                semantic_vocabulary::PackedIntegerTernaryOperation::Sha256HashLower => P::Sha256HashLower,
                semantic_vocabulary::PackedIntegerTernaryOperation::Sha256Schedule1 => P::Sha256Schedule1,
                semantic_vocabulary::PackedIntegerTernaryOperation::ExclusiveOr3 => P::ExclusiveOr3,
                semantic_vocabulary::PackedIntegerTernaryOperation::BitClearExclusiveOr => P::BitClearExclusiveOr,
                semantic_vocabulary::PackedIntegerTernaryOperation::TableLookup2U8x16 => {
                    P::TableLookup2U8x16
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8 => P::MulAddI16x8,
                semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8 => P::MulSubI16x8,
                semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8 => {
                    P::WidenMulAddU8x8ToU16x8
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4 => {
                    P::UdotAddU8x16ToU32x4
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4 => {
                    P::SdotAddI8x16ToI32x4
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8 => P::SdotAddI8x32ToI32x8,
                semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8 => P::UsdotAddU8I8x32ToI32x8,
                semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16 => P::UsdotAddU8I8x64ToI32x16,
                semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4 => {
                    P::UsdotAddU8I8x16ToI32x4
                }
            })
        }
        LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
            Some(match operation {
                FB::AddF32x4 => P::AddF32x4,
                FB::SubF32x4 => P::SubF32x4,
                FB::MulF32x4 => P::MulF32x4,
                FB::DivF32x4 => P::DivF32x4,
                FB::AddF64x2 => P::AddF64x2,
                FB::SubF64x2 => P::SubF64x2,
                FB::MulF64x2 => P::MulF64x2,
                FB::DivF64x2 => P::DivF64x2,
                FB::CmpEqF32x4 => P::CmpEqF32x4,
                FB::CmpLtF32x4 => P::CmpLtF32x4,
                FB::CmpLeF32x4 => P::CmpLeF32x4,
                FB::CmpEqF64x2 => P::CmpEqF64x2,
                FB::CmpLtF64x2 => P::CmpLtF64x2,
                FB::CmpLeF64x2 => P::CmpLeF64x2,
                FB::MinF32x4 => P::MinF32x4,
                FB::MaxF32x4 => P::MaxF32x4,
                FB::MinF64x2 => P::MinF64x2,
                FB::MaxF64x2 => P::MaxF64x2,
                FB::AddF32x8 => P::AddF32x8,
                FB::AddF32x16 => P::AddF32x16,
                FB::SubF32x8 => P::SubF32x8,
                FB::MulF32x8 => P::MulF32x8,
                FB::MulF32x16 => P::MulF32x16,
                FB::MinF32x8 => P::MinF32x8,
                FB::MaxF32x8 => P::MaxF32x8,
                FB::ConcatPairF32x4ToF32x8 => P::ConcatPairF32x4ToF32x8,
                FB::CmpEqF32x8 => P::CmpEqF32x8,
                FB::CmpLtF32x8 => P::CmpLtF32x8,
                FB::CmpLeF32x8 => P::CmpLeF32x8,
            })
        }
        LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
            Some(match operation {
                FU::SqrtF32x4 => P::SqrtF32x4,
                FU::NegF32x4 => P::NegF32x4,
                FU::ShuffleF32x4 { .. } => P::ShuffleF32x4,
                FU::SqrtF64x2 => P::SqrtF64x2,
                FU::ConvertI32x4ToF32x4 => P::ConvertI32x4ToF32x4,
                FU::ConvertF16x4ToF32x4 => P::ConvertF16x4ToF32x4,
                FU::ConvertF32x4ToF16x4 => P::ConvertF32x4ToF16x4,
                FU::ConvertF16x8ToF32x8 => P::ConvertF16x8ToF32x8,
                FU::ConvertF32x8ToF16x8 => P::ConvertF32x8ToF16x8,
                FU::ConvertF32x4ToI32x4Saturating => P::ConvertF32x4ToI32x4Saturating,
                FU::SplatF32x8 => P::SplatF32x8,
                FU::HsumF32x8 => P::HsumF32x8,
                FU::AbsF32x4 => P::AbsF32x4,
                FU::AbsF64x2 => P::AbsF64x2,
                FU::NegF64x2 => P::NegF64x2,
                FU::HsumF32x4 => P::HsumF32x4,
                FU::HminF32x4 => P::HminF32x4,
                FU::HmaxF32x4 => P::HmaxF32x4,
                FU::HsumF64x2 => P::HsumF64x2,
                FU::HminF64x2 => P::HminF64x2,
                FU::HmaxF64x2 => P::HmaxF64x2,
                FU::LoadLeF32x4 => P::LoadLeF32x4,
                FU::StoreLeF32x4 => P::StoreLeF32x4,
                FU::LoadLeF64x2 => P::LoadLeF64x2,
                FU::StoreLeF64x2 => P::StoreLeF64x2,
                FU::ConvertF32x8ToI32x8Saturating => P::ConvertF32x8ToI32x8Saturating,
                FU::ConvertI32x8ToF32x8 => P::ConvertI32x8ToF32x8,
                FU::LowHalfF32x8 => P::LowHalfF32x8,
                FU::HighHalfF32x8 => P::HighHalfF32x8,
                FU::NegF32x8 => P::NegF32x8,
            })
        }
        LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => {
            Some(match operation {
                FT::FmaF32x4 => P::FmaF32x4,
                FT::FmaF64x2 => P::FmaF64x2,
                FT::BitSelectF32x4 => P::BitSelectF32x4,
                FT::FmaF32x8 => P::FmaF32x8,
                FT::FmaF32x16 => P::FmaF32x16,
                FT::BitSelectF32x8 => P::BitSelectF32x8,
            })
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
            let kind = match operation {
                IntegerBinary::WrappingAddI16x8 => Kind::PackedAddI16x8Reg,
                IntegerBinary::WrappingSubI16x8 => Kind::PackedSubI16x8Reg,
                IntegerBinary::ShuffleI16x8 { lanes } => {
                    if PackedShuffleFastPattern::from_lanes(*lanes).is_some() {
                        Kind::PackedShuffleI16x8Reg { lanes: *lanes }
                    } else {
                        Kind::PackedShuffleGeneralI16x8Reg { lanes: *lanes }
                    }
                }
                IntegerBinary::WrappingAddU8x16 => Kind::PackedAddU8x16Reg,
                IntegerBinary::MinI16x8 => Kind::PackedMinI16x8Reg,
                IntegerBinary::CmpGtI16x8 => Kind::PackedCmpGtI16x8Reg,
                IntegerBinary::BitAndI16x8 => Kind::PackedBitAndI16x8Reg,
                IntegerBinary::BitAndNotI16x8 => Kind::PackedBitAndNotI16x8Reg,
                IntegerBinary::WrappingAddU32x4 => Kind::PackedAddU32x4Reg,
                IntegerBinary::UdotU8x16ToU32x4 => Kind::PackedUdotU8x16ToU32x4Reg,
                IntegerBinary::BitXorU64x2 => Kind::PackedBitXorU64x2Reg,
                IntegerBinary::ClmulStepU64x2 => Kind::PackedClmulStepU64x2Reg,
                IntegerBinary::AesEncryptRound => Kind::PackedBinaryRoundReg {
                    round: selected_instructions::PackedBinaryRound::AesEncryptRound,
                },
                IntegerBinary::AesEncryptLastRound => Kind::PackedBinaryRoundReg {
                    round: selected_instructions::PackedBinaryRound::AesEncryptLastRound,
                },
                IntegerBinary::AesDecryptRound => Kind::PackedBinaryRoundReg {
                    round: selected_instructions::PackedBinaryRound::AesDecryptRound,
                },
                IntegerBinary::AesDecryptLastRound => Kind::PackedBinaryRoundReg {
                    round: selected_instructions::PackedBinaryRound::AesDecryptLastRound,
                },
                IntegerBinary::AesEncryptAfterKey => Kind::PackedBinaryRoundReg {
                    round: selected_instructions::PackedBinaryRound::AesEncryptAfterKey,
                },
                IntegerBinary::AesDecryptAfterKey => Kind::PackedBinaryRoundReg {
                    round: selected_instructions::PackedBinaryRound::AesDecryptAfterKey,
                },
                IntegerBinary::Sha256Message1 => Kind::PackedBinaryRoundReg {
                    round: selected_instructions::PackedBinaryRound::Sha256Message1,
                },
                IntegerBinary::Sha256Message2 => Kind::PackedBinaryRoundReg {
                    round: selected_instructions::PackedBinaryRound::Sha256Message2,
                },
                IntegerBinary::RotateAndExclusiveOr1 => Kind::PackedBinaryRoundReg {
                    round: selected_instructions::PackedBinaryRound::RotateAndExclusiveOr1,
                },
                IntegerBinary::ClmulProductU64x2 { lanes } => {
                    Kind::PackedClmulProductU64x2Reg { lanes: *lanes }
                }
                IntegerBinary::AbsDiffI16x8 => Kind::PackedAbsDiffI16x8Reg,
                IntegerBinary::WrappingMulI16x8 => Kind::PackedMulI16x8Reg,
                IntegerBinary::MulHighI16x8 => Kind::PackedMulHighI16x8Reg,
                IntegerBinary::MulHighRoundScaleI16x8 => Kind::PackedMulHighRoundScaleI16x8Reg,
                IntegerBinary::WrappingAddU64x2 => Kind::PackedAddU64x2Reg,
                IntegerBinary::WrappingSubU64x2 => Kind::PackedSubU64x2Reg,
                IntegerBinary::MaxI16x8 => Kind::PackedMaxI16x8Reg,
                IntegerBinary::CmpEqI16x8 => Kind::PackedCmpEqI16x8Reg,
                IntegerBinary::SaturatingAddU8x16 => Kind::PackedSaturatingAddU8x16Reg,
                IntegerBinary::SaturatingSubU8x16 => Kind::PackedSaturatingSubU8x16Reg,
                IntegerBinary::SaturatingAddI8x16 => Kind::PackedSaturatingAddI8x16Reg,
                IntegerBinary::SaturatingSubI8x16 => Kind::PackedSaturatingSubI8x16Reg,
                IntegerBinary::SaturatingAddI16x8 => Kind::PackedSaturatingAddI16x8Reg,
                IntegerBinary::SaturatingSubI16x8 => Kind::PackedSaturatingSubI16x8Reg,
                IntegerBinary::SaturatingAddU16x8 => Kind::PackedSaturatingAddU16x8Reg,
                IntegerBinary::SaturatingSubU16x8 => Kind::PackedSaturatingSubU16x8Reg,
                IntegerBinary::MinI8x16 => Kind::PackedMinI8x16Reg,
                IntegerBinary::MaxI8x16 => Kind::PackedMaxI8x16Reg,
                IntegerBinary::MinU16x8 => Kind::PackedMinU16x8Reg,
                IntegerBinary::MaxU16x8 => Kind::PackedMaxU16x8Reg,
                IntegerBinary::MinI32x4 => Kind::PackedMinI32x4Reg,
                IntegerBinary::MaxI32x4 => Kind::PackedMaxI32x4Reg,
                IntegerBinary::MinU32x4 => Kind::PackedMinU32x4Reg,
                IntegerBinary::MaxU32x4 => Kind::PackedMaxU32x4Reg,
                IntegerBinary::AvgU8x16 | IntegerBinary::AvgU8x8 => Kind::PackedAvgU8x16Reg,
                IntegerBinary::AvgU16x8 => Kind::PackedAvgU16x8Reg,
                IntegerBinary::MulHighU16x8 => Kind::PackedMulHighU16x8Reg,
                IntegerBinary::MulAddWordsToI32x4 => Kind::PackedMulAddWordsToI32x4Reg,
                IntegerBinary::MulAddBytesU8x16I8x16SaturatingToI16x8 => {
                    Kind::PackedMulAddBytesU8I8SatToI16x8Reg
                }
                IntegerBinary::CmpEqU64x2 => Kind::PackedCmpEqU64x2Reg,
                IntegerBinary::CmpGtI64x2 => Kind::PackedCmpGtI64x2Reg,
                IntegerBinary::ShuffleBytesU8x16 => Kind::PackedTblU8x16Reg,
                IntegerBinary::AlignRightBytesU8x16 { count } => {
                    Kind::PackedAlignRightBytesU8x16Reg { count: *count }
                }
                IntegerBinary::BitOrU8x16 => Kind::PackedBitOrU8x16Reg,
                IntegerBinary::CmpEqU8x16 => Kind::PackedCmpEqU8x16Reg,
                IntegerBinary::CmpGtI8x16 => Kind::PackedCmpGtI8x16Reg,
                IntegerBinary::BitAndU8x16 => Kind::PackedBitAndU8x16Reg,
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
                IntegerBinary::WrappingSubU8x16 => Kind::PackedSubU8x16Reg,
                IntegerBinary::MinU8x16 => Kind::PackedMinU8x16Reg,
                IntegerBinary::MaxU8x16 => Kind::PackedMaxU8x16Reg,
                IntegerBinary::CmpEqU32x4 => Kind::PackedCmpEqU32x4Reg,
                IntegerBinary::CmpGtI32x4 => Kind::PackedCmpGtI32x4Reg,
                IntegerBinary::UnpackLowBytesU8x16 => Kind::PackedUnpackLowBytesU8x16Reg,
                IntegerBinary::UnpackHighBytesU8x16 => Kind::PackedUnpackHighBytesU8x16Reg,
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
                IntegerBinary::WrappingAddI32x4 => Kind::PackedAddU32x4Reg,
                IntegerBinary::WrappingMulI32x4 => Kind::PackedMulI32x4Reg,
                IntegerBinary::WrappingSubI32x4 | IntegerBinary::WrappingSubU32x4 => {
                    Kind::PackedSubI32x4Reg
                }
                IntegerBinary::PackI32x4PairToI16x8Saturating => {
                    Kind::PackedPackI32x4PairToI16x8SaturatingReg
                }
                IntegerBinary::ConcatU8x8 => Kind::PackedConcatU8x8Reg,
                IntegerBinary::WidenAddU8x8ToI16x8 | IntegerBinary::WidenAddLowU8x16ToI16x8 => {
                    Kind::PackedWidenAddU8x8ToI16x8Reg
                }
                IntegerBinary::WidenAddHighU8x16ToI16x8 => Kind::PackedWidenAddHighU8x16ToI16x8Reg,
                IntegerBinary::WidenMulU8x8ToU16x8 => Kind::PackedWidenMulU8x8ToU16x8Reg,
                IntegerBinary::CmpGeU16x8 => Kind::PackedCmpGeU16x8Reg,
                IntegerBinary::CmpGtU16x8 => Kind::PackedCmpGtU16x8Reg,
                IntegerBinary::SubHalvingU16x8 => Kind::PackedSubHalvingU16x8Reg,
                IntegerBinary::ShiftLanesI16x8 => Kind::PackedShiftLanesI16x8Reg,
                IntegerBinary::ShiftLanesU16x8 => Kind::PackedShiftLanesU16x8Reg,
                IntegerBinary::NarrowPairI16x8ToU8x16Saturating => {
                    Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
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
            };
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
            source: arg,
        } => {
            let (input_bytes, kind) = match operation {
                IntegerUnary::ShiftRightArithmeticI16x8 { count } => (
                    16,
                    Kind::PackedShiftRightArithmeticI16x8Reg { count: *count },
                ),
                IntegerUnary::AesMixColumns => (
                    16,
                    Kind::PackedUnaryRoundReg {
                        round: selected_instructions::PackedUnaryRound::AesMixColumns,
                    },
                ),
                IntegerUnary::AesInverseMixColumns => (
                    16,
                    Kind::PackedUnaryRoundReg {
                        round: selected_instructions::PackedUnaryRound::AesInverseMixColumns,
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
                IntegerUnary::ShiftRightArithmeticI32x4 { count } => (
                    16,
                    Kind::PackedShiftRightArithmeticI32x4Reg { count: *count },
                ),
                IntegerUnary::ShiftLeftU32x4 { count } | IntegerUnary::ShiftLeftI32x4 { count } => {
                    (16, Kind::PackedShiftLeftU32x4Reg { count: *count })
                }
                IntegerUnary::ShiftRightLogicalU32x4 { count }
                | IntegerUnary::ShiftRightLogicalI32x4 { count } => {
                    (16, Kind::PackedShiftRightLogicalU32x4Reg { count: *count })
                }
                IntegerUnary::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count } => (
                    16,
                    Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg {
                        count: *count,
                    },
                ),
                IntegerUnary::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count } => (
                    16,
                    Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                        count: *count,
                    },
                ),
                IntegerUnary::ShiftLeftI16x8 { count } => {
                    (16, Kind::PackedShiftLeftI16x8Reg { count: *count })
                }
                IntegerUnary::ShiftRightLogicalI16x8 { count } => {
                    (16, Kind::PackedShiftRightLogicalI16x8Reg { count: *count })
                }
                IntegerUnary::ShiftLeftU64x2 { count } => {
                    (16, Kind::PackedShiftLeftU64x2Reg { count: *count })
                }
                IntegerUnary::ShiftRightLogicalU64x2 { count } => {
                    (16, Kind::PackedShiftRightLogicalU64x2Reg { count: *count })
                }
                IntegerUnary::ShiftLeftBytesU8x16 { count } => {
                    (16, Kind::PackedShiftLeftBytesU8x16Reg { count: *count })
                }
                IntegerUnary::ShiftRightBytesU8x16 { count } => {
                    (16, Kind::PackedShiftRightBytesU8x16Reg { count: *count })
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
                IntegerUnary::RoundingShiftRightArithmeticI32x4 { count } => (
                    16,
                    Kind::PackedRoundingShiftRightArithmeticI32x4Reg { count: *count },
                ),
                IntegerUnary::WidenLowI16x8ToI32x4 => (16, Kind::PackedWidenLowI16x8ToI32x4Reg),
                IntegerUnary::WidenHighI16x8ToI32x4 => (16, Kind::PackedWidenHighI16x8ToI32x4Reg),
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
            };
            let inputs = [Some((arg, input_bytes)), None, None];
            (result, inputs, kind)
        }
        LegalizedScalarInstructionKind::PackedFloatBinary {
            result,
            operation,
            left,
            right,
        } => {
            let kind = match operation {
                FloatBinary::AddF32x4 => Kind::PackedAddF32x4Reg,
                FloatBinary::SubF32x4 => Kind::PackedSubF32x4Reg,
                FloatBinary::MulF32x4 => Kind::PackedMulF32x4Reg,
                FloatBinary::DivF32x4 => Kind::PackedDivF32x4Reg,
                FloatBinary::AddF64x2 => Kind::PackedAddF64x2Reg,
                FloatBinary::SubF64x2 => Kind::PackedSubF64x2Reg,
                FloatBinary::MulF64x2 => Kind::PackedMulF64x2Reg,
                FloatBinary::DivF64x2 => Kind::PackedDivF64x2Reg,
                FloatBinary::MinF32x4 => Kind::PackedMinF32x4Reg,
                FloatBinary::MaxF32x4 => Kind::PackedMaxF32x4Reg,
                FloatBinary::MinF64x2 => Kind::PackedMinF64x2Reg,
                FloatBinary::MaxF64x2 => Kind::PackedMaxF64x2Reg,
                FloatBinary::CmpEqF32x4 => Kind::PackedCmpEqF32x4Reg,
                FloatBinary::CmpLtF32x4 => Kind::PackedCmpLtF32x4Reg,
                FloatBinary::CmpLeF32x4 => Kind::PackedCmpLeF32x4Reg,
                FloatBinary::CmpEqF64x2 => Kind::PackedCmpEqF64x2Reg,
                FloatBinary::CmpLtF64x2 => Kind::PackedCmpLtF64x2Reg,
                FloatBinary::CmpLeF64x2 => Kind::PackedCmpLeF64x2Reg,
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
            };
            (result, [Some((left, 16)), Some((right, 16)), None], kind)
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            operation,
            source: arg,
        } => {
            let kind = match operation {
                FloatUnary::SqrtF32x4 => Kind::PackedSqrtF32x4Reg,
                FloatUnary::NegF32x4 => Kind::PackedNegF32x4Reg,
                FloatUnary::ShuffleF32x4 { control } => {
                    Kind::PackedShuffleU32x4Reg { control: *control }
                }
                FloatUnary::SqrtF64x2 => Kind::PackedSqrtF64x2Reg,
                FloatUnary::ConvertI32x4ToF32x4 => Kind::PackedConvertI32x4ToF32x4Reg,
                FloatUnary::ConvertF16x8ToF32x8 | FloatUnary::ConvertF32x8ToF16x8 => return None,
                FloatUnary::ConvertF16x4ToF32x4 => Kind::PackedConvertF16x4ToF32x4Reg,
                FloatUnary::ConvertF32x4ToF16x4 => Kind::PackedConvertF32x4ToF16x4Reg,
                FloatUnary::ConvertF32x4ToI32x4Saturating => {
                    Kind::PackedConvertF32x4ToI32x4SaturatingReg
                }
                FloatUnary::AbsF32x4 => Kind::PackedAbsF32x4Reg,
                FloatUnary::AbsF64x2 => Kind::PackedAbsF64x2Reg,
                FloatUnary::NegF64x2 => Kind::PackedNegF64x2Reg,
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
                FloatUnary::SplatF32x8
                | FloatUnary::HsumF32x8
                | FloatUnary::ConvertF32x8ToI32x8Saturating
                | FloatUnary::ConvertI32x8ToF32x8
                | FloatUnary::LowHalfF32x8
                | FloatUnary::HighHalfF32x8
                | FloatUnary::NegF32x8 => return None,
            };
            let bytes = if *operation == FloatUnary::ConvertF16x4ToF32x4 {
                8
            } else {
                16
            };
            (result, [Some((arg, bytes)), None, None], kind)
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            let (kind, input_bytes) = match operation {
                IntegerTernary::Sha256Rounds2 => (
                    Kind::PackedTernaryRoundReg {
                        round: selected_instructions::PackedTernaryRound::Sha256Rounds2,
                    },
                    16,
                ),
                IntegerTernary::Sha256HashUpper => (
                    Kind::PackedTernaryRoundReg {
                        round: selected_instructions::PackedTernaryRound::Sha256HashUpper,
                    },
                    16,
                ),
                IntegerTernary::Sha256HashLower => (
                    Kind::PackedTernaryRoundReg {
                        round: selected_instructions::PackedTernaryRound::Sha256HashLower,
                    },
                    16,
                ),
                IntegerTernary::Sha256Schedule1 => (
                    Kind::PackedTernaryRoundReg {
                        round: selected_instructions::PackedTernaryRound::Sha256Schedule1,
                    },
                    16,
                ),
                IntegerTernary::ExclusiveOr3 => (
                    Kind::PackedTernaryRoundReg {
                        round: selected_instructions::PackedTernaryRound::ExclusiveOr3,
                    },
                    16,
                ),
                IntegerTernary::BitClearExclusiveOr => (
                    Kind::PackedTernaryRoundReg {
                        round: selected_instructions::PackedTernaryRound::BitClearExclusiveOr,
                    },
                    16,
                ),
                IntegerTernary::TableLookup2U8x16 => (Kind::PackedTableLookup2U8x16Reg, 16),
                IntegerTernary::MulAddI16x8 => (Kind::PackedMulAddI16x8Reg, 16),
                IntegerTernary::MulSubI16x8 => (Kind::PackedMulSubI16x8Reg, 16),
                IntegerTernary::WidenMulAddU8x8ToU16x8 => {
                    (Kind::PackedWidenMulAddU8x8ToU16x8Reg, 8)
                }
                IntegerTernary::UdotAddU8x16ToU32x4 => (Kind::PackedUdotAddU8x16ToU32x4Reg, 16),
                IntegerTernary::SdotAddI8x16ToI32x4 => (Kind::PackedSdotAddI8x16ToI32x4Reg, 16),
                IntegerTernary::SdotAddI8x32ToI32x8
                | IntegerTernary::UsdotAddU8I8x64ToI32x16
                | IntegerTernary::UsdotAddU8I8x32ToI32x8 => return None,
                IntegerTernary::UsdotAddU8I8x16ToI32x4 => {
                    (Kind::PackedUsdotAddU8I8x16ToI32x4Reg, 16)
                }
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
            let kind = match operation {
                FloatTernary::FmaF32x4 => Kind::PackedFmaF32x4Reg,
                FloatTernary::FmaF64x2 => Kind::PackedFmaF64x2Reg,
                FloatTernary::BitSelectF32x4 => Kind::PackedBitSelectF32x4Reg,
                FloatTernary::FmaF32x16 | FloatTernary::FmaF32x8 | FloatTernary::BitSelectF32x8 => {
                    return None;
                }
            };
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
