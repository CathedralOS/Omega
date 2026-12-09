use super::super::*;
use semantic_vocabulary::{PackedIntegerBinaryOperation, PackedIntegerUnaryOperation};

pub(super) fn packed_instruction_primitive(
    kind: &LegalizedScalarInstructionKind,
) -> Option<language_core::sealed_intrinsics::PackedIntegerPrimitive> {
    use language_core::sealed_intrinsics::PackedIntegerPrimitive as P;
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FB, PackedFloatTernaryOperation as FT,
        PackedFloatUnaryOperation as FU,
    };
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
                PackedIntegerBinaryOperation::BitXorU8x32 => P::BitXorU8x32,
                PackedIntegerBinaryOperation::BitAndU8x32 => P::BitAndU8x32,
                PackedIntegerBinaryOperation::BitOrU8x32 => P::BitOrU8x32,
                PackedIntegerBinaryOperation::MinU8x32 => P::MinU8x32,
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
            })
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
            Some(match operation {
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
                FB::SubF32x8 => P::SubF32x8,
                FB::MulF32x8 => P::MulF32x8,
            })
        }
        LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
            Some(match operation {
                FU::SqrtF32x4 => P::SqrtF32x4,
                FU::NegF32x4 => P::NegF32x4,
                FU::ShuffleF32x4 { .. } => P::ShuffleF32x4,
                FU::SqrtF64x2 => P::SqrtF64x2,
                FU::ConvertI32x4ToF32x4 => P::ConvertI32x4ToF32x4,
                FU::ConvertF32x4ToI32x4Saturating => P::ConvertF32x4ToI32x4Saturating,
                FU::SplatF32x8 => P::SplatF32x8,
                FU::HsumF32x8 => P::HsumF32x8,
            })
        }
        LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => {
            Some(match operation {
                FT::FmaF32x4 => P::FmaF32x4,
                FT::FmaF64x2 => P::FmaF64x2,
                FT::BitSelectF32x4 => P::BitSelectF32x4,
                FT::FmaF32x8 => P::FmaF32x8,
            })
        }
        _ => None,
    }
}
