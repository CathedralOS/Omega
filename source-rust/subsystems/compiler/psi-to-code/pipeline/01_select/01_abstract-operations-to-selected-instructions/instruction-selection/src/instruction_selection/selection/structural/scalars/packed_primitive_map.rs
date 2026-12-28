// Maps legalized packed SIMD operations to sealed primitives, register-form instruction equivalents, reduction ops, and vector-consumer admission checks.

use super::super::*;
use super::packed_f32x8::is_f32x8_op;
use selected_instructions::PackedShuffleFastPattern;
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
                PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 => P::BitcastU8x32ToI16x16,
                PackedIntegerUnaryOperation::MovemaskU8x32 => P::MovemaskU8x32,
                PackedIntegerUnaryOperation::AbsI8x32 => P::AbsI8x32,
                PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 => P::BitcastI8x32ToU8x32,
                PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 => P::BitcastU8x32ToI8x32,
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

pub(super) fn packed_reg_equivalent(
    kind: SelectedInstructionKind,
    keys: &selected_instructions::SelectedConstraintKeys,
) -> Option<(
    SelectedInstructionKind,
    register_model::RegisterConstraintKey,
)> {
    use SelectedInstructionKind as K;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match kind {
        K::PackedAddI16x8 => Some((K::PackedAddI16x8Reg, keys.packed_add_i16x8_reg?)),
        K::PackedSubI16x8 => Some((K::PackedSubI16x8Reg, keys.packed_sub_i16x8_reg?)),
        K::PackedMulI16x8 => Some((K::PackedMulI16x8Reg, keys.packed_mul_i16x8_reg?)),
        K::PackedShuffleI16x8 { lanes } => Some((
            K::PackedShuffleI16x8Reg { lanes },
            keys.packed_shuffle_i16x8_reg?,
        )),
        K::PackedShuffleGeneralI16x8 { lanes } => Some((
            K::PackedShuffleGeneralI16x8Reg { lanes },
            keys.packed_shuffle_general_i16x8_reg?,
        )),
        K::PackedWidenU8x8ToI16x8 | K::PackedWidenU8x4ToI16x8 => Some((
            K::PackedWidenU8x8ToI16x8Reg,
            keys.packed_widen_u8x8_to_i16x8_reg?,
        )),
        K::PackedWidenI16x4ToI32x4 => Some((
            K::PackedWidenI16x4ToI32x4Reg,
            keys.packed_widen_i16x4_to_i32x4_reg?,
        )),
        K::PackedWidenLowI16x8ToI32x4 => Some((
            K::PackedWidenLowI16x8ToI32x4Reg,
            keys.packed_widen_low_i16x8_to_i32x4_reg?,
        )),
        K::PackedWidenHighI16x8ToI32x4 => Some((
            K::PackedWidenHighI16x8ToI32x4Reg,
            keys.packed_widen_high_i16x8_to_i32x4_reg?,
        )),
        K::PackedWidenDupU8x4ToI16x8 => Some((
            K::PackedWidenDupU8x4ToI16x8Reg,
            keys.packed_widen_dup_u8x4_to_i16x8_reg?,
        )),
        K::PackedNarrowI16x8ToU8x8Saturating | K::PackedNarrowI16x8ToU8x4Saturating => Some((
            K::PackedNarrowI16x8ToU8x8SaturatingReg,
            keys.packed_narrow_i16x8_to_u8x8_saturating_reg?,
        )),
        K::PackedNarrowI32x4ToI16x4Saturating => Some((
            K::PackedNarrowI32x4ToI16x4SaturatingReg,
            keys.packed_narrow_i32x4_to_i16x4_saturating_reg?,
        )),
        K::PackedPackI32x4PairToI16x8Saturating => Some((
            K::PackedPackI32x4PairToI16x8SaturatingReg,
            keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg?,
        )),
        K::PackedNarrowPairI16x8ToU8x16Saturating => Some((
            K::PackedNarrowPairI16x8ToU8x16SaturatingReg,
            keys.packed_narrow_pair_i16x8_to_u8x16_saturating_reg?,
        )),
        K::PackedConcatU8x8 => Some((K::PackedConcatU8x8Reg, keys.packed_concat_u8x8_reg?)),
        K::PackedWidenAddU8x8ToI16x8 | K::PackedWidenAddLowU8x16ToI16x8 => Some((
            K::PackedWidenAddU8x8ToI16x8Reg,
            keys.packed_abs_diff_i16x8_reg?,
        )),
        K::PackedWidenAddHighU8x16ToI16x8 => Some((
            K::PackedWidenAddHighU8x16ToI16x8Reg,
            keys.packed_abs_diff_i16x8_reg?,
        )),
        K::PackedMovemaskU8x16 => {
            Some((K::PackedMovemaskU8x16Reg, keys.packed_movemask_u8x16_reg?))
        }
        K::PackedMovemaskU32x4 => {
            Some((K::PackedMovemaskU32x4Reg, keys.packed_movemask_u32x4_reg?))
        }
        K::PackedMovemaskU64x2 => {
            Some((K::PackedMovemaskU64x2Reg, keys.packed_movemask_u64x2_reg?))
        }
        K::PackedMulAddI16x8Reg => Some((K::PackedMulAddI16x8Reg, keys.packed_mul_add_i16x8_reg?)),
        K::PackedMulSubI16x8Reg => Some((K::PackedMulSubI16x8Reg, keys.packed_mul_add_i16x8_reg?)),
        K::PackedWidenMulU8x8ToU16x8Reg => Some((
            K::PackedWidenMulU8x8ToU16x8Reg,
            keys.packed_abs_diff_i16x8_reg?,
        )),
        K::PackedWidenMulAddU8x8ToU16x8Reg => Some((
            K::PackedWidenMulAddU8x8ToU16x8Reg,
            keys.packed_mul_add_i16x8_reg?,
        )),
        K::PackedUdotAddU8x16ToU32x4 => Some((
            K::PackedUdotAddU8x16ToU32x4Reg,
            keys.packed_dot_add_u8x16_to_u32x4_reg?,
        )),
        K::PackedSdotAddI8x16ToI32x4 => Some((
            K::PackedSdotAddI8x16ToI32x4Reg,
            keys.packed_dot_add_u8x16_to_u32x4_reg?,
        )),
        K::PackedUsdotAddU8I8x16ToI32x4 => Some((
            K::PackedUsdotAddU8I8x16ToI32x4Reg,
            keys.packed_usdot_add_u8_i8x16_to_i32x4_reg?,
        )),
        K::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count } => Some((
            K::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count },
            keys.packed_convert_f32x4_to_i32x4_saturating_reg?,
        )),
        K::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count } => Some((
            K::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count },
            keys.packed_convert_f32x4_to_i32x4_saturating_reg?,
        )),
        K::PackedCmpGeU16x8Reg | K::PackedCmpGtU16x8Reg | K::PackedSubHalvingU16x8Reg => {
            Some((kind, keys.packed_abs_diff_i16x8_reg?))
        }
        K::PackedUnpackLowBytesU8x16Reg | K::PackedUnpackHighBytesU8x16Reg => {
            Some((kind, keys.packed_add_u8x16_reg?))
        }
        K::PackedShiftLanesI16x8Reg | K::PackedShiftLanesU16x8Reg => {
            Some((kind, keys.packed_shift_lanes_i16x8_reg?))
        }
        K::PackedAbsF32x4Reg
        | K::PackedAbsF64x2Reg
        | K::PackedNegF64x2Reg
        | K::PackedReduceFloatReg { .. } => {
            Some((kind, keys.packed_convert_f32x4_to_i32x4_saturating_reg?))
        }
        K::PackedReduceIntReg { .. } => Some((kind, keys.packed_reduce_int_reg?)),
        K::PackedCopy128Reg | K::PackedLoadI16x4ZeroExtend => {
            Some((K::PackedCopy128Reg, keys.packed_copy_128_reg?))
        }
        K::PackedMulHighI16x8 => Some((K::PackedMulHighI16x8Reg, keys.packed_mul_high_i16x8_reg?)),
        K::PackedMulHighRoundScaleI16x8 => Some((
            K::PackedMulHighRoundScaleI16x8Reg,
            keys.packed_mul_high_round_scale_i16x8_reg?,
        )),
        K::PackedAddU64x2 => Some((K::PackedAddU64x2Reg, keys.packed_add_u64x2_reg?)),
        K::PackedSubU64x2 => Some((K::PackedSubU64x2Reg, keys.packed_sub_u64x2_reg?)),
        K::PackedMaxI16x8 => Some((K::PackedMaxI16x8Reg, keys.packed_max_i16x8_reg?)),
        K::PackedCmpEqI16x8 => Some((K::PackedCmpEqI16x8Reg, keys.packed_cmpeq_i16x8_reg?)),
        K::PackedShiftRightArithmeticI16x8 { count } => Some((
            K::PackedShiftRightArithmeticI16x8Reg { count },
            keys.packed_shift_right_i16x8_reg?,
        )),
        K::PackedAddU8x16 => Some((K::PackedAddU8x16Reg, keys.packed_add_u8x16_reg?)),
        K::PackedSubU8x16 => Some((K::PackedSubU8x16Reg, keys.packed_sub_u8x16_reg?)),
        K::PackedMinU8x16 => Some((K::PackedMinU8x16Reg, keys.packed_min_u8x16_reg?)),
        K::PackedMaxU8x16 => Some((K::PackedMaxU8x16Reg, keys.packed_max_u8x16_reg?)),
        K::PackedCmpEqU8x16 => Some((K::PackedCmpEqU8x16Reg, keys.packed_cmpeq_u8x16_reg?)),
        K::PackedCmpGtI8x16 => Some((K::PackedCmpGtI8x16Reg, keys.packed_cmpgt_i8x16_reg?)),
        K::PackedBitAndU8x16 => Some((K::PackedBitAndU8x16Reg, keys.packed_bit_and_u8x16_reg?)),
        K::PackedBitOrU8x16 => Some((K::PackedBitOrU8x16Reg, keys.packed_bit_or_u8x16_reg?)),
        K::PackedTblU8x16 => Some((K::PackedTblU8x16Reg, keys.packed_tbl_u8x16_reg?)),
        K::PackedAlignRightBytesU8x16 { count } => Some((
            K::PackedAlignRightBytesU8x16Reg { count },
            keys.packed_align_right_bytes_u8x16_reg?,
        )),
        K::PackedMinI16x8 => Some((K::PackedMinI16x8Reg, keys.packed_min_i16x8_reg?)),
        K::PackedCmpGtI16x8 => Some((K::PackedCmpGtI16x8Reg, keys.packed_cmpgt_i16x8_reg?)),
        K::PackedBitAndI16x8 => Some((K::PackedBitAndI16x8Reg, keys.packed_bit_and_i16x8_reg?)),
        K::PackedBitAndNotI16x8 => Some((
            K::PackedBitAndNotI16x8Reg,
            keys.packed_bit_andnot_i16x8_reg?,
        )),
        K::PackedAbsDiffI16x8 => Some((K::PackedAbsDiffI16x8Reg, keys.packed_abs_diff_i16x8_reg?)),
        K::PackedAbsI16x8 => Some((K::PackedAbsI16x8Reg, keys.packed_abs_i16x8_reg?)),
        K::PackedSqrtF32x4 => Some((K::PackedSqrtF32x4Reg, keys.packed_sqrt_f32x4_reg?)),
        K::PackedNegF32x4 => Some((K::PackedNegF32x4Reg, keys.packed_neg_f32x4_reg?)),
        K::PackedSqrtF64x2 => Some((K::PackedSqrtF64x2Reg, keys.packed_sqrt_f64x2_reg?)),
        K::PackedConvertF16x4ToF32x4Reg => Some((kind, keys.packed_convert_f16x4_f32x4_reg?)),
        K::PackedConvertF32x4ToF16x4Reg => Some((kind, keys.packed_convert_f16x4_f32x4_reg?)),
        K::PackedConvertI32x4ToF32x4 => Some((
            K::PackedConvertI32x4ToF32x4Reg,
            keys.packed_convert_i32x4_to_f32x4_reg?,
        )),
        K::PackedConvertF32x4ToI32x4Saturating => Some((
            K::PackedConvertF32x4ToI32x4SaturatingReg,
            keys.packed_convert_f32x4_to_i32x4_saturating_reg?,
        )),
        K::PackedAddU32x4 => Some((K::PackedAddU32x4Reg, keys.packed_add_u32x4_reg?)),
        K::PackedSubI32x4 => Some((K::PackedSubI32x4Reg, keys.packed_sub_i32x4_reg?)),
        K::PackedMulI32x4 => Some((K::PackedMulI32x4Reg, keys.packed_mul_i32x4_reg?)),
        K::PackedShiftLeftU32x4 { count } => Some((
            K::PackedShiftLeftU32x4Reg { count },
            keys.packed_shift_left_u32x4_reg?,
        )),
        K::PackedShiftRightLogicalU32x4 { count } => Some((
            K::PackedShiftRightLogicalU32x4Reg { count },
            keys.packed_shift_right_logical_u32x4_reg?,
        )),
        K::PackedShiftLeftI16x8 { count } => Some((
            K::PackedShiftLeftI16x8Reg { count },
            keys.packed_shift_left_i16x8_reg?,
        )),
        K::PackedShiftRightLogicalI16x8 { count } => Some((
            K::PackedShiftRightLogicalI16x8Reg { count },
            keys.packed_shift_right_logical_i16x8_reg?,
        )),
        K::PackedShiftLeftU64x2 { count } => Some((
            K::PackedShiftLeftU64x2Reg { count },
            keys.packed_shift_left_u64x2_reg?,
        )),
        K::PackedShiftRightLogicalU64x2 { count } => Some((
            K::PackedShiftRightLogicalU64x2Reg { count },
            keys.packed_shift_right_logical_u64x2_reg?,
        )),
        K::PackedShiftLeftBytesU8x16 { count } => Some((
            K::PackedShiftLeftBytesU8x16Reg { count },
            keys.packed_shift_left_bytes_u8x16_reg?,
        )),
        K::PackedShiftRightBytesU8x16 { count } => Some((
            K::PackedShiftRightBytesU8x16Reg { count },
            keys.packed_shift_right_bytes_u8x16_reg?,
        )),
        K::PackedShuffleU32x4 { control } => Some((
            K::PackedShuffleU32x4Reg { control },
            keys.packed_shuffle_u32x4_reg?,
        )),
        K::PackedShiftRightArithmeticI32x4 { count } => Some((
            K::PackedShiftRightArithmeticI32x4Reg { count },
            keys.packed_shift_right_i32x4_reg?,
        )),
        K::PackedRoundingShiftRightArithmeticI32x4 { count } => Some((
            K::PackedRoundingShiftRightArithmeticI32x4Reg { count },
            keys.packed_rounding_shift_right_i32x4_reg?,
        )),
        K::PackedBitAndU32x4 => Some((K::PackedBitAndU32x4Reg, keys.packed_bit_and_u32x4_reg?)),
        K::PackedBitAndNotU32x4 => Some((
            K::PackedBitAndNotU32x4Reg,
            keys.packed_bit_andnot_u32x4_reg?,
        )),
        K::PackedBitXorU32x4 => Some((K::PackedBitXorU32x4Reg, keys.packed_bit_xor_u32x4_reg?)),
        K::PackedBitOrU32x4 => Some((K::PackedBitOrU32x4Reg, keys.packed_bit_or_u32x4_reg?)),
        K::PackedCmpEqU32x4 => Some((K::PackedCmpEqU32x4Reg, keys.packed_cmpeq_u32x4_reg?)),
        K::PackedCmpGtI32x4 => Some((K::PackedCmpGtI32x4Reg, keys.packed_cmpgt_i32x4_reg?)),
        K::PackedUdotU8x16ToU32x4 => Some((
            K::PackedUdotU8x16ToU32x4Reg,
            keys.packed_udot_u8x16_to_u32x4_reg?,
        )),
        K::PackedBitXorU64x2 => Some((K::PackedBitXorU64x2Reg, keys.packed_bit_xor_u64x2_reg?)),
        K::PackedClmulStepU64x2 => Some((
            K::PackedClmulStepU64x2Reg,
            keys.packed_clmul_step_u64x2_reg?,
        )),
        K::PackedAddF32x4 => Some((K::PackedAddF32x4Reg, keys.packed_add_f32x4_reg?)),
        K::PackedSubF32x4 => Some((K::PackedSubF32x4Reg, keys.packed_sub_f32x4_reg?)),
        K::PackedMulF32x4 => Some((K::PackedMulF32x4Reg, keys.packed_mul_f32x4_reg?)),
        K::PackedDivF32x4 => Some((K::PackedDivF32x4Reg, keys.packed_div_f32x4_reg?)),
        K::PackedFmaF32x4 => Some((K::PackedFmaF32x4Reg, keys.packed_fma_f32x4_reg?)),
        K::PackedBitSelectF32x4 => Some((
            K::PackedBitSelectF32x4Reg,
            keys.packed_bit_select_f32x4_reg?,
        )),
        K::PackedFmaF64x2 => Some((K::PackedFmaF64x2Reg, keys.packed_fma_f64x2_reg?)),
        K::PackedTableLookup2U8x16 => Some((
            K::PackedTableLookup2U8x16Reg,
            keys.packed_table_lookup_2_u8x16_reg?,
        )),
        K::PackedAbsI8x16 => Some((K::PackedAbsI8x16Reg, keys.packed_abs_i8x16_reg?)),
        K::PackedAbsI32x4 => Some((K::PackedAbsI32x4Reg, keys.packed_abs_i32x4_reg?)),
        K::PackedAddF64x2 => Some((K::PackedAddF64x2Reg, keys.packed_add_f64x2_reg?)),
        K::PackedSubF64x2 => Some((K::PackedSubF64x2Reg, keys.packed_sub_f64x2_reg?)),
        K::PackedMulF64x2 => Some((K::PackedMulF64x2Reg, keys.packed_mul_f64x2_reg?)),
        K::PackedDivF64x2 => Some((K::PackedDivF64x2Reg, keys.packed_div_f64x2_reg?)),
        K::PackedMinF32x4 => Some((K::PackedMinF32x4Reg, keys.packed_min_f32x4_reg?)),
        K::PackedMaxF32x4 => Some((K::PackedMaxF32x4Reg, keys.packed_max_f32x4_reg?)),
        K::PackedMinF64x2 => Some((K::PackedMinF64x2Reg, keys.packed_min_f64x2_reg?)),
        K::PackedMaxF64x2 => Some((K::PackedMaxF64x2Reg, keys.packed_max_f64x2_reg?)),
        K::PackedSaturatingAddU8x16 => Some((
            K::PackedSaturatingAddU8x16Reg,
            keys.packed_saturating_add_u8x16_reg?,
        )),
        K::PackedSaturatingSubU8x16 => Some((
            K::PackedSaturatingSubU8x16Reg,
            keys.packed_saturating_sub_u8x16_reg?,
        )),
        K::PackedSaturatingAddI8x16 => Some((
            K::PackedSaturatingAddI8x16Reg,
            keys.packed_saturating_add_i8x16_reg?,
        )),
        K::PackedSaturatingSubI8x16 => Some((
            K::PackedSaturatingSubI8x16Reg,
            keys.packed_saturating_sub_i8x16_reg?,
        )),
        K::PackedSaturatingAddI16x8 => Some((
            K::PackedSaturatingAddI16x8Reg,
            keys.packed_saturating_add_i16x8_reg?,
        )),
        K::PackedSaturatingSubI16x8 => Some((
            K::PackedSaturatingSubI16x8Reg,
            keys.packed_saturating_sub_i16x8_reg?,
        )),
        K::PackedSaturatingAddU16x8 => Some((
            K::PackedSaturatingAddU16x8Reg,
            keys.packed_saturating_add_u16x8_reg?,
        )),
        K::PackedSaturatingSubU16x8 => Some((
            K::PackedSaturatingSubU16x8Reg,
            keys.packed_saturating_sub_u16x8_reg?,
        )),
        K::PackedMinI8x16 => Some((K::PackedMinI8x16Reg, keys.packed_min_i8x16_reg?)),
        K::PackedMaxI8x16 => Some((K::PackedMaxI8x16Reg, keys.packed_max_i8x16_reg?)),
        K::PackedMinU16x8 => Some((K::PackedMinU16x8Reg, keys.packed_min_u16x8_reg?)),
        K::PackedMaxU16x8 => Some((K::PackedMaxU16x8Reg, keys.packed_max_u16x8_reg?)),
        K::PackedMinI32x4 => Some((K::PackedMinI32x4Reg, keys.packed_min_i32x4_reg?)),
        K::PackedMaxI32x4 => Some((K::PackedMaxI32x4Reg, keys.packed_max_i32x4_reg?)),
        K::PackedMinU32x4 => Some((K::PackedMinU32x4Reg, keys.packed_min_u32x4_reg?)),
        K::PackedMaxU32x4 => Some((K::PackedMaxU32x4Reg, keys.packed_max_u32x4_reg?)),
        K::PackedAvgU8x16 => Some((K::PackedAvgU8x16Reg, keys.packed_avg_u8x16_reg?)),
        K::PackedAvgU16x8 => Some((K::PackedAvgU16x8Reg, keys.packed_avg_u16x8_reg?)),
        K::PackedMulHighU16x8 => Some((K::PackedMulHighU16x8Reg, keys.packed_mul_high_u16x8_reg?)),
        K::PackedMulAddWordsToI32x4 => Some((
            K::PackedMulAddWordsToI32x4Reg,
            keys.packed_mul_add_words_to_i32x4_reg?,
        )),
        K::PackedMulAddBytesU8I8SatToI16x8 => Some((
            K::PackedMulAddBytesU8I8SatToI16x8Reg,
            keys.packed_mul_add_words_to_i32x4_reg?,
        )),
        K::PackedCmpEqU64x2 => Some((K::PackedCmpEqU64x2Reg, keys.packed_cmpeq_u64x2_reg?)),
        K::PackedCmpGtI64x2 => Some((K::PackedCmpGtI64x2Reg, keys.packed_cmpgt_i64x2_reg?)),
        K::PackedCmpEqF32x4 => Some((K::PackedCmpEqF32x4Reg, keys.packed_cmpeq_f32x4_reg?)),
        K::PackedCmpLtF32x4 => Some((K::PackedCmpLtF32x4Reg, keys.packed_cmplt_f32x4_reg?)),
        K::PackedCmpLeF32x4 => Some((K::PackedCmpLeF32x4Reg, keys.packed_cmple_f32x4_reg?)),
        K::PackedCmpEqF64x2 => Some((K::PackedCmpEqF64x2Reg, keys.packed_cmpeq_f64x2_reg?)),
        K::PackedCmpLtF64x2 => Some((K::PackedCmpLtF64x2Reg, keys.packed_cmplt_f64x2_reg?)),
        K::PackedCmpLeF64x2 => Some((K::PackedCmpLeF64x2Reg, keys.packed_cmple_f64x2_reg?)),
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

// Checks whether `inst` can consume `target` directly from a 128-bit vector
// register (shared borrow, empty projection path, and matching byte width).
pub(crate) fn packed_consumer_admits_vector(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    instruction: &LegalizedScalarInstruction,
    target: semantic_vocabulary::PlaceId,
    target_bytes: u32,
    keys: &selected_instructions::SelectedConstraintKeys,
    target_env: target::NativeTarget,
    x86_features: target::X86FeatureSet,
) -> bool {
    if !packed_register_path_supported(target_env, x86_features, &instruction.kind)
        || is_f32x8_op(&instruction.kind)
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
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match &instruction.kind {
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result,
            operation,
            left,
            right,
        } => {
            if result.place == target {
                return false;
            }
            let (sel_kind, lb, rb) = match operation {
                PackedIntegerBinaryOperation::WrappingAddI16x8 => {
                    (SelectedInstructionKind::PackedAddI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingSubI16x8 => {
                    (SelectedInstructionKind::PackedSubI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::ShuffleI16x8 { lanes } => {
                    if PackedShuffleFastPattern::from_lanes(*lanes).is_some() {
                        (
                            SelectedInstructionKind::PackedShuffleI16x8 { lanes: *lanes },
                            16,
                            16,
                        )
                    } else {
                        (
                            SelectedInstructionKind::PackedShuffleGeneralI16x8 { lanes: *lanes },
                            16,
                            16,
                        )
                    }
                }
                PackedIntegerBinaryOperation::WrappingAddU8x16 => {
                    (SelectedInstructionKind::PackedAddU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MinI16x8 => {
                    (SelectedInstructionKind::PackedMinI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGtI16x8 => {
                    (SelectedInstructionKind::PackedCmpGtI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndI16x8 => {
                    (SelectedInstructionKind::PackedBitAndI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndNotI16x8 => {
                    (SelectedInstructionKind::PackedBitAndNotI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingAddU32x4
                | PackedIntegerBinaryOperation::WrappingAddI32x4 => {
                    (SelectedInstructionKind::PackedAddU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => {
                    (SelectedInstructionKind::PackedUdotU8x16ToU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::BitXorU64x2 => {
                    (SelectedInstructionKind::PackedBitXorU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::ClmulStepU64x2 => {
                    (SelectedInstructionKind::PackedClmulStepU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::AbsDiffI16x8 => {
                    (SelectedInstructionKind::PackedAbsDiffI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingMulI16x8 => {
                    (SelectedInstructionKind::PackedMulI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MulHighI16x8 => {
                    (SelectedInstructionKind::PackedMulHighI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 => (
                    SelectedInstructionKind::PackedMulHighRoundScaleI16x8,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::WrappingAddU64x2 => {
                    (SelectedInstructionKind::PackedAddU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingSubU64x2 => {
                    (SelectedInstructionKind::PackedSubU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxI16x8 => {
                    (SelectedInstructionKind::PackedMaxI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpEqI16x8 => {
                    (SelectedInstructionKind::PackedCmpEqI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::ShuffleBytesU8x16 => {
                    (SelectedInstructionKind::PackedTblU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::AlignRightBytesU8x16 { count } => (
                    SelectedInstructionKind::PackedAlignRightBytesU8x16 { count: *count },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::BitOrU8x16 => {
                    (SelectedInstructionKind::PackedBitOrU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpEqU8x16 => {
                    (SelectedInstructionKind::PackedCmpEqU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGtI8x16 => {
                    (SelectedInstructionKind::PackedCmpGtI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndU8x16 => {
                    (SelectedInstructionKind::PackedBitAndU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndU32x4
                | PackedIntegerBinaryOperation::BitAndI32x4
                | PackedIntegerBinaryOperation::BitAndU16x8
                | PackedIntegerBinaryOperation::BitAndI8x16 => {
                    (SelectedInstructionKind::PackedBitAndU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::BitAndNotU32x4
                | PackedIntegerBinaryOperation::BitAndNotI32x4
                | PackedIntegerBinaryOperation::BitAndNotU16x8
                | PackedIntegerBinaryOperation::BitAndNotI8x16
                | PackedIntegerBinaryOperation::BitAndNotU8x16 => {
                    (SelectedInstructionKind::PackedBitAndNotU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::BitXorU32x4
                | PackedIntegerBinaryOperation::BitXorI32x4
                | PackedIntegerBinaryOperation::BitXorI16x8
                | PackedIntegerBinaryOperation::BitXorU16x8
                | PackedIntegerBinaryOperation::BitXorI8x16 => {
                    (SelectedInstructionKind::PackedBitXorU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::BitOrU32x4
                | PackedIntegerBinaryOperation::BitOrI32x4
                | PackedIntegerBinaryOperation::BitOrI16x8
                | PackedIntegerBinaryOperation::BitOrU16x8
                | PackedIntegerBinaryOperation::BitOrI8x16 => {
                    (SelectedInstructionKind::PackedBitOrU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingSubU8x16 => {
                    (SelectedInstructionKind::PackedSubU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MinU8x16 => {
                    (SelectedInstructionKind::PackedMinU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxU8x16 => {
                    (SelectedInstructionKind::PackedMaxU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpEqU32x4 => {
                    (SelectedInstructionKind::PackedCmpEqU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGtI32x4 => {
                    (SelectedInstructionKind::PackedCmpGtI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::UnpackLowBytesU8x16 => (
                    SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackHighBytesU8x16 => (
                    SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackLowWordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 8, 1, 9, 2, 10, 3, 11],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackHighWordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [4, 12, 5, 13, 6, 14, 7, 15],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 1, 8, 9, 2, 3, 10, 11],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [4, 5, 12, 13, 6, 7, 14, 15],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [0, 1, 2, 3, 8, 9, 10, 11],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => (
                    SelectedInstructionKind::PackedShuffleI16x8 {
                        lanes: [4, 5, 6, 7, 12, 13, 14, 15],
                    },
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::WrappingMulI32x4 => {
                    (SelectedInstructionKind::PackedMulI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingSubI32x4
                | PackedIntegerBinaryOperation::WrappingSubU32x4 => {
                    (SelectedInstructionKind::PackedSubI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating => (
                    SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::ConcatU8x8 => {
                    (SelectedInstructionKind::PackedConcatU8x8, 8, 8)
                }
                PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => {
                    (SelectedInstructionKind::PackedWidenAddU8x8ToI16x8, 8, 8)
                }
                PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => (
                    SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => (
                    SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 => {
                    (SelectedInstructionKind::PackedWidenMulU8x8ToU16x8Reg, 8, 8)
                }
                PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating => (
                    SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::SaturatingAddU8x16 => {
                    (SelectedInstructionKind::PackedSaturatingAddU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingSubU8x16 => {
                    (SelectedInstructionKind::PackedSaturatingSubU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingAddI8x16 => {
                    (SelectedInstructionKind::PackedSaturatingAddI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingSubI8x16 => {
                    (SelectedInstructionKind::PackedSaturatingSubI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingAddI16x8 => {
                    (SelectedInstructionKind::PackedSaturatingAddI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingSubI16x8 => {
                    (SelectedInstructionKind::PackedSaturatingSubI16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingAddU16x8 => {
                    (SelectedInstructionKind::PackedSaturatingAddU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::SaturatingSubU16x8 => {
                    (SelectedInstructionKind::PackedSaturatingSubU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MinI8x16 => {
                    (SelectedInstructionKind::PackedMinI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxI8x16 => {
                    (SelectedInstructionKind::PackedMaxI8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::MinU16x8 => {
                    (SelectedInstructionKind::PackedMinU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxU16x8 => {
                    (SelectedInstructionKind::PackedMaxU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MinI32x4 => {
                    (SelectedInstructionKind::PackedMinI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxI32x4 => {
                    (SelectedInstructionKind::PackedMaxI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::MinU32x4 => {
                    (SelectedInstructionKind::PackedMinU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::MaxU32x4 => {
                    (SelectedInstructionKind::PackedMaxU32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::AvgU8x16 => {
                    (SelectedInstructionKind::PackedAvgU8x16, 16, 16)
                }
                PackedIntegerBinaryOperation::AvgU8x8 => {
                    (SelectedInstructionKind::PackedAvgU8x16, 8, 8)
                }
                PackedIntegerBinaryOperation::AvgU16x8 => {
                    (SelectedInstructionKind::PackedAvgU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MulHighU16x8 => {
                    (SelectedInstructionKind::PackedMulHighU16x8, 16, 16)
                }
                PackedIntegerBinaryOperation::MulAddWordsToI32x4 => {
                    (SelectedInstructionKind::PackedMulAddWordsToI32x4, 16, 16)
                }
                PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 => (
                    SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8,
                    16,
                    16,
                ),
                PackedIntegerBinaryOperation::CmpEqU64x2 => {
                    (SelectedInstructionKind::PackedCmpEqU64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGtI64x2 => {
                    (SelectedInstructionKind::PackedCmpGtI64x2, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGeU16x8 => {
                    (SelectedInstructionKind::PackedCmpGeU16x8Reg, 16, 16)
                }
                PackedIntegerBinaryOperation::CmpGtU16x8 => {
                    (SelectedInstructionKind::PackedCmpGtU16x8Reg, 16, 16)
                }
                PackedIntegerBinaryOperation::SubHalvingU16x8 => {
                    (SelectedInstructionKind::PackedSubHalvingU16x8Reg, 16, 16)
                }
                PackedIntegerBinaryOperation::ShiftLanesI16x8 => {
                    (SelectedInstructionKind::PackedShiftLanesI16x8Reg, 16, 16)
                }
                PackedIntegerBinaryOperation::ShiftLanesU16x8 => {
                    (SelectedInstructionKind::PackedShiftLanesU16x8Reg, 16, 16)
                }
                PackedIntegerBinaryOperation::WrappingAddI16x16
                | PackedIntegerBinaryOperation::WrappingSubI16x16
                | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8
                | PackedIntegerBinaryOperation::WrappingAddI32x8
                | PackedIntegerBinaryOperation::WrappingSubI32x8
                | PackedIntegerBinaryOperation::WrappingMulI32x8
                | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating
                | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating
                | PackedIntegerBinaryOperation::WrappingAddU8x32
                | PackedIntegerBinaryOperation::WrappingSubU8x32
                | PackedIntegerBinaryOperation::SaturatingAddU8x32
                | PackedIntegerBinaryOperation::SaturatingAddI8x32
                | PackedIntegerBinaryOperation::WrappingAddU16x16
                | PackedIntegerBinaryOperation::WrappingSubU16x16
                | PackedIntegerBinaryOperation::WrappingMulU16x16
                | PackedIntegerBinaryOperation::SaturatingAddU16x16
                | PackedIntegerBinaryOperation::SaturatingSubU16x16
                | PackedIntegerBinaryOperation::MinU16x16
                | PackedIntegerBinaryOperation::MaxU16x16
                | PackedIntegerBinaryOperation::CmpEqU16x16
                | PackedIntegerBinaryOperation::BitAndU16x16
                | PackedIntegerBinaryOperation::BitOrU16x16
                | PackedIntegerBinaryOperation::BitXorU16x16
                | PackedIntegerBinaryOperation::WrappingAddI64x4
                | PackedIntegerBinaryOperation::WrappingSubI64x4
                | PackedIntegerBinaryOperation::CmpEqI64x4
                | PackedIntegerBinaryOperation::CmpGtI64x4
                | PackedIntegerBinaryOperation::BitAndI64x4
                | PackedIntegerBinaryOperation::BitOrI64x4
                | PackedIntegerBinaryOperation::BitXorI64x4
                | PackedIntegerBinaryOperation::WrappingAddU16x32
                | PackedIntegerBinaryOperation::WrappingSubU16x32
                | PackedIntegerBinaryOperation::WrappingMulU16x32
                | PackedIntegerBinaryOperation::SaturatingAddU16x32
                | PackedIntegerBinaryOperation::SaturatingSubU16x32
                | PackedIntegerBinaryOperation::MinU16x32
                | PackedIntegerBinaryOperation::MaxU16x32
                | PackedIntegerBinaryOperation::BitAndU16x32
                | PackedIntegerBinaryOperation::BitOrU16x32
                | PackedIntegerBinaryOperation::BitXorU16x32
                | PackedIntegerBinaryOperation::WrappingAddI64x8
                | PackedIntegerBinaryOperation::WrappingSubI64x8
                | PackedIntegerBinaryOperation::BitAndI64x8
                | PackedIntegerBinaryOperation::BitOrI64x8
                | PackedIntegerBinaryOperation::BitXorI64x8
                | PackedIntegerBinaryOperation::WrappingAddI8x64
                | PackedIntegerBinaryOperation::WrappingSubI8x64
                | PackedIntegerBinaryOperation::SaturatingAddI8x64
                | PackedIntegerBinaryOperation::SaturatingSubI8x64
                | PackedIntegerBinaryOperation::MinI8x64
                | PackedIntegerBinaryOperation::MaxI8x64
                | PackedIntegerBinaryOperation::BitAndI8x64
                | PackedIntegerBinaryOperation::BitOrI8x64
                | PackedIntegerBinaryOperation::BitXorI8x64
                | PackedIntegerBinaryOperation::SaturatingSubI8x32
                | PackedIntegerBinaryOperation::MinI8x32
                | PackedIntegerBinaryOperation::MaxI8x32
                | PackedIntegerBinaryOperation::CmpGtI8x32
                | PackedIntegerBinaryOperation::BitAndNotU8x32
                | PackedIntegerBinaryOperation::SaturatingSubU8x32
                | PackedIntegerBinaryOperation::BitXorU8x32
                | PackedIntegerBinaryOperation::BitAndU8x32
                | PackedIntegerBinaryOperation::BitOrU8x32
                | PackedIntegerBinaryOperation::MinU8x32
                | PackedIntegerBinaryOperation::ShuffleBytesU8x32
                | PackedIntegerBinaryOperation::MaxU8x32
                | PackedIntegerBinaryOperation::EqualU8x32
                | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16
                | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16
                | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating
                | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16
                | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32
                | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16
                | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8
                | PackedIntegerBinaryOperation::WrappingMulI16x16
                | PackedIntegerBinaryOperation::MulHighI16x16
                | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16
                | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16
                | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. }
                | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. }
                | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8
                | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8
                | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32
                | PackedIntegerBinaryOperation::MinI32x8
                | PackedIntegerBinaryOperation::MaxI32x8
                | PackedIntegerBinaryOperation::BitAndI32x8
                | PackedIntegerBinaryOperation::BitOrI32x8
                | PackedIntegerBinaryOperation::PermuteVarI32x8
                | PackedIntegerBinaryOperation::MinI16x16
                | PackedIntegerBinaryOperation::MaxI16x16
                | PackedIntegerBinaryOperation::BitOrI16x16
                | PackedIntegerBinaryOperation::CmpGtI16x16
                | PackedIntegerBinaryOperation::BitAndI16x16
                | PackedIntegerBinaryOperation::BitAndNotI16x16
                | PackedIntegerBinaryOperation::AbsDiffI16x16 => {
                    return false;
                }
            };
            packed_reg_equivalent(sel_kind, keys).is_some()
                && check_arg(left, lb)
                && check_arg(right, rb)
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            result,
            operation,
            source,
        } => {
            if result.place == target {
                return false;
            }
            let (sel_kind, ib) = match operation {
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count } => (
                    SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::WidenU8x8ToI16x8 => {
                    (SelectedInstructionKind::PackedWidenU8x8ToI16x8, 8)
                }
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating => (
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating,
                    16,
                ),
                PackedIntegerUnaryOperation::WidenU8x4ToI16x8 => {
                    (SelectedInstructionKind::PackedWidenU8x4ToI16x8, 4)
                }
                PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating => (
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating,
                    16,
                ),
                PackedIntegerUnaryOperation::AbsI16x8 => {
                    (SelectedInstructionKind::PackedAbsI16x8, 16)
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count } => (
                    SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { count }
                | PackedIntegerUnaryOperation::ShiftLeftI32x4 { count } => (
                    SelectedInstructionKind::PackedShiftLeftU32x4 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count }
                | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { count } => (
                    SelectedInstructionKind::PackedShiftRightLogicalU32x4 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                    count,
                } => (
                    SelectedInstructionKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg {
                        count: *count,
                    },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftLeftI16x8 { count } => (
                    SelectedInstructionKind::PackedShiftLeftI16x8 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { count } => (
                    SelectedInstructionKind::PackedShiftRightLogicalI16x8 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftLeftU64x2 { count } => (
                    SelectedInstructionKind::PackedShiftLeftU64x2 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { count } => (
                    SelectedInstructionKind::PackedShiftRightLogicalU64x2 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { count } => (
                    SelectedInstructionKind::PackedShiftLeftBytesU8x16 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { count } => (
                    SelectedInstructionKind::PackedShiftRightBytesU8x16 { count: *count },
                    16,
                ),
                PackedIntegerUnaryOperation::ShuffleU32x4 { control } => (
                    SelectedInstructionKind::PackedShuffleU32x4 { control: *control },
                    16,
                ),
                PackedIntegerUnaryOperation::WidenI16x4ToI32x4 => {
                    (SelectedInstructionKind::PackedWidenI16x4ToI32x4, 8)
                }
                PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => (
                    SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating,
                    16,
                ),
                PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 => {
                    (SelectedInstructionKind::PackedWidenDupU8x4ToI16x8, 4)
                }
                PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { count } => (
                    SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 {
                        count: *count,
                    },
                    16,
                ),
                PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 => {
                    (SelectedInstructionKind::PackedWidenLowI16x8ToI32x4, 16)
                }
                PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 => {
                    (SelectedInstructionKind::PackedWidenHighI16x8ToI32x4, 16)
                }
                PackedIntegerUnaryOperation::AbsI8x16 => {
                    (SelectedInstructionKind::PackedAbsI8x16, 16)
                }
                PackedIntegerUnaryOperation::AbsI32x4 => {
                    (SelectedInstructionKind::PackedAbsI32x4, 16)
                }
                PackedIntegerUnaryOperation::LoadLeU32x4 => {
                    (SelectedInstructionKind::PackedBitOrU32x4, 16)
                }
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating {
                    count,
                } => (
                    SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                        count: *count,
                    },
                    16,
                ),
                PackedIntegerUnaryOperation::LoadLeI16x8
                | PackedIntegerUnaryOperation::StoreLeI16x8
                | PackedIntegerUnaryOperation::LoadLeU16x8
                | PackedIntegerUnaryOperation::StoreLeU16x8
                | PackedIntegerUnaryOperation::LoadLeI32x4
                | PackedIntegerUnaryOperation::StoreLeI32x4
                | PackedIntegerUnaryOperation::StoreLeU32x4
                | PackedIntegerUnaryOperation::CastU16x8ToI16x8
                | PackedIntegerUnaryOperation::CastI16x8ToU16x8
                | PackedIntegerUnaryOperation::CastU32x4ToI32x4
                | PackedIntegerUnaryOperation::CastI32x4ToU32x4
                | PackedIntegerUnaryOperation::CastU64x2ToU8x16
                | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => {
                    (SelectedInstructionKind::PackedCopy128Reg, 16)
                }
                PackedIntegerUnaryOperation::ReduceAddU8x16
                | PackedIntegerUnaryOperation::ReduceMinU8x16
                | PackedIntegerUnaryOperation::ReduceMaxU8x16
                | PackedIntegerUnaryOperation::ReduceAddI16x8
                | PackedIntegerUnaryOperation::ReduceMinI16x8
                | PackedIntegerUnaryOperation::ReduceMaxI16x8
                | PackedIntegerUnaryOperation::ReduceMinU16x8
                | PackedIntegerUnaryOperation::ReduceMaxU16x8
                | PackedIntegerUnaryOperation::ReduceAddI32x4
                | PackedIntegerUnaryOperation::ReduceMinI32x4
                | PackedIntegerUnaryOperation::ReduceMaxI32x4
                | PackedIntegerUnaryOperation::ReduceMinU32x4
                | PackedIntegerUnaryOperation::ReduceMaxU32x4 => (
                    SelectedInstructionKind::PackedReduceIntReg {
                        op: packed_int_reduce_op(*operation).unwrap(),
                    },
                    16,
                ),
                PackedIntegerUnaryOperation::MovemaskU8x16 => {
                    (SelectedInstructionKind::PackedMovemaskU8x16, 16)
                }
                PackedIntegerUnaryOperation::MovemaskU32x4 => {
                    (SelectedInstructionKind::PackedMovemaskU32x4, 16)
                }
                PackedIntegerUnaryOperation::MovemaskU64x2 => {
                    (SelectedInstructionKind::PackedMovemaskU64x2, 16)
                }
                PackedIntegerUnaryOperation::LoadI16x4ZeroExtend
                | PackedIntegerUnaryOperation::Deinterleave3U8x16
                | PackedIntegerUnaryOperation::Interleave3U8x16
                | PackedIntegerUnaryOperation::Deinterleave4U8x16
                | PackedIntegerUnaryOperation::Interleave4U8x16
                | PackedIntegerUnaryOperation::Interleave4U8x8
                | PackedIntegerUnaryOperation::MovemaskU8x32
                | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. }
                | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16
                | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. }
                | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. }
                | PackedIntegerUnaryOperation::WidenU8x16ToI16x16
                | PackedIntegerUnaryOperation::WidenI16x8ToI32x8
                | PackedIntegerUnaryOperation::WidenU8x8ToI32x8
                | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16
                | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16
                | PackedIntegerUnaryOperation::LowHalfU8x32
                | PackedIntegerUnaryOperation::HighHalfU8x32
                | PackedIntegerUnaryOperation::LowHalfI16x16
                | PackedIntegerUnaryOperation::HighHalfI16x16
                | PackedIntegerUnaryOperation::LowHalfI32x8
                | PackedIntegerUnaryOperation::HighHalfI32x8
                | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. }
                | PackedIntegerUnaryOperation::LoadLeI32x8
                | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32
                | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. }
                | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32
                | PackedIntegerUnaryOperation::AbsI8x32
                | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32
                | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 => return false,
            };
            packed_reg_equivalent(sel_kind, keys).is_some() && check_arg(source, ib)
        }
        LegalizedScalarInstructionKind::PackedFloatBinary {
            result,
            operation,
            left,
            right,
        } => {
            if result.place == target {
                return false;
            }
            let sel_kind = match operation {
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x4 => {
                    SelectedInstructionKind::PackedAddF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::SubF32x4 => {
                    SelectedInstructionKind::PackedSubF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MulF32x4 => {
                    SelectedInstructionKind::PackedMulF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::DivF32x4 => {
                    SelectedInstructionKind::PackedDivF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::AddF64x2 => {
                    SelectedInstructionKind::PackedAddF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::SubF64x2 => {
                    SelectedInstructionKind::PackedSubF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MulF64x2 => {
                    SelectedInstructionKind::PackedMulF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::DivF64x2 => {
                    SelectedInstructionKind::PackedDivF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MinF32x4 => {
                    SelectedInstructionKind::PackedMinF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x4 => {
                    SelectedInstructionKind::PackedMaxF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MinF64x2 => {
                    SelectedInstructionKind::PackedMinF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::MaxF64x2 => {
                    SelectedInstructionKind::PackedMaxF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x4 => {
                    SelectedInstructionKind::PackedCmpEqF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x4 => {
                    SelectedInstructionKind::PackedCmpLtF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x4 => {
                    SelectedInstructionKind::PackedCmpLeF32x4
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF64x2 => {
                    SelectedInstructionKind::PackedCmpEqF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF64x2 => {
                    SelectedInstructionKind::PackedCmpLtF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF64x2 => {
                    SelectedInstructionKind::PackedCmpLeF64x2
                }
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x16
                | semantic_vocabulary::PackedFloatBinaryOperation::MulF32x16
                | semantic_vocabulary::PackedFloatBinaryOperation::AddF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::SubF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MulF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MinF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x8 => return false,
            };
            packed_reg_equivalent(sel_kind, keys).is_some()
                && check_arg(left, 16)
                && check_arg(right, 16)
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            operation,
            source,
        } => {
            if result.place == target {
                return false;
            }
            let sel_kind = match operation {
                semantic_vocabulary::PackedFloatUnaryOperation::SqrtF32x4 => {
                    SelectedInstructionKind::PackedSqrtF32x4
                }
                semantic_vocabulary::PackedFloatUnaryOperation::NegF32x4 => {
                    SelectedInstructionKind::PackedNegF32x4
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ShuffleF32x4 { control } => {
                    SelectedInstructionKind::PackedShuffleU32x4 { control: *control }
                }
                semantic_vocabulary::PackedFloatUnaryOperation::SqrtF64x2 => {
                    SelectedInstructionKind::PackedSqrtF64x2
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x4ToF32x4 => {
                    SelectedInstructionKind::PackedConvertI32x4ToF32x4
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x8ToF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToF16x8 => {
                    return false;
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x4ToF32x4 => {
                    SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToF16x4 => {
                    SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg
                }
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating => {
                    SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating
                }
                semantic_vocabulary::PackedFloatUnaryOperation::AbsF32x4 => {
                    SelectedInstructionKind::PackedAbsF32x4Reg
                }
                semantic_vocabulary::PackedFloatUnaryOperation::AbsF64x2 => {
                    SelectedInstructionKind::PackedAbsF64x2Reg
                }
                semantic_vocabulary::PackedFloatUnaryOperation::NegF64x2 => {
                    SelectedInstructionKind::PackedNegF64x2Reg
                }
                semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::HminF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::HmaxF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::HsumF64x2
                | semantic_vocabulary::PackedFloatUnaryOperation::HminF64x2
                | semantic_vocabulary::PackedFloatUnaryOperation::HmaxF64x2 => {
                    SelectedInstructionKind::PackedReduceFloatReg {
                        op: packed_float_reduce_op(*operation).unwrap(),
                    }
                }
                semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF32x4
                | semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF64x2
                | semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF64x2 => {
                    SelectedInstructionKind::PackedCopy128Reg
                }
                semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating
                | semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x8ToF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::LowHalfF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::HighHalfF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::NegF32x8 => {
                    return false;
                }
            };
            packed_reg_equivalent(sel_kind, keys).is_some() && check_arg(source, 16)
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            if result.place == target {
                return false;
            }
            let (sel_kind, a_bytes, b_bytes, c_bytes) = match operation {
                semantic_vocabulary::PackedIntegerTernaryOperation::TableLookup2U8x16 => {
                    (SelectedInstructionKind::PackedTableLookup2U8x16, 16, 16, 16)
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8 => {
                    (SelectedInstructionKind::PackedMulAddI16x8Reg, 16, 16, 16)
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8 => {
                    (SelectedInstructionKind::PackedMulSubI16x8Reg, 16, 16, 16)
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8 => (
                    SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
                    8,
                    8,
                    16,
                ),
                semantic_vocabulary::PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4 => (
                    SelectedInstructionKind::PackedUdotAddU8x16ToU32x4,
                    16,
                    16,
                    16,
                ),
                semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4 => (
                    SelectedInstructionKind::PackedSdotAddI8x16ToI32x4,
                    16,
                    16,
                    16,
                ),
                semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8
                | semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16
                | semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8 => {
                    return false;
                }
                semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4 => (
                    SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4,
                    16,
                    16,
                    16,
                ),
            };
            packed_reg_equivalent(sel_kind, keys).is_some()
                && check_arg(first_operand, a_bytes)
                && check_arg(second_operand, b_bytes)
                && check_arg(third_operand, c_bytes)
        }
        LegalizedScalarInstructionKind::PackedFloatTernary {
            result,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            if result.place == target {
                return false;
            }
            let sel_kind = match operation {
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x4 => {
                    SelectedInstructionKind::PackedFmaF32x4
                }
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF64x2 => {
                    SelectedInstructionKind::PackedFmaF64x2
                }
                semantic_vocabulary::PackedFloatTernaryOperation::BitSelectF32x4 => {
                    SelectedInstructionKind::PackedBitSelectF32x4
                }
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x16
                | semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x8
                | semantic_vocabulary::PackedFloatTernaryOperation::BitSelectF32x8 => return false,
            };
            packed_reg_equivalent(sel_kind, keys).is_some()
                && check_arg(first_operand, 16)
                && check_arg(second_operand, 16)
                && check_arg(third_operand, 16)
        }
        _ => false,
    }
}

pub(super) fn packed_int_reduce_op(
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

pub(super) fn packed_float_reduce_op(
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
            claims: Vec::new(),
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
        }
    }

    fn dummy_arg(id: u64) -> StructuralArgument {
        StructuralArgument {
            place: PlaceId::new(id).unwrap(),
            access: StructuralAccess::SharedBorrow,
            path: Vec::new(),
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
}
