//! Admit reached packed operations against the guarantees of the selected deployment.
use super::NativeExecutionScopeError;
use language_core::sealed_intrinsics::PackedIntegerPrimitive as P;
use target::{TargetBaselineFeatures, TargetProfile};
use terminal_psi::OperationKind;

pub(super) fn deployment_features(
    profile: TargetProfile,
    deployment: Option<target::AdmittedX86ScalarFmaProvider>,
) -> Option<TargetBaselineFeatures> {
    let baseline = target::target_profile_baseline_features(profile)?;
    if let TargetBaselineFeatures::X86_64(features) = baseline
        && let Some(provider) = deployment
        && provider.profile() == profile
        && provider.has_canonical_identity()
    {
        return Some(TargetBaselineFeatures::X86_64(features.union(
            target::X86FeatureSet::from_slice(provider.deployment().features()),
        )));
    }
    Some(baseline)
}

pub(super) fn check(
    kind: &OperationKind,
    features: Option<TargetBaselineFeatures>,
    target: &str,
) -> Result<(), NativeExecutionScopeError> {
    let primitive = match kind {
        OperationKind::PackedIntegerBinary { operation, .. } => packed_integer_binary(*operation),
        OperationKind::PackedIntegerUnary { operation, .. } => packed_integer_unary(*operation),
        OperationKind::PackedIntegerTernary { operation, .. } => packed_integer_ternary(*operation),
        OperationKind::PackedFloatUnary { operation, .. } => packed_float_unary(*operation),
        OperationKind::PackedFloatBinary { operation, .. } => packed_float_binary(*operation),
        OperationKind::PackedFloatTernary { operation, .. } => packed_float_ternary(*operation),
        _ => return Ok(()),
    };
    let missing = match features {
        Some(TargetBaselineFeatures::X86_64(have)) => {
            target::check_packed_primitive_for_x86(primitive, have)
                .err()
                .map(|m| m.iter().map(|f| f.name()).collect::<Vec<_>>().join(", "))
        }
        Some(TargetBaselineFeatures::Aarch64(have)) => {
            target::check_packed_primitive_for_aarch64(primitive, have)
                .err()
                .map(|m| m.iter().map(|f| f.name()).collect::<Vec<_>>().join(", "))
        }
        None => Some("a supported packed SIMD deployment".into()),
    };
    if let Some(missing) = missing {
        return Err(NativeExecutionScopeError::TargetContext(format!(
            "packed instruction `{}` on `{target}` requires {missing}",
            primitive.mnemonic()
        )));
    }
    Ok(())
}

fn packed_integer_binary(operation: semantic_vocabulary::PackedIntegerBinaryOperation) -> P {
    use semantic_vocabulary::PackedIntegerBinaryOperation as Op;
    match operation {
        Op::WrappingAddI16x8 => P::WrappingAddI16x8,
        Op::WrappingSubI16x8 => P::WrappingSubI16x8,
        // All six 16-bit interleaves have the same SSE2 / NEON contract.
        Op::ShuffleI16x8 { .. } => P::UnpackLowWords,
        Op::WrappingAddU8x16 => P::WrappingAddU8x16,
        Op::MinI16x8 => P::MinI16x8,
        Op::CmpGtI16x8 => P::CmpGtI16x8,
        Op::BitAndI16x8 => P::BitAndI16x8,
        Op::BitAndNotI16x8 => P::BitAndNotI16x8,
        Op::WrappingAddU32x4 => P::WrappingAddU32x4,
        Op::UdotU8x16ToU32x4 => P::UdotU8x16ToU32x4,
        Op::BitXorU64x2 => P::BitXorU64x2,
        Op::ClmulStepU64x2 => P::ClmulStepU64x2,
        Op::AbsDiffI16x8 => P::AbsDiffI16x8,
        Op::WrappingMulI16x8 => P::WrappingMulI16x8,
        Op::ShuffleBytesU8x16 => P::ShuffleBytesU8x16,
        Op::BitOrU8x16 => P::BitOrU8x16,
        Op::WrappingAddI32x4 => P::WrappingAddI32x4,
        Op::WrappingMulI32x4 => P::WrappingMulI32x4,
        Op::WrappingSubI32x4 => P::WrappingSubI32x4,
        Op::PackI32x4PairToI16x8Saturating => P::PackI32x4PairToI16x8Saturating,
        Op::ConcatU8x8 => P::ConcatU8x8,
        Op::NarrowPairI16x8ToU8x16Saturating => P::NarrowPairI16x8ToU8x16Saturating,
        Op::CmpEqU8x16 => P::CmpEqU8x16,
        Op::CmpGtI8x16 => P::CmpGtI8x16,
        Op::BitAndU8x16 => P::BitAndU8x16,
        Op::BitAndU32x4 => P::BitAndU32x4,
        Op::BitAndNotU32x4 => P::BitAndNotU32x4,
        Op::BitXorU32x4 => P::BitXorU32x4,
        Op::BitOrU32x4 => P::BitOrU32x4,
        Op::UnpackLowDoublewordsU32x4 => P::UnpackLowDoublewordsU32x4,
        Op::UnpackHighDoublewordsU32x4 => P::UnpackHighDoublewordsU32x4,
        Op::UnpackLowQuadwordsU32x4 => P::UnpackLowQuadwordsU32x4,
        Op::UnpackHighQuadwordsU32x4 => P::UnpackHighQuadwordsU32x4,
        Op::WrappingSubU8x16 => P::WrappingSubU8x16,
        Op::MinU8x16 => P::MinU8x16,
        Op::MaxU8x16 => P::MaxU8x16,
        Op::CmpEqU32x4 => P::CmpEqU32x4,
        Op::CmpGtI32x4 => P::CmpGtI32x4,
        Op::MulHighI16x8 => P::MulHighI16x8,
        Op::MulHighRoundScaleI16x8 => P::MulHighRoundScaleI16x8,
        Op::WrappingAddU64x2 => P::WrappingAddU64x2,
        Op::WrappingSubU64x2 => P::WrappingSubU64x2,
        Op::MaxI16x8 => P::MaxI16x8,
        Op::CmpEqI16x8 => P::CmpEqI16x8,
        Op::WrappingSubU32x4 => P::WrappingSubU32x4,
        Op::SaturatingAddU8x16 => P::SaturatingAddU8x16,
        Op::SaturatingSubU8x16 => P::SaturatingSubU8x16,
        Op::SaturatingAddI8x16 => P::SaturatingAddI8x16,
        Op::SaturatingSubI8x16 => P::SaturatingSubI8x16,
        Op::SaturatingAddI16x8 => P::SaturatingAddI16x8,
        Op::SaturatingSubI16x8 => P::SaturatingSubI16x8,
        Op::SaturatingAddU16x8 => P::SaturatingAddU16x8,
        Op::SaturatingSubU16x8 => P::SaturatingSubU16x8,
        Op::MinI8x16 => P::MinI8x16,
        Op::MaxI8x16 => P::MaxI8x16,
        Op::MinU16x8 => P::MinU16x8,
        Op::MaxU16x8 => P::MaxU16x8,
        Op::MinI32x4 => P::MinI32x4,
        Op::MaxI32x4 => P::MaxI32x4,
        Op::MinU32x4 => P::MinU32x4,
        Op::MaxU32x4 => P::MaxU32x4,
        Op::AvgU8x16 => P::AvgU8x16,
        Op::AvgU8x8 => P::AvgU8x8,
        Op::AvgU16x8 => P::AvgU16x8,
        Op::MulHighU16x8 => P::MulHighU16x8,
        Op::MulAddWordsToI32x4 => P::MulAddWordsToI32x4,
        Op::CmpEqU64x2 => P::CmpEqU64x2,
        Op::CmpGtI64x2 => P::CmpGtI64x2,
        Op::AlignRightBytesU8x16 { .. } => P::AlignRightBytesU8x16,
        Op::UnpackLowDoublewordsI32x4 => P::UnpackLowDoublewordsI32x4,
        Op::UnpackHighDoublewordsI32x4 => P::UnpackHighDoublewordsI32x4,
        Op::UnpackLowQuadwordsI32x4 => P::UnpackLowQuadwordsI32x4,
        Op::UnpackHighQuadwordsI32x4 => P::UnpackHighQuadwordsI32x4,
        Op::BitAndI32x4 => P::BitAndI32x4,
        Op::BitAndNotI32x4 => P::BitAndNotI32x4,
        Op::BitOrI32x4 => P::BitOrI32x4,
        Op::BitXorI32x4 => P::BitXorI32x4,
        Op::BitOrI16x8 => P::BitOrI16x8,
        Op::BitXorI16x8 => P::BitXorI16x8,
        Op::BitAndU16x8 => P::BitAndU16x8,
        Op::BitAndNotU16x8 => P::BitAndNotU16x8,
        Op::BitOrU16x8 => P::BitOrU16x8,
        Op::BitXorU16x8 => P::BitXorU16x8,
        Op::BitAndI8x16 => P::BitAndI8x16,
        Op::BitAndNotI8x16 => P::BitAndNotI8x16,
        Op::BitOrI8x16 => P::BitOrI8x16,
        Op::BitXorI8x16 => P::BitXorI8x16,
        Op::BitAndNotU8x16 => P::BitAndNotU8x16,
        Op::WidenAddU8x8ToI16x8 => P::WidenAddU8x8ToI16x8,
        Op::WidenAddLowU8x16ToI16x8 => P::WidenAddLowU8x16ToI16x8,
        Op::WidenAddHighU8x16ToI16x8 => P::WidenAddHighU8x16ToI16x8,
        Op::WidenMulU8x8ToU16x8 => P::WidenMulU8x8ToU16x8,
        Op::WrappingAddI16x16 => P::WrappingAddI16x16,
        Op::WrappingSubI16x16 => P::WrappingSubI16x16,
        Op::MulAddWordsI16x16ToI32x8 => P::MulAddWordsI16x16ToI32x8,
        Op::WrappingAddI32x8 => P::WrappingAddI32x8,
        Op::WrappingSubI32x8 => P::WrappingSubI32x8,
        Op::WrappingMulI32x8 => P::WrappingMulI32x8,
        Op::PackI32x8PairToI16x16Saturating => P::PackI32x8PairToI16x16Saturating,
        Op::NarrowPairI16x16ToU8x32Saturating => P::NarrowPairI16x16ToU8x32Saturating,
        Op::WrappingAddU8x32 => P::WrappingAddU8x32,
        Op::WrappingSubU8x32 => P::WrappingSubU8x32,
        Op::BitXorU8x32 => P::BitXorU8x32,
        Op::BitAndU8x32 => P::BitAndU8x32,
        Op::BitOrU8x32 => P::BitOrU8x32,
        Op::MinU8x32 => P::MinU8x32,
        Op::ShuffleBytesU8x32 => P::ShuffleBytesU8x32,
        Op::MaxU8x32 => P::MaxU8x32,
        Op::EqualU8x32 => P::EqualU8x32,
        Op::UnpackLowWordsInLanesI16x16 => P::UnpackLowWordsInLanesI16x16,
        Op::UnpackHighWordsInLanesI16x16 => P::UnpackHighWordsInLanesI16x16,
        Op::PackI32x8PairInLanesToI16x16Saturating => P::PackI32x8PairInLanesToI16x16Saturating,
        Op::UnpackLowDoublewordsInLanesI16x16 => P::UnpackLowDoublewordsInLanesI16x16,
        Op::UnpackHighDoublewordsInLanesI16x16 => P::UnpackHighDoublewordsInLanesI16x16,
        Op::UnpackLowQuadwordsInLanesI16x16 => P::UnpackLowQuadwordsInLanesI16x16,
        Op::UnpackHighQuadwordsInLanesI16x16 => P::UnpackHighQuadwordsInLanesI16x16,
        Op::NarrowPairInLanesI16x16ToU8x32Saturating => P::NarrowPairInLanesI16x16ToU8x32Saturating,
        Op::BroadcastPairI16x4ToI16x16 => P::BroadcastPairI16x4ToI16x16,
        Op::ConcatPairU8x16ToU8x32 => P::ConcatPairU8x16ToU8x32,
        Op::CmpGeU16x8 => P::CmpGeU16x8,
        Op::CmpGtU16x8 => P::CmpGtU16x8,
        Op::SubHalvingU16x8 => P::SubHalvingU16x8,
        Op::ShiftLanesI16x8 => P::ShiftLanesI16x8,
        Op::ShiftLanesU16x8 => P::ShiftLanesU16x8,
        Op::WrappingMulI16x16 => P::WrappingMulI16x16,
        Op::MulHighRoundScaleI16x16 => P::MulHighRoundScaleI16x16,
        Op::UnpackLowDwordsInLanesI32x8 => P::UnpackLowDwordsInLanesI32x8,
        Op::UnpackHighDwordsInLanesI32x8 => P::UnpackHighDwordsInLanesI32x8,
        Op::UnpackLowBytesInLanesU8x32 => P::UnpackLowBytesInLanesU8x32,
        Op::UnpackHighBytesInLanesU8x32 => P::UnpackHighBytesInLanesU8x32,
        Op::UnpackLowWordsInLanesU8x32 => P::UnpackLowWordsInLanesU8x32,
        Op::UnpackHighWordsInLanesU8x32 => P::UnpackHighWordsInLanesU8x32,
    }
}

fn packed_integer_unary(operation: semantic_vocabulary::PackedIntegerUnaryOperation) -> P {
    use semantic_vocabulary::PackedIntegerUnaryOperation as Op;
    match operation {
        Op::ShiftRightArithmeticI16x8 { .. } => P::ShiftRightI16x8,
        Op::WidenU8x8ToI16x8 => P::WidenU8x8ToI16x8,
        Op::NarrowI16x8ToU8x8Saturating => P::NarrowI16x8ToU8x8Saturating,
        Op::LoadI16x4ZeroExtend => P::LoadI16x4ZeroExtend,
        Op::WidenU8x4ToI16x8 => P::WidenU8x4ToI16x8,
        Op::NarrowI16x8ToU8x4Saturating => P::NarrowI16x8ToU8x4Saturating,
        Op::AbsI16x8 => P::AbsI16x8,
        Op::ShiftRightArithmeticI32x4 { .. } => P::ShiftRightI32x4,
        Op::WidenI16x4ToI32x4 => P::WidenI16x4ToI32x4,
        Op::NarrowI32x4ToI16x4Saturating => P::NarrowI32x4ToI16x4Saturating,
        Op::Deinterleave3U8x16 => P::Deinterleave3U8x16,
        Op::Interleave3U8x16 => P::Interleave3U8x16,
        Op::Deinterleave4U8x16 => P::Deinterleave4U8x16,
        Op::Interleave4U8x16 => P::Interleave4U8x16,
        Op::Interleave4U8x8 => P::Interleave4U8x8,
        Op::WidenDupU8x4ToI16x8 => P::WidenDupU8x4ToI16x8,
        Op::RoundingShiftRightArithmeticI32x4 { .. } => P::RoundingShiftRightI32x4,
        Op::WidenLowI16x8ToI32x4 => P::WidenLowI16x8ToI32x4,
        Op::WidenHighI16x8ToI32x4 => P::WidenHighI16x8ToI32x4,
        Op::MovemaskU8x16 => P::MovemaskU8x16,
        Op::MovemaskU32x4 => P::MovemaskU32x4,
        Op::MovemaskU64x2 => P::MovemaskU64x2,
        Op::ShiftLeftU32x4 { .. } => P::ShiftLeftU32x4,
        Op::ShiftRightLogicalU32x4 { .. } => P::ShiftRightLogicalU32x4,
        Op::LoadLeU32x4 => P::LoadLeU32x4,
        Op::ShiftLeftI16x8 { .. } => P::ShiftLeftI16x8,
        Op::ShiftRightLogicalI16x8 { .. } => P::ShiftRightLogicalI16x8,
        Op::ShiftLeftU64x2 { .. } => P::ShiftLeftU64x2,
        Op::ShiftRightLogicalU64x2 { .. } => P::ShiftRightLogicalU64x2,
        Op::AbsI8x16 => P::AbsI8x16,
        Op::AbsI32x4 => P::AbsI32x4,
        Op::ShiftLeftBytesU8x16 { .. } => P::ShiftLeftBytesU8x16,
        Op::ShiftRightBytesU8x16 { .. } => P::ShiftRightBytesU8x16,
        Op::ShuffleU32x4 { .. } => P::ShuffleU32x4,
        Op::ShiftLeftI32x4 { .. } => P::ShiftLeftI32x4,
        Op::ShiftRightLogicalI32x4 { .. } => P::ShiftRightLogicalI32x4,
        Op::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } => {
            P::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating
        }
        Op::ShiftRightArithmeticI16x16 { .. } => P::ShiftRightI16x16,
        Op::ShiftRightArithmeticI32x8 { .. } => P::ShiftRightI32x8,
        Op::WidenU8x16ToI16x16 => P::WidenU8x16ToI16x16,
        Op::WidenI16x8ToI32x8 => P::WidenI16x8ToI32x8,
        Op::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } => {
            P::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating
        }
        Op::ReduceAddU8x16 => P::ReduceAddU8x16,
        Op::ReduceMinU8x16 => P::ReduceMinU8x16,
        Op::ReduceMaxU8x16 => P::ReduceMaxU8x16,
        Op::ReduceAddI16x8 => P::ReduceAddI16x8,
        Op::ReduceMinI16x8 => P::ReduceMinI16x8,
        Op::ReduceMaxI16x8 => P::ReduceMaxI16x8,
        Op::ReduceMinU16x8 => P::ReduceMinU16x8,
        Op::ReduceMaxU16x8 => P::ReduceMaxU16x8,
        Op::ReduceAddI32x4 => P::ReduceAddI32x4,
        Op::ReduceMinI32x4 => P::ReduceMinI32x4,
        Op::ReduceMaxI32x4 => P::ReduceMaxI32x4,
        Op::ReduceMinU32x4 => P::ReduceMinU32x4,
        Op::ReduceMaxU32x4 => P::ReduceMaxU32x4,
        Op::LoadLeI16x8 => P::LoadLeI16x8,
        Op::StoreLeI16x8 => P::StoreLeI16x8,
        Op::LoadLeU16x8 => P::LoadLeU16x8,
        Op::StoreLeU16x8 => P::StoreLeU16x8,
        Op::LoadLeI32x4 => P::LoadLeI32x4,
        Op::StoreLeI32x4 => P::StoreLeI32x4,
        Op::StoreLeU32x4 => P::StoreLeU32x4,
        Op::CastU16x8ToI16x8 => P::CastU16x8ToI16x8,
        Op::CastI16x8ToU16x8 => P::CastI16x8ToU16x8,
        Op::CastU32x4ToI32x4 => P::CastU32x4ToI32x4,
        Op::CastI32x4ToU32x4 => P::CastI32x4ToU32x4,
        Op::WidenLowInLanesU8x32ToI16x16 => P::WidenLowInLanesU8x32ToI16x16,
        Op::WidenHighInLanesU8x32ToI16x16 => P::WidenHighInLanesU8x32ToI16x16,
        Op::LowHalfU8x32 => P::LowHalfU8x32,
        Op::HighHalfU8x32 => P::HighHalfU8x32,
        Op::WidenU8x8ToI32x8 => P::WidenU8x8ToI32x8,
    }
}

fn packed_integer_ternary(operation: semantic_vocabulary::PackedIntegerTernaryOperation) -> P {
    use semantic_vocabulary::PackedIntegerTernaryOperation as Op;
    match operation {
        Op::TableLookup2U8x16 => P::TableLookup2U8x16,
        Op::MulAddI16x8 => P::MulAddI16x8,
        Op::MulSubI16x8 => P::MulSubI16x8,
        Op::WidenMulAddU8x8ToU16x8 => P::WidenMulAddU8x8ToU16x8,
        Op::UdotAddU8x16ToU32x4 => P::UdotAddU8x16ToU32x4,
        Op::SdotAddI8x16ToI32x4 => P::SdotAddI8x16ToI32x4,
        Op::UsdotAddU8I8x16ToI32x4 => P::UsdotAddU8I8x16ToI32x4,
    }
}

fn packed_float_unary(operation: semantic_vocabulary::PackedFloatUnaryOperation) -> P {
    use semantic_vocabulary::PackedFloatUnaryOperation as Op;
    match operation {
        Op::SplatF32x8 => P::SplatF32x8,
        Op::HsumF32x8 => P::HsumF32x8,
        Op::SqrtF32x4 => P::SqrtF32x4,
        Op::SqrtF64x2 => P::SqrtF64x2,
        Op::ConvertI32x4ToF32x4 => P::ConvertI32x4ToF32x4,
        Op::ConvertF16x4ToF32x4 => P::ConvertF16x4ToF32x4,
        Op::ConvertF32x4ToF16x4 => P::ConvertF32x4ToF16x4,
        Op::ConvertF32x4ToI32x4Saturating => P::ConvertF32x4ToI32x4Saturating,
        Op::NegF32x4 => P::NegF32x4,
        Op::ShuffleF32x4 { .. } => P::ShuffleF32x4,
        Op::AbsF32x4 => P::AbsF32x4,
        Op::AbsF64x2 => P::AbsF64x2,
        Op::NegF64x2 => P::NegF64x2,
        Op::HsumF32x4 => P::HsumF32x4,
        Op::HminF32x4 => P::HminF32x4,
        Op::HmaxF32x4 => P::HmaxF32x4,
        Op::HsumF64x2 => P::HsumF64x2,
        Op::HminF64x2 => P::HminF64x2,
        Op::HmaxF64x2 => P::HmaxF64x2,
        Op::LoadLeF32x4 => P::LoadLeF32x4,
        Op::StoreLeF32x4 => P::StoreLeF32x4,
        Op::LoadLeF64x2 => P::LoadLeF64x2,
        Op::StoreLeF64x2 => P::StoreLeF64x2,
    }
}

fn packed_float_binary(operation: semantic_vocabulary::PackedFloatBinaryOperation) -> P {
    use semantic_vocabulary::PackedFloatBinaryOperation as Op;
    match operation {
        Op::AddF32x4 => P::AddF32x4,
        Op::SubF32x4 => P::SubF32x4,
        Op::MulF32x4 => P::MulF32x4,
        Op::AddF32x8 => P::AddF32x8,
        Op::SubF32x8 => P::SubF32x8,
        Op::MulF32x8 => P::MulF32x8,
        Op::DivF32x4 => P::DivF32x4,
        Op::AddF64x2 => P::AddF64x2,
        Op::SubF64x2 => P::SubF64x2,
        Op::MulF64x2 => P::MulF64x2,
        Op::DivF64x2 => P::DivF64x2,
        Op::CmpEqF32x4 => P::CmpEqF32x4,
        Op::CmpLtF32x4 => P::CmpLtF32x4,
        Op::CmpLeF32x4 => P::CmpLeF32x4,
        Op::CmpEqF64x2 => P::CmpEqF64x2,
        Op::CmpLtF64x2 => P::CmpLtF64x2,
        Op::CmpLeF64x2 => P::CmpLeF64x2,
        Op::MinF32x4 => P::MinF32x4,
        Op::MaxF32x4 => P::MaxF32x4,
        Op::MinF64x2 => P::MinF64x2,
        Op::MaxF64x2 => P::MaxF64x2,
    }
}

fn packed_float_ternary(operation: semantic_vocabulary::PackedFloatTernaryOperation) -> P {
    use semantic_vocabulary::PackedFloatTernaryOperation as Op;
    match operation {
        Op::FmaF32x4 => P::FmaF32x4,
        Op::FmaF32x8 => P::FmaF32x8,
        Op::FmaF64x2 => P::FmaF64x2,
        Op::BitSelectF32x4 => P::BitSelectF32x4,
    }
}
