// Selects 256-bit and 512-bit packed integer (and f16x8<->f32x8) operations across AVX-512 VNNI, AVX2, and 128-bit chunked fallbacks.

use super::super::*;
use super::packed_f32x8::{
    PackedInput, ensure_packed_destination, finish_wide_result, gpr_u64_scalar_type,
    load_chunk_128, load_chunk_256, push_typed_scratch, store_chunk_128, store_chunk_256,
    validate_and_project_packed_inputs, vec_u128_scalar_type, vec_u256_scalar_type,
};
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use selected_instructions::MachineSemanticKind;
use selected_instructions::instructions::machine_semantic_kind;
use semantic_vocabulary::{
    PackedFloatUnaryOperation as FloatUnary, PackedIntegerBinaryOperation as IntegerBinary,
    PackedIntegerTernaryOperation as IntegerTernary, PackedIntegerUnaryOperation as IntegerUnary,
};
use terminal_semantics::{PackedArrayRole, PackedFloatRole};

pub(crate) fn is_int256_op(kind: &LegalizedScalarInstructionKind) -> bool {
    matches!(
        kind,
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            operation: IntegerBinary::WrappingAddI16x16
                | IntegerBinary::WrappingSubI16x16
                | IntegerBinary::MulAddWordsI16x16ToI32x8
                | IntegerBinary::WrappingAddI32x8
                | IntegerBinary::WrappingSubI32x8
                | IntegerBinary::WrappingMulI32x8
                | IntegerBinary::PackI32x8PairToI16x16Saturating
                | IntegerBinary::NarrowPairI16x16ToU8x32Saturating
                | IntegerBinary::WrappingAddU8x32
                | IntegerBinary::WrappingSubU8x32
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
                | IntegerBinary::SaturatingAddU8x32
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
                | IntegerBinary::AbsDiffI16x16,
            ..
        } | LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: IntegerUnary::ShiftRightArithmeticI16x16 { .. }
                | IntegerUnary::ShiftLeftI16x16 { .. }
                | IntegerUnary::ShiftRightLogicalI16x16 { .. }
                | IntegerUnary::AbsI8x32
                | IntegerUnary::BitcastI8x32ToU8x32
                | IntegerUnary::BitcastU8x32ToI8x32
                | IntegerUnary::BitcastI16x16ToU8x32
                | IntegerUnary::BitcastU8x32ToI16x16
                | IntegerUnary::MovemaskU8x32
                | IntegerUnary::ShiftRightArithmeticI32x8 { .. }
                | IntegerUnary::ShiftRightLogicalI32x8 { .. }
                | IntegerUnary::LoadLeI32x8
                | IntegerUnary::BitcastI32x8ToU8x32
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
                | IntegerUnary::HighHalfI32x8,
            ..
        } | LegalizedScalarInstructionKind::PackedIntegerTernary {
            operation: IntegerTernary::SdotAddI8x32ToI32x8
                | IntegerTernary::UsdotAddU8I8x32ToI32x8
                | IntegerTernary::UsdotAddU8I8x64ToI32x16,
            ..
        } | LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: FloatUnary::ConvertF16x8ToF32x8 | FloatUnary::ConvertF32x8ToF16x8,
            ..
        }
    )
}

// Pair operations read a quarter or half of the result from each input.
fn binary_input_bytes(operation: IntegerBinary) -> u32 {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "All remaining binary operations accepted by is_int256_op take two full vectors"
    )]
    match operation {
        IntegerBinary::BroadcastPairI16x4ToI16x16 => 8,
        IntegerBinary::ConcatPairU8x16ToU8x32
        | IntegerBinary::ConcatPairI16x8ToI16x16
        | IntegerBinary::ConcatPairI32x4ToI32x8 => 16,
        IntegerBinary::WrappingAddU16x32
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
        | IntegerBinary::BitXorI8x64 => 64,
        _ => 32,
    }
}

fn load_64_zero_extend(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    (pointer, place, base_offset, _): PackedInput,
    byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let load64 = builder
        .constraints
        .packed_load_64_zero_extend
        .ok_or_else(invalid)?;
    let pointer_register = pointer.ok_or_else(invalid)?;
    let place_offset = base_offset.checked_add(byte_offset).ok_or_else(invalid)?;
    let loaded_vector = push_typed_scratch(builder, load64, 1, vec_u128_scalar_type())?;
    memory(
        builder,
        row,
        place,
        place_offset,
        8,
        SelectedMemoryAccessRole::ReadPlace,
    )?;
    builder.emit(
        SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset },
        load64,
        &[pointer_register, loaded_vector],
        provenance(row),
    )?;
    Ok(loaded_vector)
}

fn binary_avx2_256_kind(operation: IntegerBinary) -> Option<SelectedInstructionKind> {
    use SelectedInstructionKind as Kind;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over 256/512-bit binary operations"
    )]
    Some(match operation {
        IntegerBinary::WrappingAddI16x16
        | IntegerBinary::WrappingAddU16x32
        | IntegerBinary::WrappingAddU16x16 => Kind::PackedAddI16x16Reg,
        IntegerBinary::WrappingSubI16x16
        | IntegerBinary::WrappingSubU16x32
        | IntegerBinary::WrappingSubU16x16 => Kind::PackedSubI16x16Reg,
        IntegerBinary::WrappingMulI16x16
        | IntegerBinary::WrappingMulU16x32
        | IntegerBinary::WrappingMulU16x16 => Kind::PackedMulI16x16Reg,
        IntegerBinary::MulHighI16x16 => Kind::PackedMulHighI16x16Reg,
        IntegerBinary::MulHighRoundScaleI16x16 => Kind::PackedMulHighRoundScaleI16x16Reg,
        IntegerBinary::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
            Kind::PackedMulAddBytesU8I8SatToI16x16Reg
        }
        IntegerBinary::AlignRightBytesU8x32 { count } => {
            Kind::PackedAlignRightBytesU8x32Reg { count }
        }
        IntegerBinary::Permute2x128I16x16 { imm } => Kind::PackedPermute2x128I16x16Reg { imm },
        IntegerBinary::MulAddWordsI16x16ToI32x8 => Kind::PackedMaddI16x16ToI32x8Reg,
        IntegerBinary::WrappingAddI32x8 => Kind::PackedAddI32x8Reg,
        IntegerBinary::WrappingSubI32x8 => Kind::PackedSubI32x8Reg,
        IntegerBinary::WrappingMulI32x8 => Kind::PackedMulI32x8Reg,
        IntegerBinary::MinI32x8 => Kind::PackedMinI32x8Reg,
        IntegerBinary::MaxI32x8 => Kind::PackedMaxI32x8Reg,
        IntegerBinary::PermuteVarI32x8 => Kind::PackedPermuteVarI32x8Reg,
        IntegerBinary::MinI16x16 => Kind::PackedMinI16x16Reg,
        IntegerBinary::MaxI16x16 => Kind::PackedMaxI16x16Reg,
        IntegerBinary::CmpGtI16x16 => Kind::PackedCmpGtI16x16Reg,
        IntegerBinary::AbsDiffI16x16 => Kind::PackedAbsDiffI16x16Reg,
        IntegerBinary::PackI32x8PairToI16x16Saturating => Kind::PackedPackI32x8ToI16x16Reg,
        IntegerBinary::NarrowPairI16x16ToU8x32Saturating => Kind::PackedNarrowI16x16ToU8x32Reg,
        IntegerBinary::WrappingAddI8x64 | IntegerBinary::WrappingAddU8x32 => {
            Kind::PackedAddU8x32Reg
        }
        IntegerBinary::WrappingSubI8x64 | IntegerBinary::WrappingSubU8x32 => {
            Kind::PackedSubU8x32Reg
        }
        IntegerBinary::SaturatingAddI8x64 | IntegerBinary::SaturatingAddI8x32 => {
            Kind::PackedSaturatingAddI8x32Reg
        }
        IntegerBinary::SaturatingAddU16x32 | IntegerBinary::SaturatingAddU16x16 => {
            Kind::PackedSaturatingAddU16x16Reg
        }
        IntegerBinary::SaturatingSubU16x32 | IntegerBinary::SaturatingSubU16x16 => {
            Kind::PackedSaturatingSubU16x16Reg
        }
        IntegerBinary::MinU16x32 | IntegerBinary::MinU16x16 => Kind::PackedMinU16x16Reg,
        IntegerBinary::MaxU16x32 | IntegerBinary::MaxU16x16 => Kind::PackedMaxU16x16Reg,
        IntegerBinary::CmpEqU16x16 => Kind::PackedCmpEqI16x16Reg,
        IntegerBinary::BitAndI32x8
        | IntegerBinary::BitAndI16x16
        | IntegerBinary::BitAndU16x32
        | IntegerBinary::BitAndU16x16
        | IntegerBinary::BitAndI64x8
        | IntegerBinary::BitAndI64x4
        | IntegerBinary::BitAndI8x64
        | IntegerBinary::BitAndU8x32 => Kind::PackedAndU8x32Reg,
        IntegerBinary::BitOrI32x8
        | IntegerBinary::BitOrI16x16
        | IntegerBinary::BitOrU16x32
        | IntegerBinary::BitOrU16x16
        | IntegerBinary::BitOrI64x8
        | IntegerBinary::BitOrI64x4
        | IntegerBinary::BitOrI8x64
        | IntegerBinary::BitOrU8x32 => Kind::PackedOrU8x32Reg,
        IntegerBinary::BitXorU16x32
        | IntegerBinary::BitXorU16x16
        | IntegerBinary::BitXorI64x8
        | IntegerBinary::BitXorI64x4
        | IntegerBinary::BitXorI8x64
        | IntegerBinary::BitXorU8x32 => Kind::PackedXorU8x32Reg,
        IntegerBinary::BitAndNotI16x16 | IntegerBinary::BitAndNotU8x32 => {
            Kind::PackedAndNotU8x32Reg
        }
        IntegerBinary::WrappingAddI64x8 | IntegerBinary::WrappingAddI64x4 => {
            Kind::PackedAddI64x4Reg
        }
        IntegerBinary::WrappingSubI64x8 | IntegerBinary::WrappingSubI64x4 => {
            Kind::PackedSubI64x4Reg
        }
        IntegerBinary::CmpEqI64x4 => Kind::PackedCmpEqI64x4Reg,
        IntegerBinary::CmpGtI64x4 => Kind::PackedCmpGtI64x4Reg,
        IntegerBinary::SaturatingSubI8x64 | IntegerBinary::SaturatingSubI8x32 => {
            Kind::PackedSaturatingSubI8x32Reg
        }
        IntegerBinary::MinI8x64 | IntegerBinary::MinI8x32 => Kind::PackedMinI8x32Reg,
        IntegerBinary::MaxI8x64 | IntegerBinary::MaxI8x32 => Kind::PackedMaxI8x32Reg,
        IntegerBinary::CmpGtI8x32 => Kind::PackedCmpGtI8x32Reg,
        IntegerBinary::SaturatingAddU8x32 => Kind::PackedSaturatingAddU8x32Reg,
        IntegerBinary::SaturatingSubU8x32 => Kind::PackedSaturatingSubU8x32Reg,
        IntegerBinary::MinU8x32 => Kind::PackedMinU8x32Reg,
        IntegerBinary::ShuffleBytesU8x32 => Kind::PackedShuffleBytesU8x32Reg,
        IntegerBinary::MaxU8x32 => Kind::PackedMaxU8x32Reg,
        IntegerBinary::EqualU8x32 => Kind::PackedEqualU8x32Reg,
        IntegerBinary::UnpackLowWordsInLanesI16x16 | IntegerBinary::UnpackLowWordsInLanesU8x32 => {
            Kind::PackedUnpackLowWordsI16x16Reg
        }
        IntegerBinary::UnpackHighWordsInLanesI16x16
        | IntegerBinary::UnpackHighWordsInLanesU8x32 => Kind::PackedUnpackHighWordsI16x16Reg,
        IntegerBinary::UnpackLowBytesInLanesU8x32 => Kind::PackedUnpackLowBytesU8x32Reg,
        IntegerBinary::UnpackHighBytesInLanesU8x32 => Kind::PackedUnpackHighBytesU8x32Reg,
        IntegerBinary::PackI32x8PairInLanesToI16x16Saturating => {
            Kind::PackedPackInLanesI32x8ToI16x16Reg
        }
        IntegerBinary::UnpackLowDoublewordsInLanesI16x16
        | IntegerBinary::UnpackLowDwordsInLanesI32x8 => Kind::PackedUnpackLowDoublewordsI16x16Reg,
        IntegerBinary::UnpackHighDoublewordsInLanesI16x16
        | IntegerBinary::UnpackHighDwordsInLanesI32x8 => Kind::PackedUnpackHighDoublewordsI16x16Reg,
        IntegerBinary::UnpackLowQuadwordsInLanesI16x16 => Kind::PackedUnpackLowQuadwordsI16x16Reg,
        IntegerBinary::UnpackHighQuadwordsInLanesI16x16 => Kind::PackedUnpackHighQuadwordsI16x16Reg,
        IntegerBinary::NarrowPairInLanesI16x16ToU8x32Saturating => {
            Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg
        }
        _ => return None,
    })
}

fn binary_chunk_128_kind(operation: IntegerBinary) -> Option<SelectedInstructionKind> {
    use SelectedInstructionKind as Kind;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over lane-local 256/512-bit binary operations"
    )]
    Some(match operation {
        IntegerBinary::WrappingAddI16x16
        | IntegerBinary::WrappingAddU16x32
        | IntegerBinary::WrappingAddU16x16 => Kind::PackedAddI16x8Reg,
        IntegerBinary::WrappingSubI16x16
        | IntegerBinary::WrappingSubU16x32
        | IntegerBinary::WrappingSubU16x16 => Kind::PackedSubI16x8Reg,
        IntegerBinary::WrappingMulI16x16
        | IntegerBinary::WrappingMulU16x32
        | IntegerBinary::WrappingMulU16x16 => Kind::PackedMulI16x8Reg,
        IntegerBinary::MulHighI16x16 => Kind::PackedMulHighI16x8Reg,
        IntegerBinary::MulHighRoundScaleI16x16 => Kind::PackedMulHighRoundScaleI16x8Reg,
        IntegerBinary::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
            Kind::PackedMulAddBytesU8I8SatToI16x8Reg
        }
        IntegerBinary::AlignRightBytesU8x32 { count } => {
            Kind::PackedAlignRightBytesU8x16Reg { count }
        }
        IntegerBinary::MulAddWordsI16x16ToI32x8 => Kind::PackedMulAddWordsToI32x4Reg,
        IntegerBinary::WrappingAddI32x8 => Kind::PackedAddU32x4Reg,
        IntegerBinary::WrappingSubI32x8 => Kind::PackedSubI32x4Reg,
        IntegerBinary::WrappingMulI32x8 => Kind::PackedMulI32x4Reg,
        IntegerBinary::MinI32x8 => Kind::PackedMinI32x4Reg,
        IntegerBinary::MaxI32x8 => Kind::PackedMaxI32x4Reg,
        IntegerBinary::MinI16x16 => Kind::PackedMinI16x8Reg,
        IntegerBinary::MaxI16x16 => Kind::PackedMaxI16x8Reg,
        IntegerBinary::CmpGtI16x16 => Kind::PackedCmpGtI16x8Reg,
        IntegerBinary::BitAndNotI16x16 | IntegerBinary::BitAndNotU8x32 => {
            Kind::PackedBitAndNotI16x8Reg
        }
        IntegerBinary::AbsDiffI16x16 => Kind::PackedAbsDiffI16x8Reg,
        IntegerBinary::WrappingAddI8x64 | IntegerBinary::WrappingAddU8x32 => {
            Kind::PackedAddU8x16Reg
        }
        IntegerBinary::WrappingSubI8x64 | IntegerBinary::WrappingSubU8x32 => {
            Kind::PackedSubU8x16Reg
        }
        IntegerBinary::SaturatingAddI8x64 | IntegerBinary::SaturatingAddI8x32 => {
            Kind::PackedSaturatingAddI8x16Reg
        }
        IntegerBinary::SaturatingAddU16x32 | IntegerBinary::SaturatingAddU16x16 => {
            Kind::PackedSaturatingAddU16x8Reg
        }
        IntegerBinary::SaturatingSubU16x32 | IntegerBinary::SaturatingSubU16x16 => {
            Kind::PackedSaturatingSubU16x8Reg
        }
        IntegerBinary::MinU16x32 | IntegerBinary::MinU16x16 => Kind::PackedMinU16x8Reg,
        IntegerBinary::MaxU16x32 | IntegerBinary::MaxU16x16 => Kind::PackedMaxU16x8Reg,
        IntegerBinary::CmpEqU16x16 => Kind::PackedCmpEqI16x8Reg,
        IntegerBinary::BitAndI32x8
        | IntegerBinary::BitAndI16x16
        | IntegerBinary::BitAndU16x32
        | IntegerBinary::BitAndU16x16
        | IntegerBinary::BitAndI64x8
        | IntegerBinary::BitAndI64x4
        | IntegerBinary::BitAndI8x64
        | IntegerBinary::BitAndU8x32 => Kind::PackedBitAndU8x16Reg,
        IntegerBinary::BitOrI32x8
        | IntegerBinary::BitOrI16x16
        | IntegerBinary::BitOrU16x32
        | IntegerBinary::BitOrU16x16
        | IntegerBinary::BitOrI64x8
        | IntegerBinary::BitOrI64x4
        | IntegerBinary::BitOrI8x64
        | IntegerBinary::BitOrU8x32 => Kind::PackedBitOrU8x16Reg,
        IntegerBinary::BitXorU16x32
        | IntegerBinary::BitXorU16x16
        | IntegerBinary::BitXorI64x8
        | IntegerBinary::BitXorI64x4 => Kind::PackedBitXorU32x4Reg,
        IntegerBinary::BitXorI8x64 | IntegerBinary::BitXorU8x32 => Kind::PackedBitXorU64x2Reg,
        IntegerBinary::WrappingAddI64x8 | IntegerBinary::WrappingAddI64x4 => {
            Kind::PackedAddU64x2Reg
        }
        IntegerBinary::WrappingSubI64x8 | IntegerBinary::WrappingSubI64x4 => {
            Kind::PackedSubU64x2Reg
        }
        IntegerBinary::CmpEqI64x4 => Kind::PackedCmpEqU64x2Reg,
        IntegerBinary::CmpGtI64x4 => Kind::PackedCmpGtI64x2Reg,
        IntegerBinary::SaturatingSubI8x64 | IntegerBinary::SaturatingSubI8x32 => {
            Kind::PackedSaturatingSubI8x16Reg
        }
        IntegerBinary::MinI8x64 | IntegerBinary::MinI8x32 => Kind::PackedMinI8x16Reg,
        IntegerBinary::MaxI8x64 | IntegerBinary::MaxI8x32 => Kind::PackedMaxI8x16Reg,
        IntegerBinary::CmpGtI8x32 => Kind::PackedCmpGtI8x16Reg,
        IntegerBinary::SaturatingAddU8x32 => Kind::PackedSaturatingAddU8x16Reg,
        IntegerBinary::SaturatingSubU8x32 => Kind::PackedSaturatingSubU8x16Reg,
        IntegerBinary::MinU8x32 => Kind::PackedMinU8x16Reg,
        IntegerBinary::ShuffleBytesU8x32 => Kind::PackedTblU8x16RawReg,
        IntegerBinary::MaxU8x32 => Kind::PackedMaxU8x16Reg,
        IntegerBinary::EqualU8x32 => Kind::PackedCmpEqU8x16Reg,
        IntegerBinary::UnpackLowWordsInLanesI16x16 | IntegerBinary::UnpackLowWordsInLanesU8x32 => {
            Kind::PackedShuffleI16x8Reg {
                lanes: [0, 8, 1, 9, 2, 10, 3, 11],
            }
        }
        IntegerBinary::UnpackHighWordsInLanesI16x16
        | IntegerBinary::UnpackHighWordsInLanesU8x32 => Kind::PackedShuffleI16x8Reg {
            lanes: [4, 12, 5, 13, 6, 14, 7, 15],
        },
        IntegerBinary::UnpackLowBytesInLanesU8x32 => Kind::PackedUnpackLowBytesU8x16Reg,
        IntegerBinary::UnpackHighBytesInLanesU8x32 => Kind::PackedUnpackHighBytesU8x16Reg,
        IntegerBinary::PackI32x8PairInLanesToI16x16Saturating => {
            Kind::PackedPackI32x4PairToI16x8SaturatingReg
        }
        IntegerBinary::UnpackLowDoublewordsInLanesI16x16
        | IntegerBinary::UnpackLowDwordsInLanesI32x8 => Kind::PackedShuffleI16x8Reg {
            lanes: [0, 1, 8, 9, 2, 3, 10, 11],
        },
        IntegerBinary::UnpackHighDoublewordsInLanesI16x16
        | IntegerBinary::UnpackHighDwordsInLanesI32x8 => Kind::PackedShuffleI16x8Reg {
            lanes: [4, 5, 12, 13, 6, 7, 14, 15],
        },
        IntegerBinary::UnpackLowQuadwordsInLanesI16x16 => Kind::PackedShuffleI16x8Reg {
            lanes: [0, 1, 2, 3, 8, 9, 10, 11],
        },
        IntegerBinary::UnpackHighQuadwordsInLanesI16x16 => Kind::PackedShuffleI16x8Reg {
            lanes: [4, 5, 6, 7, 12, 13, 14, 15],
        },
        IntegerBinary::NarrowPairInLanesI16x16ToU8x32Saturating => {
            Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
        }
        _ => return None,
    })
}

fn unary_avx2_256_kind(operation: IntegerUnary) -> Option<SelectedInstructionKind> {
    use SelectedInstructionKind as Kind;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over 256-bit register-to-register unary operations"
    )]
    Some(match operation {
        IntegerUnary::ShiftRightArithmeticI16x16 { count } => Kind::PackedSraI16x16Reg { count },
        IntegerUnary::ShiftLeftI16x16 { count } => Kind::PackedSllI16x16Reg { count },
        IntegerUnary::ShiftRightLogicalI16x16 { count } => Kind::PackedSrlI16x16Reg { count },
        IntegerUnary::ShiftRightArithmeticI32x8 { count } => Kind::PackedSraI32x8Reg { count },
        IntegerUnary::ShiftRightLogicalI32x8 { count } => Kind::PackedSrlI32x8Reg { count },
        IntegerUnary::AbsI8x32 => Kind::PackedAbsI8x32Reg,
        IntegerUnary::WidenLowInLanesU8x32ToI16x16 => Kind::PackedWidenLowInLanesU8x32Reg,
        IntegerUnary::WidenHighInLanesU8x32ToI16x16 => Kind::PackedWidenHighInLanesU8x32Reg,
        _ => return None,
    })
}

// Only a resident YMM needs an extract. A pointer can load just the chosen
// 16 bytes, and a pair of resident 128-bit chunks can forward one unchanged.
fn read_integer_half(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    input: PackedInput,
    operation: IntegerUnary,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "Only integer half projections select a 128-bit chunk"
    )]
    let (byte_offset, kind) = match operation {
        IntegerUnary::LowHalfU8x32 | IntegerUnary::LowHalfI16x16 | IntegerUnary::LowHalfI32x8 => {
            (0, SelectedInstructionKind::PackedExtractLow128Of256Reg)
        }
        IntegerUnary::HighHalfU8x32
        | IntegerUnary::HighHalfI16x16
        | IntegerUnary::HighHalfI32x8 => {
            (16, SelectedInstructionKind::PackedExtractHigh128Of256Reg)
        }
        _ => return Err(invalid()),
    };
    let (pointer, place, base_offset, bytes) = input;
    if bytes != 32 {
        return Err(invalid());
    }
    if pointer.is_none()
        && let Some(vector) = builder
            .transport
            .packed_vector_chunk(place, base_offset, 32)
    {
        let key = builder
            .constraints
            .for_semantic(machine_semantic_kind(kind))
            .ok_or_else(invalid)?;
        let half = push_typed_scratch(builder, key, 1, vec_u128_scalar_type())?;
        builder.emit(kind, key, &[vector, half], provenance(row))?;
        return Ok(half);
    }
    load_chunk_128(builder, row, input, byte_offset)
}

pub(super) fn emit_int256(
    source: &NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let wide_feature =
        crate::instruction_selection::selection::scalar_graph::wide_x86_feature(row.payload());
    let vector_bytes = if matches!(
        wide_feature,
        Some(target::X86TargetFeature::Avx512f | target::X86TargetFeature::Avx512Vnni)
    ) || matches!(*row.payload(), LegalizedScalarInstructionKind::PackedIntegerBinary {operation, ..} if binary_input_bytes(operation) == 64)
    {
        64
    } else {
        32
    };
    let geometry = source.geometry();
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (result, raw_inputs, input_count): (
        &terminal_psi::StructuralOperationResult,
        [Option<(&terminal_psi::StructuralArgument, u32, PackedArrayRole)>; 3],
        usize,
    ) = match row.payload() {
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result,
            operation,
            left,
            right,
        } => {
            terminal_semantics::packed_integer_array_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
            let input_bytes = binary_input_bytes(*operation);
            (
                result,
                [
                    Some((left, input_bytes, PackedArrayRole::Input)),
                    Some((right, input_bytes, PackedArrayRole::RightInput)),
                    None,
                ],
                2,
            )
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            result,
            operation,
            source: argument,
        } => {
            terminal_semantics::packed_integer_unary_array_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over 256-bit integer unary operations"
            )]
            let input_bytes = match operation {
                IntegerUnary::WidenU8x16ToI16x16 | IntegerUnary::WidenI16x8ToI32x8 => 16,
                IntegerUnary::WidenU8x8ToI32x8 => 8,
                IntegerUnary::ShiftRightArithmeticI16x16 { .. }
                | IntegerUnary::ShiftLeftI16x16 { .. }
                | IntegerUnary::ShiftRightLogicalI16x16 { .. }
                | IntegerUnary::AbsI8x32
                | IntegerUnary::BitcastI8x32ToU8x32
                | IntegerUnary::BitcastU8x32ToI8x32
                | IntegerUnary::BitcastI16x16ToU8x32
                | IntegerUnary::BitcastU8x32ToI16x16
                | IntegerUnary::MovemaskU8x32
                | IntegerUnary::ShiftRightArithmeticI32x8 { .. }
                | IntegerUnary::ShiftRightLogicalI32x8 { .. }
                | IntegerUnary::LoadLeI32x8
                | IntegerUnary::BitcastI32x8ToU8x32
                | IntegerUnary::WidenLowInLanesU8x32ToI16x16
                | IntegerUnary::WidenHighInLanesU8x32ToI16x16
                | IntegerUnary::LowHalfU8x32
                | IntegerUnary::HighHalfU8x32
                | IntegerUnary::LowHalfI16x16
                | IntegerUnary::HighHalfI16x16
                | IntegerUnary::LowHalfI32x8
                | IntegerUnary::HighHalfI32x8 => 32,
                _ => unreachable!("handled by packed_integer"),
            };
            (
                result,
                [
                    Some((argument, input_bytes, PackedArrayRole::Input)),
                    None,
                    None,
                ],
                1,
            )
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result,
            operation,
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            terminal_semantics::packed_integer_ternary_array_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
            (
                result,
                [
                    Some((first_operand, vector_bytes, PackedArrayRole::Input)),
                    Some((second_operand, vector_bytes, PackedArrayRole::RightInput)),
                    Some((third_operand, vector_bytes, PackedArrayRole::ThirdInput)),
                ],
                3,
            )
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            operation,
            source: argument,
        } => {
            terminal_semantics::packed_float_unary_operand_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            let bytes = if *operation == FloatUnary::ConvertF16x8ToF32x8 {
                16
            } else {
                32
            };
            (
                result,
                [Some((argument, bytes, PackedArrayRole::Input)), None, None],
                1,
            )
        }
        _ => unreachable!(),
    };

    let result_shape = geometry
        .shape(result.structural_type)
        .map_err(|_| invalid())?;
    let half_result = matches!(
        *row.payload(),
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: IntegerUnary::LowHalfU8x32
                | IntegerUnary::HighHalfU8x32
                | IntegerUnary::LowHalfI16x16
                | IntegerUnary::HighHalfI16x16
                | IntegerUnary::LowHalfI32x8
                | IntegerUnary::HighHalfI32x8,
            ..
        } | LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: FloatUnary::ConvertF32x8ToF16x8,
            ..
        }
    );
    let movemask_u8x32 = matches!(
        *row.payload(),
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: IntegerUnary::MovemaskU8x32,
            ..
        }
    );
    let expected_result_bytes = if movemask_u8x32 {
        4
    } else if half_result {
        16
    } else {
        vector_bytes
    };
    if result_shape.byte_size != expected_result_bytes {
        return Err(invalid());
    }

    let input_pointers = validate_and_project_packed_inputs(
        source,
        row,
        builder,
        result.place,
        &raw_inputs,
        input_count,
        |selected_id, role| {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            match row.payload() {
                LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
                    terminal_semantics::packed_integer_array_type(
                        geometry.indexed(),
                        selected_id,
                        *operation,
                        role,
                    )
                    .is_some()
                }
                LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => {
                    terminal_semantics::packed_integer_unary_array_type(
                        geometry.indexed(),
                        selected_id,
                        *operation,
                        role,
                    )
                    .is_some()
                }
                LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
                    terminal_semantics::packed_integer_ternary_array_type(
                        geometry.indexed(),
                        selected_id,
                        *operation,
                        role,
                    )
                    .is_some()
                }
                LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
                    terminal_semantics::packed_float_unary_operand_type(
                        geometry.indexed(),
                        selected_id,
                        *operation,
                        PackedFloatRole::FirstInput,
                    )
                    .is_some()
                }
                _ => unreachable!(),
            }
        },
    )?;

    let result_vector_ssa = builder.transport.vector_ssa.spec(result.place);
    // Prefer a single 512-bit ZMM VNNI instruction for 64-byte dot-accumulate when
    // the target advertises AVX-512 VNNI; otherwise fall through to 32-byte AVX2 or
    // 16-byte chunked loops.
    if wide_feature == Some(target::X86TargetFeature::Avx512Vnni)
        && builder
            .wide_features
            .contains(target::X86TargetFeature::Avx512Vnni)
    {
        let destination_pointer = if result_vector_ssa
            .is_some_and(|spec| spec.total_bytes == 64 && spec.chunk_bytes == 64)
        {
            None
        } else {
            Some(ensure_packed_destination(
                builder,
                row,
                result.place,
                result_shape.byte_size,
                result_shape.alignment,
            )?)
        };
        return super::packed_f32x8::emit_zmm_operation(
            builder,
            row,
            &input_pointers[..input_count],
            result.place,
            destination_pointer,
            SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16,
            MachineSemanticKind::PackedUsdotAddU8I8x64ToI32x16,
        );
    }
    if vector_bytes == 64
        && let LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } =
            *row.payload()
    {
        use selected_instructions::instructions::IntegerBinary512 as Binary512;
        use target::X86TargetFeature::{Avx512bw, Avx512f};
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "Only full-width lane-local operations have a ZMM form"
        )]
        let (operation_512, feature) = match operation {
            IntegerBinary::WrappingAddU16x32 => (Binary512::AddWord, Avx512bw),
            IntegerBinary::WrappingSubU16x32 => (Binary512::SubWord, Avx512bw),
            IntegerBinary::WrappingMulU16x32 => (Binary512::MulLowWord, Avx512bw),
            IntegerBinary::SaturatingAddU16x32 => (Binary512::AddUnsignedWordSaturating, Avx512bw),
            IntegerBinary::SaturatingSubU16x32 => (Binary512::SubUnsignedWordSaturating, Avx512bw),
            IntegerBinary::MinU16x32 => (Binary512::MinUnsignedWord, Avx512bw),
            IntegerBinary::MaxU16x32 => (Binary512::MaxUnsignedWord, Avx512bw),
            IntegerBinary::BitAndU16x32
            | IntegerBinary::BitAndI64x8
            | IntegerBinary::BitAndI8x64 => (Binary512::And, Avx512f),
            IntegerBinary::BitOrU16x32 | IntegerBinary::BitOrI64x8 | IntegerBinary::BitOrI8x64 => {
                (Binary512::Or, Avx512f)
            }
            IntegerBinary::BitXorU16x32
            | IntegerBinary::BitXorI64x8
            | IntegerBinary::BitXorI8x64 => (Binary512::Xor, Avx512f),
            IntegerBinary::WrappingAddI64x8 => (Binary512::AddQword, Avx512f),
            IntegerBinary::WrappingSubI64x8 => (Binary512::SubQword, Avx512f),
            IntegerBinary::WrappingAddI8x64 => (Binary512::AddByte, Avx512bw),
            IntegerBinary::WrappingSubI8x64 => (Binary512::SubByte, Avx512bw),
            IntegerBinary::SaturatingAddI8x64 => (Binary512::AddSignedByteSaturating, Avx512bw),
            IntegerBinary::SaturatingSubI8x64 => (Binary512::SubSignedByteSaturating, Avx512bw),
            IntegerBinary::MinI8x64 => (Binary512::MinSignedByte, Avx512bw),
            IntegerBinary::MaxI8x64 => (Binary512::MaxSignedByte, Avx512bw),
            _ => return Err(invalid()),
        };
        if builder.wide_features.contains(feature) {
            let destination_pointer = if result_vector_ssa
                .is_some_and(|spec| spec.total_bytes == 64 && spec.chunk_bytes == 64)
            {
                None
            } else {
                Some(ensure_packed_destination(
                    builder,
                    row,
                    result.place,
                    result_shape.byte_size,
                    result_shape.alignment,
                )?)
            };
            return super::packed_f32x8::emit_zmm_operation(
                builder,
                row,
                &input_pointers[..input_count],
                result.place,
                destination_pointer,
                SelectedInstructionKind::PackedIntegerBinary512 {
                    operation: operation_512,
                },
                MachineSemanticKind::PackedIntegerBinary512,
            );
        }
    }
    let vector_128_type = vec_u128_scalar_type();
    let vector_256_type = vec_u256_scalar_type();
    let vnni_encoding = builder.vnni_encoding;

    if movemask_u8x32 {
        let gpr_type = gpr_u64_scalar_type();
        let mask_result = if let (Some(load256), Some(movemask_256_key)) = (
            builder.constraints.packed_load_256,
            builder.constraints.packed_movemask_u8x32_reg,
        ) {
            let source_vector = load_chunk_256(builder, row, load256, input_pointers[0], 0)?;
            let mask_gpr = push_typed_scratch(builder, movemask_256_key, 1, gpr_type)?;
            builder.emit(
                SelectedInstructionKind::PackedMovemaskU8x32Reg,
                movemask_256_key,
                &[source_vector, mask_gpr],
                provenance(row),
            )?;
            mask_gpr
        } else {
            let movemask_128_key = builder
                .constraints
                .packed_movemask_u8x16_reg
                .ok_or_else(invalid)?;
            let shift_left_key = builder.constraints.extend_integer_word;
            let or_key = builder
                .constraints
                .for_semantic(MachineSemanticKind::BitwiseOrI64)
                .ok_or_else(invalid)?;
            let mut halves = [VirtualRegisterId(0); 2];
            for (half_index, byte_offset) in [0u32, 16u32].into_iter().enumerate() {
                let source_chunk = load_chunk_128(builder, row, input_pointers[0], byte_offset)?;
                let mask_register = push_typed_scratch(builder, movemask_128_key, 1, gpr_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedMovemaskU8x16Reg,
                    movemask_128_key,
                    &[source_chunk, mask_register],
                    provenance(row),
                )?;
                halves[half_index] = mask_register;
            }
            let high_shifted = push_typed_scratch(builder, shift_left_key, 1, gpr_type)?;
            builder.emit(
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 16 },
                shift_left_key,
                &[halves[1], high_shifted],
                provenance(row),
            )?;
            let combined = push_typed_scratch(builder, or_key, 2, gpr_type)?;
            builder.emit(
                SelectedInstructionKind::BitwiseOrI64,
                or_key,
                &[halves[0], high_shifted, combined],
                provenance(row),
            )?;
            combined
        };
        if result.claims.is_empty()
            && result.qualification_establishments.is_empty()
            && (builder
                .transport
                .place_aliasing
                .is_fragment_eligible(result.place)
                || builder
                    .transport
                    .place_aliasing
                    .is_deferred_fragment_eligible(source, row.operation, result.place))
        {
            builder
                .transport
                .fragments
                .push(super::super::TransportFragment {
                    place: result.place,
                    byte_offset: 0,
                    byte_size: 4,
                    register: mask_result,
                });
            return Ok(());
        }
        let store_key = builder.constraints.store.ok_or_else(invalid)?;
        let destination = ensure_packed_destination(
            builder,
            row,
            result.place,
            result_shape.byte_size,
            result_shape.alignment,
        )?;
        memory(
            builder,
            row,
            result.place,
            0,
            4,
            SelectedMemoryAccessRole::WritePlace,
        )?;
        builder.emit(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            store_key,
            &[destination, mask_result],
            provenance(row),
        )?;
        builder.transport.pointers.push((result.place, destination));
        return Ok(());
    }

    // x86-64 AVX2 path: emit 256-bit VECTOR256 register instructions directly.
    let (Some(load256), Some(store256)) = (
        builder.constraints.packed_load_256,
        builder.constraints.packed_store_256,
    ) else {
        let ssa_128 = result_vector_ssa.is_some_and(|spec| {
            spec.total_bytes == result_shape.byte_size && spec.chunk_bytes == 16
        }) && !matches!(
            *row.payload(),
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: FloatUnary::ConvertF32x8ToF16x8,
                ..
            }
        );
        let destination = if ssa_128 {
            None
        } else {
            Some(ensure_packed_destination(
                builder,
                row,
                result.place,
                result_shape.byte_size,
                result_shape.alignment,
            )?)
        };
        return emit_integer_chunks_128(
            builder,
            row,
            result,
            &input_pointers,
            destination,
            vector_bytes,
        );
    };
    let ssa_256 = result_vector_ssa
        .is_some_and(|spec| spec.total_bytes == vector_bytes && spec.chunk_bytes == 32);
    let ssa_128 =
        result_vector_ssa.is_some_and(|spec| spec.total_bytes == 16 && spec.chunk_bytes == 16);
    let destination = if ssa_256 || ssa_128 {
        None
    } else {
        Some(ensure_packed_destination(
            builder,
            row,
            result.place,
            result_shape.byte_size,
            result_shape.alignment,
        )?)
    };
    let first_instruction = builder.instructions.len();
    for byte_offset in (0..vector_bytes).step_by(32) {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let output_vector = match row.payload() {
            LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
                let kind = if *operation == IntegerTernary::SdotAddI8x32ToI32x8 {
                    SelectedInstructionKind::PackedSdotAddI8x32ToI32x8Reg { vnni_encoding }
                } else if let Some(encoding) = vnni_encoding {
                    SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { encoding }
                } else {
                    SelectedInstructionKind::PackedUsdotAddU8I8x32ToI32x8Reg
                };
                let key = builder
                    .constraints
                    .for_semantic(machine_semantic_kind(kind))
                    .ok_or_else(invalid)?;
                let left = load_chunk_256(builder, row, load256, input_pointers[0], byte_offset)?;
                let right = load_chunk_256(builder, row, load256, input_pointers[1], byte_offset)?;
                let accumulator =
                    load_chunk_256(builder, row, load256, input_pointers[2], byte_offset)?;
                let destination_vector = push_typed_scratch(builder, key, 3, vector_256_type)?;
                if matches!(
                    kind,
                    SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { .. }
                ) {
                    let tied_accumulator = if input_pointers[2].0.is_none() {
                        let copy256 = builder
                            .constraints
                            .packed_copy_256_reg
                            .ok_or_else(invalid)?;
                        let fresh = push_typed_scratch(builder, copy256, 1, vector_256_type)?;
                        builder.emit(
                            SelectedInstructionKind::PackedCopy256Reg,
                            copy256,
                            &[accumulator, fresh],
                            provenance(row),
                        )?;
                        fresh
                    } else {
                        accumulator
                    };
                    builder.emit(
                        kind,
                        key,
                        &[left, right, tied_accumulator, destination_vector],
                        provenance(row),
                    )?;
                } else {
                    let first_scratch = push_typed_scratch(builder, key, 4, vector_256_type)?;
                    let second_scratch = push_typed_scratch(builder, key, 5, vector_256_type)?;
                    builder.emit(
                        kind,
                        key,
                        &[
                            left,
                            right,
                            accumulator,
                            destination_vector,
                            first_scratch,
                            second_scratch,
                        ],
                        provenance(row),
                    )?;
                }
                destination_vector
            }
            LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
                if *operation == FloatUnary::ConvertF16x8ToF32x8 {
                    let key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedConvertF16x8ToF32x8Reg)
                        .ok_or_else(invalid)?;
                    let input = load_chunk_128(builder, row, input_pointers[0], 0)?;
                    let output = push_typed_scratch(builder, key, 1, vector_256_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg,
                        key,
                        &[input, output],
                        provenance(row),
                    )?;
                    output
                } else {
                    let key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedConvertF32x8ToF16x8Reg)
                        .ok_or_else(invalid)?;
                    let input =
                        load_chunk_256(builder, row, load256, input_pointers[0], byte_offset)?;
                    let output = push_typed_scratch(builder, key, 1, vector_128_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedConvertF32x8ToF16x8Reg,
                        key,
                        &[input, output],
                        provenance(row),
                    )?;
                    store_chunk_128(builder, row, result.place, destination, output, 0)?;
                    finish_wide_result(builder, row, result.place, destination, first_instruction);
                    return Ok(());
                }
            }
            LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation:
                    IntegerBinary::ConcatPairI16x8ToI16x16
                    | IntegerBinary::ConcatPairU8x16ToU8x32
                    | IntegerBinary::ConcatPairI32x4ToI32x8,
                ..
            } => {
                // Load each 128-bit half via `PackedLoad128` so `vec128_promotion`
                // forwards upstream `xmm` values directly into `vinserti128`
                // with zero stack spills or store-forwarding stalls.
                let insert_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedInsertHigh128Of256Reg)
                    .ok_or_else(invalid)?;
                let low_half = load_chunk_128(builder, row, input_pointers[0], 0)?;
                let high_half = load_chunk_128(builder, row, input_pointers[1], 0)?;
                let output = push_typed_scratch(builder, insert_key, 2, vector_256_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedInsertHigh128Of256Reg,
                    insert_key,
                    &[low_half, high_half, output],
                    provenance(row),
                )?;
                output
            }
            LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: IntegerBinary::BroadcastPairI16x4ToI16x16,
                ..
            } => {
                // Broadcast each half from memory (a pure load, no shuffle uop),
                // then keep the low lane of the first and the high lane of the
                // second with a dword blend.
                let blend_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedBlendHalvesI256Reg)
                    .ok_or_else(invalid)?;
                let mut halves = [VirtualRegisterId(0); 2];
                for (slot_index, half) in halves.iter_mut().enumerate() {
                    let (pointer_opt, place, base_offset, bytes) = input_pointers[slot_index];
                    let pointer_register = pointer_opt.ok_or_else(invalid)?;
                    let vector_register = push_typed_scratch(builder, load256, 1, vector_256_type)?;
                    memory(
                        builder,
                        row,
                        place,
                        base_offset,
                        bytes,
                        SelectedMemoryAccessRole::ReadPlace,
                    )?;
                    builder.emit(
                        SelectedInstructionKind::PackedBroadcastLoad64To256 { byte_offset: 0 },
                        load256,
                        &[pointer_register, vector_register],
                        provenance(row),
                    )?;
                    *half = vector_register;
                }
                let output = push_typed_scratch(builder, blend_key, 2, vector_256_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedBlendHalvesI256Reg,
                    blend_key,
                    &[halves[0], halves[1], output],
                    provenance(row),
                )?;
                output
            }
            LegalizedScalarInstructionKind::PackedIntegerUnary {
                operation:
                    unary_operation @ (IntegerUnary::LowHalfU8x32
                    | IntegerUnary::HighHalfU8x32
                    | IntegerUnary::LowHalfI16x16
                    | IntegerUnary::HighHalfI16x16
                    | IntegerUnary::LowHalfI32x8
                    | IntegerUnary::HighHalfI32x8),
                ..
            } => {
                let half = read_integer_half(builder, row, input_pointers[0], *unary_operation)?;
                store_chunk_128(builder, row, result.place, destination, half, 0)?;
                finish_wide_result(builder, row, result.place, destination, first_instruction);
                return Ok(());
            }
            LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
                let register_kind = binary_avx2_256_kind(*operation).ok_or_else(invalid)?;
                let register_key = builder
                    .constraints
                    .for_semantic(machine_semantic_kind(register_kind))
                    .ok_or_else(invalid)?;
                let left_vector =
                    load_chunk_256(builder, row, load256, input_pointers[0], byte_offset)?;
                let right_vector =
                    load_chunk_256(builder, row, load256, input_pointers[1], byte_offset)?;
                let output = push_typed_scratch(builder, register_key, 2, vector_256_type)?;
                builder.emit(
                    register_kind,
                    register_key,
                    &[left_vector, right_vector, output],
                    provenance(row),
                )?;
                output
            }
            LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => {
                if let Some(register_kind) = unary_avx2_256_kind(*operation) {
                    let register_key = builder
                        .constraints
                        .for_semantic(machine_semantic_kind(register_kind))
                        .ok_or_else(invalid)?;
                    let source_vector =
                        load_chunk_256(builder, row, load256, input_pointers[0], byte_offset)?;
                    let output = push_typed_scratch(builder, register_key, 1, vector_256_type)?;
                    builder.emit(
                        register_kind,
                        register_key,
                        &[source_vector, output],
                        provenance(row),
                    )?;
                    output
                } else if matches!(
                    operation,
                    IntegerUnary::BitcastI32x8ToU8x32
                        | IntegerUnary::LoadLeI32x8
                        | IntegerUnary::BitcastI8x32ToU8x32
                        | IntegerUnary::BitcastU8x32ToI8x32
                        | IntegerUnary::BitcastI16x16ToU8x32
                        | IntegerUnary::BitcastU8x32ToI16x16
                ) {
                    load_chunk_256(builder, row, load256, input_pointers[0], byte_offset)?
                } else if matches!(
                    operation,
                    IntegerUnary::WidenU8x16ToI16x16 | IntegerUnary::WidenI16x8ToI32x8
                ) {
                    let register_kind = if *operation == IntegerUnary::WidenU8x16ToI16x16 {
                        SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg
                    } else {
                        SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg
                    };
                    let register_key = builder
                        .constraints
                        .for_semantic(machine_semantic_kind(register_kind))
                        .ok_or_else(invalid)?;
                    let input = load_chunk_128(builder, row, input_pointers[0], 0)?;
                    let output = push_typed_scratch(builder, register_key, 1, vector_256_type)?;
                    builder.emit(
                        register_kind,
                        register_key,
                        &[input, output],
                        provenance(row),
                    )?;
                    output
                } else if *operation == IntegerUnary::WidenU8x8ToI32x8 {
                    let register_key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedWidenU8x8ToI32x8Reg)
                        .ok_or_else(invalid)?;
                    let loaded_vector = load_64_zero_extend(builder, row, input_pointers[0], 0)?;
                    let output = push_typed_scratch(builder, register_key, 1, vector_256_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedWidenU8x8ToI32x8Reg,
                        register_key,
                        &[loaded_vector, output],
                        provenance(row),
                    )?;
                    output
                } else {
                    return Err(invalid());
                }
            }
            _ => unreachable!(),
        };
        store_chunk_256(
            builder,
            row,
            store256,
            result.place,
            destination,
            output_vector,
            byte_offset,
        )?;
    }
    finish_wide_result(builder, row, result.place, destination, first_instruction);
    Ok(())
}

fn broadcast_u32(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    value: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let scalar = push_typed_scratch(
        builder,
        builder.constraints.materialize_i64,
        0,
        gpr_u64_scalar_type(),
    )?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(value)),
        scalar,
        provenance(row),
    )?;
    let key = builder
        .constraints
        .for_semantic(MachineSemanticKind::PackedBroadcastGpr)
        .ok_or_else(invalid)?;
    let vector = push_typed_scratch(builder, key, 1, vec_u128_scalar_type())?;
    builder.emit(
        SelectedInstructionKind::PackedBroadcastGpr {
            lane_bytes: 4,
            half_width: false,
        },
        key,
        &[scalar, vector],
        provenance(row),
    )?;
    Ok(vector)
}

fn emit_integer_chunks_128(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    result: &terminal_psi::StructuralOperationResult,
    input_pointers: &[PackedInput; 3],
    destination: Option<VirtualRegisterId>,
    vector_bytes: u32,
) -> Result<(), SelectedInstructionError> {
    let first_instruction = builder.instructions.len();
    let vector_128_type = vec_u128_scalar_type();

    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match row.payload() {
        LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
            let kind = if *operation == IntegerTernary::SdotAddI8x32ToI32x8 {
                SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
            } else {
                SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg
            };
            let key = builder
                .constraints
                .for_semantic(machine_semantic_kind(kind))
                .ok_or_else(invalid)?;
            for byte_offset in (0..vector_bytes).step_by(16) {
                let left_chunk = load_chunk_128(builder, row, input_pointers[0], byte_offset)?;
                let right_chunk = load_chunk_128(builder, row, input_pointers[1], byte_offset)?;
                let accumulator_chunk =
                    load_chunk_128(builder, row, input_pointers[2], byte_offset)?;
                let output = push_typed_scratch(builder, key, 3, vector_128_type)?;
                builder.emit(
                    kind,
                    key,
                    &[left_chunk, right_chunk, accumulator_chunk, output],
                    provenance(row),
                )?;
                store_chunk_128(builder, row, result.place, destination, output, byte_offset)?;
            }
        }
        LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
            let widen = *operation == FloatUnary::ConvertF16x8ToF32x8;
            // A paired conversion reads all eight halves before either result
            // is written. Keep the two 128-bit results in increasing lane order.
            if widen
                && let Some(key) = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedConvertF16x8ToF32x8Reg)
            {
                let input = load_chunk_128(builder, row, input_pointers[0], 0)?;
                let low = push_typed_scratch(builder, key, 1, vector_128_type)?;
                let high = push_typed_scratch(builder, key, 2, vector_128_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg,
                    key,
                    &[input, low, high],
                    provenance(row),
                )?;
                store_chunk_128(builder, row, result.place, destination, low, 0)?;
                store_chunk_128(builder, row, result.place, destination, high, 16)?;
            } else {
                let kind = if widen {
                    SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg
                } else {
                    SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg
                };
                let key = builder
                    .constraints
                    .for_semantic(machine_semantic_kind(kind))
                    .ok_or_else(invalid)?;
                for half in [0u32, 1] {
                    let input = if widen {
                        load_64_zero_extend(builder, row, input_pointers[0], 8 * half)?
                    } else {
                        load_chunk_128(builder, row, input_pointers[0], 16 * half)?
                    };
                    let output = push_typed_scratch(builder, key, 1, vector_128_type)?;
                    builder.emit(kind, key, &[input, output], provenance(row))?;
                    if widen {
                        store_chunk_128(
                            builder,
                            row,
                            result.place,
                            destination,
                            output,
                            16 * half,
                        )?;
                    } else {
                        let destination_pointer = destination.ok_or_else(invalid)?;
                        let store64 = builder.constraints.packed_store_64.ok_or_else(invalid)?;
                        memory(
                            builder,
                            row,
                            result.place,
                            8 * half,
                            8,
                            SelectedMemoryAccessRole::WritePlace,
                        )?;
                        builder.emit(
                            SelectedInstructionKind::PackedStore64 {
                                byte_offset: 8 * half,
                            },
                            store64,
                            &[destination_pointer, output],
                            provenance(row),
                        )?;
                    }
                }
            }
        }
        LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
            if let Some(register_kind) = binary_chunk_128_kind(*operation) {
                let register_key = builder
                    .constraints
                    .for_semantic(machine_semantic_kind(register_kind))
                    .ok_or_else(invalid)?;
                for half_offset in (0..vector_bytes).step_by(16) {
                    let left_vector = load_chunk_128(builder, row, input_pointers[0], half_offset)?;
                    let right_vector =
                        load_chunk_128(builder, row, input_pointers[1], half_offset)?;
                    let output_vector =
                        push_typed_scratch(builder, register_key, 2, vector_128_type)?;
                    builder.emit(
                        register_kind,
                        register_key,
                        &[left_vector, right_vector, output_vector],
                        provenance(row),
                    )?;
                    store_chunk_128(
                        builder,
                        row,
                        result.place,
                        destination,
                        output_vector,
                        half_offset,
                    )?;
                }
            } else if *operation == IntegerBinary::BroadcastPairI16x4ToI16x16 {
                // Each 128-bit half holds one input repeated in both quadwords.
                let register_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedShuffleI16x8Reg)
                    .ok_or_else(invalid)?;
                for (input_index, destination_byte_offset) in [(0usize, 0u32), (1usize, 16u32)] {
                    let loaded_vector =
                        load_64_zero_extend(builder, row, input_pointers[input_index], 0)?;
                    let output_vector =
                        push_typed_scratch(builder, register_key, 2, vector_128_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedShuffleI16x8Reg {
                            lanes: [0, 1, 2, 3, 8, 9, 10, 11],
                        },
                        register_key,
                        &[loaded_vector, loaded_vector, output_vector],
                        provenance(row),
                    )?;
                    store_chunk_128(
                        builder,
                        row,
                        result.place,
                        destination,
                        output_vector,
                        destination_byte_offset,
                    )?;
                }
            } else if matches!(
                operation,
                IntegerBinary::ConcatPairU8x16ToU8x32
                    | IntegerBinary::ConcatPairI16x8ToI16x16
                    | IntegerBinary::ConcatPairI32x4ToI32x8
            ) {
                for (input_index, destination_byte_offset) in [(0usize, 0u32), (1usize, 16u32)] {
                    let vector_register =
                        load_chunk_128(builder, row, input_pointers[input_index], 0)?;
                    store_chunk_128(
                        builder,
                        row,
                        result.place,
                        destination,
                        vector_register,
                        destination_byte_offset,
                    )?;
                }
            } else if let IntegerBinary::Permute2x128I16x16 { imm } = *operation {
                let mut zero_vector = None;
                for (selector, destination_byte_offset) in
                    [(imm & 0x0f, 0u32), ((imm >> 4) & 0x0f, 16u32)]
                {
                    let vector_register = if (selector & 8) != 0 {
                        if let Some(existing_zero) = zero_vector {
                            existing_zero
                        } else {
                            let xor_key = builder
                                .constraints
                                .for_semantic(MachineSemanticKind::PackedBitXorU64x2Reg)
                                .ok_or_else(invalid)?;
                            let source_chunk = load_chunk_128(builder, row, input_pointers[0], 0)?;
                            let created_zero =
                                push_typed_scratch(builder, xor_key, 2, vector_128_type)?;
                            builder.emit(
                                SelectedInstructionKind::PackedBitXorU64x2Reg,
                                xor_key,
                                &[source_chunk, source_chunk, created_zero],
                                provenance(row),
                            )?;
                            zero_vector = Some(created_zero);
                            created_zero
                        }
                    } else {
                        let input_index = usize::from((selector >> 1) & 1);
                        let source_byte_offset = if (selector & 1) == 0 { 0u32 } else { 16u32 };
                        load_chunk_128(
                            builder,
                            row,
                            input_pointers[input_index],
                            source_byte_offset,
                        )?
                    };
                    store_chunk_128(
                        builder,
                        row,
                        result.place,
                        destination,
                        vector_register,
                        destination_byte_offset,
                    )?;
                }
            } else if *operation == IntegerBinary::PermuteVarI32x8 {
                // The x86-64 AVX2 catalog selects VPERMD above. For 128-bit
                // chunks use the two-table operation, never a scalar gather.
                use SelectedInstructionKind as Kind;
                let low = load_chunk_128(builder, row, input_pointers[0], 0)?;
                let high = load_chunk_128(builder, row, input_pointers[0], 16)?;
                let indices = [
                    load_chunk_128(builder, row, input_pointers[1], 0)?,
                    load_chunk_128(builder, row, input_pointers[1], 16)?,
                ];
                let mask = broadcast_u32(builder, row, 7)?;
                let scale = broadcast_u32(builder, row, 0x0404_0404)?;
                let offsets = broadcast_u32(builder, row, 0x0302_0100)?;
                let mut emit_vector = |kind, inputs: &[VirtualRegisterId]| {
                    let key = builder
                        .constraints
                        .for_semantic(machine_semantic_kind(kind))
                        .ok_or_else(invalid)?;
                    let output = push_typed_scratch(builder, key, inputs.len(), vector_128_type)?;
                    let mut operands = [output; 4];
                    operands[..inputs.len()].copy_from_slice(inputs);
                    builder.emit(kind, key, &operands[..=inputs.len()], provenance(row))?;
                    Ok::<_, SelectedInstructionError>(output)
                };
                // For lane k, TBL needs bytes [4k, 4k+1, 4k+2, 4k+3].
                // Mask before multiplication so no byte carries into its neighbor.
                let mut outputs = indices;
                for output in &mut outputs {
                    let lane = emit_vector(Kind::PackedBitAndU32x4Reg, &[*output, mask])?;
                    let bases = emit_vector(Kind::PackedMulI32x4Reg, &[lane, scale])?;
                    let bytes = emit_vector(Kind::PackedAddU32x4Reg, &[bases, offsets])?;
                    *output = emit_vector(Kind::PackedTableLookup2U8x16Reg, &[low, high, bytes])?;
                }
                store_chunk_128(builder, row, result.place, destination, outputs[0], 0)?;
                store_chunk_128(builder, row, result.place, destination, outputs[1], 16)?;
            } else if matches!(
                operation,
                IntegerBinary::PackI32x8PairToI16x16Saturating
                    | IntegerBinary::NarrowPairI16x16ToU8x32Saturating
            ) {
                // Linear order: result[0..16] packs left[0..16] with left[16..32];
                // result[16..32] packs right[0..16] with right[16..32].
                let register_kind = if *operation == IntegerBinary::PackI32x8PairToI16x16Saturating
                {
                    SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
                } else {
                    SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
                };
                let register_key = builder
                    .constraints
                    .for_semantic(machine_semantic_kind(register_kind))
                    .ok_or_else(invalid)?;
                for (input_index, destination_byte_offset) in [(0usize, 0u32), (1usize, 16u32)] {
                    let low_chunk = load_chunk_128(builder, row, input_pointers[input_index], 0)?;
                    let high_chunk = load_chunk_128(builder, row, input_pointers[input_index], 16)?;
                    let output_vector =
                        push_typed_scratch(builder, register_key, 2, vector_128_type)?;
                    builder.emit(
                        register_kind,
                        register_key,
                        &[low_chunk, high_chunk, output_vector],
                        provenance(row),
                    )?;
                    store_chunk_128(
                        builder,
                        row,
                        result.place,
                        destination,
                        output_vector,
                        destination_byte_offset,
                    )?;
                }
            } else {
                return Err(invalid());
            }
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => match operation {
            IntegerUnary::ShiftRightArithmeticI16x16 { count }
            | IntegerUnary::ShiftLeftI16x16 { count }
            | IntegerUnary::ShiftRightLogicalI16x16 { count }
            | IntegerUnary::ShiftRightArithmeticI32x8 { count }
            | IntegerUnary::ShiftRightLogicalI32x8 { count } => {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "arm guard restricts to the five 256-bit integer shift operations"
                )]
                let register_kind = match operation {
                    IntegerUnary::ShiftRightArithmeticI16x16 { .. } => {
                        SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg {
                            count: *count,
                        }
                    }
                    IntegerUnary::ShiftLeftI16x16 { .. } => {
                        SelectedInstructionKind::PackedShiftLeftI16x8Reg { count: *count }
                    }
                    IntegerUnary::ShiftRightLogicalI16x16 { .. } => {
                        SelectedInstructionKind::PackedShiftRightLogicalI16x8Reg { count: *count }
                    }
                    IntegerUnary::ShiftRightArithmeticI32x8 { .. } => {
                        SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg {
                            count: *count,
                        }
                    }
                    IntegerUnary::ShiftRightLogicalI32x8 { .. } => {
                        SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { count: *count }
                    }
                    _ => unreachable!(),
                };
                let register_key = builder
                    .constraints
                    .for_semantic(machine_semantic_kind(register_kind))
                    .ok_or_else(invalid)?;
                for half_offset in [0u32, 16u32] {
                    let source_vector =
                        load_chunk_128(builder, row, input_pointers[0], half_offset)?;
                    let output_vector =
                        push_typed_scratch(builder, register_key, 1, vector_128_type)?;
                    builder.emit(
                        register_kind,
                        register_key,
                        &[source_vector, output_vector],
                        provenance(row),
                    )?;
                    store_chunk_128(
                        builder,
                        row,
                        result.place,
                        destination,
                        output_vector,
                        half_offset,
                    )?;
                }
            }
            IntegerUnary::AbsI8x32 => {
                let register_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedAbsI8x16Reg)
                    .ok_or_else(invalid)?;
                for half_offset in [0u32, 16u32] {
                    let source_vector =
                        load_chunk_128(builder, row, input_pointers[0], half_offset)?;
                    let output_vector =
                        push_typed_scratch(builder, register_key, 1, vector_128_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedAbsI8x16Reg,
                        register_key,
                        &[source_vector, output_vector],
                        provenance(row),
                    )?;
                    store_chunk_128(
                        builder,
                        row,
                        result.place,
                        destination,
                        output_vector,
                        half_offset,
                    )?;
                }
            }
            IntegerUnary::BitcastI32x8ToU8x32
            | IntegerUnary::LoadLeI32x8
            | IntegerUnary::BitcastI8x32ToU8x32
            | IntegerUnary::BitcastU8x32ToI8x32
            | IntegerUnary::BitcastI16x16ToU8x32
            | IntegerUnary::BitcastU8x32ToI16x16 => {
                for half_offset in [0u32, 16u32] {
                    let vector_register =
                        load_chunk_128(builder, row, input_pointers[0], half_offset)?;
                    store_chunk_128(
                        builder,
                        row,
                        result.place,
                        destination,
                        vector_register,
                        half_offset,
                    )?;
                }
            }
            IntegerUnary::WidenU8x16ToI16x16 => {
                let register_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenU8x8ToI16x8Reg)
                    .ok_or_else(invalid)?;
                if let Some(high_key) = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg)
                {
                    let source_vector = load_chunk_128(builder, row, input_pointers[0], 0)?;
                    let low_vector = push_typed_scratch(builder, register_key, 1, vector_128_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                        register_key,
                        &[source_vector, low_vector],
                        provenance(row),
                    )?;
                    store_chunk_128(builder, row, result.place, destination, low_vector, 0)?;
                    let high_vector = push_typed_scratch(builder, high_key, 1, vector_128_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg,
                        high_key,
                        &[source_vector, high_vector],
                        provenance(row),
                    )?;
                    store_chunk_128(builder, row, result.place, destination, high_vector, 16)?;
                } else {
                    for (source_byte_offset, destination_byte_offset) in
                        [(0u32, 0u32), (8u32, 16u32)]
                    {
                        let source_vector = load_64_zero_extend(
                            builder,
                            row,
                            input_pointers[0],
                            source_byte_offset,
                        )?;
                        let output_vector =
                            push_typed_scratch(builder, register_key, 1, vector_128_type)?;
                        builder.emit(
                            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                            register_key,
                            &[source_vector, output_vector],
                            provenance(row),
                        )?;
                        store_chunk_128(
                            builder,
                            row,
                            result.place,
                            destination,
                            output_vector,
                            destination_byte_offset,
                        )?;
                    }
                }
            }
            IntegerUnary::WidenLowInLanesU8x32ToI16x16
            | IntegerUnary::WidenHighInLanesU8x32ToI16x16 => {
                let register_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenU8x8ToI16x8Reg)
                    .ok_or_else(invalid)?;
                let is_low = matches!(operation, IntegerUnary::WidenLowInLanesU8x32ToI16x16);
                if let Some(high_key) = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg)
                {
                    let (widen_kind, widen_key) = if is_low {
                        (
                            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                            register_key,
                        )
                    } else {
                        (
                            SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg,
                            high_key,
                        )
                    };
                    for half_offset in [0u32, 16u32] {
                        let source_vector =
                            load_chunk_128(builder, row, input_pointers[0], half_offset)?;
                        let output_vector =
                            push_typed_scratch(builder, widen_key, 1, vector_128_type)?;
                        builder.emit(
                            widen_kind,
                            widen_key,
                            &[source_vector, output_vector],
                            provenance(row),
                        )?;
                        store_chunk_128(
                            builder,
                            row,
                            result.place,
                            destination,
                            output_vector,
                            half_offset,
                        )?;
                    }
                } else {
                    let start_offset = if is_low { 0u32 } else { 8u32 };
                    for half_offset in [0u32, 16u32] {
                        let source_vector = load_64_zero_extend(
                            builder,
                            row,
                            input_pointers[0],
                            half_offset + start_offset,
                        )?;
                        let output_vector =
                            push_typed_scratch(builder, register_key, 1, vector_128_type)?;
                        builder.emit(
                            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                            register_key,
                            &[source_vector, output_vector],
                            provenance(row),
                        )?;
                        store_chunk_128(
                            builder,
                            row,
                            result.place,
                            destination,
                            output_vector,
                            half_offset,
                        )?;
                    }
                }
            }
            IntegerUnary::LowHalfU8x32
            | IntegerUnary::HighHalfU8x32
            | IntegerUnary::LowHalfI16x16
            | IntegerUnary::HighHalfI16x16
            | IntegerUnary::LowHalfI32x8
            | IntegerUnary::HighHalfI32x8 => {
                let half = read_integer_half(builder, row, input_pointers[0], *operation)?;
                store_chunk_128(builder, row, result.place, destination, half, 0)?;
            }
            IntegerUnary::WidenI16x8ToI32x8 => {
                let low_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenLowI16x8ToI32x4Reg)
                    .ok_or_else(invalid)?;
                let high_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenHighI16x8ToI32x4Reg)
                    .ok_or_else(invalid)?;
                let source_vector = load_chunk_128(builder, row, input_pointers[0], 0)?;
                let low_vector = push_typed_scratch(builder, low_key, 1, vector_128_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                    low_key,
                    &[source_vector, low_vector],
                    provenance(row),
                )?;
                store_chunk_128(builder, row, result.place, destination, low_vector, 0)?;
                let high_vector = push_typed_scratch(builder, high_key, 1, vector_128_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                    high_key,
                    &[source_vector, high_vector],
                    provenance(row),
                )?;
                store_chunk_128(builder, row, result.place, destination, high_vector, 16)?;
            }
            IntegerUnary::WidenU8x8ToI32x8 => {
                let widen8_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenU8x8ToI16x8Reg)
                    .ok_or_else(invalid)?;
                let low_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenLowI16x8ToI32x4Reg)
                    .ok_or_else(invalid)?;
                let high_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenHighI16x8ToI32x4Reg)
                    .ok_or_else(invalid)?;
                let source_vector = load_64_zero_extend(builder, row, input_pointers[0], 0)?;
                let widened_i16 = push_typed_scratch(builder, widen8_key, 1, vector_128_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                    widen8_key,
                    &[source_vector, widened_i16],
                    provenance(row),
                )?;
                let low_vector = push_typed_scratch(builder, low_key, 1, vector_128_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                    low_key,
                    &[widened_i16, low_vector],
                    provenance(row),
                )?;
                store_chunk_128(builder, row, result.place, destination, low_vector, 0)?;
                let high_vector = push_typed_scratch(builder, high_key, 1, vector_128_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                    high_key,
                    &[widened_i16, high_vector],
                    provenance(row),
                )?;
                store_chunk_128(builder, row, result.place, destination, high_vector, 16)?;
            }
            _ => unreachable!(),
        },
        _ => unreachable!(),
    }

    finish_wide_result(builder, row, result.place, destination, first_instruction);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as Bin, PackedIntegerUnaryOperation as Un,
    };
    use target::NativeTarget;
    use terminal_psi::StructuralAccess;

    #[test]
    fn projected_integer_half_reads_only_selected_bytes_on_both_targets() {
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            with_builder(target, |builder, row| {
                let place = PlaceId::new(1).unwrap();
                let base = 48;
                let pointer = transport_register(builder, place, base).unwrap();
                let input = (Some(pointer), place, base, 32);
                for (operation, byte_offset) in [
                    (Un::LowHalfU8x32, 0),
                    (Un::HighHalfU8x32, 16),
                    (Un::LowHalfI16x16, 0),
                    (Un::HighHalfI16x16, 16),
                    (Un::LowHalfI32x8, 0),
                    (Un::HighHalfI32x8, 16),
                ] {
                    let start = builder.instructions.len();
                    let half = read_integer_half(builder, row, input, operation).unwrap();
                    assert_eq!(builder.instructions.len(), start + 1);
                    let load = &builder.instructions[start];
                    assert_eq!(
                        load.kind,
                        SelectedInstructionKind::PackedLoad128 { byte_offset }
                    );
                    assert_eq!(load.operands[0].virtual_register, pointer);
                    assert_eq!(load.operands[1].virtual_register, half);
                    let access = &builder.transport.memory[start];
                    assert_eq!(access.instruction, load.id);
                    assert_eq!(access.place, place);
                    assert_eq!(access.byte_offset, base + byte_offset);
                    assert_eq!(access.byte_count, 16);
                }
                let short = (Some(pointer), place, base, 16);
                assert!(read_integer_half(builder, row, short, Un::HighHalfU8x32).is_err());
                assert_eq!(builder.instructions.len(), 6);
                assert_eq!(builder.transport.memory.len(), 6);
            });
        }
    }

    #[test]
    fn resident_integer_halves_need_no_memory() {
        let place = PlaceId::new(1).unwrap();
        let input = (None, place, 0, 32);
        with_builder(NativeTarget::linux_x64(), |builder, row| {
            let key = builder.constraints.packed_load_256.unwrap();
            let vector = push_typed_scratch(builder, key, 1, vec_u256_scalar_type()).unwrap();
            builder.transport.push_packed_vector(place, 0, 32, vector);
            for (operation, expected) in [
                (
                    Un::LowHalfI16x16,
                    SelectedInstructionKind::PackedExtractLow128Of256Reg,
                ),
                (
                    Un::HighHalfI16x16,
                    SelectedInstructionKind::PackedExtractHigh128Of256Reg,
                ),
            ] {
                let half = read_integer_half(builder, row, input, operation).unwrap();
                let extract = builder.instructions.last().unwrap();
                assert_eq!(extract.kind, expected);
                assert_eq!(extract.operands[0].virtual_register, vector);
                assert_eq!(extract.operands[1].virtual_register, half);
            }
            assert_eq!(builder.instructions.len(), 2);
            assert!(builder.transport.memory.is_empty());
        });
        with_builder(NativeTarget::linux_arm64(), |builder, row| {
            let key = builder.constraints.packed_load_128.unwrap();
            for (operation, offset) in [(Un::LowHalfI32x8, 0), (Un::HighHalfI32x8, 16)] {
                let chunk = push_typed_scratch(builder, key, 1, vec_u128_scalar_type()).unwrap();
                builder
                    .transport
                    .push_packed_vector(place, offset, 16, chunk);
                assert_eq!(
                    read_integer_half(builder, row, input, operation).unwrap(),
                    chunk
                );
            }
            assert!(builder.instructions.is_empty());
            assert!(builder.transport.memory.is_empty());
        });
    }

    fn chunk_result() -> terminal_psi::StructuralOperationResult {
        terminal_psi::StructuralOperationResult {
            place: PlaceId::new(3).unwrap(),
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        }
    }

    #[test]
    fn resident_integer_bitcast_preserves_both_halves_and_records_work_once() {
        use operation_evidence::provenance::WorkSettlement;
        with_builder(NativeTarget::linux_arm64(), |builder, row| {
            let source = PlaceId::new(1).unwrap();
            let result = chunk_result();
            let kind = LegalizedScalarInstructionKind::PackedIntegerUnary {
                operation: Un::BitcastI16x16ToU8x32,
                source: terminal_psi::StructuralArgument {
                    place: source,
                    access: StructuralAccess::SharedBorrow,
                    path: Vec::new().into(),
                },
                result: result.clone(),
            };
            let mut row = row.with_kind(&kind);

            let settlement = WorkSettlement {
                site: row.operation.into(),
                units: 4,
            };
            let work = [settlement];
            row.work = &work;
            let key = builder.constraints.packed_load_128.unwrap();
            for offset in [0, 16] {
                let half = push_typed_scratch(builder, key, 1, vec_u128_scalar_type()).unwrap();
                builder
                    .transport
                    .push_packed_vector(source, offset, 16, half);
            }
            let mut inputs = [(None, source, 0, 0); 3];
            inputs[0].3 = 32;
            emit_integer_chunks_128(builder, &row, &result, &inputs, None, 32).unwrap();
            for offset in [0, 16] {
                let half = builder
                    .transport
                    .packed_vector_chunk(source, offset, 16)
                    .unwrap();
                assert_eq!(
                    builder
                        .transport
                        .packed_vector_chunk(result.place, offset, 16),
                    Some(half)
                );
            }
            assert!(builder.instructions.is_empty());
            assert!(builder.transport.memory.is_empty());
            assert_eq!(
                builder.pending_provenance.operations_slice(),
                [row.operation]
            );
            assert_eq!(builder.pending_provenance.work_slice(), [settlement]);
        });
    }

    #[test]
    fn chunked_permutation_keeps_both_results_in_registers() {
        use terminal_psi::StructuralArgument;

        with_builder(NativeTarget::linux_arm64(), |builder, row| {
            let values = PlaceId::new(1).unwrap();
            let indices = PlaceId::new(2).unwrap();
            let result = chunk_result();
            let argument = |place| StructuralArgument {
                place,
                access: StructuralAccess::SharedBorrow,
                path: Vec::new().into(),
            };
            let kind = LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: Bin::PermuteVarI32x8,
                result: result.clone(),
                left: argument(values),
                right: argument(indices),
            };
            let row = row.with_kind(&kind);

            let mut operand = |place| {
                (
                    Some(transport_register(builder, place, 0).unwrap()),
                    place,
                    0,
                    32,
                )
            };
            let inputs = [
                operand(values),
                operand(indices),
                (None, result.place, 0, 0),
            ];
            emit_integer_chunks_128(builder, &row, &result, &inputs, None, 32).unwrap();
            assert!(builder.pending_provenance.is_empty());
            let mut lookups = builder.instructions.iter().filter(|instruction| {
                instruction.kind == SelectedInstructionKind::PackedTableLookup2U8x16Reg
            });
            for offset in [0, 16] {
                let lookup = lookups.next().unwrap();
                assert_eq!(
                    builder
                        .transport
                        .packed_vector_chunk(result.place, offset, 16),
                    Some(lookup.operands[3].virtual_register)
                );
            }
            assert!(lookups.next().is_none());
            assert_eq!(builder.transport.memory.len(), 4);
            assert!(
                builder
                    .transport
                    .memory
                    .iter()
                    .all(|access| access.byte_count == 16
                        && access.role == SelectedMemoryAccessRole::ReadPlace)
            );
        });
    }

    #[test]
    fn binary_input_width_tracks_the_declared_memory_extent() {
        for operation in [
            Bin::WrappingAddU16x32,
            Bin::WrappingSubU16x32,
            Bin::WrappingMulU16x32,
            Bin::SaturatingAddU16x32,
            Bin::SaturatingSubU16x32,
            Bin::MinU16x32,
            Bin::MaxU16x32,
            Bin::BitAndU16x32,
            Bin::BitOrU16x32,
            Bin::BitXorU16x32,
            Bin::WrappingAddI64x8,
            Bin::WrappingSubI64x8,
            Bin::BitAndI64x8,
            Bin::BitOrI64x8,
            Bin::BitXorI64x8,
            Bin::WrappingAddI8x64,
            Bin::WrappingSubI8x64,
            Bin::SaturatingAddI8x64,
            Bin::SaturatingSubI8x64,
            Bin::MinI8x64,
            Bin::MaxI8x64,
            Bin::BitAndI8x64,
            Bin::BitOrI8x64,
            Bin::BitXorI8x64,
        ] {
            assert_eq!(binary_input_bytes(operation), 64);
        }
        assert_eq!(binary_input_bytes(Bin::BroadcastPairI16x4ToI16x16), 8);
        for operation in [
            Bin::ConcatPairU8x16ToU8x32,
            Bin::ConcatPairI16x8ToI16x16,
            Bin::ConcatPairI32x4ToI32x8,
        ] {
            assert_eq!(binary_input_bytes(operation), 16);
        }
        for operation in [
            Bin::SaturatingAddI8x32,
            Bin::WrappingAddU16x16,
            Bin::WrappingSubU16x16,
            Bin::WrappingMulU16x16,
            Bin::SaturatingAddU16x16,
            Bin::SaturatingSubU16x16,
            Bin::MinU16x16,
            Bin::MaxU16x16,
            Bin::CmpEqU16x16,
            Bin::BitAndU16x16,
            Bin::BitOrU16x16,
            Bin::BitXorU16x16,
            Bin::WrappingAddI64x4,
            Bin::WrappingSubI64x4,
            Bin::CmpEqI64x4,
            Bin::CmpGtI64x4,
            Bin::BitAndI64x4,
            Bin::BitOrI64x4,
            Bin::BitXorI64x4,
            Bin::SaturatingSubI8x32,
            Bin::MinI8x32,
            Bin::MaxI8x32,
            Bin::CmpGtI8x32,
            Bin::BitAndNotU8x32,
            Bin::SaturatingAddU8x32,
            Bin::SaturatingSubU8x32,
            Bin::WrappingAddU8x32,
            Bin::WrappingSubU8x32,
        ] {
            assert_eq!(binary_input_bytes(operation), 32);
        }
    }
}
