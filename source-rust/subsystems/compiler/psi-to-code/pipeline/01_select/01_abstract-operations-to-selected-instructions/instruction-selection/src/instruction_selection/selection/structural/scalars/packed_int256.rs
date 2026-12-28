// Selects 256-bit and 512-bit packed integer (and f16x8<->f32x8) operations across AVX-512 VNNI, AVX2, and 128-bit chunked fallbacks.

use super::super::*;
use super::packed_f32x8::{push_typed_scratch, vec_u128_scalar_type, vec_u256_scalar_type};
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::reference_input;
use selected_instructions::MachineSemanticKind;
use semantic_vocabulary::{
    PackedFloatUnaryOperation as Float, PackedIntegerTernaryOperation as Tern,
};
use semantic_vocabulary::{PackedIntegerBinaryOperation as Bin, PackedIntegerUnaryOperation as Un};
use terminal_psi::StructuralAccess;
use terminal_semantics::{PackedArrayRole, PackedFloatRole};

pub(crate) fn is_int256_op(kind: &LegalizedScalarInstructionKind) -> bool {
    matches!(
        kind,
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            operation: Bin::WrappingAddI16x16
                | Bin::WrappingSubI16x16
                | Bin::MulAddWordsI16x16ToI32x8
                | Bin::WrappingAddI32x8
                | Bin::WrappingSubI32x8
                | Bin::WrappingMulI32x8
                | Bin::PackI32x8PairToI16x16Saturating
                | Bin::NarrowPairI16x16ToU8x32Saturating
                | Bin::WrappingAddU8x32
                | Bin::WrappingSubU8x32
                | Bin::SaturatingAddI8x32
                | Bin::WrappingAddU16x16
                | Bin::WrappingSubU16x16
                | Bin::WrappingMulU16x16
                | Bin::SaturatingAddU16x16
                | Bin::SaturatingSubU16x16
                | Bin::MinU16x16
                | Bin::MaxU16x16
                | Bin::CmpEqU16x16
                | Bin::BitAndU16x16
                | Bin::BitOrU16x16
                | Bin::BitXorU16x16
                | Bin::WrappingAddI64x4
                | Bin::WrappingSubI64x4
                | Bin::CmpEqI64x4
                | Bin::CmpGtI64x4
                | Bin::BitAndI64x4
                | Bin::BitOrI64x4
                | Bin::BitXorI64x4
                | Bin::WrappingAddU16x32
                | Bin::WrappingSubU16x32
                | Bin::WrappingMulU16x32
                | Bin::SaturatingAddU16x32
                | Bin::SaturatingSubU16x32
                | Bin::MinU16x32
                | Bin::MaxU16x32
                | Bin::BitAndU16x32
                | Bin::BitOrU16x32
                | Bin::BitXorU16x32
                | Bin::WrappingAddI64x8
                | Bin::WrappingSubI64x8
                | Bin::BitAndI64x8
                | Bin::BitOrI64x8
                | Bin::BitXorI64x8
                | Bin::WrappingAddI8x64
                | Bin::WrappingSubI8x64
                | Bin::SaturatingAddI8x64
                | Bin::SaturatingSubI8x64
                | Bin::MinI8x64
                | Bin::MaxI8x64
                | Bin::BitAndI8x64
                | Bin::BitOrI8x64
                | Bin::BitXorI8x64
                | Bin::SaturatingSubI8x32
                | Bin::MinI8x32
                | Bin::MaxI8x32
                | Bin::CmpGtI8x32
                | Bin::BitAndNotU8x32
                | Bin::SaturatingAddU8x32
                | Bin::SaturatingSubU8x32
                | Bin::BitXorU8x32
                | Bin::BitAndU8x32
                | Bin::BitOrU8x32
                | Bin::MinU8x32
                | Bin::ShuffleBytesU8x32
                | Bin::MaxU8x32
                | Bin::EqualU8x32
                | Bin::UnpackLowWordsInLanesI16x16
                | Bin::UnpackHighWordsInLanesI16x16
                | Bin::PackI32x8PairInLanesToI16x16Saturating
                | Bin::UnpackLowDoublewordsInLanesI16x16
                | Bin::UnpackHighDoublewordsInLanesI16x16
                | Bin::UnpackLowQuadwordsInLanesI16x16
                | Bin::UnpackHighQuadwordsInLanesI16x16
                | Bin::NarrowPairInLanesI16x16ToU8x32Saturating
                | Bin::BroadcastPairI16x4ToI16x16
                | Bin::ConcatPairU8x16ToU8x32
                | Bin::ConcatPairI16x8ToI16x16
                | Bin::ConcatPairI32x4ToI32x8
                | Bin::WrappingMulI16x16
                | Bin::MulHighI16x16
                | Bin::MulHighRoundScaleI16x16
                | Bin::MulAddBytesU8x32I8x32SaturatingToI16x16
                | Bin::AlignRightBytesU8x32 { .. }
                | Bin::Permute2x128I16x16 { .. }
                | Bin::UnpackLowDwordsInLanesI32x8
                | Bin::UnpackHighDwordsInLanesI32x8
                | Bin::UnpackLowBytesInLanesU8x32
                | Bin::UnpackHighBytesInLanesU8x32
                | Bin::UnpackLowWordsInLanesU8x32
                | Bin::UnpackHighWordsInLanesU8x32
                | Bin::MinI32x8
                | Bin::MaxI32x8
                | Bin::BitAndI32x8
                | Bin::BitOrI32x8
                | Bin::PermuteVarI32x8
                | Bin::MinI16x16
                | Bin::MaxI16x16
                | Bin::BitOrI16x16
                | Bin::CmpGtI16x16
                | Bin::BitAndI16x16
                | Bin::BitAndNotI16x16
                | Bin::AbsDiffI16x16,
            ..
        } | LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: Un::ShiftRightArithmeticI16x16 { .. }
                | Un::ShiftLeftI16x16 { .. }
                | Un::ShiftRightLogicalI16x16 { .. }
                | Un::AbsI8x32
                | Un::BitcastI8x32ToU8x32
                | Un::BitcastU8x32ToI8x32
                | Un::BitcastI16x16ToU8x32
                | Un::BitcastU8x32ToI16x16
                | Un::MovemaskU8x32
                | Un::ShiftRightArithmeticI32x8 { .. }
                | Un::ShiftRightLogicalI32x8 { .. }
                | Un::LoadLeI32x8
                | Un::BitcastI32x8ToU8x32
                | Un::WidenU8x16ToI16x16
                | Un::WidenI16x8ToI32x8
                | Un::WidenU8x8ToI32x8
                | Un::WidenLowInLanesU8x32ToI16x16
                | Un::WidenHighInLanesU8x32ToI16x16
                | Un::LowHalfU8x32
                | Un::HighHalfU8x32
                | Un::LowHalfI16x16
                | Un::HighHalfI16x16
                | Un::LowHalfI32x8
                | Un::HighHalfI32x8,
            ..
        } | LegalizedScalarInstructionKind::PackedIntegerTernary {
            operation: Tern::SdotAddI8x32ToI32x8
                | Tern::UsdotAddU8I8x32ToI32x8
                | Tern::UsdotAddU8I8x64ToI32x16,
            ..
        } | LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: Float::ConvertF16x8ToF32x8 | Float::ConvertF32x8ToF16x8,
            ..
        }
    )
}

// Pair operations read a quarter or half of the result from each input.
fn binary_input_bytes(operation: Bin) -> u32 {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "All remaining binary operations accepted by is_int256_op take two full vectors"
    )]
    match operation {
        Bin::BroadcastPairI16x4ToI16x16 => 8,
        Bin::ConcatPairU8x16ToU8x32
        | Bin::ConcatPairI16x8ToI16x16
        | Bin::ConcatPairI32x4ToI32x8 => 16,
        Bin::WrappingAddU16x32
        | Bin::WrappingSubU16x32
        | Bin::WrappingMulU16x32
        | Bin::SaturatingAddU16x32
        | Bin::SaturatingSubU16x32
        | Bin::MinU16x32
        | Bin::MaxU16x32
        | Bin::BitAndU16x32
        | Bin::BitOrU16x32
        | Bin::BitXorU16x32
        | Bin::WrappingAddI64x8
        | Bin::WrappingSubI64x8
        | Bin::BitAndI64x8
        | Bin::BitOrI64x8
        | Bin::BitXorI64x8
        | Bin::WrappingAddI8x64
        | Bin::WrappingSubI8x64
        | Bin::SaturatingAddI8x64
        | Bin::SaturatingSubI8x64
        | Bin::MinI8x64
        | Bin::MaxI8x64
        | Bin::BitAndI8x64
        | Bin::BitOrI8x64
        | Bin::BitXorI8x64 => 64,
        _ => 32,
    }
}

pub(super) fn emit_int256(
    source: &NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let wide_feature =
        crate::instruction_selection::selection::scalar_graph::wide_x86_feature(&row.kind);
    let vector_bytes = if matches!(
        wide_feature,
        Some(target::X86TargetFeature::Avx512f | target::X86TargetFeature::Avx512Vnni)
    ) || matches!(row.kind, LegalizedScalarInstructionKind::PackedIntegerBinary {operation, ..} if binary_input_bytes(operation) == 64)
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
    ) = match &row.kind {
        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result,
            operation,
            left,
            right,
        } => {
            terminal_semantics::packed_integer_array_type(
                geometry.iter(),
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
            source: arg,
        } => {
            terminal_semantics::packed_integer_unary_array_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            let in_bytes = match operation {
                Un::ShiftRightArithmeticI16x16 { .. }
                | Un::ShiftLeftI16x16 { .. }
                | Un::ShiftRightLogicalI16x16 { .. }
                | Un::AbsI8x32
                | Un::BitcastI8x32ToU8x32
                | Un::BitcastU8x32ToI8x32
                | Un::BitcastI16x16ToU8x32
                | Un::BitcastU8x32ToI16x16
                | Un::MovemaskU8x32
                | Un::ShiftRightArithmeticI32x8 { .. }
                | Un::ShiftRightLogicalI32x8 { .. }
                | Un::LoadLeI32x8
                | Un::BitcastI32x8ToU8x32 => 32,
                Un::WidenU8x16ToI16x16 | Un::WidenI16x8ToI32x8 => 16,
                Un::WidenU8x8ToI32x8 => 8,
                Un::WidenLowInLanesU8x32ToI16x16
                | Un::WidenHighInLanesU8x32ToI16x16
                | Un::LowHalfU8x32
                | Un::HighHalfU8x32
                | Un::LowHalfI16x16
                | Un::HighHalfI16x16
                | Un::LowHalfI32x8
                | Un::HighHalfI32x8 => 32,
                _ => unreachable!("handled by packed_integer"),
            };
            (
                result,
                [Some((arg, in_bytes, PackedArrayRole::Input)), None, None],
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
                geometry.iter(),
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
            source,
        } => {
            terminal_semantics::packed_float_unary_operand_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            let bytes = if *operation == Float::ConvertF16x8ToF32x8 {
                16
            } else {
                32
            };
            (
                result,
                [Some((source, bytes, PackedArrayRole::Input)), None, None],
                1,
            )
        }
        _ => unreachable!(),
    };

    let result_shape = geometry
        .shape(result.structural_type)
        .map_err(|_| invalid())?;
    let half_result = matches!(
        row.kind,
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: Un::LowHalfU8x32
                | Un::HighHalfU8x32
                | Un::LowHalfI16x16
                | Un::HighHalfI16x16
                | Un::LowHalfI32x8
                | Un::HighHalfI32x8,
            ..
        } | LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: Float::ConvertF32x8ToF16x8,
            ..
        }
    );
    let movemask_u8x32 = matches!(
        row.kind,
        LegalizedScalarInstructionKind::PackedIntegerUnary {
            operation: Un::MovemaskU8x32,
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

    let mut input_ptrs: [(
        Option<VirtualRegisterId>,
        semantic_vocabulary::PlaceId,
        u32,
        u32,
    ); 3] = [(None, result.place, 0u32, 0u32); 3];
    for (input_index, (argument, expected_bytes, role)) in raw_inputs[..input_count]
        .iter()
        .flatten()
        .copied()
        .enumerate()
    {
        if argument.access != StructuralAccess::SharedBorrow || argument.place == result.place {
            return Err(invalid());
        }
        let root = reference_input::root_type(source, argument.place).ok_or_else(invalid)?;
        let selected_id = (!argument.path.iter().any(|segment| {
            matches!(
                segment,
                terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
            )
        }))
        .then(|| {
            terminal_semantics::runtime_structural_copy_type(
                geometry.iter(),
                root,
                &argument.path,
                None,
            )
        })
        .flatten()
        .ok_or_else(invalid)?;
        let selected = geometry.declaration(selected_id).map_err(|_| invalid())?;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let valid_type = match &row.kind {
            LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
                terminal_semantics::packed_integer_array_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_some()
            }
            LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => {
                terminal_semantics::packed_integer_unary_array_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_some()
            }
            LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
                terminal_semantics::packed_integer_ternary_array_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_some()
            }
            LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
                terminal_semantics::packed_float_unary_operand_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    PackedFloatRole::FirstInput,
                )
                .is_some()
            }
            _ => unreachable!(),
        };
        let shape = geometry.shape(selected.id).map_err(|_| invalid())?;
        if !valid_type || shape.byte_size != expected_bytes {
            return Err(invalid());
        }
        let projected = leaf_copy::project_operand(source, row, builder, argument, &[])?;
        let address = if let Some(pointer) = projected.pointer {
            Some(if projected.byte_offset == 0 {
                pointer
            } else {
                let address = transport_register(builder, argument.place, projected.byte_offset)?;
                transport_at_byte_offset(
                    builder,
                    pointer,
                    address,
                    projected.byte_offset,
                    provenance(row),
                )?
            })
        } else if projected.indices.is_empty()
            && builder.transport.has_packed_vector(argument.place)
        {
            None
        } else {
            return Err(invalid());
        };
        input_ptrs[input_index] = (
            address,
            argument.place,
            projected.byte_offset,
            expected_bytes,
        );
    }

    let result_vector_ssa = builder.transport.vector_ssa.spec(result.place);
    let ensure_destination =
        |builder: &mut Builder<'_>| -> Result<VirtualRegisterId, SelectedInstructionError> {
            let slot = builder.transport.push_structural_local_slot(
                row.operation,
                result.place,
                result_shape.byte_size,
                result_shape.alignment,
            );
            local_storage::address(builder, row, slot, 0, result_shape.byte_size, false)
        };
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
            Some(ensure_destination(builder)?)
        };
        return super::packed_f32x8::emit_zmm_operation(
            builder,
            row,
            &input_ptrs[..input_count],
            result.place,
            destination_pointer,
            SelectedInstructionKind::PackedUsdotAddU8I8x64ToI32x16,
            MachineSemanticKind::PackedUsdotAddU8I8x64ToI32x16,
        );
    }
    if vector_bytes == 64
        && let LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } = row.kind
    {
        use selected_instructions::instructions::IntegerBinary512 as Binary;
        use target::X86TargetFeature::{Avx512bw, Avx512f};
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "Only full-width lane-local operations have a ZMM form"
        )]
        let (operation, feature) = match operation {
            Bin::WrappingAddU16x32 => (Binary::AddWord, Avx512bw),
            Bin::WrappingSubU16x32 => (Binary::SubWord, Avx512bw),
            Bin::WrappingMulU16x32 => (Binary::MulLowWord, Avx512bw),
            Bin::SaturatingAddU16x32 => (Binary::AddUnsignedWordSaturating, Avx512bw),
            Bin::SaturatingSubU16x32 => (Binary::SubUnsignedWordSaturating, Avx512bw),
            Bin::MinU16x32 => (Binary::MinUnsignedWord, Avx512bw),
            Bin::MaxU16x32 => (Binary::MaxUnsignedWord, Avx512bw),
            Bin::BitAndU16x32 | Bin::BitAndI64x8 | Bin::BitAndI8x64 => (Binary::And, Avx512f),
            Bin::BitOrU16x32 | Bin::BitOrI64x8 | Bin::BitOrI8x64 => (Binary::Or, Avx512f),
            Bin::BitXorU16x32 | Bin::BitXorI64x8 | Bin::BitXorI8x64 => (Binary::Xor, Avx512f),
            Bin::WrappingAddI64x8 => (Binary::AddQword, Avx512f),
            Bin::WrappingSubI64x8 => (Binary::SubQword, Avx512f),
            Bin::WrappingAddI8x64 => (Binary::AddByte, Avx512bw),
            Bin::WrappingSubI8x64 => (Binary::SubByte, Avx512bw),
            Bin::SaturatingAddI8x64 => (Binary::AddSignedByteSaturating, Avx512bw),
            Bin::SaturatingSubI8x64 => (Binary::SubSignedByteSaturating, Avx512bw),
            Bin::MinI8x64 => (Binary::MinSignedByte, Avx512bw),
            Bin::MaxI8x64 => (Binary::MaxSignedByte, Avx512bw),
            _ => return Err(invalid()),
        };
        if builder.wide_features.contains(feature) {
            let destination_pointer = if result_vector_ssa
                .is_some_and(|spec| spec.total_bytes == 64 && spec.chunk_bytes == 64)
            {
                None
            } else {
                Some(ensure_destination(builder)?)
            };
            return super::packed_f32x8::emit_zmm_operation(
                builder,
                row,
                &input_ptrs[..input_count],
                result.place,
                destination_pointer,
                SelectedInstructionKind::PackedIntegerBinary512 { operation },
                MachineSemanticKind::PackedIntegerBinary512,
            );
        }
    }
    let vec_type = vec_u128_scalar_type();
    let vec256_ty = vec_u256_scalar_type();

    let vnni_encoding = builder.vnni_encoding;

    if movemask_u8x32 {
        let u64_ty = ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"),
        );
        let mask_result = if let (Some(load256), Some(mm256_key)) = (
            builder.constraints.packed_load_256,
            builder.constraints.packed_movemask_u8x32_reg,
        ) {
            let (ptr_opt, place, base_off, bytes) = input_ptrs[0];
            let vsrc = if let Some(pointer_reg) = ptr_opt {
                let vsrc = push_typed_scratch(builder, load256, 1, vec256_ty)?;
                memory(
                    builder,
                    row,
                    place,
                    base_off,
                    bytes,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    load256,
                    &[pointer_reg, vsrc],
                    provenance(row),
                )?;
                vsrc
            } else {
                builder
                    .transport
                    .packed_vector_chunk(place, base_off, 32)
                    .ok_or_else(invalid)?
            };
            let mask_gpr = push_typed_scratch(builder, mm256_key, 1, u64_ty)?;
            builder.emit(
                SelectedInstructionKind::PackedMovemaskU8x32Reg,
                mm256_key,
                &[vsrc, mask_gpr],
                provenance(row),
            )?;
            mask_gpr
        } else {
            let load128 = builder.constraints.packed_load_128.ok_or_else(invalid)?;
            let mm128_key = builder
                .constraints
                .packed_movemask_u8x16_reg
                .ok_or_else(invalid)?;
            let shl_key = builder.constraints.extend_integer_word;
            let or_key = builder
                .constraints
                .for_semantic(MachineSemanticKind::BitwiseOrI64)
                .ok_or_else(invalid)?;
            let (ptr_opt, place, base_off, _) = input_ptrs[0];
            let mut halves = [VirtualRegisterId(0); 2];
            for (half_index, byte_offset) in [0u32, 16u32].into_iter().enumerate() {
                let vsrc = if let Some(pointer_reg) = ptr_opt {
                    let vsrc = push_typed_scratch(builder, load128, 1, vec_type)?;
                    memory(
                        builder,
                        row,
                        place,
                        base_off + byte_offset,
                        16,
                        SelectedMemoryAccessRole::ReadPlace,
                    )?;
                    builder.emit(
                        SelectedInstructionKind::PackedLoad128 { byte_offset },
                        load128,
                        &[pointer_reg, vsrc],
                        provenance(row),
                    )?;
                    vsrc
                } else {
                    builder
                        .transport
                        .packed_vector_chunk(place, base_off + byte_offset, 16)
                        .ok_or_else(invalid)?
                };
                let mask_register = push_typed_scratch(builder, mm128_key, 1, u64_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedMovemaskU8x16Reg,
                    mm128_key,
                    &[vsrc, mask_register],
                    provenance(row),
                )?;
                halves[half_index] = mask_register;
            }
            let hi_shifted = push_typed_scratch(builder, shl_key, 1, u64_ty)?;
            builder.emit(
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 16 },
                shl_key,
                &[halves[1], hi_shifted],
                provenance(row),
            )?;
            let combined = push_typed_scratch(builder, or_key, 2, u64_ty)?;
            builder.emit(
                SelectedInstructionKind::BitwiseOrI64,
                or_key,
                &[halves[0], hi_shifted, combined],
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
        let destination = ensure_destination(builder)?;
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
            row.kind,
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Float::ConvertF32x8ToF16x8,
                ..
            }
        );
        let destination = if ssa_128 {
            None
        } else {
            Some(ensure_destination(builder)?)
        };
        return emit_integer_chunks_128(
            builder,
            row,
            result,
            &input_ptrs,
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
        Some(ensure_destination(builder)?)
    };
    let before_instructions = builder.instructions.len();
    for byte_offset in (0..vector_bytes).step_by(32) {
        let emit_load256 = |builder: &mut Builder<'_>,
                            input_index: usize|
         -> Result<VirtualRegisterId, SelectedInstructionError> {
            let (ptr_opt, place, base_off, bytes) = input_ptrs[input_index];
            if ptr_opt.is_none() {
                return builder
                    .transport
                    .packed_vector_chunk(place, base_off + byte_offset, 32)
                    .ok_or_else(invalid);
            }
            let pointer_reg = ptr_opt.ok_or_else(invalid)?;
            let vector_register = push_typed_scratch(builder, load256, 1, vec256_ty)?;
            memory(
                builder,
                row,
                place,
                base_off + byte_offset,
                bytes.min(32),
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            builder.emit(
                SelectedInstructionKind::PackedLoad256 { byte_offset },
                load256,
                &[pointer_reg, vector_register],
                provenance(row),
            )?;
            Ok(vector_register)
        };
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let vout = match &row.kind {
            LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
                let (kind, semantic) = if *operation == Tern::SdotAddI8x32ToI32x8 {
                    (
                        SelectedInstructionKind::PackedSdotAddI8x32ToI32x8Reg { vnni_encoding },
                        MachineSemanticKind::PackedSdotAddI8x32ToI32x8Reg,
                    )
                } else if let Some(encoding) = vnni_encoding {
                    (
                        SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { encoding },
                        MachineSemanticKind::PackedAvxVnniDotAddU8I8x32Reg,
                    )
                } else {
                    (
                        SelectedInstructionKind::PackedUsdotAddU8I8x32ToI32x8Reg,
                        MachineSemanticKind::PackedUsdotAddU8I8x32ToI32x8Reg,
                    )
                };
                let key = builder
                    .constraints
                    .for_semantic(semantic)
                    .ok_or_else(invalid)?;
                let left = emit_load256(builder, 0)?;
                let right = emit_load256(builder, 1)?;
                let accumulator = emit_load256(builder, 2)?;
                let destination = push_typed_scratch(builder, key, 3, vec256_ty)?;
                if matches!(
                    kind,
                    SelectedInstructionKind::PackedAvxVnniDotAddU8I8x32Reg { .. }
                ) {
                    let tied_acc = if input_ptrs[2].0.is_none() {
                        let copy256 = builder
                            .constraints
                            .packed_copy_256_reg
                            .ok_or_else(invalid)?;
                        let fresh = push_typed_scratch(builder, copy256, 1, vec256_ty)?;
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
                        &[left, right, tied_acc, destination],
                        provenance(row),
                    )?;
                } else {
                    let first_scratch = push_typed_scratch(builder, key, 4, vec256_ty)?;
                    let second_scratch = push_typed_scratch(builder, key, 5, vec256_ty)?;
                    builder.emit(
                        kind,
                        key,
                        &[
                            left,
                            right,
                            accumulator,
                            destination,
                            first_scratch,
                            second_scratch,
                        ],
                        provenance(row),
                    )?;
                }
                destination
            }
            LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
                if *operation == Float::ConvertF16x8ToF32x8 {
                    let load128 = builder.constraints.packed_load_128.ok_or_else(invalid)?;
                    let key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedConvertF16x8ToF32x8Reg)
                        .ok_or_else(invalid)?;
                    let (ptr_opt, place, byte_offset, bytes) = input_ptrs[0];
                    let input = if let Some(pointer_reg) = ptr_opt {
                        let input = push_typed_scratch(builder, load128, 1, vec_type)?;
                        memory(
                            builder,
                            row,
                            place,
                            byte_offset,
                            bytes,
                            SelectedMemoryAccessRole::ReadPlace,
                        )?;
                        builder.emit(
                            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                            load128,
                            &[pointer_reg, input],
                            provenance(row),
                        )?;
                        input
                    } else {
                        builder
                            .transport
                            .packed_vector_chunk(place, byte_offset, 16)
                            .ok_or_else(invalid)?
                    };
                    let out = push_typed_scratch(builder, key, 1, vec256_ty)?;
                    builder.emit(
                        SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg,
                        key,
                        &[input, out],
                        provenance(row),
                    )?;
                    out
                } else {
                    let store128 = builder.constraints.packed_store_128.ok_or_else(invalid)?;
                    let key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedConvertF32x8ToF16x8Reg)
                        .ok_or_else(invalid)?;
                    let input = emit_load256(builder, 0)?;
                    let out = push_typed_scratch(builder, key, 1, vec_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedConvertF32x8ToF16x8Reg,
                        key,
                        &[input, out],
                        provenance(row),
                    )?;
                    if let Some(destination) = destination {
                        memory(
                            builder,
                            row,
                            result.place,
                            0,
                            16,
                            SelectedMemoryAccessRole::WritePlace,
                        )?;
                        builder.emit(
                            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                            store128,
                            &[destination, out],
                            provenance(row),
                        )?;
                        builder.transport.pointers.push((result.place, destination));
                    } else {
                        builder
                            .transport
                            .push_packed_vector(result.place, 0, 16, out);
                    }
                    return Ok(());
                }
            }
            LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation:
                    Bin::ConcatPairI16x8ToI16x16
                    | Bin::ConcatPairU8x16ToU8x32
                    | Bin::ConcatPairI32x4ToI32x8,
                ..
            } => {
                // Load each 128-bit half via `PackedLoad128` so `vec128_promotion`
                // forwards upstream `xmm` values directly into `vinserti128`
                // with zero stack spills or store-forwarding stalls.
                let load128 = builder.constraints.packed_load_128.ok_or_else(invalid)?;
                let insert_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedInsertHigh128Of256Reg)
                    .ok_or_else(invalid)?;
                let mut halves = [VirtualRegisterId(0); 2];
                for (slot_index, half) in halves.iter_mut().enumerate() {
                    let (ptr_opt, place, base_off, bytes) = input_ptrs[slot_index];
                    *half = if let Some(pointer_reg) = ptr_opt {
                        let vector_register = push_typed_scratch(builder, load128, 1, vec_type)?;
                        memory(
                            builder,
                            row,
                            place,
                            base_off,
                            bytes,
                            SelectedMemoryAccessRole::ReadPlace,
                        )?;
                        builder.emit(
                            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                            load128,
                            &[pointer_reg, vector_register],
                            provenance(row),
                        )?;
                        vector_register
                    } else {
                        builder
                            .transport
                            .packed_vector_chunk(place, base_off, 16)
                            .ok_or_else(invalid)?
                    };
                }
                let out = push_typed_scratch(builder, insert_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedInsertHigh128Of256Reg,
                    insert_key,
                    &[halves[0], halves[1], out],
                    provenance(row),
                )?;
                out
            }
            LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: Bin::BroadcastPairI16x4ToI16x16,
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
                    let (ptr_opt, place, base_off, bytes) = input_ptrs[slot_index];
                    let pointer_reg = ptr_opt.ok_or_else(invalid)?;
                    let vector_register = push_typed_scratch(builder, load256, 1, vec256_ty)?;
                    memory(
                        builder,
                        row,
                        place,
                        base_off,
                        bytes,
                        SelectedMemoryAccessRole::ReadPlace,
                    )?;
                    builder.emit(
                        SelectedInstructionKind::PackedBroadcastLoad64To256 { byte_offset: 0 },
                        load256,
                        &[pointer_reg, vector_register],
                        provenance(row),
                    )?;
                    *half = vector_register;
                }
                let out = push_typed_scratch(builder, blend_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedBlendHalvesI256Reg,
                    blend_key,
                    &[halves[0], halves[1], out],
                    provenance(row),
                )?;
                out
            }
            LegalizedScalarInstructionKind::PackedIntegerUnary {
                operation:
                    unary_operation @ (Un::LowHalfU8x32
                    | Un::HighHalfU8x32
                    | Un::LowHalfI16x16
                    | Un::HighHalfI16x16
                    | Un::LowHalfI32x8
                    | Un::HighHalfI32x8),
                ..
            } => {
                let store128 = builder.constraints.packed_store_128.ok_or_else(invalid)?;
                let (register_kind, sem) = if matches!(
                    unary_operation,
                    Un::LowHalfU8x32 | Un::LowHalfI16x16 | Un::LowHalfI32x8
                ) {
                    (
                        SelectedInstructionKind::PackedExtractLow128Of256Reg,
                        MachineSemanticKind::PackedExtractLow128Of256Reg,
                    )
                } else {
                    (
                        SelectedInstructionKind::PackedExtractHigh128Of256Reg,
                        MachineSemanticKind::PackedExtractHigh128Of256Reg,
                    )
                };
                let register_key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
                let vsrc = emit_load256(builder, 0)?;
                let half = push_typed_scratch(builder, register_key, 1, vec_type)?;
                builder.emit(register_kind, register_key, &[vsrc, half], provenance(row))?;
                if let Some(destination) = destination {
                    memory(
                        builder,
                        row,
                        result.place,
                        0,
                        16,
                        SelectedMemoryAccessRole::WritePlace,
                    )?;
                    builder.emit(
                        SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        store128,
                        &[destination, half],
                        provenance(row),
                    )?;
                    builder.transport.pointers.push((result.place, destination));
                } else {
                    builder
                        .transport
                        .push_packed_vector(result.place, 0, 16, half);
                }
                return Ok(());
            }
            LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                let (register_kind, sem) = match operation {
                    Bin::WrappingAddI16x16 => (
                        SelectedInstructionKind::PackedAddI16x16Reg,
                        MachineSemanticKind::PackedAddI16x16Reg,
                    ),
                    Bin::WrappingSubI16x16 => (
                        SelectedInstructionKind::PackedSubI16x16Reg,
                        MachineSemanticKind::PackedSubI16x16Reg,
                    ),
                    Bin::WrappingMulI16x16 => (
                        SelectedInstructionKind::PackedMulI16x16Reg,
                        MachineSemanticKind::PackedMulI16x16Reg,
                    ),
                    Bin::MulHighI16x16 => (
                        SelectedInstructionKind::PackedMulHighI16x16Reg,
                        MachineSemanticKind::PackedMulHighI16x16Reg,
                    ),
                    Bin::MulHighRoundScaleI16x16 => (
                        SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg,
                        MachineSemanticKind::PackedMulHighRoundScaleI16x16Reg,
                    ),
                    Bin::MulAddBytesU8x32I8x32SaturatingToI16x16 => (
                        SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg,
                        MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x16Reg,
                    ),
                    Bin::AlignRightBytesU8x32 { count } => (
                        SelectedInstructionKind::PackedAlignRightBytesU8x32Reg { count: *count },
                        MachineSemanticKind::PackedAlignRightBytesU8x32Reg,
                    ),
                    Bin::Permute2x128I16x16 { imm } => (
                        SelectedInstructionKind::PackedPermute2x128I16x16Reg { imm: *imm },
                        MachineSemanticKind::PackedPermute2x128I16x16Reg,
                    ),
                    Bin::MulAddWordsI16x16ToI32x8 => (
                        SelectedInstructionKind::PackedMaddI16x16ToI32x8Reg,
                        MachineSemanticKind::PackedMaddI16x16ToI32x8Reg,
                    ),
                    Bin::WrappingAddI32x8 => (
                        SelectedInstructionKind::PackedAddI32x8Reg,
                        MachineSemanticKind::PackedAddI32x8Reg,
                    ),
                    Bin::WrappingSubI32x8 => (
                        SelectedInstructionKind::PackedSubI32x8Reg,
                        MachineSemanticKind::PackedSubI32x8Reg,
                    ),
                    Bin::WrappingMulI32x8 => (
                        SelectedInstructionKind::PackedMulI32x8Reg,
                        MachineSemanticKind::PackedMulI32x8Reg,
                    ),
                    Bin::MinI32x8 => (
                        SelectedInstructionKind::PackedMinI32x8Reg,
                        MachineSemanticKind::PackedMinI32x8Reg,
                    ),
                    Bin::MaxI32x8 => (
                        SelectedInstructionKind::PackedMaxI32x8Reg,
                        MachineSemanticKind::PackedMaxI32x8Reg,
                    ),
                    Bin::BitAndI32x8 => (
                        SelectedInstructionKind::PackedAndU8x32Reg,
                        MachineSemanticKind::PackedAndU8x32Reg,
                    ),
                    Bin::BitOrI32x8 => (
                        SelectedInstructionKind::PackedOrU8x32Reg,
                        MachineSemanticKind::PackedOrU8x32Reg,
                    ),
                    Bin::PermuteVarI32x8 => (
                        SelectedInstructionKind::PackedPermuteVarI32x8Reg,
                        MachineSemanticKind::PackedPermuteVarI32x8Reg,
                    ),
                    Bin::MinI16x16 => (
                        SelectedInstructionKind::PackedMinI16x16Reg,
                        MachineSemanticKind::PackedMinI16x16Reg,
                    ),
                    Bin::MaxI16x16 => (
                        SelectedInstructionKind::PackedMaxI16x16Reg,
                        MachineSemanticKind::PackedMaxI16x16Reg,
                    ),
                    Bin::BitOrI16x16 => (
                        SelectedInstructionKind::PackedOrU8x32Reg,
                        MachineSemanticKind::PackedOrU8x32Reg,
                    ),
                    Bin::CmpGtI16x16 => (
                        SelectedInstructionKind::PackedCmpGtI16x16Reg,
                        MachineSemanticKind::PackedCmpGtI16x16Reg,
                    ),
                    Bin::BitAndI16x16 => (
                        SelectedInstructionKind::PackedAndU8x32Reg,
                        MachineSemanticKind::PackedAndU8x32Reg,
                    ),
                    Bin::BitAndNotI16x16 => (
                        SelectedInstructionKind::PackedAndNotU8x32Reg,
                        MachineSemanticKind::PackedAndNotU8x32Reg,
                    ),
                    Bin::AbsDiffI16x16 => (
                        SelectedInstructionKind::PackedAbsDiffI16x16Reg,
                        MachineSemanticKind::PackedAbsDiffI16x16Reg,
                    ),
                    Bin::PackI32x8PairToI16x16Saturating => (
                        SelectedInstructionKind::PackedPackI32x8ToI16x16Reg,
                        MachineSemanticKind::PackedPackI32x8ToI16x16Reg,
                    ),
                    Bin::NarrowPairI16x16ToU8x32Saturating => (
                        SelectedInstructionKind::PackedNarrowI16x16ToU8x32Reg,
                        MachineSemanticKind::PackedNarrowI16x16ToU8x32Reg,
                    ),
                    Bin::WrappingAddI8x64 | Bin::WrappingAddU8x32 => (
                        SelectedInstructionKind::PackedAddU8x32Reg,
                        MachineSemanticKind::PackedAddU8x32Reg,
                    ),
                    Bin::WrappingSubI8x64 | Bin::WrappingSubU8x32 => (
                        SelectedInstructionKind::PackedSubU8x32Reg,
                        MachineSemanticKind::PackedSubU8x32Reg,
                    ),
                    Bin::SaturatingAddI8x64 | Bin::SaturatingAddI8x32 => (
                        SelectedInstructionKind::PackedSaturatingAddI8x32Reg,
                        MachineSemanticKind::PackedSaturatingAddI8x32Reg,
                    ),
                    Bin::WrappingAddU16x32 | Bin::WrappingAddU16x16 => (
                        SelectedInstructionKind::PackedAddI16x16Reg,
                        MachineSemanticKind::PackedAddI16x16Reg,
                    ),
                    Bin::WrappingSubU16x32 | Bin::WrappingSubU16x16 => (
                        SelectedInstructionKind::PackedSubI16x16Reg,
                        MachineSemanticKind::PackedSubI16x16Reg,
                    ),
                    Bin::WrappingMulU16x32 | Bin::WrappingMulU16x16 => (
                        SelectedInstructionKind::PackedMulI16x16Reg,
                        MachineSemanticKind::PackedMulI16x16Reg,
                    ),
                    Bin::SaturatingAddU16x32 | Bin::SaturatingAddU16x16 => (
                        SelectedInstructionKind::PackedSaturatingAddU16x16Reg,
                        MachineSemanticKind::PackedSaturatingAddU16x16Reg,
                    ),
                    Bin::SaturatingSubU16x32 | Bin::SaturatingSubU16x16 => (
                        SelectedInstructionKind::PackedSaturatingSubU16x16Reg,
                        MachineSemanticKind::PackedSaturatingSubU16x16Reg,
                    ),
                    Bin::MinU16x32 | Bin::MinU16x16 => (
                        SelectedInstructionKind::PackedMinU16x16Reg,
                        MachineSemanticKind::PackedMinU16x16Reg,
                    ),
                    Bin::MaxU16x32 | Bin::MaxU16x16 => (
                        SelectedInstructionKind::PackedMaxU16x16Reg,
                        MachineSemanticKind::PackedMaxU16x16Reg,
                    ),
                    Bin::CmpEqU16x16 => (
                        SelectedInstructionKind::PackedCmpEqI16x16Reg,
                        MachineSemanticKind::PackedCmpEqI16x16Reg,
                    ),
                    Bin::BitAndU16x32 | Bin::BitAndU16x16 => (
                        SelectedInstructionKind::PackedAndU8x32Reg,
                        MachineSemanticKind::PackedAndU8x32Reg,
                    ),
                    Bin::BitOrU16x32 | Bin::BitOrU16x16 => (
                        SelectedInstructionKind::PackedOrU8x32Reg,
                        MachineSemanticKind::PackedOrU8x32Reg,
                    ),
                    Bin::BitXorU16x32 | Bin::BitXorU16x16 => (
                        SelectedInstructionKind::PackedXorU8x32Reg,
                        MachineSemanticKind::PackedXorU8x32Reg,
                    ),
                    Bin::WrappingAddI64x8 | Bin::WrappingAddI64x4 => (
                        SelectedInstructionKind::PackedAddI64x4Reg,
                        MachineSemanticKind::PackedAddI64x4Reg,
                    ),
                    Bin::WrappingSubI64x8 | Bin::WrappingSubI64x4 => (
                        SelectedInstructionKind::PackedSubI64x4Reg,
                        MachineSemanticKind::PackedSubI64x4Reg,
                    ),
                    Bin::CmpEqI64x4 => (
                        SelectedInstructionKind::PackedCmpEqI64x4Reg,
                        MachineSemanticKind::PackedCmpEqI64x4Reg,
                    ),
                    Bin::CmpGtI64x4 => (
                        SelectedInstructionKind::PackedCmpGtI64x4Reg,
                        MachineSemanticKind::PackedCmpGtI64x4Reg,
                    ),
                    Bin::BitAndI64x8 | Bin::BitAndI64x4 => (
                        SelectedInstructionKind::PackedAndU8x32Reg,
                        MachineSemanticKind::PackedAndU8x32Reg,
                    ),
                    Bin::BitOrI64x8 | Bin::BitOrI64x4 => (
                        SelectedInstructionKind::PackedOrU8x32Reg,
                        MachineSemanticKind::PackedOrU8x32Reg,
                    ),
                    Bin::BitXorI64x8 | Bin::BitXorI64x4 => (
                        SelectedInstructionKind::PackedXorU8x32Reg,
                        MachineSemanticKind::PackedXorU8x32Reg,
                    ),
                    Bin::SaturatingSubI8x64 | Bin::SaturatingSubI8x32 => (
                        SelectedInstructionKind::PackedSaturatingSubI8x32Reg,
                        MachineSemanticKind::PackedSaturatingSubI8x32Reg,
                    ),
                    Bin::MinI8x64 | Bin::MinI8x32 => (
                        SelectedInstructionKind::PackedMinI8x32Reg,
                        MachineSemanticKind::PackedMinI8x32Reg,
                    ),
                    Bin::MaxI8x64 | Bin::MaxI8x32 => (
                        SelectedInstructionKind::PackedMaxI8x32Reg,
                        MachineSemanticKind::PackedMaxI8x32Reg,
                    ),
                    Bin::CmpGtI8x32 => (
                        SelectedInstructionKind::PackedCmpGtI8x32Reg,
                        MachineSemanticKind::PackedCmpGtI8x32Reg,
                    ),
                    Bin::BitAndNotU8x32 => (
                        SelectedInstructionKind::PackedAndNotU8x32Reg,
                        MachineSemanticKind::PackedAndNotU8x32Reg,
                    ),
                    Bin::SaturatingAddU8x32 => (
                        SelectedInstructionKind::PackedSaturatingAddU8x32Reg,
                        MachineSemanticKind::PackedSaturatingAddU8x32Reg,
                    ),
                    Bin::SaturatingSubU8x32 => (
                        SelectedInstructionKind::PackedSaturatingSubU8x32Reg,
                        MachineSemanticKind::PackedSaturatingSubU8x32Reg,
                    ),
                    Bin::BitXorI8x64 | Bin::BitXorU8x32 => (
                        SelectedInstructionKind::PackedXorU8x32Reg,
                        MachineSemanticKind::PackedXorU8x32Reg,
                    ),
                    Bin::BitAndI8x64 | Bin::BitAndU8x32 => (
                        SelectedInstructionKind::PackedAndU8x32Reg,
                        MachineSemanticKind::PackedAndU8x32Reg,
                    ),
                    Bin::BitOrI8x64 | Bin::BitOrU8x32 => (
                        SelectedInstructionKind::PackedOrU8x32Reg,
                        MachineSemanticKind::PackedOrU8x32Reg,
                    ),
                    Bin::MinU8x32 => (
                        SelectedInstructionKind::PackedMinU8x32Reg,
                        MachineSemanticKind::PackedMinU8x32Reg,
                    ),
                    Bin::ShuffleBytesU8x32 => (
                        SelectedInstructionKind::PackedShuffleBytesU8x32Reg,
                        MachineSemanticKind::PackedShuffleBytesU8x32Reg,
                    ),
                    Bin::MaxU8x32 => (
                        SelectedInstructionKind::PackedMaxU8x32Reg,
                        MachineSemanticKind::PackedMaxU8x32Reg,
                    ),
                    Bin::EqualU8x32 => (
                        SelectedInstructionKind::PackedEqualU8x32Reg,
                        MachineSemanticKind::PackedEqualU8x32Reg,
                    ),
                    Bin::UnpackLowWordsInLanesI16x16 | Bin::UnpackLowWordsInLanesU8x32 => (
                        SelectedInstructionKind::PackedUnpackLowWordsI16x16Reg,
                        MachineSemanticKind::PackedUnpackLowWordsI16x16Reg,
                    ),
                    Bin::UnpackHighWordsInLanesI16x16 | Bin::UnpackHighWordsInLanesU8x32 => (
                        SelectedInstructionKind::PackedUnpackHighWordsI16x16Reg,
                        MachineSemanticKind::PackedUnpackHighWordsI16x16Reg,
                    ),
                    Bin::UnpackLowBytesInLanesU8x32 => (
                        SelectedInstructionKind::PackedUnpackLowBytesU8x32Reg,
                        MachineSemanticKind::PackedUnpackLowBytesU8x32Reg,
                    ),
                    Bin::UnpackHighBytesInLanesU8x32 => (
                        SelectedInstructionKind::PackedUnpackHighBytesU8x32Reg,
                        MachineSemanticKind::PackedUnpackHighBytesU8x32Reg,
                    ),
                    Bin::PackI32x8PairInLanesToI16x16Saturating => (
                        SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg,
                        MachineSemanticKind::PackedPackInLanesI32x8ToI16x16Reg,
                    ),
                    Bin::UnpackLowDoublewordsInLanesI16x16 | Bin::UnpackLowDwordsInLanesI32x8 => (
                        SelectedInstructionKind::PackedUnpackLowDoublewordsI16x16Reg,
                        MachineSemanticKind::PackedUnpackLowDoublewordsI16x16Reg,
                    ),
                    Bin::UnpackHighDoublewordsInLanesI16x16 | Bin::UnpackHighDwordsInLanesI32x8 => {
                        (
                            SelectedInstructionKind::PackedUnpackHighDoublewordsI16x16Reg,
                            MachineSemanticKind::PackedUnpackHighDoublewordsI16x16Reg,
                        )
                    }
                    Bin::UnpackLowQuadwordsInLanesI16x16 => (
                        SelectedInstructionKind::PackedUnpackLowQuadwordsI16x16Reg,
                        MachineSemanticKind::PackedUnpackLowQuadwordsI16x16Reg,
                    ),
                    Bin::UnpackHighQuadwordsInLanesI16x16 => (
                        SelectedInstructionKind::PackedUnpackHighQuadwordsI16x16Reg,
                        MachineSemanticKind::PackedUnpackHighQuadwordsI16x16Reg,
                    ),
                    Bin::NarrowPairInLanesI16x16ToU8x32Saturating => (
                        SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg,
                        MachineSemanticKind::PackedNarrowPairInLanesI16x16ToU8x32Reg,
                    ),
                    _ => unreachable!(),
                };
                let register_key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
                let vl = emit_load256(builder, 0)?;
                let vr = emit_load256(builder, 1)?;
                let out = push_typed_scratch(builder, register_key, 2, vec256_ty)?;
                builder.emit(register_kind, register_key, &[vl, vr, out], provenance(row))?;
                out
            }
            LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => match operation
            {
                Un::ShiftRightArithmeticI16x16 { count } => {
                    let register_key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedSraI16x16Reg)
                        .ok_or_else(invalid)?;
                    let vsrc = emit_load256(builder, 0)?;
                    let out = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                    builder.emit(
                        SelectedInstructionKind::PackedSraI16x16Reg { count: *count },
                        register_key,
                        &[vsrc, out],
                        provenance(row),
                    )?;
                    out
                }
                Un::ShiftLeftI16x16 { count } => {
                    let register_key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedSllI16x16Reg)
                        .ok_or_else(invalid)?;
                    let vsrc = emit_load256(builder, 0)?;
                    let out = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                    builder.emit(
                        SelectedInstructionKind::PackedSllI16x16Reg { count: *count },
                        register_key,
                        &[vsrc, out],
                        provenance(row),
                    )?;
                    out
                }
                Un::ShiftRightLogicalI16x16 { count } => {
                    let register_key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedSrlI16x16Reg)
                        .ok_or_else(invalid)?;
                    let vsrc = emit_load256(builder, 0)?;
                    let out = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                    builder.emit(
                        SelectedInstructionKind::PackedSrlI16x16Reg { count: *count },
                        register_key,
                        &[vsrc, out],
                        provenance(row),
                    )?;
                    out
                }
                Un::ShiftRightArithmeticI32x8 { count } => {
                    let register_key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedSraI32x8Reg)
                        .ok_or_else(invalid)?;
                    let vsrc = emit_load256(builder, 0)?;
                    let out = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                    builder.emit(
                        SelectedInstructionKind::PackedSraI32x8Reg { count: *count },
                        register_key,
                        &[vsrc, out],
                        provenance(row),
                    )?;
                    out
                }
                Un::ShiftRightLogicalI32x8 { count } => {
                    let register_key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedSrlI32x8Reg)
                        .ok_or_else(invalid)?;
                    let vsrc = emit_load256(builder, 0)?;
                    let out = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                    builder.emit(
                        SelectedInstructionKind::PackedSrlI32x8Reg { count: *count },
                        register_key,
                        &[vsrc, out],
                        provenance(row),
                    )?;
                    out
                }
                Un::AbsI8x32 => {
                    let register_key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedAbsI8x32Reg)
                        .ok_or_else(invalid)?;
                    let source = emit_load256(builder, 0)?;
                    let output = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                    builder.emit(
                        SelectedInstructionKind::PackedAbsI8x32Reg,
                        register_key,
                        &[source, output],
                        provenance(row),
                    )?;
                    output
                }
                Un::BitcastI32x8ToU8x32
                | Un::LoadLeI32x8
                | Un::BitcastI8x32ToU8x32
                | Un::BitcastU8x32ToI8x32
                | Un::BitcastI16x16ToU8x32
                | Un::BitcastU8x32ToI16x16 => emit_load256(builder, 0)?,
                Un::WidenLowInLanesU8x32ToI16x16 | Un::WidenHighInLanesU8x32ToI16x16 => {
                    let (register_kind, sem) =
                        if matches!(operation, Un::WidenLowInLanesU8x32ToI16x16) {
                            (
                                SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg,
                                MachineSemanticKind::PackedWidenLowInLanesU8x32Reg,
                            )
                        } else {
                            (
                                SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg,
                                MachineSemanticKind::PackedWidenHighInLanesU8x32Reg,
                            )
                        };
                    let register_key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
                    let vsrc = emit_load256(builder, 0)?;
                    let out = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                    builder.emit(register_kind, register_key, &[vsrc, out], provenance(row))?;
                    out
                }
                Un::WidenU8x16ToI16x16 | Un::WidenI16x8ToI32x8 => {
                    let load128 = builder.constraints.packed_load_128.ok_or_else(invalid)?;
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                    )]
                    let (register_kind, sem) = match operation {
                        Un::WidenU8x16ToI16x16 => (
                            SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg,
                            MachineSemanticKind::PackedWidenU8x16ToI16x16Reg,
                        ),
                        Un::WidenI16x8ToI32x8 => (
                            SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg,
                            MachineSemanticKind::PackedWidenI16x8ToI32x8Reg,
                        ),
                        _ => unreachable!(),
                    };
                    let register_key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
                    let (ptr_opt, place, base_off, bytes) = input_ptrs[0];
                    let v_xmm = if let Some(pointer_reg) = ptr_opt {
                        let v_xmm = push_typed_scratch(builder, load128, 1, vec_type)?;
                        memory(
                            builder,
                            row,
                            place,
                            base_off,
                            bytes,
                            SelectedMemoryAccessRole::ReadPlace,
                        )?;
                        builder.emit(
                            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                            load128,
                            &[pointer_reg, v_xmm],
                            provenance(row),
                        )?;
                        v_xmm
                    } else {
                        builder
                            .transport
                            .packed_vector_chunk(place, base_off, 16)
                            .ok_or_else(invalid)?
                    };
                    let out = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                    builder.emit(register_kind, register_key, &[v_xmm, out], provenance(row))?;
                    out
                }
                Un::WidenU8x8ToI32x8 => {
                    let load64 = builder
                        .constraints
                        .packed_load_64_zero_extend
                        .ok_or_else(invalid)?;
                    let register_key = builder
                        .constraints
                        .for_semantic(MachineSemanticKind::PackedWidenU8x8ToI32x8Reg)
                        .ok_or_else(invalid)?;
                    let (ptr_opt, place, base_off, bytes) = input_ptrs[0];
                    let pointer_reg = ptr_opt.ok_or_else(invalid)?;
                    let v_xmm = push_typed_scratch(builder, load64, 1, vec_type)?;
                    memory(
                        builder,
                        row,
                        place,
                        base_off,
                        bytes,
                        SelectedMemoryAccessRole::ReadPlace,
                    )?;
                    builder.emit(
                        SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 },
                        load64,
                        &[pointer_reg, v_xmm],
                        provenance(row),
                    )?;
                    let out = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                    builder.emit(
                        SelectedInstructionKind::PackedWidenU8x8ToI32x8Reg,
                        register_key,
                        &[v_xmm, out],
                        provenance(row),
                    )?;
                    out
                }
                _ => unreachable!(),
            },
            _ => unreachable!(),
        };
        if let Some(destination) = destination {
            memory(
                builder,
                row,
                result.place,
                byte_offset,
                32,
                SelectedMemoryAccessRole::WritePlace,
            )?;
            builder.emit(
                SelectedInstructionKind::PackedStore256 { byte_offset },
                store256,
                &[destination, vout],
                provenance(row),
            )?;
        } else {
            builder
                .transport
                .push_packed_vector(result.place, byte_offset, 32, vout);
        }
    }
    if let Some(destination) = destination {
        builder.transport.pointers.push((result.place, destination));
    } else if builder.instructions.len() == before_instructions {
        builder.pending_provenance.operations.push(row.operation);
        builder
            .pending_provenance
            .work
            .extend(row.work.iter().cloned());
    }
    Ok(())
}

fn broadcast_u32(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    value: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let scalar = push_typed_scratch(
        builder,
        builder.constraints.materialize_i64,
        0,
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type")),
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
    row: &LegalizedScalarInstruction,
    result: &terminal_psi::StructuralOperationResult,
    input_ptrs: &[(
        Option<VirtualRegisterId>,
        semantic_vocabulary::PlaceId,
        u32,
        u32,
    ); 3],
    destination: Option<VirtualRegisterId>,
    vector_bytes: u32,
) -> Result<(), SelectedInstructionError> {
    let vec_type = vec_u128_scalar_type();
    let load128 = builder.constraints.packed_load_128.ok_or_else(invalid)?;
    let store128 = builder.constraints.packed_store_128.ok_or_else(invalid)?;

    let emit_load128 =
        |builder: &mut Builder<'_>,
         (ptr_opt, place, base_byte_offset, _): (Option<VirtualRegisterId>, PlaceId, u32, u32),
         byte_offset: u32|
         -> Result<VirtualRegisterId, SelectedInstructionError> {
            if ptr_opt.is_none() {
                return builder
                    .transport
                    .packed_vector_chunk(place, base_byte_offset + byte_offset, 16)
                    .ok_or_else(invalid);
            }
            let pointer_register = ptr_opt.ok_or_else(invalid)?;
            let vector_reg = push_typed_scratch(builder, load128, 1, vec_type)?;
            memory(
                builder,
                row,
                place,
                base_byte_offset + byte_offset,
                16,
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            builder.emit(
                SelectedInstructionKind::PackedLoad128 { byte_offset },
                load128,
                &[pointer_register, vector_reg],
                provenance(row),
            )?;
            Ok(vector_reg)
        };
    let emit_store128 = |builder: &mut Builder<'_>,
                         vector_reg: VirtualRegisterId,
                         byte_offset: u32|
     -> Result<(), SelectedInstructionError> {
        let Some(destination) = destination else {
            builder
                .transport
                .push_packed_vector(result.place, byte_offset, 16, vector_reg);
            return Ok(());
        };
        memory(
            builder,
            row,
            result.place,
            byte_offset,
            16,
            SelectedMemoryAccessRole::WritePlace,
        )?;
        builder.emit(
            SelectedInstructionKind::PackedStore128 { byte_offset },
            store128,
            &[destination, vector_reg],
            provenance(row),
        )
    };

    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match &row.kind {
        LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
            let (kind, sem) = if *operation == Tern::SdotAddI8x32ToI32x8 {
                (
                    SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg,
                    MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg,
                )
            } else {
                (
                    SelectedInstructionKind::PackedUsdotAddU8I8x16ToI32x4Reg,
                    MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4Reg,
                )
            };
            let key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
            for byte_offset in (0..vector_bytes).step_by(16) {
                let left_chunk = emit_load128(builder, input_ptrs[0], byte_offset)?;
                let right_chunk = emit_load128(builder, input_ptrs[1], byte_offset)?;
                let accumulator_chunk = emit_load128(builder, input_ptrs[2], byte_offset)?;
                let out = push_typed_scratch(builder, key, 3, vec_type)?;
                builder.emit(
                    kind,
                    key,
                    &[left_chunk, right_chunk, accumulator_chunk, out],
                    provenance(row),
                )?;
                emit_store128(builder, out, byte_offset)?;
            }
        }
        LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
            let widen = *operation == Float::ConvertF16x8ToF32x8;
            // A paired conversion reads all eight halves before either result
            // is written. Keep the two 128-bit results in increasing lane order.
            if widen
                && let Some(key) = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedConvertF16x8ToF32x8Reg)
            {
                let input = emit_load128(builder, input_ptrs[0], 0)?;
                let low = push_typed_scratch(builder, key, 1, vec_type)?;
                let high = push_typed_scratch(builder, key, 2, vec_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedConvertF16x8ToF32x8Reg,
                    key,
                    &[input, low, high],
                    provenance(row),
                )?;
                emit_store128(builder, low, 0)?;
                emit_store128(builder, high, 16)?;
            } else {
                let (kind, sem) = if widen {
                    (
                        SelectedInstructionKind::PackedConvertF16x4ToF32x4Reg,
                        MachineSemanticKind::PackedConvertF16x4ToF32x4Reg,
                    )
                } else {
                    (
                        SelectedInstructionKind::PackedConvertF32x4ToF16x4Reg,
                        MachineSemanticKind::PackedConvertF32x4ToF16x4Reg,
                    )
                };
                let key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
                for half in [0u32, 1] {
                    let input = if widen {
                        let (ptr_opt, place, byte_offset, _) = input_ptrs[0];
                        let pointer_register = ptr_opt.ok_or_else(invalid)?;
                        let load64 = builder
                            .constraints
                            .packed_load_64_zero_extend
                            .ok_or_else(invalid)?;
                        let input = push_typed_scratch(builder, load64, 1, vec_type)?;
                        memory(
                            builder,
                            row,
                            place,
                            byte_offset + 8 * half,
                            8,
                            SelectedMemoryAccessRole::ReadPlace,
                        )?;
                        builder.emit(
                            SelectedInstructionKind::PackedLoad64ZeroExtend {
                                byte_offset: 8 * half,
                            },
                            load64,
                            &[pointer_register, input],
                            provenance(row),
                        )?;
                        input
                    } else {
                        emit_load128(builder, input_ptrs[0], 16 * half)?
                    };
                    let out = push_typed_scratch(builder, key, 1, vec_type)?;
                    builder.emit(kind, key, &[input, out], provenance(row))?;
                    if widen {
                        emit_store128(builder, out, 16 * half)?;
                    } else {
                        let destination = destination.ok_or_else(invalid)?;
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
                            &[destination, out],
                            provenance(row),
                        )?;
                    }
                }
            }
        }
        LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => match operation {
            Bin::WrappingAddI16x16
            | Bin::WrappingSubI16x16
            | Bin::MulAddWordsI16x16ToI32x8
            | Bin::WrappingAddI32x8
            | Bin::WrappingSubI32x8
            | Bin::WrappingMulI32x8
            | Bin::WrappingAddU8x32
            | Bin::WrappingSubU8x32
            | Bin::SaturatingAddI8x32
            | Bin::WrappingAddU16x16
            | Bin::WrappingSubU16x16
            | Bin::WrappingMulU16x16
            | Bin::SaturatingAddU16x16
            | Bin::SaturatingSubU16x16
            | Bin::MinU16x16
            | Bin::MaxU16x16
            | Bin::CmpEqU16x16
            | Bin::BitAndU16x16
            | Bin::BitOrU16x16
            | Bin::BitXorU16x16
            | Bin::WrappingAddI64x4
            | Bin::WrappingSubI64x4
            | Bin::CmpEqI64x4
            | Bin::CmpGtI64x4
            | Bin::BitAndI64x4
            | Bin::BitOrI64x4
            | Bin::BitXorI64x4
            | Bin::WrappingAddU16x32
            | Bin::WrappingSubU16x32
            | Bin::WrappingMulU16x32
            | Bin::SaturatingAddU16x32
            | Bin::SaturatingSubU16x32
            | Bin::MinU16x32
            | Bin::MaxU16x32
            | Bin::BitAndU16x32
            | Bin::BitOrU16x32
            | Bin::BitXorU16x32
            | Bin::WrappingAddI64x8
            | Bin::WrappingSubI64x8
            | Bin::BitAndI64x8
            | Bin::BitOrI64x8
            | Bin::BitXorI64x8
            | Bin::WrappingAddI8x64
            | Bin::WrappingSubI8x64
            | Bin::SaturatingAddI8x64
            | Bin::SaturatingSubI8x64
            | Bin::MinI8x64
            | Bin::MaxI8x64
            | Bin::BitAndI8x64
            | Bin::BitOrI8x64
            | Bin::BitXorI8x64
            | Bin::SaturatingSubI8x32
            | Bin::MinI8x32
            | Bin::MaxI8x32
            | Bin::CmpGtI8x32
            | Bin::BitAndNotU8x32
            | Bin::SaturatingAddU8x32
            | Bin::SaturatingSubU8x32
            | Bin::BitXorU8x32
            | Bin::BitAndU8x32
            | Bin::BitOrU8x32
            | Bin::MinU8x32
            | Bin::ShuffleBytesU8x32
            | Bin::MaxU8x32
            | Bin::EqualU8x32
            | Bin::UnpackLowWordsInLanesI16x16
            | Bin::UnpackHighWordsInLanesI16x16
            | Bin::PackI32x8PairInLanesToI16x16Saturating
            | Bin::UnpackLowDoublewordsInLanesI16x16
            | Bin::UnpackHighDoublewordsInLanesI16x16
            | Bin::UnpackLowQuadwordsInLanesI16x16
            | Bin::UnpackHighQuadwordsInLanesI16x16
            | Bin::NarrowPairInLanesI16x16ToU8x32Saturating
            | Bin::WrappingMulI16x16
            | Bin::MulHighI16x16
            | Bin::MulHighRoundScaleI16x16
            | Bin::MulAddBytesU8x32I8x32SaturatingToI16x16
            | Bin::AlignRightBytesU8x32 { .. }
            | Bin::UnpackLowDwordsInLanesI32x8
            | Bin::UnpackHighDwordsInLanesI32x8
            | Bin::UnpackLowBytesInLanesU8x32
            | Bin::UnpackHighBytesInLanesU8x32
            | Bin::UnpackLowWordsInLanesU8x32
            | Bin::UnpackHighWordsInLanesU8x32
            | Bin::MinI32x8
            | Bin::MaxI32x8
            | Bin::BitAndI32x8
            | Bin::BitOrI32x8
            | Bin::MinI16x16
            | Bin::MaxI16x16
            | Bin::BitOrI16x16
            | Bin::CmpGtI16x16
            | Bin::BitAndI16x16
            | Bin::BitAndNotI16x16
            | Bin::AbsDiffI16x16 => {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                let (register_kind, sem) = match operation {
                    Bin::WrappingAddI16x16 => (
                        SelectedInstructionKind::PackedAddI16x8Reg,
                        MachineSemanticKind::PackedAddI16x8Reg,
                    ),
                    Bin::WrappingSubI16x16 => (
                        SelectedInstructionKind::PackedSubI16x8Reg,
                        MachineSemanticKind::PackedSubI16x8Reg,
                    ),
                    Bin::WrappingMulI16x16 => (
                        SelectedInstructionKind::PackedMulI16x8Reg,
                        MachineSemanticKind::PackedMulI16x8Reg,
                    ),
                    Bin::MulHighI16x16 => (
                        SelectedInstructionKind::PackedMulHighI16x8Reg,
                        MachineSemanticKind::PackedMulHighI16x8Reg,
                    ),
                    Bin::MulHighRoundScaleI16x16 => (
                        SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg,
                        MachineSemanticKind::PackedMulHighRoundScaleI16x8Reg,
                    ),
                    Bin::MulAddBytesU8x32I8x32SaturatingToI16x16 => (
                        SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg,
                        MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8Reg,
                    ),
                    Bin::AlignRightBytesU8x32 { count } => (
                        SelectedInstructionKind::PackedAlignRightBytesU8x16Reg { count: *count },
                        MachineSemanticKind::PackedAlignRightBytesU8x16Reg,
                    ),
                    Bin::MulAddWordsI16x16ToI32x8 => (
                        SelectedInstructionKind::PackedMulAddWordsToI32x4Reg,
                        MachineSemanticKind::PackedMulAddWordsToI32x4Reg,
                    ),
                    Bin::WrappingAddI32x8 => (
                        SelectedInstructionKind::PackedAddU32x4Reg,
                        MachineSemanticKind::PackedAddU32x4Reg,
                    ),
                    Bin::WrappingSubI32x8 => (
                        SelectedInstructionKind::PackedSubI32x4Reg,
                        MachineSemanticKind::PackedSubI32x4Reg,
                    ),
                    Bin::WrappingMulI32x8 => (
                        SelectedInstructionKind::PackedMulI32x4Reg,
                        MachineSemanticKind::PackedMulI32x4Reg,
                    ),
                    Bin::MinI32x8 => (
                        SelectedInstructionKind::PackedMinI32x4Reg,
                        MachineSemanticKind::PackedMinI32x4Reg,
                    ),
                    Bin::MaxI32x8 => (
                        SelectedInstructionKind::PackedMaxI32x4Reg,
                        MachineSemanticKind::PackedMaxI32x4Reg,
                    ),
                    Bin::BitAndI32x8 => (
                        SelectedInstructionKind::PackedBitAndU8x16Reg,
                        MachineSemanticKind::PackedBitAndU8x16Reg,
                    ),
                    Bin::BitOrI32x8 => (
                        SelectedInstructionKind::PackedBitOrU8x16Reg,
                        MachineSemanticKind::PackedBitOrU8x16Reg,
                    ),
                    Bin::MinI16x16 => (
                        SelectedInstructionKind::PackedMinI16x8Reg,
                        MachineSemanticKind::PackedMinI16x8Reg,
                    ),
                    Bin::MaxI16x16 => (
                        SelectedInstructionKind::PackedMaxI16x8Reg,
                        MachineSemanticKind::PackedMaxI16x8Reg,
                    ),
                    Bin::BitOrI16x16 => (
                        SelectedInstructionKind::PackedBitOrU8x16Reg,
                        MachineSemanticKind::PackedBitOrU8x16Reg,
                    ),
                    Bin::CmpGtI16x16 => (
                        SelectedInstructionKind::PackedCmpGtI16x8Reg,
                        MachineSemanticKind::PackedCmpGtI16x8Reg,
                    ),
                    Bin::BitAndI16x16 => (
                        SelectedInstructionKind::PackedBitAndU8x16Reg,
                        MachineSemanticKind::PackedBitAndU8x16Reg,
                    ),
                    Bin::BitAndNotI16x16 => (
                        SelectedInstructionKind::PackedBitAndNotI16x8Reg,
                        MachineSemanticKind::PackedBitAndNotI16x8Reg,
                    ),
                    Bin::AbsDiffI16x16 => (
                        SelectedInstructionKind::PackedAbsDiffI16x8Reg,
                        MachineSemanticKind::PackedAbsDiffI16x8Reg,
                    ),
                    Bin::WrappingAddI8x64 | Bin::WrappingAddU8x32 => (
                        SelectedInstructionKind::PackedAddU8x16Reg,
                        MachineSemanticKind::PackedAddU8x16Reg,
                    ),
                    Bin::WrappingSubI8x64 | Bin::WrappingSubU8x32 => (
                        SelectedInstructionKind::PackedSubU8x16Reg,
                        MachineSemanticKind::PackedSubU8x16Reg,
                    ),
                    Bin::SaturatingAddI8x64 | Bin::SaturatingAddI8x32 => (
                        SelectedInstructionKind::PackedSaturatingAddI8x16Reg,
                        MachineSemanticKind::PackedSaturatingAddI8x16Reg,
                    ),
                    Bin::WrappingAddU16x32 | Bin::WrappingAddU16x16 => (
                        SelectedInstructionKind::PackedAddI16x8Reg,
                        MachineSemanticKind::PackedAddI16x8Reg,
                    ),
                    Bin::WrappingSubU16x32 | Bin::WrappingSubU16x16 => (
                        SelectedInstructionKind::PackedSubI16x8Reg,
                        MachineSemanticKind::PackedSubI16x8Reg,
                    ),
                    Bin::WrappingMulU16x32 | Bin::WrappingMulU16x16 => (
                        SelectedInstructionKind::PackedMulI16x8Reg,
                        MachineSemanticKind::PackedMulI16x8Reg,
                    ),
                    Bin::SaturatingAddU16x32 | Bin::SaturatingAddU16x16 => (
                        SelectedInstructionKind::PackedSaturatingAddU16x8Reg,
                        MachineSemanticKind::PackedSaturatingAddU16x8Reg,
                    ),
                    Bin::SaturatingSubU16x32 | Bin::SaturatingSubU16x16 => (
                        SelectedInstructionKind::PackedSaturatingSubU16x8Reg,
                        MachineSemanticKind::PackedSaturatingSubU16x8Reg,
                    ),
                    Bin::MinU16x32 | Bin::MinU16x16 => (
                        SelectedInstructionKind::PackedMinU16x8Reg,
                        MachineSemanticKind::PackedMinU16x8Reg,
                    ),
                    Bin::MaxU16x32 | Bin::MaxU16x16 => (
                        SelectedInstructionKind::PackedMaxU16x8Reg,
                        MachineSemanticKind::PackedMaxU16x8Reg,
                    ),
                    Bin::CmpEqU16x16 => (
                        SelectedInstructionKind::PackedCmpEqI16x8Reg,
                        MachineSemanticKind::PackedCmpEqI16x8Reg,
                    ),
                    Bin::BitAndU16x32 | Bin::BitAndU16x16 => (
                        SelectedInstructionKind::PackedBitAndU8x16Reg,
                        MachineSemanticKind::PackedBitAndU8x16Reg,
                    ),
                    Bin::BitOrU16x32 | Bin::BitOrU16x16 => (
                        SelectedInstructionKind::PackedBitOrU8x16Reg,
                        MachineSemanticKind::PackedBitOrU8x16Reg,
                    ),
                    Bin::BitXorU16x32 | Bin::BitXorU16x16 => (
                        SelectedInstructionKind::PackedBitXorU32x4Reg,
                        MachineSemanticKind::PackedBitXorU32x4Reg,
                    ),
                    Bin::WrappingAddI64x8 | Bin::WrappingAddI64x4 => (
                        SelectedInstructionKind::PackedAddU64x2Reg,
                        MachineSemanticKind::PackedAddU64x2Reg,
                    ),
                    Bin::WrappingSubI64x8 | Bin::WrappingSubI64x4 => (
                        SelectedInstructionKind::PackedSubU64x2Reg,
                        MachineSemanticKind::PackedSubU64x2Reg,
                    ),
                    Bin::CmpEqI64x4 => (
                        SelectedInstructionKind::PackedCmpEqU64x2Reg,
                        MachineSemanticKind::PackedCmpEqU64x2Reg,
                    ),
                    Bin::CmpGtI64x4 => (
                        SelectedInstructionKind::PackedCmpGtI64x2Reg,
                        MachineSemanticKind::PackedCmpGtI64x2Reg,
                    ),
                    Bin::BitAndI64x8 | Bin::BitAndI64x4 => (
                        SelectedInstructionKind::PackedBitAndU8x16Reg,
                        MachineSemanticKind::PackedBitAndU8x16Reg,
                    ),
                    Bin::BitOrI64x8 | Bin::BitOrI64x4 => (
                        SelectedInstructionKind::PackedBitOrU8x16Reg,
                        MachineSemanticKind::PackedBitOrU8x16Reg,
                    ),
                    Bin::BitXorI64x8 | Bin::BitXorI64x4 => (
                        SelectedInstructionKind::PackedBitXorU32x4Reg,
                        MachineSemanticKind::PackedBitXorU32x4Reg,
                    ),
                    Bin::SaturatingSubI8x64 | Bin::SaturatingSubI8x32 => (
                        SelectedInstructionKind::PackedSaturatingSubI8x16Reg,
                        MachineSemanticKind::PackedSaturatingSubI8x16Reg,
                    ),
                    Bin::MinI8x64 | Bin::MinI8x32 => (
                        SelectedInstructionKind::PackedMinI8x16Reg,
                        MachineSemanticKind::PackedMinI8x16Reg,
                    ),
                    Bin::MaxI8x64 | Bin::MaxI8x32 => (
                        SelectedInstructionKind::PackedMaxI8x16Reg,
                        MachineSemanticKind::PackedMaxI8x16Reg,
                    ),
                    Bin::CmpGtI8x32 => (
                        SelectedInstructionKind::PackedCmpGtI8x16Reg,
                        MachineSemanticKind::PackedCmpGtI8x16Reg,
                    ),
                    Bin::BitAndNotU8x32 => (
                        SelectedInstructionKind::PackedBitAndNotI16x8Reg,
                        MachineSemanticKind::PackedBitAndNotI16x8Reg,
                    ),
                    Bin::SaturatingAddU8x32 => (
                        SelectedInstructionKind::PackedSaturatingAddU8x16Reg,
                        MachineSemanticKind::PackedSaturatingAddU8x16Reg,
                    ),
                    Bin::SaturatingSubU8x32 => (
                        SelectedInstructionKind::PackedSaturatingSubU8x16Reg,
                        MachineSemanticKind::PackedSaturatingSubU8x16Reg,
                    ),
                    Bin::BitXorI8x64 | Bin::BitXorU8x32 => (
                        SelectedInstructionKind::PackedBitXorU64x2Reg,
                        MachineSemanticKind::PackedBitXorU64x2Reg,
                    ),
                    Bin::BitAndI8x64 | Bin::BitAndU8x32 => (
                        SelectedInstructionKind::PackedBitAndU8x16Reg,
                        MachineSemanticKind::PackedBitAndU8x16Reg,
                    ),
                    Bin::BitOrI8x64 | Bin::BitOrU8x32 => (
                        SelectedInstructionKind::PackedBitOrU8x16Reg,
                        MachineSemanticKind::PackedBitOrU8x16Reg,
                    ),
                    Bin::MinU8x32 => (
                        SelectedInstructionKind::PackedMinU8x16Reg,
                        MachineSemanticKind::PackedMinU8x16Reg,
                    ),
                    Bin::ShuffleBytesU8x32 => (
                        SelectedInstructionKind::PackedTblU8x16RawReg,
                        MachineSemanticKind::PackedTblU8x16RawReg,
                    ),
                    Bin::MaxU8x32 => (
                        SelectedInstructionKind::PackedMaxU8x16Reg,
                        MachineSemanticKind::PackedMaxU8x16Reg,
                    ),
                    Bin::EqualU8x32 => (
                        SelectedInstructionKind::PackedCmpEqU8x16Reg,
                        MachineSemanticKind::PackedCmpEqU8x16Reg,
                    ),
                    Bin::UnpackLowWordsInLanesI16x16 | Bin::UnpackLowWordsInLanesU8x32 => (
                        SelectedInstructionKind::PackedShuffleI16x8Reg {
                            lanes: [0, 8, 1, 9, 2, 10, 3, 11],
                        },
                        MachineSemanticKind::PackedShuffleI16x8Reg,
                    ),
                    Bin::UnpackHighWordsInLanesI16x16 | Bin::UnpackHighWordsInLanesU8x32 => (
                        SelectedInstructionKind::PackedShuffleI16x8Reg {
                            lanes: [4, 12, 5, 13, 6, 14, 7, 15],
                        },
                        MachineSemanticKind::PackedShuffleI16x8Reg,
                    ),
                    Bin::UnpackLowBytesInLanesU8x32 => (
                        SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg,
                        MachineSemanticKind::PackedUnpackLowBytesU8x16Reg,
                    ),
                    Bin::UnpackHighBytesInLanesU8x32 => (
                        SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg,
                        MachineSemanticKind::PackedUnpackHighBytesU8x16Reg,
                    ),
                    Bin::PackI32x8PairInLanesToI16x16Saturating => (
                        SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                        MachineSemanticKind::PackedPackI32x4PairToI16x8SaturatingReg,
                    ),
                    Bin::UnpackLowDoublewordsInLanesI16x16 | Bin::UnpackLowDwordsInLanesI32x8 => (
                        SelectedInstructionKind::PackedShuffleI16x8Reg {
                            lanes: [0, 1, 8, 9, 2, 3, 10, 11],
                        },
                        MachineSemanticKind::PackedShuffleI16x8Reg,
                    ),
                    Bin::UnpackHighDoublewordsInLanesI16x16 | Bin::UnpackHighDwordsInLanesI32x8 => {
                        (
                            SelectedInstructionKind::PackedShuffleI16x8Reg {
                                lanes: [4, 5, 12, 13, 6, 7, 14, 15],
                            },
                            MachineSemanticKind::PackedShuffleI16x8Reg,
                        )
                    }
                    Bin::UnpackLowQuadwordsInLanesI16x16 => (
                        SelectedInstructionKind::PackedShuffleI16x8Reg {
                            lanes: [0, 1, 2, 3, 8, 9, 10, 11],
                        },
                        MachineSemanticKind::PackedShuffleI16x8Reg,
                    ),
                    Bin::UnpackHighQuadwordsInLanesI16x16 => (
                        SelectedInstructionKind::PackedShuffleI16x8Reg {
                            lanes: [4, 5, 6, 7, 12, 13, 14, 15],
                        },
                        MachineSemanticKind::PackedShuffleI16x8Reg,
                    ),
                    Bin::NarrowPairInLanesI16x16ToU8x32Saturating => (
                        SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
                        MachineSemanticKind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
                    ),
                    _ => unreachable!(),
                };
                let register_key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
                for half in (0..vector_bytes).step_by(16) {
                    let vl = emit_load128(builder, input_ptrs[0], half)?;
                    let vr = emit_load128(builder, input_ptrs[1], half)?;
                    let vout = push_typed_scratch(builder, register_key, 2, vec_type)?;
                    builder.emit(
                        register_kind,
                        register_key,
                        &[vl, vr, vout],
                        provenance(row),
                    )?;
                    emit_store128(builder, vout, half)?;
                }
            }
            Bin::BroadcastPairI16x4ToI16x16 => {
                // Each 128-bit half holds one input repeated in both quadwords.
                let load64 = builder
                    .constraints
                    .packed_load_64_zero_extend
                    .ok_or_else(invalid)?;
                let register_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedShuffleI16x8Reg)
                    .ok_or_else(invalid)?;
                for (input_index, destination_byte_offset) in [(0usize, 0u32), (1usize, 16u32)] {
                    let (ptr_opt, place, base_byte_offset, _) = input_ptrs[input_index];
                    let pointer_register = ptr_opt.ok_or_else(invalid)?;
                    let vector_reg = push_typed_scratch(builder, load64, 1, vec_type)?;
                    memory(
                        builder,
                        row,
                        place,
                        base_byte_offset,
                        8,
                        SelectedMemoryAccessRole::ReadPlace,
                    )?;
                    builder.emit(
                        SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 },
                        load64,
                        &[pointer_register, vector_reg],
                        provenance(row),
                    )?;
                    let vout = push_typed_scratch(builder, register_key, 2, vec_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedShuffleI16x8Reg {
                            lanes: [0, 1, 2, 3, 8, 9, 10, 11],
                        },
                        register_key,
                        &[vector_reg, vector_reg, vout],
                        provenance(row),
                    )?;
                    emit_store128(builder, vout, destination_byte_offset)?;
                }
            }
            Bin::ConcatPairU8x16ToU8x32
            | Bin::ConcatPairI16x8ToI16x16
            | Bin::ConcatPairI32x4ToI32x8 => {
                for (input_index, destination_byte_offset) in [(0usize, 0u32), (1usize, 16u32)] {
                    let vector_reg = emit_load128(builder, input_ptrs[input_index], 0)?;
                    emit_store128(builder, vector_reg, destination_byte_offset)?;
                }
            }
            Bin::Permute2x128I16x16 { imm } => {
                let mut zero_vreg = None;
                for (sel, destination_byte_offset) in
                    [(imm & 0x0f, 0u32), ((imm >> 4) & 0x0f, 16u32)]
                {
                    let vector_reg = if (sel & 8) != 0 {
                        if let Some(zero_reg) = zero_vreg {
                            zero_reg
                        } else {
                            let xor_key = builder
                                .constraints
                                .for_semantic(MachineSemanticKind::PackedBitXorU64x2Reg)
                                .ok_or_else(invalid)?;
                            let source_chunk = emit_load128(builder, input_ptrs[0], 0)?;
                            let zero_reg = push_typed_scratch(builder, xor_key, 2, vec_type)?;
                            builder.emit(
                                SelectedInstructionKind::PackedBitXorU64x2Reg,
                                xor_key,
                                &[source_chunk, source_chunk, zero_reg],
                                provenance(row),
                            )?;
                            zero_vreg = Some(zero_reg);
                            zero_reg
                        }
                    } else {
                        let input_index = usize::from((sel >> 1) & 1);
                        let source_byte_offset = if (sel & 1) == 0 { 0u32 } else { 16u32 };
                        emit_load128(builder, input_ptrs[input_index], source_byte_offset)?
                    };
                    emit_store128(builder, vector_reg, destination_byte_offset)?;
                }
            }
            Bin::PermuteVarI32x8
                if builder.environment.target().architecture == target::Architecture::Aarch64 =>
            {
                use MachineSemanticKind as Semantic;
                use SelectedInstructionKind as Kind;
                let low = emit_load128(builder, input_ptrs[0], 0)?;
                let high = emit_load128(builder, input_ptrs[0], 16)?;
                let indices = [
                    emit_load128(builder, input_ptrs[1], 0)?,
                    emit_load128(builder, input_ptrs[1], 16)?,
                ];
                let mask = broadcast_u32(builder, row, 7)?;
                let scale = broadcast_u32(builder, row, 0x0404_0404)?;
                let offsets = broadcast_u32(builder, row, 0x0302_0100)?;
                let mut vector = |semantic, kind, inputs: &[VirtualRegisterId]| {
                    let key = builder
                        .constraints
                        .for_semantic(semantic)
                        .ok_or_else(invalid)?;
                    let output = push_typed_scratch(builder, key, inputs.len(), vec_type)?;
                    let mut operands = [output; 4];
                    operands[..inputs.len()].copy_from_slice(inputs);
                    builder.emit(kind, key, &operands[..=inputs.len()], provenance(row))?;
                    Ok::<_, SelectedInstructionError>(output)
                };
                // For lane k, TBL needs bytes [4k, 4k+1, 4k+2, 4k+3].
                // Mask before multiplication so no byte carries into its neighbor.
                let mut outputs = indices;
                for output in &mut outputs {
                    let lane = vector(
                        Semantic::PackedBitAndU32x4Reg,
                        Kind::PackedBitAndU32x4Reg,
                        &[*output, mask],
                    )?;
                    let bases = vector(
                        Semantic::PackedMulI32x4Reg,
                        Kind::PackedMulI32x4Reg,
                        &[lane, scale],
                    )?;
                    let bytes = vector(
                        Semantic::PackedAddU32x4Reg,
                        Kind::PackedAddU32x4Reg,
                        &[bases, offsets],
                    )?;
                    *output = vector(
                        Semantic::PackedTableLookup2U8x16Reg,
                        Kind::PackedTableLookup2U8x16Reg,
                        &[low, high, bytes],
                    )?;
                }
                emit_store128(builder, outputs[0], 0)?;
                emit_store128(builder, outputs[1], 16)?;
            }
            Bin::PermuteVarI32x8 => {
                // Without 256-bit `vpermd`, we gather each of the 8 lanes in GPRs,
                // masking each index to 0..7 to match the hardware 3-bit lane selector.
                let load32 = builder.constraints.load32.ok_or_else(invalid)?;
                let store_key = builder.constraints.store.ok_or_else(invalid)?;
                let and_imm = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::BitwiseAndI64Immediate)
                    .ok_or_else(invalid)?;
                let shl_imm = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::ShiftLeftI64Immediate)
                    .ok_or_else(invalid)?;
                let add_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::WrappingAddI64)
                    .ok_or_else(invalid)?;
                let u64_ty = ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"),
                );
                let (val_ptr_opt, val_place, val_base_off, _) = input_ptrs[0];
                let value_pointer = val_ptr_opt.ok_or_else(invalid)?;
                let (idx_ptr_opt, idx_place, idx_base_off, _) = input_ptrs[1];
                let index_pointer = idx_ptr_opt.ok_or_else(invalid)?;
                for lane in 0u32..8 {
                    let byte_offset = lane * 4;
                    let index_register = push_typed_scratch(builder, load32, 1, u64_ty)?;
                    memory(
                        builder,
                        row,
                        idx_place,
                        idx_base_off + byte_offset,
                        4,
                        SelectedMemoryAccessRole::ReadPlace,
                    )?;
                    builder.emit(
                        SelectedInstructionKind::Load32 { byte_offset },
                        load32,
                        &[index_pointer, index_register],
                        provenance(row),
                    )?;
                    let masked = push_typed_scratch(builder, and_imm, 1, u64_ty)?;
                    builder.emit(
                        SelectedInstructionKind::BitwiseAndI64Immediate { mask: 7 },
                        and_imm,
                        &[index_register, masked],
                        provenance(row),
                    )?;
                    let byte_off = push_typed_scratch(builder, shl_imm, 1, u64_ty)?;
                    builder.emit(
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                        shl_imm,
                        &[masked, byte_off],
                        provenance(row),
                    )?;
                    let element_pointer = push_typed_scratch(builder, add_key, 2, u64_ty)?;
                    builder.emit(
                        SelectedInstructionKind::WrappingAddI64,
                        add_key,
                        &[value_pointer, byte_off, element_pointer],
                        provenance(row),
                    )?;
                    let element_value = push_typed_scratch(builder, load32, 1, u64_ty)?;
                    memory(
                        builder,
                        row,
                        val_place,
                        val_base_off,
                        32,
                        SelectedMemoryAccessRole::ReadPlace,
                    )?;
                    builder.emit(
                        SelectedInstructionKind::Load32 { byte_offset: 0 },
                        load32,
                        &[element_pointer, element_value],
                        provenance(row),
                    )?;
                    memory(
                        builder,
                        row,
                        result.place,
                        byte_offset,
                        4,
                        SelectedMemoryAccessRole::WritePlace,
                    )?;
                    let destination = destination.ok_or_else(invalid)?;
                    builder.emit(
                        SelectedInstructionKind::Store {
                            byte_offset,
                            byte_size: 4,
                        },
                        store_key,
                        &[destination, element_value],
                        provenance(row),
                    )?;
                }
            }
            Bin::PackI32x8PairToI16x16Saturating | Bin::NarrowPairI16x16ToU8x32Saturating => {
                // Linear order: result[0..16] packs left[0..16] with left[16..32];
                // result[16..32] packs right[0..16] with right[16..32].
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                let (register_kind, sem) = match operation {
                    Bin::PackI32x8PairToI16x16Saturating => (
                        SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                        MachineSemanticKind::PackedPackI32x4PairToI16x8SaturatingReg,
                    ),
                    Bin::NarrowPairI16x16ToU8x32Saturating => (
                        SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
                        MachineSemanticKind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
                    ),
                    _ => unreachable!(),
                };
                let register_key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
                for (input_index, destination_byte_offset) in [(0usize, 0u32), (1usize, 16u32)] {
                    let vlo = emit_load128(builder, input_ptrs[input_index], 0)?;
                    let vhi = emit_load128(builder, input_ptrs[input_index], 16)?;
                    let vout = push_typed_scratch(builder, register_key, 2, vec_type)?;
                    builder.emit(
                        register_kind,
                        register_key,
                        &[vlo, vhi, vout],
                        provenance(row),
                    )?;
                    emit_store128(builder, vout, destination_byte_offset)?;
                }
            }
            _ => unreachable!(),
        },
        LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => match operation {
            Un::ShiftRightArithmeticI16x16 { count }
            | Un::ShiftLeftI16x16 { count }
            | Un::ShiftRightLogicalI16x16 { count }
            | Un::ShiftRightArithmeticI32x8 { count }
            | Un::ShiftRightLogicalI32x8 { count } => {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                let (register_kind, sem) = match operation {
                    Un::ShiftRightArithmeticI16x16 { .. } => (
                        SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg {
                            count: *count,
                        },
                        MachineSemanticKind::PackedShiftRightArithmeticI16x8Reg,
                    ),
                    Un::ShiftLeftI16x16 { .. } => (
                        SelectedInstructionKind::PackedShiftLeftI16x8Reg { count: *count },
                        MachineSemanticKind::PackedShiftLeftI16x8Reg,
                    ),
                    Un::ShiftRightLogicalI16x16 { .. } => (
                        SelectedInstructionKind::PackedShiftRightLogicalI16x8Reg { count: *count },
                        MachineSemanticKind::PackedShiftRightLogicalI16x8Reg,
                    ),
                    Un::ShiftRightArithmeticI32x8 { .. } => (
                        SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg {
                            count: *count,
                        },
                        MachineSemanticKind::PackedShiftRightArithmeticI32x4Reg,
                    ),
                    Un::ShiftRightLogicalI32x8 { .. } => (
                        SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { count: *count },
                        MachineSemanticKind::PackedShiftRightLogicalU32x4Reg,
                    ),
                    _ => unreachable!(),
                };
                let register_key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
                for half in [0u32, 16u32] {
                    let vsrc = emit_load128(builder, input_ptrs[0], half)?;
                    let vout = push_typed_scratch(builder, register_key, 1, vec_type)?;
                    builder.emit(register_kind, register_key, &[vsrc, vout], provenance(row))?;
                    emit_store128(builder, vout, half)?;
                }
            }
            Un::AbsI8x32 => {
                let register_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedAbsI8x16Reg)
                    .ok_or_else(invalid)?;
                for half in [0u32, 16u32] {
                    let source = emit_load128(builder, input_ptrs[0], half)?;
                    let output = push_typed_scratch(builder, register_key, 1, vec_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedAbsI8x16Reg,
                        register_key,
                        &[source, output],
                        provenance(row),
                    )?;
                    emit_store128(builder, output, half)?;
                }
            }
            Un::BitcastI32x8ToU8x32
            | Un::LoadLeI32x8
            | Un::BitcastI8x32ToU8x32
            | Un::BitcastU8x32ToI8x32
            | Un::BitcastI16x16ToU8x32
            | Un::BitcastU8x32ToI16x16 => {
                for half in [0u32, 16u32] {
                    let vector_reg = emit_load128(builder, input_ptrs[0], half)?;
                    emit_store128(builder, vector_reg, half)?;
                }
            }
            Un::WidenU8x16ToI16x16 => {
                let register_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenU8x8ToI16x8Reg)
                    .ok_or_else(invalid)?;
                if let Some(high_key) = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg)
                {
                    let vsrc = emit_load128(builder, input_ptrs[0], 0)?;
                    let vlo = push_typed_scratch(builder, register_key, 1, vec_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                        register_key,
                        &[vsrc, vlo],
                        provenance(row),
                    )?;
                    emit_store128(builder, vlo, 0)?;
                    let vhi = push_typed_scratch(builder, high_key, 1, vec_type)?;
                    builder.emit(
                        SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg,
                        high_key,
                        &[vsrc, vhi],
                        provenance(row),
                    )?;
                    emit_store128(builder, vhi, 16)?;
                } else {
                    let load64 = builder
                        .constraints
                        .packed_load_64_zero_extend
                        .ok_or_else(invalid)?;
                    let (ptr_opt, place, base_byte_offset, _) = input_ptrs[0];
                    let pointer_register = ptr_opt.ok_or_else(invalid)?;
                    for (source_byte_offset, destination_byte_offset) in
                        [(0u32, 0u32), (8u32, 16u32)]
                    {
                        let vsrc = push_typed_scratch(builder, load64, 1, vec_type)?;
                        memory(
                            builder,
                            row,
                            place,
                            base_byte_offset + source_byte_offset,
                            8,
                            SelectedMemoryAccessRole::ReadPlace,
                        )?;
                        builder.emit(
                            SelectedInstructionKind::PackedLoad64ZeroExtend {
                                byte_offset: source_byte_offset,
                            },
                            load64,
                            &[pointer_register, vsrc],
                            provenance(row),
                        )?;
                        let vout = push_typed_scratch(builder, register_key, 1, vec_type)?;
                        builder.emit(
                            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                            register_key,
                            &[vsrc, vout],
                            provenance(row),
                        )?;
                        emit_store128(builder, vout, destination_byte_offset)?;
                    }
                }
            }
            Un::WidenLowInLanesU8x32ToI16x16 | Un::WidenHighInLanesU8x32ToI16x16 => {
                let register_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenU8x8ToI16x8Reg)
                    .ok_or_else(invalid)?;
                let is_low = matches!(operation, Un::WidenLowInLanesU8x32ToI16x16);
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
                    for half in [0u32, 16u32] {
                        let vsrc = emit_load128(builder, input_ptrs[0], half)?;
                        let vout = push_typed_scratch(builder, widen_key, 1, vec_type)?;
                        builder.emit(widen_kind, widen_key, &[vsrc, vout], provenance(row))?;
                        emit_store128(builder, vout, half)?;
                    }
                } else {
                    let load64 = builder
                        .constraints
                        .packed_load_64_zero_extend
                        .ok_or_else(invalid)?;
                    let (ptr_opt, place, base_byte_offset, _) = input_ptrs[0];
                    let pointer_register = ptr_opt.ok_or_else(invalid)?;
                    let start = if is_low { 0u32 } else { 8u32 };
                    for half in [0u32, 16u32] {
                        let source_byte_offset = half + start;
                        let vsrc = push_typed_scratch(builder, load64, 1, vec_type)?;
                        memory(
                            builder,
                            row,
                            place,
                            base_byte_offset + source_byte_offset,
                            8,
                            SelectedMemoryAccessRole::ReadPlace,
                        )?;
                        builder.emit(
                            SelectedInstructionKind::PackedLoad64ZeroExtend {
                                byte_offset: source_byte_offset,
                            },
                            load64,
                            &[pointer_register, vsrc],
                            provenance(row),
                        )?;
                        let vout = push_typed_scratch(builder, register_key, 1, vec_type)?;
                        builder.emit(
                            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                            register_key,
                            &[vsrc, vout],
                            provenance(row),
                        )?;
                        emit_store128(builder, vout, half)?;
                    }
                }
            }
            Un::LowHalfU8x32
            | Un::HighHalfU8x32
            | Un::LowHalfI16x16
            | Un::HighHalfI16x16
            | Un::LowHalfI32x8
            | Un::HighHalfI32x8 => {
                let source_byte_offset = if matches!(
                    operation,
                    Un::LowHalfU8x32 | Un::LowHalfI16x16 | Un::LowHalfI32x8
                ) {
                    0u32
                } else {
                    16u32
                };
                let vector_reg = emit_load128(builder, input_ptrs[0], source_byte_offset)?;
                emit_store128(builder, vector_reg, 0)?;
            }
            Un::WidenI16x8ToI32x8 => {
                let low_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenLowI16x8ToI32x4Reg)
                    .ok_or_else(invalid)?;
                let high_key = builder
                    .constraints
                    .for_semantic(MachineSemanticKind::PackedWidenHighI16x8ToI32x4Reg)
                    .ok_or_else(invalid)?;
                let vsrc = emit_load128(builder, input_ptrs[0], 0)?;
                let vlo = push_typed_scratch(builder, low_key, 1, vec_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                    low_key,
                    &[vsrc, vlo],
                    provenance(row),
                )?;
                emit_store128(builder, vlo, 0)?;
                let vhi = push_typed_scratch(builder, high_key, 1, vec_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                    high_key,
                    &[vsrc, vhi],
                    provenance(row),
                )?;
                emit_store128(builder, vhi, 16)?;
            }
            Un::WidenU8x8ToI32x8 => {
                let load64 = builder
                    .constraints
                    .packed_load_64_zero_extend
                    .ok_or_else(invalid)?;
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
                let (ptr_opt, place, base_byte_offset, _) = input_ptrs[0];
                let pointer_register = ptr_opt.ok_or_else(invalid)?;
                let vsrc = push_typed_scratch(builder, load64, 1, vec_type)?;
                memory(
                    builder,
                    row,
                    place,
                    base_byte_offset,
                    8,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 },
                    load64,
                    &[pointer_register, vsrc],
                    provenance(row),
                )?;
                let vi16 = push_typed_scratch(builder, widen8_key, 1, vec_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                    widen8_key,
                    &[vsrc, vi16],
                    provenance(row),
                )?;
                let vlo = push_typed_scratch(builder, low_key, 1, vec_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                    low_key,
                    &[vi16, vlo],
                    provenance(row),
                )?;
                emit_store128(builder, vlo, 0)?;
                let vhi = push_typed_scratch(builder, high_key, 1, vec_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                    high_key,
                    &[vi16, vhi],
                    provenance(row),
                )?;
                emit_store128(builder, vhi, 16)?;
            }
            _ => unreachable!(),
        },
        _ => unreachable!(),
    }

    if let Some(destination) = destination {
        builder.transport.pointers.push((result.place, destination));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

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
