// Selects 256-bit (f32x8) and 512-bit (f32x16) packed float operations, targeting AVX-512, AVX2/FMA, or a 128-bit fallback.

use super::super::*;
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::reference_input;
use terminal_psi::StructuralAccess;

pub(super) fn is_f32x8_op(kind: &LegalizedScalarInstructionKind) -> bool {
    matches!(
        kind,
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating
                | semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x8ToF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::LowHalfF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::HighHalfF32x8
                | semantic_vocabulary::PackedFloatUnaryOperation::NegF32x8,
            ..
        } | LegalizedScalarInstructionKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::AddF32x16
                | semantic_vocabulary::PackedFloatBinaryOperation::MulF32x16
                | semantic_vocabulary::PackedFloatBinaryOperation::AddF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::SubF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MulF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MinF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x8,
            ..
        } | LegalizedScalarInstructionKind::PackedFloatTernary {
            operation: semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x16
                | semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x8
                | semantic_vocabulary::PackedFloatTernaryOperation::BitSelectF32x8,
            ..
        }
    )
}

// Allocates a fresh virtual register typed to the constraint row's operand class
// for the instruction we are about to emit.
pub(super) fn push_typed_scratch(
    builder: &mut Builder<'_>,
    key: register_model::RegisterConstraintKey,
    operand_index: usize,
    scalar_type: semantic_vocabulary::ScalarType,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let instruction = SelectedInstructionId(
        builder
            .instructions
            .len()
            .try_into()
            .map_err(|_| invalid())?,
    );
    let constraint_row = builder
        .catalog
        .catalog()
        .constraint(key)
        .ok_or(SelectedInstructionError::MissingConstraint(key))?;
    let class = constraint_row
        .operands
        .get(operand_index)
        .ok_or_else(invalid)?
        .class;
    let id = VirtualRegisterId(builder.registers.len().try_into().map_err(|_| invalid())?);
    builder
        .registers
        .push(selected_instructions::VirtualRegister {
            id,
            scalar_type,
            class,
            origin: selected_instructions::VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand: operand_index as u16,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    Ok(id)
}

pub(super) fn vec_u128_scalar_type() -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 128)
            .expect("u128 integer type"),
    )
}

pub(super) fn vec_u256_scalar_type() -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 256)
            .expect("u256 integer type"),
    )
}

pub(super) fn gpr_u64_scalar_type() -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"),
    )
}

pub(super) fn emit_f32x8(
    source: &NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as Bin, PackedFloatTernaryOperation as Tern,
        PackedFloatUnaryOperation as Un,
    };
    use terminal_semantics::PackedFloatRole;

    let wide = matches!(
        &row.kind,
        LegalizedScalarInstructionKind::PackedFloatBinary {
            operation: Bin::AddF32x16 | Bin::MulF32x16,
            ..
        } | LegalizedScalarInstructionKind::PackedFloatTernary {
            operation: Tern::FmaF32x16,
            ..
        }
    );
    let vector_bytes = if wide { 64u32 } else { 32 };
    let geometry = source.geometry();
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (result, raw_inputs, input_count): (
        &terminal_psi::StructuralOperationResult,
        [Option<(&terminal_psi::StructuralArgument, u32, PackedFloatRole)>; 3],
        usize,
    ) = match &row.kind {
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            operation,
            source: arg,
        } => {
            terminal_semantics::packed_float_unary_operand_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            let in_bytes = match operation {
                Un::SplatF32x8 => 4,
                Un::HsumF32x8
                | Un::ConvertF32x8ToI32x8Saturating
                | Un::ConvertI32x8ToF32x8
                | Un::LowHalfF32x8
                | Un::HighHalfF32x8
                | Un::NegF32x8 => 32,
                Un::SqrtF32x4
                | Un::NegF32x4
                | Un::AbsF32x4
                | Un::ShuffleF32x4 { .. }
                | Un::SqrtF64x2
                | Un::AbsF64x2
                | Un::NegF64x2
                | Un::ConvertI32x4ToF32x4
                | Un::ConvertF16x4ToF32x4
                | Un::ConvertF32x4ToF16x4
                | Un::ConvertF16x8ToF32x8
                | Un::ConvertF32x8ToF16x8
                | Un::ConvertF32x4ToI32x4Saturating
                | Un::HsumF32x4
                | Un::HminF32x4
                | Un::HmaxF32x4
                | Un::HsumF64x2
                | Un::HminF64x2
                | Un::HmaxF64x2
                | Un::LoadLeF32x4
                | Un::StoreLeF32x4
                | Un::LoadLeF64x2
                | Un::StoreLeF64x2 => unreachable!("handled by emit"),
            };
            (
                result,
                [
                    Some((arg, in_bytes, PackedFloatRole::FirstInput)),
                    None,
                    None,
                ],
                1,
            )
        }
        LegalizedScalarInstructionKind::PackedFloatBinary {
            result,
            operation,
            left,
            right,
        } => {
            terminal_semantics::packed_float_binary_operand_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            let in_bytes = if matches!(operation, Bin::ConcatPairF32x4ToF32x8) {
                16
            } else {
                vector_bytes
            };
            (
                result,
                [
                    Some((left, in_bytes, PackedFloatRole::FirstInput)),
                    Some((right, in_bytes, PackedFloatRole::SecondInput)),
                    None,
                ],
                2,
            )
        }
        LegalizedScalarInstructionKind::PackedFloatTernary {
            result,
            operation,
            a,
            b,
            c,
        } => {
            terminal_semantics::packed_float_ternary_operand_type(
                geometry.iter(),
                result.structural_type,
                *operation,
                PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            (
                result,
                [
                    Some((a, vector_bytes, PackedFloatRole::FirstInput)),
                    Some((b, vector_bytes, PackedFloatRole::SecondInput)),
                    Some((c, vector_bytes, PackedFloatRole::ThirdInput)),
                ],
                3,
            )
        }
        _ => unreachable!(),
    };

    let result_shape = geometry
        .shape(result.structural_type)
        .map_err(|_| invalid())?;
    let mut input_ptrs = [(VirtualRegisterId(0), result.place, 0u32, 0u32); 3];
    for (idx, (argument, expected_bytes, role)) in raw_inputs[..input_count]
        .iter()
        .flatten()
        .copied()
        .enumerate()
    {
        if argument.access != StructuralAccess::SharedBorrow || argument.place == result.place {
            return Err(invalid());
        }
        let root = reference_input::root_type(source, argument.place).ok_or_else(invalid)?;
        let (_, selected) =
            terminal_semantics::canonical_static_projection(geometry.iter(), root, &argument.path)
                .ok_or_else(invalid)?;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let valid_type = match &row.kind {
            LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
                terminal_semantics::packed_float_unary_operand_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_some()
            }
            LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
                terminal_semantics::packed_float_binary_operand_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_some()
            }
            LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => {
                terminal_semantics::packed_float_ternary_operand_type(
                    geometry.iter(),
                    selected.id,
                    *operation,
                    role,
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
        let pointer = projected.pointer.ok_or_else(invalid)?;
        let address = if projected.byte_offset == 0 {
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
        };
        input_ptrs[idx] = (
            address,
            argument.place,
            projected.byte_offset,
            expected_bytes,
        );
    }

    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        result_shape.byte_size,
        result_shape.alignment,
    );
    let destination = local_storage::address(builder, row, slot, 0, result_shape.byte_size, false)?;
    if wide
        && builder
            .x86_deployment_features
            .contains(target::X86TargetFeature::Avx512f)
    {
        use selected_instructions::MachineSemanticKind as Semantic;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let (kind, semantic) = match row.kind {
            LegalizedScalarInstructionKind::PackedFloatBinary {
                operation: Bin::AddF32x16,
                ..
            } => (
                SelectedInstructionKind::PackedAddF32x16,
                Semantic::PackedAddF32x16,
            ),
            LegalizedScalarInstructionKind::PackedFloatBinary {
                operation: Bin::MulF32x16,
                ..
            } => (
                SelectedInstructionKind::PackedMulF32x16,
                Semantic::PackedMulF32x16,
            ),
            LegalizedScalarInstructionKind::PackedFloatTernary {
                operation: Tern::FmaF32x16,
                ..
            } => (
                SelectedInstructionKind::PackedFmaF32x16,
                Semantic::PackedFmaF32x16,
            ),
            _ => return Err(invalid()),
        };
        return emit_zmm_operation(
            builder,
            row,
            &input_ptrs[..input_count],
            result.place,
            destination,
            kind,
            semantic,
        );
    }
    let vec_ty = vec_u128_scalar_type();
    let vec256_ty = vec_u256_scalar_type();

    // x86-64 path: lower directly to 256-bit VECTOR256 AVX2/FMA register instructions.
    let (Some(load256), Some(store256)) = (
        builder.constraints.keys.packed_load_256,
        builder.constraints.keys.packed_store_256,
    ) else {
        return emit_f32_chunks_128(builder, row, result, &input_ptrs, destination, vector_bytes);
    };
    for byte_offset in (0..vector_bytes).step_by(32) {
        let emit_load256 = |builder: &mut Builder<'_>,
                            idx: usize|
         -> Result<VirtualRegisterId, SelectedInstructionError> {
            let (ptr, place, base_off, bytes) = input_ptrs[idx];
            let v = push_typed_scratch(builder, load256, 1, vec256_ty)?;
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
                &[ptr, v],
                provenance(row),
            )?;
            Ok(v)
        };
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        match &row.kind {
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::SplatF32x8,
                ..
            } => {
                let load32 = builder
                    .constraints
                    .keys
                    .packed_load_32_zero_extend
                    .ok_or_else(invalid)?;
                let splat_key = builder
                    .constraints
                    .keys
                    .packed_splat_f32x8_reg
                    .ok_or_else(invalid)?;
                let (ptr, place, base_off, bytes) = input_ptrs[0];
                let v_xmm = push_typed_scratch(builder, load32, 1, vec_ty)?;
                memory(
                    builder,
                    row,
                    place,
                    base_off,
                    bytes,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 },
                    load32,
                    &[ptr, v_xmm],
                    provenance(row),
                )?;
                let v_ymm = push_typed_scratch(builder, splat_key, 1, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedSplatF32x8Reg,
                    splat_key,
                    &[v_xmm, v_ymm],
                    provenance(row),
                )?;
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
                    &[destination, v_ymm],
                    provenance(row),
                )?;
            }
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::HsumF32x8,
                ..
            } => {
                let hsum_key = builder
                    .constraints
                    .keys
                    .packed_hsum_f32x8_to_f32_reg
                    .ok_or_else(invalid)?;
                let store32 = builder
                    .constraints
                    .keys
                    .packed_store_32
                    .ok_or_else(invalid)?;
                let v_ymm = emit_load256(builder, 0)?;
                let v_dst = push_typed_scratch(builder, hsum_key, 1, vec_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedHsumF32x8ToF32Reg,
                    hsum_key,
                    &[v_ymm, v_dst],
                    provenance(row),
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
                    SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
                    store32,
                    &[destination, v_dst],
                    provenance(row),
                )?;
            }
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: op @ (Un::LowHalfF32x8 | Un::HighHalfF32x8),
                ..
            } => {
                let store128 = builder
                    .constraints
                    .keys
                    .packed_store_128
                    .ok_or_else(invalid)?;
                let (reg_kind, sem) = if matches!(op, Un::LowHalfF32x8) {
                    (
                        SelectedInstructionKind::PackedExtractLow128Of256Reg,
                        selected_instructions::MachineSemanticKind::PackedExtractLow128Of256Reg,
                    )
                } else {
                    (
                        SelectedInstructionKind::PackedExtractHigh128Of256Reg,
                        selected_instructions::MachineSemanticKind::PackedExtractHigh128Of256Reg,
                    )
                };
                let reg_key = builder
                    .constraints
                    .keys
                    .for_semantic(sem)
                    .ok_or_else(invalid)?;
                let vsrc = emit_load256(builder, 0)?;
                let half = push_typed_scratch(builder, reg_key, 1, vec_ty)?;
                builder.emit(reg_kind, reg_key, &[vsrc, half], provenance(row))?;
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
            }
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::NegF32x8,
                ..
            } => {
                let mat_key = builder.constraints.keys.materialize_i64;
                let bcast_key = builder
                    .constraints
                    .keys
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedBroadcastGpr256)
                    .ok_or_else(invalid)?;
                let xor_key = builder
                    .constraints
                    .keys
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedXorU8x32Reg)
                    .ok_or_else(invalid)?;
                let vsrc = emit_load256(builder, 0)?;
                let sign_gpr = push_typed_scratch(builder, mat_key, 0, gpr_u64_scalar_type())?;
                builder.emit(
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(0x8000_0000),
                    },
                    mat_key,
                    &[sign_gpr],
                    provenance(row),
                )?;
                let sign_vec = push_typed_scratch(builder, bcast_key, 1, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedBroadcastGpr256 { lane_bytes: 4 },
                    bcast_key,
                    &[sign_gpr, sign_vec],
                    provenance(row),
                )?;
                let vout = push_typed_scratch(builder, xor_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedXorU8x32Reg,
                    xor_key,
                    &[vsrc, sign_vec, vout],
                    provenance(row),
                )?;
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
            }
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: op @ (Un::ConvertF32x8ToI32x8Saturating | Un::ConvertI32x8ToF32x8),
                ..
            } => {
                let (reg_kind, sem) = match op {
                Un::ConvertF32x8ToI32x8Saturating => (
                    SelectedInstructionKind::PackedConvertF32x8ToI32x8SaturatingReg,
                    selected_instructions::MachineSemanticKind::PackedConvertF32x8ToI32x8SaturatingReg,
                ),
                Un::ConvertI32x8ToF32x8 => (
                    SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg,
                    selected_instructions::MachineSemanticKind::PackedConvertI32x8ToF32x8Reg,
                ),
                Un::SplatF32x8 | Un::HsumF32x8 | Un::SqrtF32x4 | Un::SqrtF64x2 | Un::ConvertI32x4ToF32x4 | Un::ConvertF16x4ToF32x4 | Un::ConvertF16x8ToF32x8 | Un::ConvertF32x4ToF16x4 | Un::ConvertF32x8ToF16x8 | Un::ConvertF32x4ToI32x4Saturating | Un::NegF32x4 | Un::ShuffleF32x4 { .. } | Un::AbsF32x4 | Un::AbsF64x2 | Un::NegF64x2 | Un::HsumF32x4 | Un::HminF32x4 | Un::HmaxF32x4 | Un::HsumF64x2 | Un::HminF64x2 | Un::HmaxF64x2 | Un::LoadLeF32x4 | Un::StoreLeF32x4 | Un::LoadLeF64x2 | Un::StoreLeF64x2 | Un::LowHalfF32x8 | Un::HighHalfF32x8 | Un::NegF32x8 => unreachable!(),
            };
                let reg_key = builder
                    .constraints
                    .keys
                    .for_semantic(sem)
                    .ok_or_else(invalid)?;
                let vsrc = emit_load256(builder, 0)?;
                let vout = push_typed_scratch(builder, reg_key, 1, vec256_ty)?;
                builder.emit(reg_kind, reg_key, &[vsrc, vout], provenance(row))?;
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
            }
            LegalizedScalarInstructionKind::PackedFloatBinary {
                operation: Bin::ConcatPairF32x4ToF32x8,
                ..
            } => {
                let load128 = builder
                    .constraints
                    .keys
                    .packed_load_128
                    .ok_or_else(invalid)?;
                let insert_key = builder
                    .constraints
                    .keys
                    .for_semantic(
                        selected_instructions::MachineSemanticKind::PackedInsertHigh128Of256Reg,
                    )
                    .ok_or_else(invalid)?;
                let mut halves = [VirtualRegisterId(0); 2];
                for (slot_index, half) in halves.iter_mut().enumerate() {
                    let (ptr, place, base_off, bytes) = input_ptrs[slot_index];
                    let v = push_typed_scratch(builder, load128, 1, vec_ty)?;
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
                        &[ptr, v],
                        provenance(row),
                    )?;
                    *half = v;
                }
                let vout = push_typed_scratch(builder, insert_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedInsertHigh128Of256Reg,
                    insert_key,
                    &[halves[0], halves[1], vout],
                    provenance(row),
                )?;
                memory(
                    builder,
                    row,
                    result.place,
                    0,
                    32,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256,
                    &[destination, vout],
                    provenance(row),
                )?;
            }
            LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
                let (reg_kind, reg_key) = match operation {
                    Bin::AddF32x8 | Bin::AddF32x16 => (
                        SelectedInstructionKind::PackedAddF32x8Reg,
                        builder
                            .constraints
                            .keys
                            .packed_add_f32x8_reg
                            .ok_or_else(invalid)?,
                    ),
                    Bin::SubF32x8 => (
                        SelectedInstructionKind::PackedSubF32x8Reg,
                        builder
                            .constraints
                            .keys
                            .packed_sub_f32x8_reg
                            .ok_or_else(invalid)?,
                    ),
                    Bin::MulF32x8 | Bin::MulF32x16 => (
                        SelectedInstructionKind::PackedMulF32x8Reg,
                        builder
                            .constraints
                            .keys
                            .packed_mul_f32x8_reg
                            .ok_or_else(invalid)?,
                    ),
                    Bin::MinF32x8 => (
                        SelectedInstructionKind::PackedMinF32x8Reg,
                        builder
                            .constraints
                            .keys
                            .for_semantic(
                                selected_instructions::MachineSemanticKind::PackedMinF32x8Reg,
                            )
                            .ok_or_else(invalid)?,
                    ),
                    Bin::MaxF32x8 => (
                        SelectedInstructionKind::PackedMaxF32x8Reg,
                        builder
                            .constraints
                            .keys
                            .for_semantic(
                                selected_instructions::MachineSemanticKind::PackedMaxF32x8Reg,
                            )
                            .ok_or_else(invalid)?,
                    ),
                    Bin::CmpEqF32x8 | Bin::CmpLtF32x8 | Bin::CmpLeF32x8 => {
                        let predicate = match operation {
                            Bin::CmpEqF32x8 => 0u8,
                            Bin::CmpLtF32x8 => 1u8,
                            _ => 2u8,
                        };
                        (
                            SelectedInstructionKind::PackedCmpF32x8Reg { predicate },
                            builder
                                .constraints
                                .keys
                                .for_semantic(
                                    selected_instructions::MachineSemanticKind::PackedCmpF32x8Reg,
                                )
                                .ok_or_else(invalid)?,
                        )
                    }
                    Bin::ConcatPairF32x4ToF32x8
                    | Bin::AddF32x4
                    | Bin::SubF32x4
                    | Bin::MulF32x4
                    | Bin::DivF32x4
                    | Bin::AddF64x2
                    | Bin::SubF64x2
                    | Bin::MulF64x2
                    | Bin::DivF64x2
                    | Bin::CmpEqF32x4
                    | Bin::CmpLtF32x4
                    | Bin::CmpLeF32x4
                    | Bin::CmpEqF64x2
                    | Bin::CmpLtF64x2
                    | Bin::CmpLeF64x2
                    | Bin::MinF32x4
                    | Bin::MaxF32x4
                    | Bin::MinF64x2
                    | Bin::MaxF64x2 => unreachable!(),
                };
                let vl = emit_load256(builder, 0)?;
                let vr = emit_load256(builder, 1)?;
                let vout = push_typed_scratch(builder, reg_key, 2, vec256_ty)?;
                builder.emit(reg_kind, reg_key, &[vl, vr, vout], provenance(row))?;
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
            }
            LegalizedScalarInstructionKind::PackedFloatTernary {
                operation: Tern::BitSelectF32x8,
                ..
            } => {
                let and_key = builder
                    .constraints
                    .keys
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedAndU8x32Reg)
                    .ok_or_else(invalid)?;
                let andn_key = builder
                    .constraints
                    .keys
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedAndNotU8x32Reg)
                    .ok_or_else(invalid)?;
                let or_key = builder
                    .constraints
                    .keys
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedOrU8x32Reg)
                    .ok_or_else(invalid)?;
                let vmask = emit_load256(builder, 0)?;
                let vtrue = emit_load256(builder, 1)?;
                let vfalse = emit_load256(builder, 2)?;
                let t_part = push_typed_scratch(builder, and_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedAndU8x32Reg,
                    and_key,
                    &[vmask, vtrue, t_part],
                    provenance(row),
                )?;
                let f_part = push_typed_scratch(builder, andn_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedAndNotU8x32Reg,
                    andn_key,
                    &[vmask, vfalse, f_part],
                    provenance(row),
                )?;
                let vout = push_typed_scratch(builder, or_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedOrU8x32Reg,
                    or_key,
                    &[t_part, f_part, vout],
                    provenance(row),
                )?;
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
            }
            LegalizedScalarInstructionKind::PackedFloatTernary {
                operation: Tern::FmaF32x8 | Tern::FmaF32x16,
                ..
            } => {
                let fma_key = builder
                    .constraints
                    .keys
                    .packed_fma_f32x8_reg
                    .ok_or_else(invalid)?;
                let vacc = emit_load256(builder, 0)?;
                let va = emit_load256(builder, 1)?;
                let vb = emit_load256(builder, 2)?;
                let vout = push_typed_scratch(builder, fma_key, 3, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedFmaF32x8Reg,
                    fma_key,
                    &[vacc, va, vb, vout],
                    provenance(row),
                )?;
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
            }
            _ => unreachable!(),
        }
    }
    builder.transport.pointers.push((result.place, destination));
    Ok(())
}

fn emit_f32_chunks_128(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    result: &terminal_psi::StructuralOperationResult,
    input_ptrs: &[(VirtualRegisterId, semantic_vocabulary::PlaceId, u32, u32); 3],
    destination: VirtualRegisterId,
    vector_bytes: u32,
) -> Result<(), SelectedInstructionError> {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as Bin, PackedFloatTernaryOperation as Tern,
        PackedFloatUnaryOperation as Un,
    };
    let vec_ty = vec_u128_scalar_type();
    let load128 = builder
        .constraints
        .keys
        .packed_load_128
        .ok_or_else(invalid)?;
    let store128 = builder
        .constraints
        .keys
        .packed_store_128
        .ok_or_else(invalid)?;
    let load32_gpr = builder.constraints.keys.load32.ok_or_else(invalid)?;
    let gpr_ty = gpr_u64_scalar_type();
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match &row.kind {
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: Un::SplatF32x8,
            ..
        } => {
            let (ptr, place, base_off, _) = input_ptrs[0];
            let val = push_typed_scratch(builder, load32_gpr, 1, gpr_ty)?;
            memory(
                builder,
                row,
                place,
                base_off,
                4,
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            builder.emit(
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                load32_gpr,
                &[ptr, val],
                provenance(row),
            )?;
            for lane in 0u32..8 {
                let off = lane * 4;
                memory(
                    builder,
                    row,
                    result.place,
                    off,
                    4,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit_store(off, 4, destination, val, provenance(row))?;
            }
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: Un::HsumF32x8,
            ..
        } => {
            let (ptr, place, base_off, _) = input_ptrs[0];
            let mut lanes = [VirtualRegisterId(0); 8];
            for lane in 0u32..8 {
                let off = lane * 4;
                let v = push_typed_scratch(builder, load32_gpr, 1, gpr_ty)?;
                memory(
                    builder,
                    row,
                    place,
                    base_off + off,
                    4,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::Load32 { byte_offset: off },
                    load32_gpr,
                    &[ptr, v],
                    provenance(row),
                )?;
                lanes[lane as usize] = v;
            }
            let form = selected_instructions::IeeeFloatArithmeticForm {
                operation: selected_instructions::IeeeFloatArithmeticOperation::Add,
                format: semantic_vocabulary::IeeeFloatFormat::Binary32,
            };
            let add_key = builder
                .constraints
                .keys
                .for_semantic(
                    selected_instructions::MachineSemanticKind::NearestIeeeFloatArithmetic(form),
                )
                .ok_or_else(invalid)?;
            let mut emit_fadd =
                |l: VirtualRegisterId,
                 r: VirtualRegisterId|
                 -> Result<VirtualRegisterId, SelectedInstructionError> {
                    let dst = push_typed_scratch(builder, add_key, 2, gpr_ty)?;
                    builder.emit(
                        SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                        add_key,
                        &[l, r, dst],
                        provenance(row),
                    )?;
                    Ok(dst)
                };
            // Without 256-bit vector registers, we lower the horizontal sum as scalar
            // binary32 loads and a fixed pairwise tree ((l0+l4)+(l1+l5))+((l2+l6)+(l3+l7))
            // so the reduction order matches the AVX2 vextractf128 + vhaddps sequence.
            let s0 = emit_fadd(lanes[0], lanes[4])?;
            let s1 = emit_fadd(lanes[1], lanes[5])?;
            let s2 = emit_fadd(lanes[2], lanes[6])?;
            let s3 = emit_fadd(lanes[3], lanes[7])?;
            let p0 = emit_fadd(s0, s1)?;
            let p1 = emit_fadd(s2, s3)?;
            let total = emit_fadd(p0, p1)?;
            memory(
                builder,
                row,
                result.place,
                0,
                4,
                SelectedMemoryAccessRole::WritePlace,
            )?;
            builder.emit_store(0, 4, destination, total, provenance(row))?;
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: op @ (Un::LowHalfF32x8 | Un::HighHalfF32x8),
            ..
        } => {
            let (s_ptr, s_place, s_off, _) = input_ptrs[0];
            let src_half = if matches!(op, Un::LowHalfF32x8) {
                0u32
            } else {
                16u32
            };
            let vs = push_typed_scratch(builder, load128, 1, vec_ty)?;
            memory(
                builder,
                row,
                s_place,
                s_off + src_half,
                16,
                SelectedMemoryAccessRole::ReadPlace,
            )?;
            builder.emit(
                SelectedInstructionKind::PackedLoad128 {
                    byte_offset: src_half,
                },
                load128,
                &[s_ptr, vs],
                provenance(row),
            )?;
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
                &[destination, vs],
                provenance(row),
            )?;
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation:
                op @ (Un::ConvertF32x8ToI32x8Saturating | Un::ConvertI32x8ToF32x8 | Un::NegF32x8),
            ..
        } => {
            let (reg_kind, reg_key) = match op {
                Un::ConvertF32x8ToI32x8Saturating => (
                    SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg,
                    builder
                        .constraints
                        .keys
                        .packed_convert_f32x4_to_i32x4_saturating_reg
                        .ok_or_else(invalid)?,
                ),
                Un::ConvertI32x8ToF32x8 => (
                    SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_convert_i32x4_to_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Un::NegF32x8 => (
                    SelectedInstructionKind::PackedNegF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_neg_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Un::SplatF32x8
                | Un::HsumF32x8
                | Un::LowHalfF32x8
                | Un::HighHalfF32x8
                | Un::SqrtF32x4
                | Un::SqrtF64x2
                | Un::ConvertI32x4ToF32x4
                | Un::ConvertF16x4ToF32x4
                | Un::ConvertF16x8ToF32x8
                | Un::ConvertF32x4ToF16x4
                | Un::ConvertF32x8ToF16x8
                | Un::ConvertF32x4ToI32x4Saturating
                | Un::NegF32x4
                | Un::ShuffleF32x4 { .. }
                | Un::AbsF32x4
                | Un::AbsF64x2
                | Un::NegF64x2
                | Un::HsumF32x4
                | Un::HminF32x4
                | Un::HmaxF32x4
                | Un::HsumF64x2
                | Un::HminF64x2
                | Un::HmaxF64x2
                | Un::LoadLeF32x4
                | Un::StoreLeF32x4
                | Un::LoadLeF64x2
                | Un::StoreLeF64x2 => unreachable!(),
            };
            let (s_ptr, s_place, s_off, _) = input_ptrs[0];
            for half in (0..vector_bytes).step_by(16) {
                let vs = push_typed_scratch(builder, load128, 1, vec_ty)?;
                memory(
                    builder,
                    row,
                    s_place,
                    s_off + half,
                    16,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad128 { byte_offset: half },
                    load128,
                    &[s_ptr, vs],
                    provenance(row),
                )?;
                let vout = push_typed_scratch(builder, reg_key, 1, vec_ty)?;
                builder.emit(reg_kind, reg_key, &[vs, vout], provenance(row))?;
                memory(
                    builder,
                    row,
                    result.place,
                    half,
                    16,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedStore128 { byte_offset: half },
                    store128,
                    &[destination, vout],
                    provenance(row),
                )?;
            }
        }
        LegalizedScalarInstructionKind::PackedFloatBinary {
            operation: Bin::ConcatPairF32x4ToF32x8,
            ..
        } => {
            for (slot_index, dst_half) in [0u32, 16u32].into_iter().enumerate() {
                let (ptr, place, off, _) = input_ptrs[slot_index];
                let vh = push_typed_scratch(builder, load128, 1, vec_ty)?;
                memory(
                    builder,
                    row,
                    place,
                    off,
                    16,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128,
                    &[ptr, vh],
                    provenance(row),
                )?;
                memory(
                    builder,
                    row,
                    result.place,
                    dst_half,
                    16,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedStore128 {
                        byte_offset: dst_half,
                    },
                    store128,
                    &[destination, vh],
                    provenance(row),
                )?;
            }
        }
        LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
            let (reg_kind, reg_key) = match operation {
                Bin::AddF32x8 | Bin::AddF32x16 => (
                    SelectedInstructionKind::PackedAddF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_add_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::SubF32x8 => (
                    SelectedInstructionKind::PackedSubF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_sub_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::MulF32x8 | Bin::MulF32x16 => (
                    SelectedInstructionKind::PackedMulF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_mul_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::MinF32x8 => (
                    SelectedInstructionKind::PackedMinF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_min_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::MaxF32x8 => (
                    SelectedInstructionKind::PackedMaxF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_max_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::CmpEqF32x8 => (
                    SelectedInstructionKind::PackedCmpEqF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_cmpeq_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::CmpLtF32x8 => (
                    SelectedInstructionKind::PackedCmpLtF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_cmplt_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::CmpLeF32x8 => (
                    SelectedInstructionKind::PackedCmpLeF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_cmple_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::ConcatPairF32x4ToF32x8
                | Bin::AddF32x4
                | Bin::SubF32x4
                | Bin::MulF32x4
                | Bin::DivF32x4
                | Bin::AddF64x2
                | Bin::SubF64x2
                | Bin::MulF64x2
                | Bin::DivF64x2
                | Bin::CmpEqF32x4
                | Bin::CmpLtF32x4
                | Bin::CmpLeF32x4
                | Bin::CmpEqF64x2
                | Bin::CmpLtF64x2
                | Bin::CmpLeF64x2
                | Bin::MinF32x4
                | Bin::MaxF32x4
                | Bin::MinF64x2
                | Bin::MaxF64x2 => unreachable!(),
            };
            let (l_ptr, l_place, l_off, _) = input_ptrs[0];
            let (r_ptr, r_place, r_off, _) = input_ptrs[1];
            for half in (0..vector_bytes).step_by(16) {
                let vl = push_typed_scratch(builder, load128, 1, vec_ty)?;
                memory(
                    builder,
                    row,
                    l_place,
                    l_off + half,
                    16,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad128 { byte_offset: half },
                    load128,
                    &[l_ptr, vl],
                    provenance(row),
                )?;
                let vr = push_typed_scratch(builder, load128, 1, vec_ty)?;
                memory(
                    builder,
                    row,
                    r_place,
                    r_off + half,
                    16,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad128 { byte_offset: half },
                    load128,
                    &[r_ptr, vr],
                    provenance(row),
                )?;
                let vout = push_typed_scratch(builder, reg_key, 2, vec_ty)?;
                builder.emit(reg_kind, reg_key, &[vl, vr, vout], provenance(row))?;
                memory(
                    builder,
                    row,
                    result.place,
                    half,
                    16,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedStore128 { byte_offset: half },
                    store128,
                    &[destination, vout],
                    provenance(row),
                )?;
            }
        }
        LegalizedScalarInstructionKind::PackedFloatTernary {
            operation: op @ (Tern::FmaF32x8 | Tern::FmaF32x16 | Tern::BitSelectF32x8),
            ..
        } => {
            let is_select = matches!(op, Tern::BitSelectF32x8);
            let (tern_kind, tern_key) = if is_select {
                (
                    SelectedInstructionKind::PackedBitSelectF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_bit_select_f32x4_reg
                        .ok_or_else(invalid)?,
                )
            } else {
                (
                    SelectedInstructionKind::PackedFmaF32x4Reg,
                    builder
                        .constraints
                        .keys
                        .packed_fma_f32x4_reg
                        .ok_or_else(invalid)?,
                )
            };
            let (acc_ptr, acc_place, acc_off, _) = input_ptrs[0];
            let (a_ptr, a_place, a_off, _) = input_ptrs[1];
            let (b_ptr, b_place, b_off, _) = input_ptrs[2];
            for half in (0..vector_bytes).step_by(16) {
                let vacc = push_typed_scratch(builder, load128, 1, vec_ty)?;
                memory(
                    builder,
                    row,
                    acc_place,
                    acc_off + half,
                    16,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad128 { byte_offset: half },
                    load128,
                    &[acc_ptr, vacc],
                    provenance(row),
                )?;
                let va = push_typed_scratch(builder, load128, 1, vec_ty)?;
                memory(
                    builder,
                    row,
                    a_place,
                    a_off + half,
                    16,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad128 { byte_offset: half },
                    load128,
                    &[a_ptr, va],
                    provenance(row),
                )?;
                let vb = push_typed_scratch(builder, load128, 1, vec_ty)?;
                memory(
                    builder,
                    row,
                    b_place,
                    b_off + half,
                    16,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedLoad128 { byte_offset: half },
                    load128,
                    &[b_ptr, vb],
                    provenance(row),
                )?;
                let vout = push_typed_scratch(builder, tern_key, 3, vec_ty)?;
                let ops = if is_select {
                    [vacc, va, vb, vout]
                } else {
                    [va, vb, vacc, vout]
                };
                builder.emit(tern_kind, tern_key, &ops, provenance(row))?;
                memory(
                    builder,
                    row,
                    result.place,
                    half,
                    16,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedStore128 { byte_offset: half },
                    store128,
                    &[destination, vout],
                    provenance(row),
                )?;
            }
        }
        _ => unreachable!(),
    }
    builder.transport.pointers.push((result.place, destination));
    Ok(())
}

pub(super) fn emit_zmm_operation(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    inputs: &[(VirtualRegisterId, semantic_vocabulary::PlaceId, u32, u32)],
    result: semantic_vocabulary::PlaceId,
    destination: VirtualRegisterId,
    kind: SelectedInstructionKind,
    semantic: selected_instructions::MachineSemanticKind,
) -> Result<(), SelectedInstructionError> {
    let key = builder
        .constraints
        .keys
        .for_semantic(semantic)
        .ok_or_else(invalid)?;
    let load_key = builder
        .constraints
        .keys
        .packed_load_512
        .ok_or_else(invalid)?;
    let store_key = builder
        .constraints
        .keys
        .packed_store_512
        .ok_or_else(invalid)?;
    let vector_type = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 512)
            .expect("u512 integer type"),
    );
    let mut operands = [VirtualRegisterId(0); 4];
    let mut operand_count = 0usize;
    for &(pointer, place, byte_offset, byte_count) in inputs {
        memory(
            builder,
            row,
            place,
            byte_offset,
            byte_count,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        let input = push_typed_scratch(builder, load_key, 1, vector_type)?;
        builder.emit(
            SelectedInstructionKind::PackedLoad512 { byte_offset: 0 },
            load_key,
            &[pointer, input],
            provenance(row),
        )?;
        operands[operand_count] = input;
        operand_count += 1;
    }
    // Both destructive forms tie the result to the last input.
    if kind == SelectedInstructionKind::PackedFmaF32x16 {
        operands[..operand_count].rotate_left(1);
    }
    // A cached load can have later users. Give a destructive instruction a
    // single-use accumulator that the allocator can coalesce with its source.
    if operand_count == 3 {
        let copy_key = builder
            .constraints
            .keys
            .packed_copy_512_reg
            .ok_or_else(invalid)?;
        let accumulator = push_typed_scratch(builder, copy_key, 1, vector_type)?;
        builder.emit(
            SelectedInstructionKind::PackedCopy512Reg,
            copy_key,
            &[operands[2], accumulator],
            provenance(row),
        )?;
        operands[2] = accumulator;
    }
    let output = push_typed_scratch(builder, key, operand_count, vector_type)?;
    operands[operand_count] = output;
    operand_count += 1;
    builder.emit(kind, key, &operands[..operand_count], provenance(row))?;
    memory(
        builder,
        row,
        result,
        0,
        64,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit(
        SelectedInstructionKind::PackedStore512 { byte_offset: 0 },
        store_key,
        &[destination, output],
        provenance(row),
    )?;
    builder.transport.pointers.push((result, destination));
    Ok(())
}
