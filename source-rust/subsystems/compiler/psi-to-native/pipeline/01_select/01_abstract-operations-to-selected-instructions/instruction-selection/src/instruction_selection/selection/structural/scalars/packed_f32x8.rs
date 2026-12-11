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
                | semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x8ToF32x8,
            ..
        } | LegalizedScalarInstructionKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::AddF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::SubF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MulF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MinF32x8
                | semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x8,
            ..
        } | LegalizedScalarInstructionKind::PackedFloatTernary {
            operation: semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x8,
            ..
        }
    )
}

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

    let geometry = source.geometry();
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
                Un::HsumF32x8 | Un::ConvertF32x8ToI32x8Saturating | Un::ConvertI32x8ToF32x8 => 32,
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
            (
                result,
                [
                    Some((left, 32, PackedFloatRole::FirstInput)),
                    Some((right, 32, PackedFloatRole::SecondInput)),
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
                    Some((a, 32, PackedFloatRole::FirstInput)),
                    Some((b, 32, PackedFloatRole::SecondInput)),
                    Some((c, 32, PackedFloatRole::ThirdInput)),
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
        let root = reference_input::root_type(source, argument.place).ok_or_else(invalid)?;
        let (_, selected) =
            terminal_semantics::canonical_static_projection(geometry.iter(), root, &argument.path)
                .ok_or_else(invalid)?;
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
        if !valid_type
            || argument.access != StructuralAccess::SharedBorrow
            || argument.place == result.place
            || shape.byte_size != expected_bytes
        {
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
    let keys = builder.constraints.keys.clone();
    let vec_ty = vec_u128_scalar_type();
    let vec256_ty = vec_u256_scalar_type();

    // x86-64 path: lower directly to 256-bit VECTOR256 AVX2/FMA register instructions.
    if let (Some(load256), Some(store256)) = (keys.packed_load_256, keys.packed_store_256) {
        let mut emit_load256 = |idx: usize| -> Result<VirtualRegisterId, SelectedInstructionError> {
            let (ptr, place, base_off, bytes) = input_ptrs[idx];
            let v = push_typed_scratch(builder, load256, 1, vec256_ty)?;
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
                &[ptr, v],
                provenance(row),
            )?;
            Ok(v)
        };
        match &row.kind {
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::SplatF32x8,
                ..
            } => {
                let load32 = keys.packed_load_32_zero_extend.ok_or_else(invalid)?;
                let splat_key = keys.packed_splat_f32x8_reg.ok_or_else(invalid)?;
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
                    0,
                    32,
                    SelectedMemoryAccessRole::WritePlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256,
                    &[destination, v_ymm],
                    provenance(row),
                )?;
            }
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::HsumF32x8,
                ..
            } => {
                let hsum_key = keys.packed_hsum_f32x8_to_f32_reg.ok_or_else(invalid)?;
                let store32 = keys.packed_store_32.ok_or_else(invalid)?;
                let v_ymm = emit_load256(0)?;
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
                    _ => unreachable!(),
                };
                let reg_key = keys.for_semantic(sem).ok_or_else(invalid)?;
                let vsrc = emit_load256(0)?;
                let vout = push_typed_scratch(builder, reg_key, 1, vec256_ty)?;
                builder.emit(reg_kind, reg_key, &[vsrc, vout], provenance(row))?;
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
                    Bin::AddF32x8 => (
                        SelectedInstructionKind::PackedAddF32x8Reg,
                        keys.packed_add_f32x8_reg.ok_or_else(invalid)?,
                    ),
                    Bin::SubF32x8 => (
                        SelectedInstructionKind::PackedSubF32x8Reg,
                        keys.packed_sub_f32x8_reg.ok_or_else(invalid)?,
                    ),
                    Bin::MulF32x8 => (
                        SelectedInstructionKind::PackedMulF32x8Reg,
                        keys.packed_mul_f32x8_reg.ok_or_else(invalid)?,
                    ),
                    Bin::MinF32x8 => (
                        SelectedInstructionKind::PackedMinF32x8Reg,
                        keys.for_semantic(
                            selected_instructions::MachineSemanticKind::PackedMinF32x8Reg,
                        )
                        .ok_or_else(invalid)?,
                    ),
                    Bin::MaxF32x8 => (
                        SelectedInstructionKind::PackedMaxF32x8Reg,
                        keys.for_semantic(
                            selected_instructions::MachineSemanticKind::PackedMaxF32x8Reg,
                        )
                        .ok_or_else(invalid)?,
                    ),
                    _ => unreachable!(),
                };
                let vl = emit_load256(0)?;
                let vr = emit_load256(1)?;
                let vout = push_typed_scratch(builder, reg_key, 2, vec256_ty)?;
                builder.emit(reg_kind, reg_key, &[vl, vr, vout], provenance(row))?;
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
            LegalizedScalarInstructionKind::PackedFloatTernary {
                operation: Tern::FmaF32x8,
                ..
            } => {
                let fma_key = keys.packed_fma_f32x8_reg.ok_or_else(invalid)?;
                let vacc = emit_load256(0)?;
                let va = emit_load256(1)?;
                let vb = emit_load256(2)?;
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
            _ => unreachable!(),
        }
        builder.transport.pointers.push((result.place, destination));
        return Ok(());
    }

    // Fallback (AArch64 / targets without VECTOR256): lower as 2x 128-bit NEON or scalar tree.
    let load128 = keys.packed_load_128.ok_or_else(invalid)?;
    let store128 = keys.packed_store_128.ok_or_else(invalid)?;
    let load32_gpr = keys.load32.ok_or_else(invalid)?;
    let gpr_ty = gpr_u64_scalar_type();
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
            let add_key = keys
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
            operation: op @ (Un::ConvertF32x8ToI32x8Saturating | Un::ConvertI32x8ToF32x8),
            ..
        } => {
            let (reg_kind, reg_key) = match op {
                Un::ConvertF32x8ToI32x8Saturating => (
                    SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg,
                    keys.packed_convert_f32x4_to_i32x4_saturating_reg
                        .ok_or_else(invalid)?,
                ),
                Un::ConvertI32x8ToF32x8 => (
                    SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg,
                    keys.packed_convert_i32x4_to_f32x4_reg.ok_or_else(invalid)?,
                ),
                _ => unreachable!(),
            };
            let (s_ptr, s_place, s_off, _) = input_ptrs[0];
            for half in [0u32, 16u32] {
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
        LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
            let (reg_kind, reg_key) = match operation {
                Bin::AddF32x8 => (
                    SelectedInstructionKind::PackedAddF32x4Reg,
                    keys.packed_add_f32x4_reg.ok_or_else(invalid)?,
                ),
                Bin::SubF32x8 => (
                    SelectedInstructionKind::PackedSubF32x4Reg,
                    keys.packed_sub_f32x4_reg.ok_or_else(invalid)?,
                ),
                Bin::MulF32x8 => (
                    SelectedInstructionKind::PackedMulF32x4Reg,
                    keys.packed_mul_f32x4_reg.ok_or_else(invalid)?,
                ),
                Bin::MinF32x8 => (
                    SelectedInstructionKind::PackedMinF32x4Reg,
                    keys.packed_min_f32x4_reg.ok_or_else(invalid)?,
                ),
                Bin::MaxF32x8 => (
                    SelectedInstructionKind::PackedMaxF32x4Reg,
                    keys.packed_max_f32x4_reg.ok_or_else(invalid)?,
                ),
                _ => unreachable!(),
            };
            let (l_ptr, l_place, l_off, _) = input_ptrs[0];
            let (r_ptr, r_place, r_off, _) = input_ptrs[1];
            for half in [0u32, 16u32] {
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
            operation: Tern::FmaF32x8,
            ..
        } => {
            let fma_key = keys.packed_fma_f32x4_reg.ok_or_else(invalid)?;
            let (acc_ptr, acc_place, acc_off, _) = input_ptrs[0];
            let (a_ptr, a_place, a_off, _) = input_ptrs[1];
            let (b_ptr, b_place, b_off, _) = input_ptrs[2];
            for half in [0u32, 16u32] {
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
                let vout = push_typed_scratch(builder, fma_key, 3, vec_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedFmaF32x4Reg,
                    fma_key,
                    &[va, vb, vacc, vout],
                    provenance(row),
                )?;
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
