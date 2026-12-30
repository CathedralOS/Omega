// Selects 256-bit (f32x8) and 512-bit (f32x16) packed float operations, targeting AVX-512, AVX2/FMA, or a 128-bit fallback.

use super::super::*;
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::reference_input;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use terminal_psi::StructuralAccess;

pub(crate) fn is_f32x8_op(kind: &LegalizedScalarInstructionKind) -> bool {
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

// A resident projection, concatenation or bitcast can reuse every input
// register. Carry its work onto the next instruction just as for a leaf copy.
pub(super) fn finish_wide_result(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    destination: Option<VirtualRegisterId>,
    first_instruction: usize,
) {
    if let Some(destination) = destination {
        builder.transport.pointers.push((place, destination));
    } else if builder.instructions.len() == first_instruction {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().copied());
    }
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

// AVX comparisons share one constraint key. The predicate is part of the instruction.
fn binary_register_256(
    operation: semantic_vocabulary::PackedFloatBinaryOperation,
) -> Option<(
    SelectedInstructionKind,
    selected_instructions::MachineSemanticKind,
)> {
    use SelectedInstructionKind as Kind;
    use selected_instructions::MachineSemanticKind as Semantic;
    use semantic_vocabulary::PackedFloatBinaryOperation as Bin;

    Some(match operation {
        Bin::AddF32x8 | Bin::AddF32x16 => (Kind::PackedAddF32x8Reg, Semantic::PackedAddF32x8Reg),
        Bin::SubF32x8 => (Kind::PackedSubF32x8Reg, Semantic::PackedSubF32x8Reg),
        Bin::MulF32x8 | Bin::MulF32x16 => (Kind::PackedMulF32x8Reg, Semantic::PackedMulF32x8Reg),
        Bin::MinF32x8 => (Kind::PackedMinF32x8Reg, Semantic::PackedMinF32x8Reg),
        Bin::MaxF32x8 => (Kind::PackedMaxF32x8Reg, Semantic::PackedMaxF32x8Reg),
        Bin::CmpEqF32x8 => (
            Kind::PackedCmpF32x8Reg { predicate: 0 },
            Semantic::PackedCmpF32x8Reg,
        ),
        Bin::CmpLtF32x8 => (
            Kind::PackedCmpF32x8Reg { predicate: 1 },
            Semantic::PackedCmpF32x8Reg,
        ),
        Bin::CmpLeF32x8 => (
            Kind::PackedCmpF32x8Reg { predicate: 2 },
            Semantic::PackedCmpF32x8Reg,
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
        | Bin::MaxF64x2 => return None,
    })
}

pub(super) fn emit_f32x8(
    source: &NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as Bin, PackedFloatTernaryOperation as Tern,
        PackedFloatUnaryOperation as Un,
    };
    use terminal_semantics::PackedFloatRole;

    let wide_feature =
        crate::instruction_selection::selection::scalar_graph::wide_x86_feature(row.payload());
    let wide = matches!(
        wide_feature,
        Some(target::X86TargetFeature::Avx512f | target::X86TargetFeature::Avx512Vnni)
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
    ) = match row.payload() {
        LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            operation,
            source: arg,
        } => {
            terminal_semantics::packed_float_unary_operand_type(
                geometry.indexed(),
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
                geometry.indexed(),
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
            a: first_operand,
            b: second_operand,
            c: third_operand,
        } => {
            terminal_semantics::packed_float_ternary_operand_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
            (
                result,
                [
                    Some((first_operand, vector_bytes, PackedFloatRole::FirstInput)),
                    Some((second_operand, vector_bytes, PackedFloatRole::SecondInput)),
                    Some((third_operand, vector_bytes, PackedFloatRole::ThirdInput)),
                ],
                3,
            )
        }
        _ => unreachable!(),
    };

    let result_shape = geometry
        .shape(result.structural_type)
        .map_err(|_| invalid())?;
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
                geometry.indexed(),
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
        let valid_type = match row.payload() {
            LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
                terminal_semantics::packed_float_unary_operand_type(
                    geometry.indexed(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_some()
            }
            LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
                terminal_semantics::packed_float_binary_operand_type(
                    geometry.indexed(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_some()
            }
            LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => {
                terminal_semantics::packed_float_ternary_operand_type(
                    geometry.indexed(),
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
    if wide_feature == Some(target::X86TargetFeature::Avx512f)
        && builder
            .wide_features
            .contains(target::X86TargetFeature::Avx512f)
    {
        use selected_instructions::MachineSemanticKind as Semantic;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let (kind, semantic) = match *row.payload() {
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
        let destination_pointer = if result_vector_ssa
            .is_some_and(|spec| spec.total_bytes == 64 && spec.chunk_bytes == 64)
        {
            None
        } else {
            Some(ensure_destination(builder)?)
        };
        return emit_zmm_operation(
            builder,
            row,
            &input_ptrs[..input_count],
            result.place,
            destination_pointer,
            kind,
            semantic,
        );
    }
    let vec_type = vec_u128_scalar_type();
    let vec256_ty = vec_u256_scalar_type();

    // x86-64 path: lower directly to 256-bit VECTOR256 AVX2/FMA register instructions.
    let (Some(load256), Some(store256)) = (
        builder.constraints.packed_load_256,
        builder.constraints.packed_store_256,
    ) else {
        let ssa_128 = result_vector_ssa.is_some_and(|spec| {
            spec.total_bytes == result_shape.byte_size && spec.chunk_bytes == 16
        }) && !matches!(
            *row.payload(),
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::HsumF32x8,
                ..
            }
        ) && (!matches!(
            *row.payload(),
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::SplatF32x8,
                ..
            }
        ) || builder
            .constraints
            .for_semantic(selected_instructions::MachineSemanticKind::PackedBroadcastGpr)
            .is_some());
        let destination = if ssa_128 {
            None
        } else {
            Some(ensure_destination(builder)?)
        };
        return emit_f32_chunks_128(builder, row, result, &input_ptrs, destination, vector_bytes);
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
    let first_instruction = builder.instructions.len();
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
            let pointer_register = ptr_opt.ok_or_else(invalid)?;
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
                &[pointer_register, vector_register],
                provenance(row),
            )?;
            Ok(vector_register)
        };
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        match row.payload() {
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::SplatF32x8,
                ..
            } => {
                let load32 = builder
                    .constraints
                    .packed_load_32_zero_extend
                    .ok_or_else(invalid)?;
                let splat_key = builder
                    .constraints
                    .packed_splat_f32x8_reg
                    .ok_or_else(invalid)?;
                let (ptr_opt, place, base_off, bytes) = input_ptrs[0];
                let pointer_register = ptr_opt.ok_or_else(invalid)?;
                let v_xmm = push_typed_scratch(builder, load32, 1, vec_type)?;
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
                    &[pointer_register, v_xmm],
                    provenance(row),
                )?;
                let v_ymm = push_typed_scratch(builder, splat_key, 1, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedSplatF32x8Reg,
                    splat_key,
                    &[v_xmm, v_ymm],
                    provenance(row),
                )?;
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
                        &[destination, v_ymm],
                        provenance(row),
                    )?;
                } else {
                    builder
                        .transport
                        .push_packed_vector(result.place, byte_offset, 32, v_ymm);
                }
            }
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::HsumF32x8,
                ..
            } => {
                let hsum_key = builder
                    .constraints
                    .packed_hsum_f32x8_to_f32_reg
                    .ok_or_else(invalid)?;
                let store32 = builder.constraints.packed_store_32.ok_or_else(invalid)?;
                let v_ymm = emit_load256(builder, 0)?;
                let v_dst = push_typed_scratch(builder, hsum_key, 1, vec_type)?;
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
                let destination = destination.ok_or_else(invalid)?;
                builder.emit(
                    SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
                    store32,
                    &[destination, v_dst],
                    provenance(row),
                )?;
            }
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: unary_operation @ (Un::LowHalfF32x8 | Un::HighHalfF32x8),
                ..
            } => {
                let store128 = builder.constraints.packed_store_128.ok_or_else(invalid)?;
                let (register_kind, sem) = if matches!(unary_operation, Un::LowHalfF32x8) {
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
                } else {
                    builder
                        .transport
                        .push_packed_vector(result.place, 0, 16, half);
                }
            }
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: Un::NegF32x8,
                ..
            } => {
                let mat_key = builder.constraints.materialize_i64;
                let bcast_key = builder
                    .constraints
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedBroadcastGpr256)
                    .ok_or_else(invalid)?;
                let xor_key = builder
                    .constraints
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedXorU8x32Reg)
                    .ok_or_else(invalid)?;
                let vsrc = emit_load256(builder, 0)?;
                let sign_gpr = push_typed_scratch(builder, mat_key, 0, gpr_u64_scalar_type())?;
                builder.emit(
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::unsigned(0x8000_0000),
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
            LegalizedScalarInstructionKind::PackedFloatUnary {
                operation:
                    unary_operation @ (Un::ConvertF32x8ToI32x8Saturating | Un::ConvertI32x8ToF32x8),
                ..
            } => {
                let (register_kind, sem) = match unary_operation {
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
                let register_key = builder.constraints.for_semantic(sem).ok_or_else(invalid)?;
                let vsrc = emit_load256(builder, 0)?;
                let vout = push_typed_scratch(builder, register_key, 1, vec256_ty)?;
                builder.emit(register_kind, register_key, &[vsrc, vout], provenance(row))?;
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
            LegalizedScalarInstructionKind::PackedFloatBinary {
                operation: Bin::ConcatPairF32x4ToF32x8,
                ..
            } => {
                let load128 = builder.constraints.packed_load_128.ok_or_else(invalid)?;
                let insert_key = builder
                    .constraints
                    .for_semantic(
                        selected_instructions::MachineSemanticKind::PackedInsertHigh128Of256Reg,
                    )
                    .ok_or_else(invalid)?;
                let mut halves = [VirtualRegisterId(0); 2];
                for (slot_index, half) in halves.iter_mut().enumerate() {
                    let (ptr_opt, place, base_off, bytes) = input_ptrs[slot_index];
                    let pointer_register = ptr_opt.ok_or_else(invalid)?;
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
                        &[pointer_register, vector_register],
                        provenance(row),
                    )?;
                    *half = vector_register;
                }
                let vout = push_typed_scratch(builder, insert_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedInsertHigh128Of256Reg,
                    insert_key,
                    &[halves[0], halves[1], vout],
                    provenance(row),
                )?;
                if let Some(destination) = destination {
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
                } else {
                    builder
                        .transport
                        .push_packed_vector(result.place, 0, 32, vout);
                }
            }
            LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
                let (kind, semantic) = binary_register_256(*operation).ok_or_else(invalid)?;
                let key = builder
                    .constraints
                    .for_semantic(semantic)
                    .ok_or_else(invalid)?;
                let left = emit_load256(builder, 0)?;
                let right = emit_load256(builder, 1)?;
                let output = push_typed_scratch(builder, key, 2, vec256_ty)?;
                builder.emit(kind, key, &[left, right, output], provenance(row))?;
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
                        &[destination, output],
                        provenance(row),
                    )?;
                } else {
                    builder
                        .transport
                        .push_packed_vector(result.place, byte_offset, 32, output);
                }
            }
            LegalizedScalarInstructionKind::PackedFloatTernary {
                operation: Tern::BitSelectF32x8,
                ..
            } => {
                let and_key = builder
                    .constraints
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedAndU8x32Reg)
                    .ok_or_else(invalid)?;
                let and_not_key = builder
                    .constraints
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedAndNotU8x32Reg)
                    .ok_or_else(invalid)?;
                let or_key = builder
                    .constraints
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedOrU8x32Reg)
                    .ok_or_else(invalid)?;
                let mask = emit_load256(builder, 0)?;
                let when_true = emit_load256(builder, 1)?;
                let when_false = emit_load256(builder, 2)?;
                let selected_true = push_typed_scratch(builder, and_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedAndU8x32Reg,
                    and_key,
                    &[mask, when_true, selected_true],
                    provenance(row),
                )?;
                let selected_false = push_typed_scratch(builder, and_not_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedAndNotU8x32Reg,
                    and_not_key,
                    &[mask, when_false, selected_false],
                    provenance(row),
                )?;
                let output = push_typed_scratch(builder, or_key, 2, vec256_ty)?;
                builder.emit(
                    SelectedInstructionKind::PackedOrU8x32Reg,
                    or_key,
                    &[selected_true, selected_false, output],
                    provenance(row),
                )?;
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
                        &[destination, output],
                        provenance(row),
                    )?;
                } else {
                    builder
                        .transport
                        .push_packed_vector(result.place, byte_offset, 32, output);
                }
            }
            LegalizedScalarInstructionKind::PackedFloatTernary {
                operation: Tern::FmaF32x8 | Tern::FmaF32x16,
                ..
            } => {
                let fma_key = builder
                    .constraints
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
            _ => unreachable!(),
        }
    }
    finish_wide_result(builder, row, result.place, destination, first_instruction);
    Ok(())
}

// Selection takes mask, true, false. The four-lane FMA takes its accumulator last.
fn ternary_half_operands(
    kind: SelectedInstructionKind,
    [first, second, third]: [VirtualRegisterId; 3],
    output: VirtualRegisterId,
) -> [VirtualRegisterId; 4] {
    if matches!(kind, SelectedInstructionKind::PackedFmaF32x4Reg) {
        [second, third, first, output]
    } else {
        [first, second, third, output]
    }
}

fn emit_f32_chunks_128(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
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
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as Bin, PackedFloatTernaryOperation as Tern,
        PackedFloatUnaryOperation as Un,
    };
    let first_instruction = builder.instructions.len();
    let vec_type = vec_u128_scalar_type();
    let load128 = builder.constraints.packed_load_128.ok_or_else(invalid)?;
    let store128 = builder.constraints.packed_store_128.ok_or_else(invalid)?;
    let load32_gpr = builder.constraints.load32.ok_or_else(invalid)?;
    let gpr_type = gpr_u64_scalar_type();
    // Loads address the projected pointer. Footprints address the original place.
    let load_half = |builder: &mut Builder<'_>,
                     input_index: usize,
                     source_offset: u32|
     -> Result<VirtualRegisterId, SelectedInstructionError> {
        let (pointer_opt, place, base_offset, _) = input_ptrs[input_index];
        let read_offset = base_offset.checked_add(source_offset).ok_or_else(invalid)?;
        if pointer_opt.is_none() {
            return builder
                .transport
                .packed_vector_chunk(place, read_offset, 16)
                .ok_or_else(invalid);
        }
        let pointer = pointer_opt.ok_or_else(invalid)?;
        let half = push_typed_scratch(builder, load128, 1, vec_type)?;
        memory(
            builder,
            row,
            place,
            read_offset,
            16,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        builder.emit(
            SelectedInstructionKind::PackedLoad128 {
                byte_offset: source_offset,
            },
            load128,
            &[pointer, half],
            provenance(row),
        )?;
        Ok(half)
    };
    let store_half = |builder: &mut Builder<'_>,
                      half: VirtualRegisterId,
                      destination_offset: u32|
     -> Result<(), SelectedInstructionError> {
        let Some(destination) = destination else {
            builder
                .transport
                .push_packed_vector(result.place, destination_offset, 16, half);
            return Ok(());
        };
        memory(
            builder,
            row,
            result.place,
            destination_offset,
            16,
            SelectedMemoryAccessRole::WritePlace,
        )?;
        builder.emit(
            SelectedInstructionKind::PackedStore128 {
                byte_offset: destination_offset,
            },
            store128,
            &[destination, half],
            provenance(row),
        )?;
        Ok(())
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match row.payload() {
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: Un::SplatF32x8,
            ..
        } => {
            let (ptr_opt, place, base_off, _) = input_ptrs[0];
            let pointer_register = ptr_opt.ok_or_else(invalid)?;
            let scalar_register = push_typed_scratch(builder, load32_gpr, 1, gpr_type)?;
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
                &[pointer_register, scalar_register],
                provenance(row),
            )?;
            if destination.is_none()
                && let Some(bcast_key) = builder
                    .constraints
                    .for_semantic(selected_instructions::MachineSemanticKind::PackedBroadcastGpr)
            {
                let vector_register = push_typed_scratch(builder, bcast_key, 1, vec_type)?;
                builder.emit(
                    SelectedInstructionKind::PackedBroadcastGpr {
                        lane_bytes: 4,
                        half_width: false,
                    },
                    bcast_key,
                    &[scalar_register, vector_register],
                    provenance(row),
                )?;
                store_half(builder, vector_register, 0)?;
                store_half(builder, vector_register, 16)?;
            } else {
                for lane in 0u32..8 {
                    let byte_offset = lane * 4;
                    memory(
                        builder,
                        row,
                        result.place,
                        byte_offset,
                        4,
                        SelectedMemoryAccessRole::WritePlace,
                    )?;
                    let destination = destination.ok_or_else(invalid)?;
                    builder.emit_store(
                        byte_offset,
                        4,
                        destination,
                        scalar_register,
                        provenance(row),
                    )?;
                }
            }
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: Un::HsumF32x8,
            ..
        } => {
            let (ptr_opt, place, base_off, _) = input_ptrs[0];
            let pointer_register = ptr_opt.ok_or_else(invalid)?;
            let mut lanes = [VirtualRegisterId(0); 8];
            for lane in 0u32..8 {
                let byte_offset = lane * 4;
                let vector_register = push_typed_scratch(builder, load32_gpr, 1, gpr_type)?;
                memory(
                    builder,
                    row,
                    place,
                    base_off + byte_offset,
                    4,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(
                    SelectedInstructionKind::Load32 { byte_offset },
                    load32_gpr,
                    &[pointer_register, vector_register],
                    provenance(row),
                )?;
                lanes[lane as usize] = vector_register;
            }
            let form = selected_instructions::IeeeFloatArithmeticForm {
                operation: selected_instructions::IeeeFloatArithmeticOperation::Add,
                format: semantic_vocabulary::IeeeFloatFormat::Binary32,
            };
            let add_key = builder
                .constraints
                .for_semantic(
                    selected_instructions::MachineSemanticKind::NearestIeeeFloatArithmetic(form),
                )
                .ok_or_else(invalid)?;
            let mut emit_fadd =
                |left_reg: VirtualRegisterId,
                 right_reg: VirtualRegisterId|
                 -> Result<VirtualRegisterId, SelectedInstructionError> {
                    let destination = push_typed_scratch(builder, add_key, 2, gpr_type)?;
                    builder.emit(
                        SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
                        add_key,
                        &[left_reg, right_reg, destination],
                        provenance(row),
                    )?;
                    Ok(destination)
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
            let destination = destination.ok_or_else(invalid)?;
            builder.emit_store(0, 4, destination, total, provenance(row))?;
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation: operation @ (Un::LowHalfF32x8 | Un::HighHalfF32x8),
            ..
        } => {
            let source_offset = if matches!(operation, Un::LowHalfF32x8) {
                0
            } else {
                16
            };
            let half = load_half(builder, 0, source_offset)?;
            store_half(builder, half, 0)?;
        }
        LegalizedScalarInstructionKind::PackedFloatUnary {
            operation:
                unary_operation @ (Un::ConvertF32x8ToI32x8Saturating
                | Un::ConvertI32x8ToF32x8
                | Un::NegF32x8),
            ..
        } => {
            let (register_kind, register_key) = match unary_operation {
                Un::ConvertF32x8ToI32x8Saturating => (
                    SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg,
                    builder
                        .constraints
                        .packed_convert_f32x4_to_i32x4_saturating_reg
                        .ok_or_else(invalid)?,
                ),
                Un::ConvertI32x8ToF32x8 => (
                    SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg,
                    builder
                        .constraints
                        .packed_convert_i32x4_to_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Un::NegF32x8 => (
                    SelectedInstructionKind::PackedNegF32x4Reg,
                    builder
                        .constraints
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
            for byte_offset in (0..vector_bytes).step_by(16) {
                let input = load_half(builder, 0, byte_offset)?;
                let output = push_typed_scratch(builder, register_key, 1, vec_type)?;
                builder.emit(
                    register_kind,
                    register_key,
                    &[input, output],
                    provenance(row),
                )?;
                store_half(builder, output, byte_offset)?;
            }
        }
        LegalizedScalarInstructionKind::PackedFloatBinary {
            operation: Bin::ConcatPairF32x4ToF32x8,
            ..
        } => {
            let low = load_half(builder, 0, 0)?;
            store_half(builder, low, 0)?;
            let high = load_half(builder, 1, 0)?;
            store_half(builder, high, 16)?;
        }
        LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
            let (register_kind, register_key) = match operation {
                Bin::AddF32x8 | Bin::AddF32x16 => (
                    SelectedInstructionKind::PackedAddF32x4Reg,
                    builder
                        .constraints
                        .packed_add_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::SubF32x8 => (
                    SelectedInstructionKind::PackedSubF32x4Reg,
                    builder
                        .constraints
                        .packed_sub_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::MulF32x8 | Bin::MulF32x16 => (
                    SelectedInstructionKind::PackedMulF32x4Reg,
                    builder
                        .constraints
                        .packed_mul_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::MinF32x8 => (
                    SelectedInstructionKind::PackedMinF32x4Reg,
                    builder
                        .constraints
                        .packed_min_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::MaxF32x8 => (
                    SelectedInstructionKind::PackedMaxF32x4Reg,
                    builder
                        .constraints
                        .packed_max_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::CmpEqF32x8 => (
                    SelectedInstructionKind::PackedCmpEqF32x4Reg,
                    builder
                        .constraints
                        .packed_cmpeq_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::CmpLtF32x8 => (
                    SelectedInstructionKind::PackedCmpLtF32x4Reg,
                    builder
                        .constraints
                        .packed_cmplt_f32x4_reg
                        .ok_or_else(invalid)?,
                ),
                Bin::CmpLeF32x8 => (
                    SelectedInstructionKind::PackedCmpLeF32x4Reg,
                    builder
                        .constraints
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
            for byte_offset in (0..vector_bytes).step_by(16) {
                let left = load_half(builder, 0, byte_offset)?;
                let right = load_half(builder, 1, byte_offset)?;
                let output = push_typed_scratch(builder, register_key, 2, vec_type)?;
                builder.emit(
                    register_kind,
                    register_key,
                    &[left, right, output],
                    provenance(row),
                )?;
                store_half(builder, output, byte_offset)?;
            }
        }
        LegalizedScalarInstructionKind::PackedFloatTernary {
            operation: ternary_operation @ (Tern::FmaF32x8 | Tern::FmaF32x16 | Tern::BitSelectF32x8),
            ..
        } => {
            let is_select = matches!(ternary_operation, Tern::BitSelectF32x8);
            let (tern_kind, tern_key) = if is_select {
                (
                    SelectedInstructionKind::PackedBitSelectF32x4Reg,
                    builder
                        .constraints
                        .packed_bit_select_f32x4_reg
                        .ok_or_else(invalid)?,
                )
            } else {
                (
                    SelectedInstructionKind::PackedFmaF32x4Reg,
                    builder
                        .constraints
                        .packed_fma_f32x4_reg
                        .ok_or_else(invalid)?,
                )
            };
            for byte_offset in (0..vector_bytes).step_by(16) {
                let first = load_half(builder, 0, byte_offset)?;
                let second = load_half(builder, 1, byte_offset)?;
                let third = load_half(builder, 2, byte_offset)?;
                let output = push_typed_scratch(builder, tern_key, 3, vec_type)?;
                let operands = ternary_half_operands(tern_kind, [first, second, third], output);
                builder.emit(tern_kind, tern_key, &operands, provenance(row))?;
                store_half(builder, output, byte_offset)?;
            }
        }
        _ => unreachable!(),
    }
    finish_wide_result(builder, row, result.place, destination, first_instruction);
    Ok(())
}

pub(super) fn emit_zmm_operation(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    inputs: &[(
        Option<VirtualRegisterId>,
        semantic_vocabulary::PlaceId,
        u32,
        u32,
    )],
    result: semantic_vocabulary::PlaceId,
    destination: Option<VirtualRegisterId>,
    kind: SelectedInstructionKind,
    semantic: selected_instructions::MachineSemanticKind,
) -> Result<(), SelectedInstructionError> {
    let key = builder
        .constraints
        .for_semantic(semantic)
        .ok_or_else(invalid)?;
    let load_key = builder.constraints.packed_load_512.ok_or_else(invalid)?;
    let store_key = builder.constraints.packed_store_512.ok_or_else(invalid)?;
    let vector_type = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 512)
            .expect("u512 integer type"),
    );
    let mut operands = [VirtualRegisterId(0); 4];
    let mut operand_count = 0usize;
    for &(pointer_opt, place, byte_offset, byte_count) in inputs {
        let input = if let Some(pointer) = pointer_opt {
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
            input
        } else {
            builder
                .transport
                .packed_vector_chunk(place, byte_offset, 64)
                .ok_or_else(invalid)?
        };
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
    if let Some(destination) = destination {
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
    } else {
        builder.transport.push_packed_vector(result, 0, 64, output);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::MachineSemanticKind;
    use semantic_vocabulary::PackedFloatBinaryOperation;

    #[test]
    fn forwarded_float_half_carries_its_work_to_the_next_instruction() {
        use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
        use operation_evidence::provenance::WorkSettlement;
        use semantic_vocabulary::{PackedFloatUnaryOperation, StructuralTypeId};
        use terminal_psi::{StructuralArgument, StructuralMultiplicity, StructuralOperationResult};

        with_builder(target::NativeTarget::linux_arm64(), |builder, row| {
            let source = PlaceId::new(1).unwrap();
            let result = StructuralOperationResult {
                place: PlaceId::new(2).unwrap(),
                structural_type: StructuralTypeId::new(1).unwrap(),
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            };
            let kind = LegalizedScalarInstructionKind::PackedFloatUnary {
                operation: PackedFloatUnaryOperation::HighHalfF32x8,
                result: result.clone(),
                source: StructuralArgument {
                    place: source,
                    access: StructuralAccess::SharedBorrow,
                    path: Vec::new().into(),
                },
            };
            let mut row = row.with_kind(&kind);

            let settlement = WorkSettlement {
                site: row.operation.into(),
                units: 3,
            };
            let work = [settlement];
            row.work = &work;
            let key = builder.constraints.packed_load_128.unwrap();
            let high = push_typed_scratch(builder, key, 1, vec_u128_scalar_type()).unwrap();
            builder.transport.push_packed_vector(source, 16, 16, high);
            let mut inputs = [(None, source, 0, 0); 3];
            inputs[0].3 = 32;
            emit_f32_chunks_128(builder, &row, &result, &inputs, None, 32).unwrap();
            assert_eq!(
                builder.transport.packed_vector_chunk(result.place, 0, 16),
                Some(high)
            );
            assert!(builder.instructions.is_empty());
            assert!(builder.transport.memory.is_empty());
            let settled = builder.settle_provenance(Default::default());
            assert_eq!(settled.operations_slice(), [row.operation]);
            assert_eq!(settled.work_slice(), [settlement]);
            assert!(builder.pending_provenance.is_empty());
        });
    }

    #[test]
    fn mask_selection_keeps_its_first_operand_while_fma_rotates_the_accumulator() {
        let inputs = [
            VirtualRegisterId(10),
            VirtualRegisterId(11),
            VirtualRegisterId(12),
        ];
        let output = VirtualRegisterId(13);
        assert_eq!(
            ternary_half_operands(
                SelectedInstructionKind::PackedBitSelectF32x4Reg,
                inputs,
                output
            ),
            [inputs[0], inputs[1], inputs[2], output]
        );
        assert_eq!(
            ternary_half_operands(SelectedInstructionKind::PackedFmaF32x4Reg, inputs, output),
            [inputs[1], inputs[2], inputs[0], output]
        );
    }

    #[test]
    fn wide_comparisons_share_a_key_and_preserve_their_predicate() {
        for (operation, predicate) in [
            (PackedFloatBinaryOperation::CmpEqF32x8, 0),
            (PackedFloatBinaryOperation::CmpLtF32x8, 1),
            (PackedFloatBinaryOperation::CmpLeF32x8, 2),
        ] {
            let (kind, semantic) = binary_register_256(operation).unwrap();
            assert_eq!(semantic, MachineSemanticKind::PackedCmpF32x8Reg);
            assert_eq!(
                kind,
                SelectedInstructionKind::PackedCmpF32x8Reg { predicate }
            );
        }
        assert!(binary_register_256(PackedFloatBinaryOperation::CmpEqF32x4).is_none());
        assert!(binary_register_256(PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8).is_none());
    }
}
