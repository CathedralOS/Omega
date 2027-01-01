// Selects 128-bit packed integer/float operations and hardware AES/SHA crypto rounds, routing wider ops to packed_f32x8 and packed_int256.

use super::super::*;
use super::packed_f32x8::{
    emit_f32x8, gpr_u64_scalar_type, is_f32x8_op, push_typed_scratch, vec_u128_scalar_type,
};
use super::packed_int256::{emit_int256, is_int256_op};
use super::packed_primitive_map::{
    PackedOperation, is_structure_transpose, packed_consumer_admits_vector, packed_operation,
    packed_register_path_supported,
};
use crate::instruction_selection::native_geometry::NativeFunction;
use crate::instruction_selection::selection::reference_input;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use semantic_vocabulary::PackedIntegerUnaryOperation;
use terminal_psi::StructuralAccess;
use terminal_semantics::PackedArrayRole;

/// Select a hardware replacement for a direct, read-only call with an owned result.
pub(crate) fn emit_checked_crypto_round(
    source: &NativeFunction<'_>,
    row: &EmissionRow<'_>,
    call: &legalized_operations::LegalizedScalarCall,
    builder: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    use terminal_psi::CheckedCryptoRound as Round;

    let Some(machine) = call.target.machine() else {
        return Ok(false);
    };
    let Some((_, round)) = builder
        .crypto_rounds
        .iter()
        .find(|(candidate, _)| *candidate == machine)
    else {
        return Ok(false);
    };
    let (kind, key, enabled) = match round {
        Round::AesEncrypt => (
            SelectedInstructionKind::PackedAesEncryptRound,
            builder.constraints.packed_aes_encrypt_round,
            builder.x86_aes_ni,
        ),
        Round::AesEncryptLast => (
            SelectedInstructionKind::PackedAesEncryptLastRound,
            builder.constraints.packed_aes_encrypt_last_round,
            builder.x86_aes_ni,
        ),
        Round::AesDecrypt => (
            SelectedInstructionKind::PackedAesDecryptRound,
            builder.constraints.packed_aes_decrypt_round,
            builder.x86_aes_ni,
        ),
        Round::AesDecryptLast => (
            SelectedInstructionKind::PackedAesDecryptLastRound,
            builder.constraints.packed_aes_decrypt_last_round,
            builder.x86_aes_ni,
        ),
        Round::Sha256Rounds2 => (
            SelectedInstructionKind::PackedSha256Rounds2,
            builder.constraints.packed_sha256_rounds2,
            builder.x86_sha_ni,
        ),
        Round::Sha256Message1 => (
            SelectedInstructionKind::PackedSha256Message1,
            builder.constraints.packed_sha256_message1,
            builder.x86_sha_ni,
        ),
        Round::Sha256Message2 => (
            SelectedInstructionKind::PackedSha256Message2,
            builder.constraints.packed_sha256_message2,
            builder.x86_sha_ni,
        ),
    };
    if !enabled {
        return Ok(false);
    }
    let Some(result) = &call.structural_result else {
        return Ok(false);
    };
    let lane_bits = if matches!(
        round,
        Round::AesEncrypt | Round::AesEncryptLast | Round::AesDecrypt | Round::AesDecryptLast
    ) {
        8
    } else {
        32
    };
    let input_count = if *round == Round::Sha256Rounds2 { 3 } else { 2 };
    // Only replace plain, side-effect-free authored calls; any suspension crossing,
    // claim transfer, obligation, crash continuation, or access binding requires
    // the full call boundary and cannot be collapsed into a single crypto round.
    if call.arguments.len() != input_count
        || !matches!(call.source, target_vocabulary::NativeCallOrigin::Authored)
        || call.suspension_crossing.is_some()
        || !call.claim_transfers.is_empty()
        || !call.requirement_obligations.is_empty()
        || !call.crash_continuations.is_empty()
        || !call.access_bindings.is_empty()
        || !crypto_lane_record(source, result.structural_type, lane_bits)
    {
        return Ok(false);
    }
    let mut inputs: [Option<(
        &terminal_psi::StructuralArgument,
        &[legalized_operations::LegalizedRuntimeIndexOperand],
    )>; 3] = [None; 3];
    let mut input_len = 0usize;
    for argument in call.arguments.iter() {
        let legalized_operations::LegalizedScalarArgument::Structural {
            semantic,
            target,
            indices,
        } = argument
        else {
            return Ok(false);
        };
        if semantic.access != StructuralAccess::SharedBorrow
            || !indices.is_empty()
            || !crypto_lane_record(source, target.structural_type, lane_bits)
            || !builder
                .transport
                .pointers
                .iter()
                .any(|(place, _)| *place == semantic.place)
        {
            return Ok(false);
        }
        inputs[input_len] = Some((semantic, indices.as_ref()));
        input_len += 1;
    }
    let key = key.ok_or_else(invalid)?;
    let result_shape = source
        .geometry()
        .shape(result.structural_type)
        .map_err(|_| invalid())?;
    let mut operands = [VirtualRegisterId(0); 4];
    let mut operand_len = 0usize;
    for (argument, indices) in inputs[..input_len].iter().flatten().copied() {
        let projected = leaf_copy::project_operand(source, row, builder, argument, indices)?;
        let mut address = projected.pointer.ok_or_else(invalid)?;
        if projected.byte_offset != 0 {
            let adjusted = transport_register(builder, argument.place, projected.byte_offset)?;
            transport_at_byte_offset(
                builder,
                address,
                adjusted,
                projected.byte_offset,
                provenance(row),
            )?;
            address = adjusted;
        }
        memory(
            builder,
            row,
            argument.place,
            projected.byte_offset,
            16,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        operands[operand_len] = address;
        operand_len += 1;
    }
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        16,
        result_shape.alignment,
    );
    let destination = local_storage::address(builder, row, slot, 0, 16, false)?;
    operands[operand_len] = destination;
    operand_len += 1;
    memory(
        builder,
        row,
        result.place,
        0,
        16,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit(kind, key, &operands[..operand_len], provenance(row))?;
    builder.transport.pointers.push((result.place, destination));
    Ok(true)
}

fn crypto_lane_record(
    source: &NativeFunction<'_>,
    structural_type: semantic_vocabulary::StructuralTypeId,
    lane_bits: u16,
) -> bool {
    use terminal_psi::{ArrayExtent, StructuralFieldType, StructuralTypeShape as Shape};
    let geometry = source.geometry();
    let shape = || {
        let record = geometry.declaration(structural_type).ok()?;
        let Shape::Record { fields, .. } = &record.shape else {
            return None;
        };
        let [values] = fields.as_slice() else {
            return None;
        };
        let StructuralFieldType::Structural(array_type) = values.field_type else {
            return None;
        };
        let array = geometry.declaration(array_type).ok()?;
        let Shape::FixedArray {
            element,
            length: ArrayExtent::Literal(length),
        } = array.shape
        else {
            return None;
        };
        let lane = geometry.declaration(element).ok()?;
        Some(
            length == u64::from(128 / lane_bits)
                && matches!(
                    lane.shape,
                    Shape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(integer))
                        if integer.sign() == IntegerSign::Unsigned && integer.bits() == Some(lane_bits)
                )
                && geometry.shape(structural_type).ok()?.byte_size == 16,
        )
    };
    shape() == Some(true)
}

enum PackedInput {
    Vector(VirtualRegisterId),
    Memory {
        pointer: VirtualRegisterId,
        place: semantic_vocabulary::PlaceId,
        offset: u32,
        bytes: u32,
    },
}

#[derive(Clone, Copy)]
enum PackedResult {
    Vector(VirtualRegisterId),
    Scalar(VirtualRegisterId),
}

fn emit_register_operation(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    kind: SelectedInstructionKind,
    key: register_model::RegisterConstraintKey,
    inputs: &[PackedInput],
    secret: bool,
) -> Result<PackedResult, SelectedInstructionError> {
    let vector_type = vec_u128_scalar_type();
    let mut operands = [VirtualRegisterId(0); 4];
    for (index, input) in inputs.iter().enumerate() {
        operands[index] = match *input {
            PackedInput::Vector(register) => register,
            PackedInput::Memory {
                pointer,
                place,
                offset,
                bytes,
            } => {
                let (load, constraint) = match bytes {
                    16 => (
                        SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                        builder.constraints.packed_load_128,
                    ),
                    8 => (
                        SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 },
                        builder.constraints.packed_load_64_zero_extend,
                    ),
                    4 => (
                        SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 },
                        builder.constraints.packed_load_32_zero_extend,
                    ),
                    _ => return Err(invalid()),
                };
                let load_key = constraint.ok_or_else(invalid)?;
                let register = push_typed_scratch(builder, load_key, 1, vector_type)?;
                memory(
                    builder,
                    row,
                    place,
                    offset,
                    bytes,
                    SelectedMemoryAccessRole::ReadPlace,
                )?;
                builder.emit(load, load_key, &[pointer, register], provenance(row))?;
                register
            }
        };
    }
    let scalar = matches!(
        kind,
        SelectedInstructionKind::PackedReduceIntReg { .. }
            | SelectedInstructionKind::PackedMovemaskU8x16Reg
            | SelectedInstructionKind::PackedMovemaskU32x4Reg
            | SelectedInstructionKind::PackedMovemaskU64x2Reg
    );
    let output_type = if scalar {
        gpr_u64_scalar_type()
    } else {
        vector_type
    };
    let output = push_typed_scratch(builder, key, inputs.len(), output_type)?;
    operands[inputs.len()] = output;
    // The result classification bounds every data lane. Never mark the
    // pointer used to fetch a lane, even for a destructive destination.
    if secret {
        for &register in &operands[..=inputs.len()] {
            builder.payloads.mark_secret_register(register);
        }
    }
    builder.emit(kind, key, &operands[..=inputs.len()], provenance(row))?;
    Ok(if scalar {
        PackedResult::Scalar(output)
    } else {
        PackedResult::Vector(output)
    })
}

fn store_packed_result(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    destination: VirtualRegisterId,
    place: semantic_vocabulary::PlaceId,
    bytes: u32,
    result: PackedResult,
) -> Result<(), SelectedInstructionError> {
    let (kind, key, register) = match (result, bytes) {
        (PackedResult::Vector(register), 16) => (
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            builder.constraints.packed_store_128,
            register,
        ),
        (PackedResult::Vector(register), 8) => (
            SelectedInstructionKind::PackedStore64 { byte_offset: 0 },
            builder.constraints.packed_store_64,
            register,
        ),
        (PackedResult::Vector(register), 4) => (
            SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
            builder.constraints.packed_store_32,
            register,
        ),
        (PackedResult::Scalar(register), 4) => (
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            builder.constraints.store,
            register,
        ),
        _ => return Err(invalid()),
    };
    let key = key.ok_or_else(invalid)?;
    memory(
        builder,
        row,
        place,
        0,
        bytes,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit(kind, key, &[destination, register], provenance(row))?;
    Ok(())
}

pub(crate) fn emit(
    source: &NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    if is_f32x8_op(row.payload()) {
        return emit_f32x8(source, row, builder);
    }
    if is_int256_op(row.payload()) {
        return emit_int256(source, row, builder);
    }
    let geometry = source.geometry();
    let PackedOperation {
        result,
        inputs: input_specs,
        kind,
        key,
    } = packed_operation(row.payload(), builder.constraints).ok_or_else(invalid)?;
    let target_env = builder.environment.target();
    let x86_features = builder
        .wide_features
        .union(builder.x86_deployment_features.with_implied());
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match row.payload() {
        LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
            terminal_semantics::packed_integer_array_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
        }
        LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => {
            terminal_semantics::packed_integer_unary_array_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
        }
        LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
            terminal_semantics::packed_float_binary_operand_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
        }
        LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
            terminal_semantics::packed_float_unary_operand_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
        }
        LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
            terminal_semantics::packed_integer_ternary_array_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedArrayRole::Result,
            )
            .ok_or_else(invalid)?;
        }
        LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => {
            terminal_semantics::packed_float_ternary_operand_type(
                geometry.indexed(),
                result.structural_type,
                *operation,
                terminal_semantics::PackedFloatRole::Result,
            )
            .ok_or_else(invalid)?;
        }
        _ => return Err(invalid()),
    }

    let result_shape = geometry
        .shape(result.structural_type)
        .map_err(|_| invalid())?;
    let mut inputs = Vec::with_capacity(input_specs.len());
    for (index, (argument, expected_bytes)) in input_specs.into_iter().flatten().enumerate() {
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
        match row.payload() {
            LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
                let role = if index == 1 {
                    PackedArrayRole::RightInput
                } else {
                    PackedArrayRole::Input
                };
                if terminal_semantics::packed_integer_array_type(
                    geometry.indexed(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedIntegerUnary { operation, .. } => {
                if terminal_semantics::packed_integer_unary_array_type(
                    geometry.indexed(),
                    selected.id,
                    *operation,
                    PackedArrayRole::Input,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => {
                let role = if index == 0 {
                    terminal_semantics::PackedFloatRole::FirstInput
                } else {
                    terminal_semantics::PackedFloatRole::SecondInput
                };
                if terminal_semantics::packed_float_binary_operand_type(
                    geometry.indexed(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedFloatUnary { operation, .. } => {
                if terminal_semantics::packed_float_unary_operand_type(
                    geometry.indexed(),
                    selected.id,
                    *operation,
                    terminal_semantics::PackedFloatRole::FirstInput,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => {
                let role = match index {
                    0 => terminal_semantics::PackedArrayRole::Input,
                    1 => terminal_semantics::PackedArrayRole::RightInput,
                    _ => terminal_semantics::PackedArrayRole::ThirdInput,
                };
                if terminal_semantics::packed_integer_ternary_array_type(
                    geometry.indexed(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => {
                let role = match index {
                    0 => terminal_semantics::PackedFloatRole::FirstInput,
                    1 => terminal_semantics::PackedFloatRole::SecondInput,
                    _ => terminal_semantics::PackedFloatRole::ThirdInput,
                };
                if terminal_semantics::packed_float_ternary_operand_type(
                    geometry.indexed(),
                    selected.id,
                    *operation,
                    role,
                )
                .is_none()
                {
                    return Err(invalid());
                }
            }
            _ => unreachable!(),
        }
        let shape = geometry.shape(selected.id).map_err(|_| invalid())?;
        if shape.byte_size != expected_bytes {
            return Err(invalid());
        }
        let projected = leaf_copy::project_operand(source, row, builder, argument, &[])?;
        if projected.pointer.is_none()
            && projected.indices.is_empty()
            && let Some(vreg) = builder.transport.packed_vector_chunk(
                argument.place,
                projected.byte_offset,
                expected_bytes,
            )
        {
            inputs.push(PackedInput::Vector(vreg));
            continue;
        }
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
        inputs.push(PackedInput::Memory {
            pointer: address,
            place: argument.place,
            offset: projected.byte_offset,
            bytes: expected_bytes,
        });
    }

    if let LegalizedScalarInstructionKind::PackedIntegerUnary {
        operation:
            deinterleave_op @ (PackedIntegerUnaryOperation::Deinterleave3U8x16
            | PackedIntegerUnaryOperation::Deinterleave4U8x16),
        ..
    } = row.payload()
        && let Some(vec_spec) = builder.transport.vector_ssa.spec(result.place)
        && vec_spec.chunk_bytes == 16
        && vec_spec.total_bytes == result_shape.byte_size
        && let [
            PackedInput::Memory {
                pointer,
                place,
                offset,
                bytes,
            },
        ] = inputs.as_slice()
    {
        let (deinterleave_kind, deinterleave_semantic, plane_count) =
            if *deinterleave_op == PackedIntegerUnaryOperation::Deinterleave3U8x16 {
                (
                    SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs,
                    selected_instructions::MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs,
                    3usize,
                )
            } else {
                (
                    SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs,
                    selected_instructions::MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs,
                    4usize,
                )
            };
        let deinterleave_key = builder
            .constraints
            .for_semantic(deinterleave_semantic)
            .ok_or_else(invalid)?;
        let vector_type = vec_u128_scalar_type();
        let mut deinterleave_operands = [VirtualRegisterId(0); 5];
        deinterleave_operands[0] = *pointer;
        for plane_index in 0..plane_count {
            deinterleave_operands[1 + plane_index] =
                push_typed_scratch(builder, deinterleave_key, 1 + plane_index, vector_type)?;
        }
        memory(
            builder,
            row,
            *place,
            *offset,
            *bytes,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        builder.emit(
            deinterleave_kind,
            deinterleave_key,
            &deinterleave_operands[..1 + plane_count],
            provenance(row),
        )?;
        for plane_index in 0..plane_count {
            builder.transport.push_packed_vector(
                result.place,
                (plane_index as u32) * 16,
                16,
                deinterleave_operands[1 + plane_index],
            );
        }
        return Ok(());
    }

    // A structure transpose spans multiple vector registers. Keep its
    // compound memory operation when no plane assignment was available.
    if is_structure_transpose(kind) {
        let [
            PackedInput::Memory {
                pointer,
                place,
                offset,
                bytes,
            },
        ] = inputs.as_slice()
        else {
            return Err(invalid());
        };
        let slot = builder.transport.push_structural_local_slot(
            row.operation,
            result.place,
            result_shape.byte_size,
            result_shape.alignment,
        );
        let destination =
            local_storage::address(builder, row, slot, 0, result_shape.byte_size, false)?;
        memory(
            builder,
            row,
            *place,
            *offset,
            *bytes,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        memory(
            builder,
            row,
            result.place,
            0,
            result_shape.byte_size,
            SelectedMemoryAccessRole::WritePlace,
        )?;
        builder.emit(kind, key, &[*pointer, destination], provenance(row))?;
        builder.transport.pointers.push((result.place, destination));
        return Ok(());
    }

    // Placement only determines the transfers around the pure instruction.
    // Read every input before materializing a destination that might alias it.
    if !matches!(result_shape.byte_size, 4 | 8 | 16) {
        return Err(invalid());
    }
    // Checked Psi carries the primitive's CPU guard. The initial selection
    // precedes dispatch analysis, so deployment features alone cannot rule out
    // a guarded instruction. Require the local proof for register transport
    // across operations, just as for the vector SSA plan.
    let register_transport =
        packed_register_path_supported(target_env, x86_features, row.payload());
    let packed_load_128 = builder.constraints.packed_load_128;
    let packed_load_64_zero_extend = builder.constraints.packed_load_64_zero_extend;
    let packed_load_32_zero_extend = builder.constraints.packed_load_32_zero_extend;
    let packed_store_128 = builder.constraints.packed_store_128;
    let packed_store_64 = builder.constraints.packed_store_64;
    let packed_store_32 = builder.constraints.packed_store_32;
    let packed_to_gpr64 = builder.constraints.packed_to_gpr64;
    let packed_high_to_gpr64 = builder.constraints.packed_high_to_gpr64;
    let copy_i64 = builder.constraints.copy_i64;
    let vector_ssa_owned = result_shape.byte_size == 16
        && builder
            .transport
            .vector_ssa
            .spec(result.place)
            .is_some_and(|spec| spec.total_bytes == 16 && spec.chunk_bytes == 16);
    if !register_transport
        && (vector_ssa_owned
            || inputs
                .iter()
                .any(|input| matches!(input, PackedInput::Vector(_))))
    {
        return Err(invalid());
    }
    let returns_in_gprs = register_transport
        && !vector_ssa_owned
        && packed_to_gpr64.is_some()
        && (result_shape.byte_size != 16 || packed_high_to_gpr64.is_some())
        && builder
            .transport
            .place_aliasing
            .packed_result_returns_in_gprs(
                source,
                row.operation,
                result.place,
                result_shape.byte_size,
            );
    let local_vector_only = vector_ssa_owned
        || (register_transport
            && !returns_in_gprs
            && matches!(result_shape.byte_size, 8 | 16)
            && result.claims.is_empty()
            && result.qualification_establishments.is_empty()
            && packed_load_128.is_some()
            && packed_load_64_zero_extend.is_some()
            && packed_load_32_zero_extend.is_some()
            && packed_store_128.is_some()
            && packed_store_64.is_some()
            && packed_store_32.is_some()
            && builder
                .transport
                .place_aliasing
                .packed_result_is_local_vector_only(
                    source,
                    row.operation,
                    result.place,
                    |inst, target| {
                        packed_consumer_admits_vector(
                            source,
                            inst,
                            target,
                            result_shape.byte_size,
                            builder.constraints,
                            target_env,
                            x86_features,
                        )
                    },
                ));
    let secret = source.secret_packed_type(result.structural_type);
    let output = emit_register_operation(builder, row, kind, key, &inputs, secret)?;
    if returns_in_gprs {
        let vector_result = match output {
            PackedResult::Vector(register) => register,
            PackedResult::Scalar(register) => {
                builder
                    .transport
                    .fragments
                    .push(super::super::TransportFragment {
                        place: result.place,
                        byte_offset: 0,
                        byte_size: 4,
                        register,
                    });
                return Ok(());
            }
        };
        let gpr_ty = gpr_u64_scalar_type();
        let to_gpr_lo = packed_to_gpr64.ok_or_else(invalid)?;
        let low_reg = push_typed_scratch(builder, to_gpr_lo, 1, gpr_ty)?;
        if secret {
            builder.payloads.mark_secret_register(low_reg);
        }
        builder.emit(
            SelectedInstructionKind::PackedToGpr64,
            to_gpr_lo,
            &[vector_result, low_reg],
            provenance(row),
        )?;
        match result_shape.byte_size {
            16 => {
                let to_gpr_hi = packed_high_to_gpr64.ok_or_else(invalid)?;
                let high_reg = push_typed_scratch(builder, to_gpr_hi, 1, gpr_ty)?;
                if secret {
                    builder.payloads.mark_secret_register(high_reg);
                }
                builder.emit(
                    SelectedInstructionKind::PackedHighToGpr64,
                    to_gpr_hi,
                    &[vector_result, high_reg],
                    provenance(row),
                )?;
                builder
                    .transport
                    .fragments
                    .push(super::super::TransportFragment {
                        place: result.place,
                        byte_offset: 0,
                        byte_size: 8,
                        register: low_reg,
                    });
                builder
                    .transport
                    .fragments
                    .push(super::super::TransportFragment {
                        place: result.place,
                        byte_offset: 8,
                        byte_size: 8,
                        register: high_reg,
                    });
            }
            8 => {
                builder
                    .transport
                    .fragments
                    .push(super::super::TransportFragment {
                        place: result.place,
                        byte_offset: 0,
                        byte_size: 8,
                        register: low_reg,
                    });
            }
            4 => {
                // `sqxtun.8b` writes 8 bytes into the low half of `vector_result`;
                // zero-extending the extracted low 32 bits preserves exact
                // parity with a 4-byte `str s / ldr w` return.
                let lo32 = transport_register(builder, result.place, 0)?;
                builder.emit(
                    SelectedInstructionKind::ZeroExtendU32,
                    copy_i64,
                    &[low_reg, lo32],
                    provenance(row),
                )?;
                builder
                    .transport
                    .fragments
                    .push(super::super::TransportFragment {
                        place: result.place,
                        byte_offset: 0,
                        byte_size: 4,
                        register: lo32,
                    });
            }
            _ => return Err(invalid()),
        }
        return Ok(());
    }
    // Local vector-only results stay in a virtual vector register without
    // allocating a stack slot; every consumer was verified to accept it directly.
    if local_vector_only && let PackedResult::Vector(vector_result) = output {
        builder.transport.push_packed_vector(
            result.place,
            0,
            result_shape.byte_size,
            vector_result,
        );
        return Ok(());
    }
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        result.place,
        result_shape.byte_size,
        result_shape.alignment,
    );
    let destination = local_storage::address(builder, row, slot, 0, result_shape.byte_size, false)?;
    store_packed_result(
        builder,
        row,
        destination,
        result.place,
        result_shape.byte_size,
        output,
    )?;
    builder.transport.pointers.push((result.place, destination));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use selected_instructions::SelectedInstructionKind as Kind;
    use target::NativeTarget;

    #[test]
    fn addressable_packed_inputs_are_read_before_an_aliasing_store() {
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            with_builder(target, |builder, row| {
                let place = PlaceId::new(1).unwrap();
                let pointer = transport_register(builder, place, 0).unwrap();
                let other = transport_register(builder, place, 16).unwrap();
                let inputs = [
                    PackedInput::Memory {
                        pointer,
                        place,
                        offset: 0,
                        bytes: 16,
                    },
                    PackedInput::Memory {
                        pointer: other,
                        place,
                        offset: 16,
                        bytes: 16,
                    },
                ];
                let key = builder.constraints.packed_add_i16x8_reg.unwrap();
                let output = emit_register_operation(
                    builder,
                    row,
                    Kind::PackedAddI16x8Reg,
                    key,
                    &inputs,
                    true,
                )
                .unwrap();
                store_packed_result(builder, row, pointer, place, 16, output).unwrap();
                let [left, right, add, store] = builder.instructions.as_slice() else {
                    panic!("expected two loads, a register add and a store")
                };
                assert_eq!(left.kind, Kind::PackedLoad128 { byte_offset: 0 });
                assert_eq!(right.kind, left.kind);
                assert_eq!(add.kind, Kind::PackedAddI16x8Reg);
                for operand in &add.operands {
                    assert!(
                        builder
                            .payloads
                            .is_secret_register(operand.virtual_register)
                    );
                }
                assert!(!builder.payloads.is_secret_register(pointer));
                assert!(!builder.payloads.is_secret_register(other));
                assert_eq!(store.kind, Kind::PackedStore128 { byte_offset: 0 });
                assert_eq!(
                    left.operands[1].virtual_register,
                    add.operands[0].virtual_register
                );
                assert_eq!(
                    right.operands[1].virtual_register,
                    add.operands[1].virtual_register
                );
                assert_eq!(
                    add.operands[2].virtual_register,
                    store.operands[1].virtual_register
                );
                assert_eq!(store.operands[0].virtual_register, pointer);
                let accesses = &builder.transport.memory;
                assert_eq!(accesses.len(), 3);
                for (access, (instruction, offset, role)) in accesses.iter().zip([
                    (left.id, 0, SelectedMemoryAccessRole::ReadPlace),
                    (right.id, 16, SelectedMemoryAccessRole::ReadPlace),
                    (store.id, 0, SelectedMemoryAccessRole::WritePlace),
                ]) {
                    assert_eq!(access.instruction, instruction);
                    assert_eq!(access.role, role);
                    assert_eq!(access.byte_offset, offset);
                    assert_eq!(access.byte_count, 16);
                    assert_eq!(access.place, place);
                }
            });
        }
    }

    #[test]
    fn narrow_transfers_touch_only_the_declared_bytes() {
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            with_builder(target, |builder, row| {
                let place = PlaceId::new(1).unwrap();
                let pointer = transport_register(builder, place, 0).unwrap();
                for (bytes, load, store) in [
                    (
                        4,
                        Kind::PackedLoad32ZeroExtend { byte_offset: 0 },
                        Kind::PackedStore32 { byte_offset: 0 },
                    ),
                    (
                        8,
                        Kind::PackedLoad64ZeroExtend { byte_offset: 0 },
                        Kind::PackedStore64 { byte_offset: 0 },
                    ),
                ] {
                    let start = builder.instructions.len();
                    let reads = builder.transport.memory.len();
                    let input = PackedInput::Memory {
                        pointer,
                        place,
                        offset: 0,
                        bytes,
                    };
                    let widen = builder.constraints.packed_widen_u8x8_to_i16x8_reg.unwrap();
                    let PackedResult::Vector(wide) = emit_register_operation(
                        builder,
                        row,
                        Kind::PackedWidenU8x8ToI16x8Reg,
                        widen,
                        &[input],
                        false,
                    )
                    .unwrap() else {
                        panic!("expected a vector")
                    };
                    let narrow = builder
                        .constraints
                        .packed_narrow_i16x8_to_u8x8_saturating_reg
                        .unwrap();
                    let output = emit_register_operation(
                        builder,
                        row,
                        Kind::PackedNarrowI16x8ToU8x8SaturatingReg,
                        narrow,
                        &[PackedInput::Vector(wide)],
                        false,
                    )
                    .unwrap();
                    store_packed_result(builder, row, pointer, place, bytes, output).unwrap();
                    assert_eq!(builder.instructions.len(), start + 4);
                    assert_eq!(builder.instructions[start].kind, load);
                    assert_eq!(builder.instructions[start + 3].kind, store);
                    assert_eq!(builder.transport.memory.len(), reads + 2);
                    assert_eq!(builder.transport.memory[reads].byte_count, bytes);
                    assert_eq!(builder.transport.memory[reads + 1].byte_count, bytes);
                }
            });
        }
    }
}
