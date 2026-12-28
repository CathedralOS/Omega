// Lowers exact-extent byte copies into inline vector/GPR load-store chunks or bulk/streaming byte-copy instructions.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::{
    Written, footprint_at_origin,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, SelectedInstructionKind, SelectedInstructionProvenance, admits_memory_displacement,
    displaced_memory_pointer, transport_register,
};
use crate::instruction_selection::selection::extent_copy;
use crate::instruction_selection::selection::scalar_call_abi::load_transfer;
use selected_instructions::{SelectedMemoryAccessOrigin, VirtualRegisterId};
use semantic_vocabulary::{IntegerValue, PlaceId};

pub(crate) struct CopyEnd<'a> {
    pub(crate) place: PlaceId, // Originating structural place for memory-access provenance.
    pub(crate) pointer: VirtualRegisterId, // Base pointer register before `byte_offset`.
    pub(crate) byte_offset: u32, // Constant displacement from `pointer` to the copied extent.
    pub(crate) elements: &'a [legalized_operations::LegalizedRuntimeIndexOperand], // Runtime indices folded into `pointer`.
}

// Copies `byte_size` bytes inline using the widest target-admitted register width
// (64B ZMM on AVX-512F, 32B YMM on AVX/AVX2, 16B XMM/NEON, or 8B GPRs), delegating
// to `bulk` once `byte_size` exceeds `INLINE_MAX_BYTES`.
pub(crate) fn copy(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    provenance: SelectedInstructionProvenance,
    from: CopyEnd<'_>,
    to: CopyEnd<'_>,
    byte_size: u32,
) -> Result<(), SelectedInstructionError> {
    if byte_size > extent_copy::INLINE_MAX_BYTES {
        return bulk(builder, origin, provenance, from, to, byte_size, false);
    }
    let architecture = builder.environment.target().architecture;
    let proven_features = builder
        .wide_features
        .union(builder.x86_deployment_features.with_implied());
    let use_zmm =
        byte_size == 64 && extent_copy::allows_x86_vector512_copy(architecture, proven_features);
    let use_ymm = !use_zmm && extent_copy::allows_x86_vector256_copy(architecture, proven_features);
    let vector_bytes = if use_zmm { 64 } else { 32 };
    let vector_keys = (builder.allow_vector128_copy
        && byte_size >= extent_copy::VECTOR128_MIN_BYTES
        && (use_zmm || use_ymm))
        .then(|| {
            let keys = builder.constraints;
            if use_zmm {
                Some((keys.packed_load_512?, keys.packed_store_512?))
            } else {
                Some((keys.packed_load_256?, keys.packed_store_256?))
            }
        })
        .flatten();
    let vector128_keys = (builder.allow_vector128_copy
        && byte_size >= extent_copy::VECTOR128_MIN_BYTES
        && matches!(
            builder.environment.target().architecture,
            target::Architecture::Aarch64 | target::Architecture::X86_64
        ))
    .then(|| {
        Some((
            builder.constraints.packed_load_128?,
            builder.constraints.packed_store_128?,
        ))
    })
    .flatten();
    let max_width = if vector_keys.is_some() {
        vector_bytes
    } else if vector128_keys.is_some() {
        16
    } else {
        8
    };
    for (cursor, width) in extent_copy::chunks_with_max(byte_size, max_width) {
        let offset = from
            .byte_offset
            .checked_add(cursor)
            .ok_or_else(SelectedInstructionError::custody)?;
        let width_bytes = u32::from(width);
        let (input, displacement) = if admits_memory_displacement(builder, offset, width_bytes) {
            (from.pointer, offset)
        } else {
            displaced_memory_pointer(
                builder,
                from.place,
                from.pointer,
                offset,
                width_bytes,
                provenance.clone(),
            )?
        };
        if width_bytes == vector_bytes
            && let Some((load_key, store_key)) = vector_keys
        {
            let value = vector_transport_register(
                builder,
                load_key,
                from.place,
                offset,
                u16::from(width) * 8,
            )?;
            access(builder, origin, &from, cursor, vector_bytes, Written::None)?;
            builder.emit(
                if use_zmm {
                    SelectedInstructionKind::PackedLoad512 {
                        byte_offset: displacement,
                    }
                } else {
                    SelectedInstructionKind::PackedLoad256 {
                        byte_offset: displacement,
                    }
                },
                load_key,
                &[input, value],
                provenance.clone(),
            )?;
            let offset = to
                .byte_offset
                .checked_add(cursor)
                .ok_or_else(SelectedInstructionError::custody)?;
            let (output, displacement) =
                if admits_memory_displacement(builder, offset, vector_bytes) {
                    (to.pointer, offset)
                } else {
                    displaced_memory_pointer(
                        builder,
                        to.place,
                        to.pointer,
                        offset,
                        vector_bytes,
                        provenance.clone(),
                    )?
                };
            access(
                builder,
                origin,
                &to,
                cursor,
                vector_bytes,
                Written::Structural,
            )?;
            builder.emit(
                if use_zmm {
                    SelectedInstructionKind::PackedStore512 {
                        byte_offset: displacement,
                    }
                } else {
                    SelectedInstructionKind::PackedStore256 {
                        byte_offset: displacement,
                    }
                },
                store_key,
                &[output, value],
                provenance.clone(),
            )?;
            continue;
        }
        if width == 16
            && let Some((load128_key, store128_key)) = vector128_keys
        {
            let value = vector128_transport_register(builder, load128_key, from.place, offset)?;
            access(builder, origin, &from, cursor, 16, Written::None)?;
            builder.emit(
                SelectedInstructionKind::PackedLoad128 {
                    byte_offset: displacement,
                },
                load128_key,
                &[input, value],
                provenance.clone(),
            )?;
            let offset = to
                .byte_offset
                .checked_add(cursor)
                .ok_or_else(SelectedInstructionError::custody)?;
            let (output, displacement) = if admits_memory_displacement(builder, offset, 16) {
                (to.pointer, offset)
            } else {
                displaced_memory_pointer(
                    builder,
                    to.place,
                    to.pointer,
                    offset,
                    16,
                    provenance.clone(),
                )?
            };
            access(builder, origin, &to, cursor, 16, Written::Structural)?;
            builder.emit(
                SelectedInstructionKind::PackedStore128 {
                    byte_offset: displacement,
                },
                store128_key,
                &[output, value],
                provenance.clone(),
            )?;
            continue;
        }
        let value = transport_register(builder, from.place, offset)?;
        access(builder, origin, &from, cursor, width_bytes, Written::None)?;
        let (kind, key) = load_transfer(builder.constraints, width_bytes, displacement)
            .ok_or_else(SelectedInstructionError::custody)?;
        builder.emit(
            kind,
            key.ok_or_else(SelectedInstructionError::custody)?,
            &[input, value],
            provenance.clone(),
        )?;
        let offset = to
            .byte_offset
            .checked_add(cursor)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (output, displacement) = if admits_memory_displacement(builder, offset, width_bytes) {
            (to.pointer, offset)
        } else {
            displaced_memory_pointer(
                builder,
                to.place,
                to.pointer,
                offset,
                width_bytes,
                provenance.clone(),
            )?
        };
        access(
            builder,
            origin,
            &to,
            cursor,
            width_bytes,
            Written::Structural,
        )?;
        builder.emit_store(displacement, width, output, value, provenance.clone())?;
    }
    Ok(())
}

pub(crate) fn bulk(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    provenance: SelectedInstructionProvenance,
    from: CopyEnd<'_>,
    to: CopyEnd<'_>,
    byte_size: u32,
    streaming: bool,
) -> Result<(), SelectedInstructionError> {
    let source = if from.byte_offset == 0 {
        from.pointer
    } else {
        address(builder, &from, provenance.clone())?
    };
    let destination = if to.byte_offset == 0 {
        to.pointer
    } else {
        address(builder, &to, provenance.clone())?
    };
    // A streaming replacement of one or two vectors already has an exact extent. Keep the
    // source loads visible to vector promotion so a preceding producer can supply
    // the vector registers directly without spilling to memory and reloading as integers.
    if streaming
        && byte_size == 16
        && builder.allow_vector128_copy
        && let (Some(load), Some(store)) = (
            builder.constraints.packed_load_128,
            builder.constraints.packed_store_128_streaming,
        )
    {
        let value = vector128_transport_register(builder, load, from.place, from.byte_offset)?;
        access(builder, origin, &from, 0, 16, Written::None)?;
        builder.emit(
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load,
            &[source, value],
            provenance.clone(),
        )?;
        access(builder, origin, &to, 0, byte_size, Written::Structural)?;
        return builder.emit(
            SelectedInstructionKind::PackedStore128Streaming { byte_offset: 0 },
            store,
            &[destination, value],
            provenance,
        );
    }
    if streaming
        && byte_size == 32
        && builder.allow_vector128_copy
        && let (Some(load), Some(store)) = (
            builder.constraints.packed_load_128,
            builder.constraints.packed_store128_pair,
        )
    {
        let mut load_half = |offset: u32| {
            let input_offset = from
                .byte_offset
                .checked_add(offset)
                .ok_or_else(SelectedInstructionError::custody)?;
            let value = vector128_transport_register(builder, load, from.place, input_offset)?;
            access(builder, origin, &from, offset, 16, Written::None)?;
            builder.emit(
                SelectedInstructionKind::PackedLoad128 {
                    byte_offset: offset,
                },
                load,
                &[source, value],
                provenance.clone(),
            )?;
            Ok::<_, SelectedInstructionError>(value)
        };
        let lower = load_half(0)?;
        let upper = load_half(16)?;
        access(builder, origin, &to, 0, byte_size, Written::Structural)?;
        return builder.emit(
            SelectedInstructionKind::PackedStore128Pair {
                byte_offset: 0,
                streaming: true,
            },
            store,
            &[destination, lower, upper],
            provenance,
        );
    }
    if streaming
        && byte_size == 32
        && builder.allow_vector128_copy
        && let (Some(load), Some(store)) = (
            builder.constraints.packed_load_128,
            builder.constraints.packed_store_128_streaming,
        )
    {
        let mut load_half = |offset: u32| {
            let input_offset = from
                .byte_offset
                .checked_add(offset)
                .ok_or_else(SelectedInstructionError::custody)?;
            let value = vector128_transport_register(builder, load, from.place, input_offset)?;
            access(builder, origin, &from, offset, 16, Written::None)?;
            builder.emit(
                SelectedInstructionKind::PackedLoad128 {
                    byte_offset: offset,
                },
                load,
                &[source, value],
                provenance.clone(),
            )?;
            Ok::<_, SelectedInstructionError>(value)
        };
        let lower = load_half(0)?;
        let upper = load_half(16)?;
        access(builder, origin, &to, 0, 16, Written::Structural)?;
        builder.emit(
            SelectedInstructionKind::PackedStore128Streaming { byte_offset: 0 },
            store,
            &[destination, lower],
            provenance.clone(),
        )?;
        access(builder, origin, &to, 16, 16, Written::Structural)?;
        return builder.emit(
            SelectedInstructionKind::PackedStore128Streaming { byte_offset: 16 },
            store,
            &[destination, upper],
            provenance,
        );
    }
    let count = transport_register(builder, to.place, 0)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(byte_size)),
        count,
        provenance.clone(),
    )?;
    let (kind, key) = if streaming {
        (
            SelectedInstructionKind::StreamingCopy,
            builder.constraints.streaming_copy,
        )
    } else {
        (
            SelectedInstructionKind::CopyBytes,
            builder.constraints.copy_bytes,
        )
    };
    let key = key.ok_or_else(|| {
        SelectedInstructionError::custody_because(
            "exact extent copy has no admitted byte-copy form",
        )
    })?;
    let instruction = selected_instructions::SelectedInstructionId(
        builder
            .instructions
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let operands = extent_copy::bulk_operands(
        instruction,
        [source, destination, count],
        key,
        builder.catalog,
        &mut builder.registers,
    )?;
    access(builder, origin, &from, 0, byte_size, Written::None)?;
    access(builder, origin, &to, 0, byte_size, Written::Structural)?;
    builder.emit(kind, key, &operands, provenance)
}

pub(crate) fn vector256_transport_register(
    builder: &mut Builder<'_>,
    load_key: register_model::RegisterConstraintKey,
    place: PlaceId,
    byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    vector_transport_register(builder, load_key, place, byte_offset, 256)
}

pub(crate) fn vector128_transport_register(
    builder: &mut Builder<'_>,
    load128_key: register_model::RegisterConstraintKey,
    place: PlaceId,
    byte_offset: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    vector_transport_register(builder, load128_key, place, byte_offset, 128)
}

fn vector_transport_register(
    builder: &mut Builder<'_>,
    load_key: register_model::RegisterConstraintKey,
    place: PlaceId,
    byte_offset: u32,
    bits: u16,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let instruction = selected_instructions::SelectedInstructionId(
        builder
            .instructions
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let constraint_row = builder
        .catalog
        .catalog()
        .constraint(load_key)
        .ok_or(SelectedInstructionError::MissingConstraint(load_key))?;
    let class = constraint_row
        .operands
        .get(1)
        .ok_or_else(SelectedInstructionError::custody)?
        .class;
    let id = VirtualRegisterId(
        builder
            .registers
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let scalar_type = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, bits)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    builder
        .registers
        .push(selected_instructions::VirtualRegister {
            id,
            scalar_type,
            class,
            origin: selected_instructions::VirtualRegisterOrigin::AbiTransport {
                instruction,
                place,
                byte_offset,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    Ok(id)
}

fn address(
    builder: &mut Builder<'_>,
    end: &CopyEnd<'_>,
    provenance: SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if end.byte_offset == 0 {
        return Ok(end.pointer);
    }
    let address = transport_register(builder, end.place, end.byte_offset)?;
    builder.emit_address_offset(end.byte_offset, end.pointer, address, provenance)?;
    Ok(address)
}

fn access(
    builder: &mut Builder<'_>,
    origin: SelectedMemoryAccessOrigin,
    end: &CopyEnd<'_>,
    cursor: u32,
    byte_size: u32,
    written: Written,
) -> Result<(), SelectedInstructionError> {
    let offset = end
        .byte_offset
        .checked_add(cursor)
        .ok_or_else(SelectedInstructionError::custody)?;
    footprint_at_origin(
        builder,
        origin,
        end.place,
        offset,
        byte_size,
        end.elements,
        written,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use target::NativeTarget;

    #[test]
    fn streaming_pair_needs_exact_extent_vector_permission_and_target_support() {
        for (bytes, vectors, target, expected_kind) in [
            (
                32,
                true,
                NativeTarget::macos_arm64(),
                Some(SelectedInstructionKind::PackedStore128Pair {
                    byte_offset: 0,
                    streaming: true,
                }),
            ),
            (
                32,
                true,
                NativeTarget::linux_arm64(),
                Some(SelectedInstructionKind::PackedStore128Pair {
                    byte_offset: 0,
                    streaming: true,
                }),
            ),
            (
                16,
                true,
                NativeTarget::macos_arm64(),
                Some(SelectedInstructionKind::PackedStore128Streaming { byte_offset: 0 }),
            ),
            (
                16,
                true,
                NativeTarget::linux_arm64(),
                Some(SelectedInstructionKind::PackedStore128Streaming { byte_offset: 0 }),
            ),
            (16, false, NativeTarget::macos_arm64(), None),
            (32, false, NativeTarget::macos_arm64(), None),
        ] {
            with_builder(target, |builder, row| {
                builder.allow_vector128_copy = vectors;
                let mut endpoint = |index| {
                    let place = PlaceId::new(index).unwrap();
                    CopyEnd {
                        place,
                        pointer: transport_register(builder, place, 0).unwrap(),
                        byte_offset: 0,
                        elements: &[],
                    }
                };
                let source = endpoint(1);
                let destination = endpoint(2);
                bulk(
                    builder,
                    SelectedMemoryAccessOrigin::Operation(row.operation),
                    Default::default(),
                    source,
                    destination,
                    bytes,
                    true,
                )
                .unwrap();
                let instructions = &builder.instructions;
                match expected_kind {
                    Some(store_kind @ SelectedInstructionKind::PackedStore128Pair { .. }) => {
                        assert_eq!(instructions.len(), 3);
                        for (index, offset) in [0, 16].into_iter().enumerate() {
                            assert_eq!(
                                instructions[index].kind,
                                SelectedInstructionKind::PackedLoad128 {
                                    byte_offset: offset
                                }
                            );
                            assert_eq!(
                                instructions[index].operands[1].virtual_register,
                                instructions[2].operands[index + 1].virtual_register
                            );
                        }
                        assert_eq!(instructions[2].kind, store_kind);
                    }
                    Some(store_kind @ SelectedInstructionKind::PackedStore128Streaming { .. }) => {
                        assert_eq!(instructions.len(), 2);
                        assert_eq!(
                            instructions[0].kind,
                            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 }
                        );
                        assert_eq!(
                            instructions[0].operands[1].virtual_register,
                            instructions[1].operands[1].virtual_register
                        );
                        assert_eq!(instructions[1].kind, store_kind);
                    }
                    _ => {
                        assert_eq!(
                            instructions.last().unwrap().kind,
                            SelectedInstructionKind::StreamingCopy
                        );
                    }
                }
            });
        }
    }

    #[test]
    fn x86_inline_copy_gates_wide_vectors_on_deployment_features() {
        let run_inline_copy = |features: target::X86FeatureSet, byte_size: u32| {
            let mut selected_kinds = Vec::new();
            with_builder(NativeTarget::linux_x64(), |builder, row| {
                builder.allow_vector128_copy = true;
                builder.x86_deployment_features = features;
                let mut make_endpoint = |place_raw: u64| {
                    let place = PlaceId::new(place_raw).unwrap();
                    CopyEnd {
                        place,
                        pointer: transport_register(builder, place, 0).unwrap(),
                        byte_offset: 0,
                        elements: &[],
                    }
                };
                let source = make_endpoint(1);
                let destination = make_endpoint(2);
                copy(
                    builder,
                    SelectedMemoryAccessOrigin::Operation(row.operation),
                    Default::default(),
                    source,
                    destination,
                    byte_size,
                )
                .unwrap();
                selected_kinds = builder
                    .instructions
                    .iter()
                    .map(|instruction| instruction.kind)
                    .collect();
            });
            selected_kinds
        };

        for sse_features in [
            target::X86FeatureSet::EMPTY,
            target::X86FeatureSet::from_feature(target::X86TargetFeature::Sse4_1),
        ] {
            for byte_size in [32_u32, 64_u32] {
                let selected_kinds = run_inline_copy(sse_features, byte_size);
                assert!(
                    !selected_kinds.iter().any(|instruction_kind| matches!(
                        instruction_kind,
                        SelectedInstructionKind::PackedLoad256 { .. }
                            | SelectedInstructionKind::PackedStore256 { .. }
                            | SelectedInstructionKind::PackedLoad512 { .. }
                            | SelectedInstructionKind::PackedStore512 { .. }
                    )),
                    "SSE-only x86 inline copy of {byte_size} bytes must not emit YMM/ZMM forms: {selected_kinds:?}"
                );
                let load128_count = selected_kinds
                    .iter()
                    .filter(|instruction_kind| {
                        matches!(
                            instruction_kind,
                            SelectedInstructionKind::PackedLoad128 { .. }
                        )
                    })
                    .count();
                let store128_count = selected_kinds
                    .iter()
                    .filter(|instruction_kind| {
                        matches!(
                            instruction_kind,
                            SelectedInstructionKind::PackedStore128 { .. }
                        )
                    })
                    .count();
                assert_eq!(load128_count, (byte_size / 16) as usize);
                assert_eq!(store128_count, (byte_size / 16) as usize);
            }
        }

        for avx_features in [
            target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx),
            target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx2),
        ] {
            let selected_kinds = run_inline_copy(avx_features, 64);
            assert_eq!(
                selected_kinds
                    .iter()
                    .filter(|instruction_kind| {
                        matches!(
                            instruction_kind,
                            SelectedInstructionKind::PackedLoad256 { .. }
                        )
                    })
                    .count(),
                2
            );
            assert_eq!(
                selected_kinds
                    .iter()
                    .filter(|instruction_kind| {
                        matches!(
                            instruction_kind,
                            SelectedInstructionKind::PackedStore256 { .. }
                        )
                    })
                    .count(),
                2
            );
            assert!(!selected_kinds.iter().any(|instruction_kind| matches!(
                instruction_kind,
                SelectedInstructionKind::PackedLoad512 { .. }
                    | SelectedInstructionKind::PackedStore512 { .. }
            )));
        }

        let avx512_kinds = run_inline_copy(
            target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx512f),
            64,
        );
        assert_eq!(
            avx512_kinds
                .iter()
                .filter(|instruction_kind| {
                    matches!(
                        instruction_kind,
                        SelectedInstructionKind::PackedLoad512 { .. }
                    )
                })
                .count(),
            1
        );
        assert_eq!(
            avx512_kinds
                .iter()
                .filter(|instruction_kind| {
                    matches!(
                        instruction_kind,
                        SelectedInstructionKind::PackedStore512 { .. }
                    )
                })
                .count(),
            1
        );
    }
}
