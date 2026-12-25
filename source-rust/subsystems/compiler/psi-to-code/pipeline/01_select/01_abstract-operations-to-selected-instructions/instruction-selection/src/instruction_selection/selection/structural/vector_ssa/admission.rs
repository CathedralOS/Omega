// Vector SSA place-admission predicates for instructions, successors, terminators, and packed ops.

use super::super::aggregates::place_aliasing::PlaceAliasingFacts;
use super::super::scalars::packed_f32x8::is_f32x8_op;
use super::super::scalars::packed_int256::is_int256_op;
use super::super::{LegalizedScalarInstruction, LegalizedScalarInstructionKind, PlaceId};
use super::emission::avx2_packed_input_chunk_bytes;
use super::{CandidateKind, VectorSsaSpec};
use crate::instruction_selection::native_geometry::NativeFunction;
use legalized_operations::LegalizedScalarTerminator;
use selected_instructions::{MachineSemanticKind, SelectedConstraintKeys};
use semantic_vocabulary::OperationId;
use target::{Architecture, NativeTarget, X86FeatureSet, X86TargetFeature};
use terminal_psi::{RecordFieldValue, StructuralAccess};

pub(super) fn is_defining_mention(
    kind: CandidateKind,
    op: OperationId,
    place: PlaceId,
    place_aliasing: &PlaceAliasingFacts,
) -> bool {
    match kind {
        CandidateKind::PackedOp { def_op, .. }
        | CandidateKind::WrapperRecord { def_op, .. }
        | CandidateKind::WholeLeafCopy { def_op, .. }
        | CandidateKind::HomogeneousSplat { def_op, .. }
        | CandidateKind::Gpr64Pair { def_op, .. }
        | CandidateKind::ZeroedVector { def_op, .. }
        | CandidateKind::SharedRefAlias { def_op, .. } => op == def_op,
        CandidateKind::DeferredLocal { source_place, .. } => {
            place_aliasing.is_deferred_establish(op, place)
                || place_aliasing.is_deferred_store(op, place, source_place)
        }
        CandidateKind::BlockParameter { .. } | CandidateKind::EntryVector128 => false,
    }
}

pub(super) fn packed_op_uses_zmm(
    kind: &LegalizedScalarInstructionKind,
    features: X86FeatureSet,
) -> bool {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FBin, PackedFloatTernaryOperation as FTern,
        PackedIntegerBinaryOperation as IBin, PackedIntegerTernaryOperation as ITern,
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only 512-bit packed operations require AVX-512"
    )]
    match kind {
        LegalizedScalarInstructionKind::PackedFloatBinary {
            operation: FBin::AddF32x16 | FBin::MulF32x16,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatTernary {
            operation: FTern::FmaF32x16,
            ..
        } => features.contains(X86TargetFeature::Avx512f),
        LegalizedScalarInstructionKind::PackedIntegerTernary {
            operation: ITern::UsdotAddU8I8x64ToI32x16,
            ..
        } => features.contains(X86TargetFeature::Avx512Vnni),
        LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only 512-bit packed integer binary operations require AVX-512"
            )]
            let req = match operation {
                IBin::WrappingAddU16x32
                | IBin::WrappingSubU16x32
                | IBin::WrappingMulU16x32
                | IBin::SaturatingAddU16x32
                | IBin::SaturatingSubU16x32
                | IBin::MinU16x32
                | IBin::MaxU16x32
                | IBin::WrappingAddI8x64
                | IBin::WrappingSubI8x64
                | IBin::SaturatingAddI8x64
                | IBin::SaturatingSubI8x64
                | IBin::MinI8x64
                | IBin::MaxI8x64 => Some(X86TargetFeature::Avx512bw),
                IBin::BitAndU16x32
                | IBin::BitOrU16x32
                | IBin::BitXorU16x32
                | IBin::BitAndI64x8
                | IBin::BitOrI64x8
                | IBin::BitXorI64x8
                | IBin::WrappingAddI64x8
                | IBin::WrappingSubI64x8
                | IBin::BitAndI8x64
                | IBin::BitOrI8x64
                | IBin::BitXorI8x64 => Some(X86TargetFeature::Avx512f),
                _ => None,
            };
            req.is_some_and(|feature| features.contains(feature))
        }
        _ => false,
    }
}

pub(super) fn supports_materialize_zero(
    chunk_bytes: u32,
    constraints: &SelectedConstraintKeys,
) -> bool {
    let semantic = match chunk_bytes {
        16 => MachineSemanticKind::PackedMaterializeZero,
        32 => MachineSemanticKind::PackedMaterializeZero256,
        64 => MachineSemanticKind::PackedMaterializeZero512,
        _ => return false,
    };
    constraints.for_semantic(semantic).is_some()
}

pub(super) fn supports_broadcast_gpr(
    chunk_bytes: u32,
    lane_bytes: u8,
    features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
) -> bool {
    match chunk_bytes {
        16 => constraints
            .for_semantic(MachineSemanticKind::PackedBroadcastGpr)
            .is_some(),
        32 => {
            features.contains(X86TargetFeature::Avx2)
                && constraints
                    .for_semantic(MachineSemanticKind::PackedBroadcastGpr256)
                    .is_some()
        }
        64 => {
            features.contains(X86TargetFeature::Avx512f)
                && (lane_bytes >= 4 || features.contains(X86TargetFeature::Avx512bw))
                && constraints
                    .for_semantic(MachineSemanticKind::PackedBroadcastGpr512)
                    .is_some()
        }
        _ => false,
    }
}

pub(crate) fn argument_projects_vector_whole_zero(
    source: &NativeFunction<'_>,
    arg: &terminal_psi::StructuralArgument,
    expected_bytes: u32,
) -> bool {
    if argument_projects_whole_zero(source, arg, expected_bytes) {
        return true;
    }
    if matches!(
        arg.path.as_slice(),
        [terminal_psi::StructuralPathSegment::Referent]
    ) && let Some(root) =
        crate::instruction_selection::selection::reference_input::root_type(source, arg.place)
        && let Ok(decl) = source.geometry().declaration(root)
        && let terminal_psi::StructuralTypeShape::Reference {
            referent,
            access: StructuralAccess::SharedBorrow,
            ..
        } = decl.shape
        && source
            .geometry()
            .shape(referent)
            .is_ok_and(|s| s.byte_size == expected_bytes)
    {
        return true;
    }
    false
}

pub(crate) fn argument_projects_whole_zero(
    source: &NativeFunction<'_>,
    arg: &terminal_psi::StructuralArgument,
    expected_bytes: u32,
) -> bool {
    let Some(root) =
        crate::instruction_selection::selection::reference_input::root_type(source, arg.place)
    else {
        return false;
    };
    let Some(geom) = crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
        root,
        crate::instruction_selection::selection::arrival_parameter_input::parameter(source, arg.place),
        &arg.path,
        source.geometry(),
    ) else {
        return false;
    };
    if !geom.readable
        || geom.byte_offset != 0
        || !geom.pointer_slots.is_empty()
        || !geom.elements.is_empty()
    {
        return false;
    }
    let Some((_, selected)) =
        terminal_semantics::canonical_static_projection(source.geometry().iter(), root, &arg.path)
    else {
        return false;
    };
    source
        .geometry()
        .shape(selected.id)
        .is_ok_and(|s| s.byte_size == expected_bytes)
}

pub(super) fn terminator_structural_successors(
    terminator: &LegalizedScalarTerminator,
) -> Vec<&legalized_operations::LegalizedScalarSuccessor> {
    match terminator {
        LegalizedScalarTerminator::Jump { successor, .. } => vec![successor],
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => vec![when_true, when_false],
        LegalizedScalarTerminator::StructuralCase { .. }
        | LegalizedScalarTerminator::Return(_)
        | LegalizedScalarTerminator::ReturnCleanup { .. }
        | LegalizedScalarTerminator::InvokeNoNormal { .. }
        | LegalizedScalarTerminator::ExternalCompletion { .. }
        | LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit { .. } => Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn terminator_admits_vector_place(
    source: &NativeFunction<'_>,
    target_env: NativeTarget,
    terminator: &LegalizedScalarTerminator,
    place: PlaceId,
    spec: VectorSsaSpec,
    block_features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
    lookup: impl Fn(PlaceId) -> Option<(VectorSsaSpec, CandidateKind)>,
) -> bool {
    match terminator {
        LegalizedScalarTerminator::Jump { successor, .. } => {
            if !successor.cleanup_calls.is_empty() {
                return false;
            }
            successor_admits_vector_place(source, successor, place, spec, &lookup)
        }
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            if !when_true.cleanup_calls.is_empty() || !when_false.cleanup_calls.is_empty() {
                return false;
            }
            successor_admits_vector_place(source, when_true, place, spec, &lookup)
                && successor_admits_vector_place(source, when_false, place, spec, &lookup)
        }
        LegalizedScalarTerminator::Return(ret) => {
            let legalized_operations::LegalizedScalarReturnValue::Structural {
                source: ref return_source,
                ..
            } = ret.value
            else {
                return false;
            };
            if return_source.place() != place {
                return false;
            }
            let Some(placement) = source.call_plan.result.as_ref() else {
                return false;
            };
            if placement.shape.byte_size != spec.total_bytes {
                return false;
            }
            if crate::instruction_selection::selection::aggregate_result_input::indirect_result(
                placement,
            )
            .is_some()
            {
                return true;
            }
            if placement.shape.class == calling_conventions::ValueClass::Vector128 {
                return spec.chunk_bytes == 16
                    && !placement.locations.is_empty()
                    && placement.locations.iter().all(|location| {
                        matches!(
                            location,
                            calling_conventions::ValueLocation::Register {
                                value_byte_offset,
                                byte_size: 16,
                                ..
                            } if value_byte_offset % 16 == 0
                                && value_byte_offset.checked_add(16).is_some_and(|end| end <= spec.total_bytes)
                        )
                    });
            }
            let supports_gpr_extract = constraints.packed_to_gpr64.is_some()
                && constraints.packed_high_to_gpr64.is_some()
                && (target_env.architecture != Architecture::X86_64
                    || block_features.contains(X86TargetFeature::Avx));
            supports_gpr_extract
                && spec.chunk_bytes == 16
                && !placement.locations.is_empty()
                && placement.locations.iter().all(|location| {
                    matches!(
                        location,
                        calling_conventions::ValueLocation::Register {
                            value_byte_offset,
                            byte_size: 8,
                            ..
                        } if value_byte_offset % 8 == 0
                            && value_byte_offset.checked_add(8).is_some_and(|end| end <= spec.total_bytes)
                    )
                })
        }
        LegalizedScalarTerminator::ReturnCleanup { .. }
        | LegalizedScalarTerminator::StructuralCase { .. }
        | LegalizedScalarTerminator::InvokeNoNormal { .. }
        | LegalizedScalarTerminator::ExternalCompletion { .. }
        | LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit { .. } => false,
    }
}

pub(super) fn successor_admits_vector_place(
    source: &NativeFunction<'_>,
    successor: &legalized_operations::LegalizedScalarSuccessor,
    place: PlaceId,
    spec: VectorSsaSpec,
    lookup: &impl Fn(PlaceId) -> Option<(VectorSsaSpec, CandidateKind)>,
) -> bool {
    for binding in &successor.structural_bindings {
        if binding.semantic.argument.place != place {
            continue;
        }
        if !binding.indices.is_empty()
            || !argument_projects_whole_zero(source, &binding.semantic.argument, spec.total_bytes)
        {
            return false;
        }
        let Some((param_spec, CandidateKind::BlockParameter { .. })) =
            lookup(binding.semantic.parameter)
        else {
            return false;
        };
        if param_spec != spec {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
pub(super) fn instruction_admits_vector_place(
    source: &NativeFunction<'_>,
    target_env: NativeTarget,
    inst: &LegalizedScalarInstruction,
    place: PlaceId,
    spec: VectorSsaSpec,
    block_features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
    place_aliasing: &PlaceAliasingFacts,
    has_view_length: &impl Fn(PlaceId) -> bool,
    lookup: impl Fn(PlaceId) -> Option<(VectorSsaSpec, CandidateKind)>,
) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "fail closed on all other legalized instruction consumers"
    )]
    match &inst.kind {
        LegalizedScalarInstructionKind::ReleaseReference { .. }
        | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. } => true,

        LegalizedScalarInstructionKind::ElementViewLength {
            source: src,
            length_byte_offset,
            ..
        }
        | LegalizedScalarInstructionKind::ByteSequenceLength {
            source: src,
            length_byte_offset,
            ..
        } => {
            *length_byte_offset == 8
                && src.path.is_empty()
                && src.place == place
                && has_view_length(place)
        }

        LegalizedScalarInstructionKind::EstablishReference { result, .. }
        | LegalizedScalarInstructionKind::EstablishElementView { result, .. }
        | LegalizedScalarInstructionKind::ElementViewSubslice { result, .. }
        | LegalizedScalarInstructionKind::ByteSequenceSubslice { result, .. }
        | LegalizedScalarInstructionKind::ElementViewFixedArray { result, .. } => {
            if let Some((res_spec, CandidateKind::SharedRefAlias { source_place, .. })) =
                lookup(result.place)
            {
                source_place == place && res_spec == spec
            } else {
                false
            }
        }

        LegalizedScalarInstructionKind::EstablishRecord {
            result,
            fields,
            shape,
            ..
        } => {
            if result.place == place {
                return false;
            }
            if fields.len() != 1 || shape.byte_size != spec.total_bytes {
                return false;
            }
            let Some(record_fields) =
                crate::instruction_selection::selection::record_input::fields(source, inst)
            else {
                return false;
            };
            let [(offset, field_shape, _)] = record_fields.as_slice() else {
                return false;
            };
            if *offset != 0 || field_shape.byte_size != spec.total_bytes {
                return false;
            }
            lookup(result.place).is_some_and(|(res_spec, _)| res_spec == spec)
                && matches!(
                    &fields[0].value,
                    RecordFieldValue::Structural(arg)
                        if arg.place == place
                            && arg.access == StructuralAccess::Owned
                            && arg.path.is_empty()
                )
        }

        LegalizedScalarInstructionKind::StructuralLeafCopy {
            result,
            source: src,
            byte_offset,
            shape,
            indices,
            path,
            ..
        } => {
            result.place != place
                && *src == place
                && *byte_offset == 0
                && indices.is_empty()
                && lookup(result.place).is_some_and(|(res_spec, res_kind)| {
                    res_spec == spec
                        && (shape.byte_size == spec.total_bytes
                            || matches!(
                                res_kind,
                                CandidateKind::SharedRefAlias { source_place, .. }
                                    if source_place == place
                            ))
                })
                && matches!(
                    path,
                    operation_operands::structural_stores::StructuralCopyPath::Ordinary(p)
                        if p.is_empty()
                            || p.iter()
                                .all(|seg| matches!(seg, terminal_psi::StructuralPathSegment::Field(_)))
                )
        }

        LegalizedScalarInstructionKind::StoreStructuralField {
            streaming,
            destination,
            value,
            shape,
            indices,
            ..
        } => {
            if *streaming || *value != place || destination.place() == place {
                return false;
            }
            if shape.byte_size != spec.total_bytes {
                return false;
            }
            if place_aliasing.is_deferred_store(inst.operation, destination.place(), place) {
                return indices.is_empty()
                    && lookup(destination.place()).is_some_and(|(dst_spec, _)| dst_spec == spec);
            }
            // Non-deferred store into a memory-backed place / slice (`store_slice` / `store`):
            // allowed as long as `destination` is NOT itself a promoted vector SSA place.
            lookup(destination.place()).is_none()
        }

        LegalizedScalarInstructionKind::PackedIntegerUnary {
            result,
            source: input,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            source: input,
            ..
        } => {
            result.place != place
                && packed_op_admits_vector_input(
                    source,
                    target_env,
                    inst,
                    input,
                    place,
                    spec,
                    block_features,
                    constraints,
                )
        }

        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result,
            left,
            right,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatBinary {
            result,
            left,
            right,
            ..
        } => {
            result.place != place
                && (left.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        left,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
                && (right.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        right,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
        }

        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result, a, b, c, ..
        }
        | LegalizedScalarInstructionKind::PackedFloatTernary {
            result, a, b, c, ..
        } => {
            result.place != place
                && (a.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        a,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
                && (b.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        b,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
                && (c.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        inst,
                        c,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
        }

        LegalizedScalarInstructionKind::Call(call) => {
            if spec.total_bytes != 16 || spec.chunk_bytes != 16 {
                return false;
            }
            if call
                .structural_result
                .as_ref()
                .is_some_and(|result| result.place == place)
            {
                return false;
            }
            if call.descriptor_origins.iter().any(|origin| match origin {
                target_vocabulary::LegalizedDescriptorOrigin::Argument {
                    source: origin_argument,
                    ..
                } => origin_argument.place == place,
                target_vocabulary::LegalizedDescriptorOrigin::Literal {
                    place: origin_place,
                    ..
                } => *origin_place == place,
                target_vocabulary::LegalizedDescriptorOrigin::Empty
                | target_vocabulary::LegalizedDescriptorOrigin::Opaque => false,
            }) {
                return false;
            }
            let mut matched_argument = false;
            for (argument_index, argument) in call.arguments.iter().enumerate() {
                let target_vocabulary::LegalizedScalarArgument::Structural {
                    semantic,
                    target,
                    indices,
                } = argument
                else {
                    continue;
                };
                if semantic.place != place && target.place != place {
                    continue;
                }
                matched_argument = true;
                if semantic.place != place
                    || target.place != place
                    || semantic.access != StructuralAccess::Owned
                    || target.access != StructuralAccess::Owned
                    || !semantic.path.is_empty()
                    || !target.path.is_empty()
                    || !indices.is_empty()
                    || target.source_byte_offset != 0
                    || target.shape.byte_size != 16
                    || target.destination.shape.byte_size != 16
                    || target.destination.shape.class != calling_conventions::ValueClass::Vector128
                    || target.shape.alignment != target.destination.shape.alignment
                    || !matches!(
                        target.source,
                        target_vocabulary::TargetStructuralArgumentSource::StructuralHome { .. }
                            | target_vocabulary::TargetStructuralArgumentSource::BlockParameter { .. }
                            | target_vocabulary::TargetStructuralArgumentSource::Placement(_)
                    )
                    || !matches!(
                        target.destination.locations.as_slice(),
                        [calling_conventions::ValueLocation::Register {
                            value_byte_offset: 0,
                            byte_size: 16,
                            ..
                        }]
                    )
                    || call.access_bindings.iter().any(|binding| {
                        usize::try_from(binding.argument_index) == Ok(argument_index)
                    })
                {
                    return false;
                }
            }
            matched_argument
        }

        // Fail closed on every other consumer (calls, mutable borrows, partial reads,
        // element projections, foreign calls, atomics, etc.).
        LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
        | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. } => {
            let Some((read_place, byte_offset, pointer_slots)) =
                crate::instruction_selection::selection::primitive_local_input::read_geometry(
                    source, inst,
                )
            else {
                return false;
            };
            let indices_empty =
                if let LegalizedScalarInstructionKind::PrimitiveScalarRead { indices, .. } =
                    &inst.kind
                {
                    indices.is_empty()
                } else {
                    true
                };
            let Some(def) = inst.result else {
                return false;
            };
            let Some(shape) =
                calling_conventions::terminal_layout::register_storage_shape(def.scalar_type)
            else {
                return false;
            };
            let Some(codec) =
                crate::instruction_selection::selection::primitive_local_input::read_storage_codec(
                    source, inst,
                )
            else {
                return false;
            };
            let Some(canonical) =
                runtime_abi::ScalarStorageCodec::from_scalar(def.scalar_type.as_checking())
            else {
                return false;
            };
            if codec != canonical || matches!(codec.byte_size(), 3 | 5 | 6 | 7) {
                return false;
            }
            let chunk_index = byte_offset / spec.chunk_bytes;
            let offset_in_chunk = byte_offset % spec.chunk_bytes;
            let has_store = match spec.chunk_bytes {
                16 => constraints.packed_store_128.is_some(),
                32 => constraints.packed_store_256.is_some(),
                64 => constraints.packed_store_512.is_some(),
                _ => false,
            };
            read_place == place
                && pointer_slots.is_empty()
                && indices_empty
                && has_store
                && usize::try_from(chunk_index).is_ok_and(|idx| idx < spec.chunk_count())
                && offset_in_chunk
                    .checked_add(shape.byte_size)
                    .is_some_and(|end| end <= spec.chunk_bytes)
                && crate::instruction_selection::selection::scalar_call_abi::load_transfer(
                    constraints,
                    shape.byte_size,
                    offset_in_chunk,
                )
                .and_then(|(_, key)| key)
                .is_some()
        }

        _ => false,
    }
}

pub(super) fn packed_op_admits_vector_input(
    source: &NativeFunction<'_>,
    target_env: NativeTarget,
    inst: &LegalizedScalarInstruction,
    arg: &terminal_psi::StructuralArgument,
    place: PlaceId,
    spec: VectorSsaSpec,
    block_features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
) -> bool {
    if arg.place != place || arg.access != StructuralAccess::SharedBorrow {
        return false;
    }
    if !argument_projects_vector_whole_zero(source, arg, spec.total_bytes) {
        return false;
    }
    if is_int256_op(&inst.kind) {
        // 64B ZMM ops expect 64B chunks; AVX2 ops expect 32B chunks except
        // 16B-input widen/concat/f16 ops (16B chunks), MovemaskU8x32 (32B when
        // `packed_movemask_u8x32_reg` is present, else 16B), and memory-only ops.
        let uses_zmm = packed_op_uses_zmm(&inst.kind, block_features);
        if uses_zmm {
            return spec.chunk_bytes == 64;
        }
        if constraints.packed_load_256.is_some() {
            return avx2_packed_input_chunk_bytes(
                &inst.kind,
                constraints.packed_movemask_u8x32_reg.is_some(),
            ) == Some(spec.chunk_bytes);
        }
        let has_widen_high_u8x16 = constraints
            .for_semantic(MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg)
            .is_some();
        if matches!(
            inst.kind,
            LegalizedScalarInstructionKind::PackedIntegerUnary {
                operation: semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x8ToI32x8,
                ..
            } | LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: semantic_vocabulary::PackedIntegerBinaryOperation::PermuteVarI32x8
                    | semantic_vocabulary::PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16,
                ..
            }
        ) || (!has_widen_high_u8x16
            && matches!(
                inst.kind,
                LegalizedScalarInstructionKind::PackedIntegerUnary {
                    operation: semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x16ToI16x16
                        | semantic_vocabulary::PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16
                        | semantic_vocabulary::PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16,
                    ..
                }
            ))
            || (matches!(
                inst.kind,
                LegalizedScalarInstructionKind::PackedFloatUnary {
                    operation: semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x8ToF32x8,
                    ..
                }
            ) && constraints
                .for_semantic(MachineSemanticKind::PackedConvertF16x8ToF32x8Reg)
                .is_none())
        {
            return false;
        }
        return spec.chunk_bytes == 16;
    }
    if is_f32x8_op(&inst.kind) {
        let uses_zmm = packed_op_uses_zmm(&inst.kind, block_features);
        if uses_zmm {
            return spec.chunk_bytes == 64;
        }
        if constraints.packed_load_256.is_some() {
            return avx2_packed_input_chunk_bytes(
                &inst.kind,
                constraints.packed_movemask_u8x32_reg.is_some(),
            ) == Some(spec.chunk_bytes);
        }
        return spec.chunk_bytes == 16
            && !matches!(
                inst.kind,
                LegalizedScalarInstructionKind::PackedFloatUnary {
                    operation: semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8
                        | semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8,
                    ..
                }
            );
    }
    // 128-bit packed op in `packed_integer.rs`:
    spec.total_bytes == 16
        && spec.chunk_bytes == 16
        && super::super::scalars::packed_primitive_map::packed_consumer_admits_vector(
            source,
            inst,
            place,
            16,
            constraints,
            target_env,
        )
}
