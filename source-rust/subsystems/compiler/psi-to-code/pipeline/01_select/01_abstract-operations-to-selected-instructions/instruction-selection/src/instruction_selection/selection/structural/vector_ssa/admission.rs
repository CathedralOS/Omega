// Vector SSA place-admission predicates for instructions, successors, terminators, and packed ops.

use super::super::aggregates::place_aliasing::PlaceAliasingFacts;
use super::super::scalars::packed_f32x8::is_f32x8_op;
use super::super::scalars::packed_int256::is_int256_op;
use super::super::{LegalizedScalarInstruction, LegalizedScalarInstructionKind, PlaceId};
use super::emission::avx2_packed_input_chunk_bytes;
use super::{CandidateKind, MAX_VECTOR_CHUNKS, VectorSsaSpec};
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
        | CandidateKind::MultiFieldVectorRecord { def_op, .. }
        | CandidateKind::LeafCopy { def_op, .. }
        | CandidateKind::MemoryLeafLoad { def_op, .. }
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

pub(super) fn vector_slice_compatible(
    source_spec: VectorSsaSpec,
    slice_spec: VectorSsaSpec,
    byte_offset: u32,
) -> bool {
    source_spec.chunk_bytes == slice_spec.chunk_bytes
        && byte_offset.is_multiple_of(source_spec.chunk_bytes)
        && byte_offset
            .checked_add(slice_spec.total_bytes)
            .is_some_and(|slice_end| slice_end <= source_spec.total_bytes)
}

pub(super) fn ordinary_vector_leaf_copy_path(
    path: &operation_operands::structural_stores::StructuralCopyPath,
) -> bool {
    match path {
        operation_operands::structural_stores::StructuralCopyPath::Ordinary(segments) => {
            segments.is_empty()
                || segments
                    .iter()
                    .all(|segment| matches!(segment, terminal_psi::StructuralPathSegment::Field(_)))
                || (matches!(
                    segments.first(),
                    Some(terminal_psi::StructuralPathSegment::Referent)
                ) && segments[1..].iter().all(|segment| {
                    matches!(segment, terminal_psi::StructuralPathSegment::Field(_))
                }))
        }
        operation_operands::structural_stores::StructuralCopyPath::Case(_) => false,
    }
}

pub(super) fn element_view_stride(
    source: &NativeFunction<'_>,
    view_type: semantic_vocabulary::StructuralTypeId,
) -> Option<u64> {
    let declaration = source.geometry().declaration(view_type).ok()?;
    let terminal_psi::StructuralTypeShape::ElementView { element, .. } = declaration.shape else {
        return None;
    };
    let element_shape = source.geometry().shape(element).ok()?;
    let stride =
        crate::instruction_selection::structural_inputs::structural_reference_input::align(
            element_shape.byte_size,
            element_shape.alignment,
        )?;
    (stride > 0).then_some(u64::from(stride))
}

pub(super) fn projected_element_view_window(
    source: &NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
) -> Option<(u32, u32)> {
    let root_type = crate::instruction_selection::selection::reference_input::root_type(
        source,
        argument.place,
    )?;
    let geometry =
        crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
            root_type,
            crate::instruction_selection::selection::arrival_parameter_input::parameter(
                source,
                argument.place,
            ),
            &argument.path,
            source.geometry(),
        )?;
    if !geometry.readable || !geometry.elements.is_empty() {
        return None;
    }
    let referent_field_path = matches!(
        argument.path.first(),
        Some(terminal_psi::StructuralPathSegment::Referent)
    ) && argument.path[1..]
        .iter()
        .all(|segment| matches!(segment, terminal_psi::StructuralPathSegment::Field(_)));
    if !(geometry.pointer_slots.is_empty()
        || (referent_field_path && geometry.pointer_slots.len() == 1))
    {
        return None;
    }
    let selected_id = terminal_semantics::runtime_structural_copy_type(
        source.geometry().iter(),
        root_type,
        &argument.path,
        None,
    )?;
    let selected_shape = source.geometry().shape(selected_id).ok()?;
    Some((geometry.byte_offset, selected_shape.byte_size))
}

pub(super) fn multi_field_vector_record_sources(
    source: &NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    spec: VectorSsaSpec,
) -> Option<([PlaceId; MAX_VECTOR_CHUNKS], usize)> {
    let LegalizedScalarInstructionKind::EstablishRecord { fields, shape, .. } = &row.kind else {
        return None;
    };
    let chunk_count = spec.chunk_count();
    if shape.byte_size != spec.total_bytes
        || chunk_count <= 1
        || chunk_count > MAX_VECTOR_CHUNKS
        || fields.len() != chunk_count
    {
        return None;
    }
    let record_fields = crate::instruction_selection::selection::record_input::fields(source, row)?;
    if record_fields.len() != chunk_count {
        return None;
    }
    let placeholder = PlaceId::new(1)?;
    let mut ordered_sources = [placeholder; MAX_VECTOR_CHUNKS];
    let mut covered_mask = 0u8;
    for (field_init, &(field_offset, field_shape, _)) in fields.iter().zip(record_fields.iter()) {
        if field_shape.byte_size != spec.chunk_bytes
            || !field_offset.is_multiple_of(spec.chunk_bytes)
        {
            return None;
        }
        let chunk_index = usize::try_from(field_offset / spec.chunk_bytes).ok()?;
        if chunk_index >= chunk_count || (covered_mask & (1u8 << chunk_index)) != 0 {
            return None;
        }
        let RecordFieldValue::Structural(field_argument) = &field_init.value else {
            return None;
        };
        if field_argument.access != StructuralAccess::Owned || !field_argument.path.is_empty() {
            return None;
        }
        ordered_sources[chunk_index] = field_argument.place;
        covered_mask |= 1u8 << chunk_index;
    }
    let expected_mask = (1u8 << chunk_count) - 1;
    (covered_mask == expected_mask).then_some((ordered_sources, chunk_count))
}

pub(crate) fn argument_projects_vector_chunk_bytes(
    source: &NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
    expected_chunk_bytes: u32,
) -> bool {
    if argument_projects_vector_whole_zero(source, argument, expected_chunk_bytes) {
        return true;
    }
    let Some((byte_offset, selected_bytes)) = projected_element_view_window(source, argument)
    else {
        return false;
    };
    selected_bytes == expected_chunk_bytes && byte_offset.is_multiple_of(expected_chunk_bytes)
}

fn argument_projects_vector_chunk(
    source: &NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
    spec: VectorSsaSpec,
    expected_chunk_bytes: u32,
) -> bool {
    if spec.total_bytes == expected_chunk_bytes
        && argument_projects_vector_whole_zero(source, argument, expected_chunk_bytes)
    {
        return true;
    }
    let Some((byte_offset, selected_bytes)) = projected_element_view_window(source, argument)
    else {
        return false;
    };
    selected_bytes == expected_chunk_bytes
        && byte_offset.is_multiple_of(spec.chunk_bytes)
        && byte_offset
            .checked_add(selected_bytes)
            .is_some_and(|chunk_end| chunk_end <= spec.total_bytes)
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
            if let Some((
                res_spec,
                CandidateKind::SharedRefAlias {
                    source_place,
                    byte_offset,
                    ..
                },
            )) = lookup(result.place)
            {
                source_place == place && vector_slice_compatible(spec, res_spec, byte_offset)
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
            if fields.len() == 1 && shape.byte_size == spec.total_bytes {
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
                return lookup(result.place).is_some_and(|(res_spec, _)| res_spec == spec)
                    && matches!(
                        &fields[0].value,
                        RecordFieldValue::Structural(arg)
                            if arg.place == place
                                && arg.access == StructuralAccess::Owned
                                && arg.path.is_empty()
                    );
            }
            if let Some((
                res_spec,
                CandidateKind::MultiFieldVectorRecord {
                    field_count,
                    field_sources,
                    ..
                },
            )) = lookup(result.place)
            {
                let count = usize::from(field_count);
                return spec.total_bytes == res_spec.chunk_bytes
                    && spec.chunk_bytes == res_spec.chunk_bytes
                    && shape.byte_size == res_spec.total_bytes
                    && fields.len() == count
                    && field_sources[..count].contains(&place)
                    && fields.iter().all(|field_init| {
                        matches!(
                            &field_init.value,
                            RecordFieldValue::Structural(field_argument)
                                if field_argument.access == StructuralAccess::Owned
                                    && field_argument.path.is_empty()
                        )
                    });
            }
            false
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
                && indices.is_empty()
                && lookup(result.place).is_some_and(|(res_spec, res_kind)| {
                    vector_slice_compatible(spec, res_spec, *byte_offset)
                        && (shape.byte_size == res_spec.total_bytes
                            || (*byte_offset == 0
                                && matches!(
                                    res_kind,
                                    CandidateKind::SharedRefAlias {
                                        source_place,
                                        byte_offset: 0,
                                        ..
                                    } if source_place == place && res_spec == spec
                                )))
                })
                && ordinary_vector_leaf_copy_path(path)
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
    if is_int256_op(&inst.kind) {
        if !argument_projects_vector_whole_zero(source, arg, spec.total_bytes) {
            return false;
        }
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
        if !argument_projects_vector_whole_zero(source, arg, spec.total_bytes) {
            return false;
        }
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
    // 128-bit packed op in `packed_integer.rs`: admit either a whole 16-byte
    // vector or a chunk-aligned 16-byte field projection inside a multi-chunk
    // (32/48/64-byte) 16-byte-chunked vector record.
    spec.chunk_bytes == 16
        && argument_projects_vector_chunk(source, arg, spec, 16)
        && super::super::scalars::packed_primitive_map::packed_consumer_admits_vector(
            source,
            inst,
            place,
            16,
            constraints,
            target_env,
        )
}
