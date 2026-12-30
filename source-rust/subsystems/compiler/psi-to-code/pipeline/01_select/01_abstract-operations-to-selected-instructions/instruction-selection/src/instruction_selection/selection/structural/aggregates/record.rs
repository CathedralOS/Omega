// Record establishment lowering: pooled byte literals, single-field wrapper aliasing,
// register-fragment packing, direct indirect-return construction, and covered-range zero-initialization.

use super::super::encoded_scalar::{backing_address, constant_codec};
use super::super::{
    Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind, PlaceId,
    SelectedInstructionProvenance, SelectedMemoryAccessRole, VirtualRegisterId, memory,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::ValueId;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::local_storage;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    scalar_field_codec, scalar_field_fragments,
};
pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let fields = crate::instruction_selection::selection::record_input::fields(
        source,
        Some(&row.kind),
        row.result,
    )
    .ok_or_else(|| invalid())?;
    let LegalizedScalarInstructionKind::EstablishRecord {
        result,
        fields: initializers,
        shape,
        ..
    } = &row.kind
    else {
        return Err(invalid());
    };
    if let Some(literal) = builder
        .publication
        .and_then(|publication| publication.byte_literal(row.operation))
    {
        let byte_size =
            usize::try_from(shape.byte_size).map_err(|_| SelectedInstructionError::custody())?;
        if literal.place != result.place
            || literal.bytes.len() != byte_size
            || usize::from(literal.alignment) < usize::from(shape.alignment)
        {
            return Err(SelectedInstructionError::custody());
        }
        let pointer = transport_register(builder, result.place, 0)?;
        let key = builder
            .constraints
            .byte_literal_image_address
            .ok_or_else(SelectedInstructionError::custody)?;
        let image_provenance = super::super::provenance_for(builder, row);
        builder.emit(
            selected_instructions::SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
                    operation: row.operation,
                    place: result.place,
                },
            },
            key,
            &[pointer],
            image_provenance,
        )?;
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    }
    if initializers.is_empty()
        && builder
            .transport
            .place_aliasing
            .is_direct_zero_store_establish(row.operation, result.place)
    {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().cloned());
        return Ok(());
    }
    if let Some(vec_spec) = builder.transport.vector_ssa.spec(result.place)
        && shape.byte_size == vec_spec.total_bytes
        && let [(offset, field_shape, _)] = fields.as_slice()
        && *offset == 0
        && field_shape.byte_size == shape.byte_size
        && let [initializer] = initializers.as_ref()
        && let terminal_psi::RecordFieldValue::Structural(arg) = &initializer.value
        && arg.access == terminal_psi::StructuralAccess::Owned
        && arg.path.is_empty()
    {
        if builder
            .transport
            .forward_packed_vectors(arg.place, result.place)
        {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
            return Ok(());
        }
        let projected = super::leaf_copy::project_operand(source, row, builder, arg, &[])?;
        if let Some(pointer) = projected.pointer {
            let load_prov = super::super::provenance_for(builder, row);
            super::super::vector_ssa::emit_load_into_packed_vectors(
                builder,
                crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(row),
                load_prov,
                super::leaf_copy::CopyEnd {
                    place: arg.place,
                    pointer,
                    byte_offset: projected.byte_offset,
                    elements: projected.indices,
                },
                result.place,
                vec_spec,
            )?;
            return Ok(());
        }
    }
    if let Some(vec_spec) = builder.transport.vector_ssa.spec(result.place)
        && shape.byte_size == vec_spec.total_bytes
        && fields.len() == vec_spec.chunk_count()
        && fields.len() > 1
        && fields.len() == initializers.len()
        && fields.len() <= super::super::vector_ssa::MAX_VECTOR_CHUNKS
    {
        let mut field_entries: [Option<(u32, &terminal_psi::StructuralArgument)>;
            super::super::vector_ssa::MAX_VECTOR_CHUNKS] =
            [None; super::super::vector_ssa::MAX_VECTOR_CHUNKS];
        let mut all_fields_valid = true;
        for (initializer, &(field_offset, field_shape, _)) in initializers.iter().zip(fields.iter())
        {
            if field_shape.byte_size != vec_spec.chunk_bytes
                || !field_offset.is_multiple_of(vec_spec.chunk_bytes)
            {
                all_fields_valid = false;
                break;
            }
            let chunk_index = (field_offset / vec_spec.chunk_bytes) as usize;
            let terminal_psi::RecordFieldValue::Structural(field_argument) = &initializer.value
            else {
                all_fields_valid = false;
                break;
            };
            if chunk_index >= fields.len()
                || field_entries[chunk_index].is_some()
                || field_argument.access != terminal_psi::StructuralAccess::Owned
                || !field_argument.path.is_empty()
            {
                all_fields_valid = false;
                break;
            }
            field_entries[chunk_index] = Some((field_offset, field_argument));
        }
        if all_fields_valid
            && field_entries[..fields.len()]
                .iter()
                .all(|entry| entry.is_some())
        {
            let instructions_before = builder.instructions.len();
            let single_chunk_spec = super::super::vector_ssa::VectorSsaSpec {
                total_bytes: vec_spec.chunk_bytes,
                chunk_bytes: vec_spec.chunk_bytes,
            };
            let mut assembled_chunks: [(u32, VirtualRegisterId);
                super::super::vector_ssa::MAX_VECTOR_CHUNKS] =
                [(0, VirtualRegisterId(0)); super::super::vector_ssa::MAX_VECTOR_CHUNKS];
            for (chunk_index, entry) in field_entries[..fields.len()].iter().enumerate() {
                let (field_offset, field_argument) = entry.ok_or_else(invalid)?;
                let chunk_register = if let Some(existing_register) = builder
                    .transport
                    .packed_vector_chunk(field_argument.place, 0, vec_spec.chunk_bytes)
                {
                    existing_register
                } else {
                    let projected = super::leaf_copy::project_operand(
                        source,
                        row,
                        builder,
                        field_argument,
                        &[],
                    )?;
                    let pointer = projected.pointer.ok_or_else(invalid)?;
                    let load_provenance = if builder.instructions.len() == instructions_before {
                        super::super::provenance_for(builder, row)
                    } else {
                        SelectedInstructionProvenance::default()
                    };
                    let loaded_chunks = super::super::vector_ssa::load_chunks_from_memory(
                        builder,
                        crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(row),
                        load_provenance,
                        field_argument.place,
                        pointer,
                        projected.byte_offset,
                        single_chunk_spec,
                    )?;
                    loaded_chunks[0]
                };
                assembled_chunks[chunk_index] = (field_offset, chunk_register);
            }
            for &(field_offset, chunk_register) in &assembled_chunks[..fields.len()] {
                builder.transport.push_packed_vector(
                    result.place,
                    field_offset,
                    vec_spec.chunk_bytes,
                    chunk_register,
                );
            }
            if builder.instructions.len() == instructions_before {
                builder
                    .pending_provenance
                    .extend_operations([row.operation]);
                builder
                    .pending_provenance
                    .extend_work(row.work.iter().cloned());
            }
            return Ok(());
        }
    }
    // A single-field zero-offset wrapper record whose field covers the entire
    // record with compatible alignment reuses its immutable source pointer
    // directly instead of allocating a new stack slot and copying the bytes.
    if shape.byte_size > 0
        && result.claims.is_empty()
        && result.qualification_establishments.is_empty()
        && matches!(
            result.multiplicity,
            terminal_psi::StructuralMultiplicity::Unrestricted
                | terminal_psi::StructuralMultiplicity::Affine
        )
        && !super::place_aliasing::is_view_descriptor(source, result.structural_type)
        && builder
            .transport
            .place_aliasing
            .is_immutable_result(result.place)
        && let [(offset, field_shape, _)] = fields.as_slice()
        && *offset == 0
        && field_shape.byte_size == shape.byte_size
        && field_shape.alignment >= shape.alignment
        && let [initializer] = initializers.as_ref()
        && let terminal_psi::RecordFieldValue::Structural(arg) = &initializer.value
        && arg.access == terminal_psi::StructuralAccess::Owned
        && arg.path.is_empty()
        && source.structural.is_some()
        && builder
            .transport
            .place_aliasing
            .is_immutable_source(arg.place)
        && crate::instruction_selection::selection::reference_input::root_type(source, arg.place)
            .is_some_and(|root| {
                !super::place_aliasing::is_view_descriptor(source, root)
                    && source.geometry().shape(root).ok().is_some_and(|src_shape| {
                        src_shape.byte_size >= shape.byte_size
                            && src_shape.alignment >= shape.alignment
                    })
                    && crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
                        root,
                        crate::instruction_selection::selection::arrival_parameter_input::parameter(
                            source, arg.place,
                        ),
                        &arg.path,
                        source.geometry(),
                    )
                    .is_some_and(|geometry| {
                        geometry.readable
                            && geometry.byte_offset == 0
                            && geometry.pointer_slots.is_empty()
                            && geometry.elements.is_empty()
                    })
            })
    {
        let mut pointers = builder
            .transport
            .pointers
            .iter()
            .filter(|(place, _)| *place == arg.place);
        if let Some((_, pointer)) = pointers.next()
            && pointers.next().is_none()
        {
            let pointer = *pointer;
            builder.pending_provenance.extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
            builder.transport.pointers.push((result.place, pointer));
            return Ok(());
        }
        if builder
            .transport
            .place_aliasing
            .is_fragment_eligible(result.place)
            && source
                .geometry()
                .internal_owned_value_shape(
                    result.structural_type,
                    source.call_plan.policy,
                    *shape,
                )
                .class
                != calling_conventions::ValueClass::Vector128
        {
            let existing_len = builder.transport.fragments.len();
            let mut has_any = false;
            let mut has_non_gpr = false;
            for fragment in &builder.transport.fragments {
                if fragment.place == arg.place {
                    has_any = true;
                    if builder.registers[fragment.register.0 as usize].class != builder.class {
                        has_non_gpr = true;
                        break;
                    }
                }
            }
            if has_any && !has_non_gpr {
                builder.pending_provenance.extend_operations([row.operation]);
                builder
                    .pending_provenance
                    .extend_work(row.work.iter().cloned());
                for fragment_index in 0..existing_len {
                    let mut fragment = builder.transport.fragments[fragment_index];
                    if fragment.place == arg.place {
                        fragment.place = result.place;
                        builder.transport.fragments.push(fragment);
                    }
                }
                return Ok(());
            }
        }
    }
    if establish_in_fragments(source, row, builder, result, initializers, &fields, *shape)? {
        return Ok(());
    }
    let covered = covered_field_ranges(
        source,
        builder,
        result.structural_type,
        initializers,
        &fields,
        shape.byte_size,
    );
    if builder
        .transport
        .place_aliasing
        .is_direct_indirect_return_record(row.operation, result.place)
        && let Some(result_pointer) = builder.transport.result_pointer
        && let Some(destination) = source
            .structural
            .as_ref()
            .and_then(|signature| signature.result.as_ref())
            .map(|returned| returned.place)
    {
        let before = builder.instructions.len();
        zero_uncovered_storage(row, builder, destination, result_pointer, *shape, &covered)?;
        write_fields(
            source,
            row,
            builder,
            destination,
            result.structural_type,
            result_pointer,
            initializers,
            &fields,
        )?;
        if builder.instructions.len() == before {
            builder
                .pending_provenance
                .extend_operations([row.operation]);
            builder
                .pending_provenance
                .extend_work(row.work.iter().cloned());
        }
        builder
            .transport
            .pointers
            .push((result.place, result_pointer));
        return Ok(());
    }
    let pointer = initialize_storage_with_covered(row, builder, result.place, *shape, &covered)?;
    if shape.byte_size == 0 {
        builder.transport.pointers.push((result.place, pointer));
        return Ok(());
    }
    write_fields(
        source,
        row,
        builder,
        result.place,
        result.structural_type,
        pointer,
        initializers,
        &fields,
    )?;
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}
pub(crate) fn initialize_storage(
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    destination: PlaceId,
    shape: calling_conventions::ValueShape,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    initialize_storage_with_covered(row, builder, destination, shape, &[])
}

/// Allocate a structural local home and zero-initialize every naturally-aligned
/// chunk that is not fully overwritten by the caller's immediately following
/// field/element stores. Covered intervals are half-open `[start, end)` byte
/// ranges within `[0, shape.byte_size)`.
pub(crate) fn initialize_storage_with_covered(
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    destination: PlaceId,
    shape: calling_conventions::ValueShape,
    covered_ranges: &[(u32, u32)],
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        destination,
        shape.byte_size.max(1),
        shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
    zero_uncovered_storage(row, builder, destination, pointer, shape, covered_ranges)?;
    Ok(pointer)
}

fn zero_uncovered_storage(
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    destination: PlaceId,
    pointer: VirtualRegisterId,
    shape: calling_conventions::ValueShape,
    covered_ranges: &[(u32, u32)],
) -> Result<(), SelectedInstructionError> {
    if shape.byte_size == 0 {
        return Ok(());
    }
    if let &[(start, end)] = covered_ranges
        && start == 0
        && end >= shape.byte_size
    {
        return Ok(());
    }
    let merged = if covered_ranges.is_empty() {
        Vec::new()
    } else {
        let merged = merge_covered_ranges(covered_ranges, shape.byte_size);
        if is_fully_covered(&merged, 0, shape.byte_size) {
            return Ok(());
        }
        merged
    };
    let max_width = super::super::zero_fill::vector_zero_max_width(builder);
    let (inline_max_bytes, inline_store_budget) = if max_width >= 16 {
        (
            super::super::zero_fill::INLINE_HOME_MAX_BYTES,
            super::super::zero_fill::INLINE_VECTOR_MAX_STORES,
        )
    } else {
        (
            crate::instruction_selection::selection::extent_copy::INLINE_MAX_BYTES,
            (crate::instruction_selection::selection::extent_copy::INLINE_MAX_BYTES / 8) as usize,
        )
    };
    // Plan large holes from the field intervals. Enumerating a chunk per
    // word only to abandon the list for a bulk clear costs memory proportional
    // to the size of a potentially multi-megabyte local.
    if shape.byte_size > inline_max_bytes {
        let gaps = uncovered_ranges(shape.byte_size, &merged);
        let mut gap_count = 0usize;
        let mut uncovered = 0u32;
        for (start, end) in gaps.clone() {
            gap_count += 1;
            uncovered += end - start;
        }
        if uncovered > inline_max_bytes {
            // Charge each extra bulk clear one inline region. Prefer one
            // whole-home clear when scattered padding would grow the code.
            let saved = shape.byte_size - uncovered;
            if gap_count > inline_store_budget
                || saved < inline_max_bytes.saturating_mul(gap_count as u32)
            {
                return super::super::zero_fill::whole_home(
                    builder,
                    row,
                    destination,
                    pointer,
                    shape.byte_size,
                    SelectedMemoryAccessRole::WritePlace,
                );
            }
            for (start, end) in gaps {
                super::super::zero_fill::zero_copy_end(
                    builder,
                    row,
                    super::super::byte_copy::CopyEnd {
                        place: destination,
                        pointer,
                        byte_offset: start,
                        elements: &[],
                    },
                    end - start,
                )?;
            }
            return Ok(());
        }
    }
    let chunks = super::zeroed::coalesce_leaf_stores_with_max(
        uncovered_zero_chunks(shape.byte_size, &merged),
        max_width,
    );
    if shape.byte_size > inline_max_bytes && chunks.len() > inline_store_budget {
        return super::super::zero_fill::whole_home(
            builder,
            row,
            destination,
            pointer,
            shape.byte_size,
            SelectedMemoryAccessRole::WritePlace,
        );
    }
    super::super::zero_fill::emit_zero_chunks(
        builder,
        row,
        destination,
        pointer,
        &chunks,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    Ok(())
}

pub(crate) fn structural_operand_writes_whole_shape(
    builder: &Builder<'_>,
    argument: &terminal_psi::StructuralArgument,
    field_shape: calling_conventions::ValueShape,
) -> bool {
    if field_shape.byte_size == 0 {
        return false;
    }
    if builder
        .transport
        .pointers
        .iter()
        .any(|(place, _)| *place == argument.place)
    {
        return true;
    }
    if !argument.path.is_empty() {
        return false;
    }
    if builder
        .transport
        .vector_ssa
        .spec(argument.place)
        .is_some_and(|spec| {
            spec.total_bytes == field_shape.byte_size
                && builder.transport.has_packed_vector(argument.place)
        })
    {
        return true;
    }
    // Keep common small fragment counts (<= 8) on the stack to avoid a heap allocation per field check.
    let mut stack = [(0u32, 0u32); 8];
    let mut stack_len = 0usize;
    let mut spill: Vec<(u32, u32)> = Vec::new();
    let mut previous = (0u32, 0u32);
    let mut needs_sort = false;
    for fragment in &builder.transport.fragments {
        if fragment.place != argument.place || fragment.byte_size == 0 {
            continue;
        }
        let Some(end) = fragment.byte_offset.checked_add(fragment.byte_size) else {
            continue;
        };
        let range = (fragment.byte_offset, end);
        if (stack_len > 0 || !spill.is_empty()) && range < previous {
            needs_sort = true;
        }
        previous = range;
        if spill.is_empty() && stack_len < stack.len() {
            stack[stack_len] = range;
            stack_len += 1;
        } else {
            if spill.is_empty() {
                spill.extend_from_slice(&stack[..stack_len]);
            }
            spill.push(range);
        }
    }
    let ranges: &mut [(u32, u32)] = if !spill.is_empty() {
        spill.as_mut_slice()
    } else if stack_len > 0 {
        &mut stack[..stack_len]
    } else {
        return false;
    };
    if needs_sort {
        ranges.sort_unstable();
    }
    let mut cursor = 0u32;
    for &(start, end) in ranges.iter() {
        if start != cursor {
            return false;
        }
        cursor = end;
    }
    cursor == field_shape.byte_size
}

/// Keep small (`<= 16` byte) immutable scalar-only records directly in
/// `Transport.fragments` instead of allocating a local stack slot and
/// storing/reloading every field.
fn establish_in_fragments(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    result: &terminal_psi::StructuralOperationResult,
    initializers: &[terminal_psi::RecordFieldInitializer],
    fields: &[(
        u32,
        calling_conventions::ValueShape,
        Option<semantic_vocabulary::ScalarType>,
    )],
    shape: calling_conventions::ValueShape,
) -> Result<bool, SelectedInstructionError> {
    if shape.byte_size == 0
        || shape.byte_size > 16
        || !result.claims.is_empty()
        || !result.qualification_establishments.is_empty()
        || !matches!(
            result.multiplicity,
            terminal_psi::StructuralMultiplicity::Unrestricted
                | terminal_psi::StructuralMultiplicity::Affine
        )
        || super::place_aliasing::is_view_descriptor(source, result.structural_type)
        || !builder
            .transport
            .place_aliasing
            .is_fragment_eligible(result.place)
        || initializers.len() != fields.len()
        || fields.is_empty()
        || source.structural.is_none()
        || initializers
            .iter()
            .any(|init| matches!(init.value, terminal_psi::RecordFieldValue::Structural(_)))
    {
        return Ok(false);
    }
    let declarations = source.geometry();
    let fragment_count = if shape.byte_size > 8 { 2 } else { 1 };
    let mut buckets: [Vec<(
        u32,
        u32,
        VirtualRegisterId,
        semantic_vocabulary::ClosedScalarType,
    )>; 2] = [Vec::new(), Vec::new()];
    let mut provenance_values: Vec<ValueId> = Vec::with_capacity(initializers.len());
    let mut provenance_obligations: Vec<semantic_vocabulary::ObligationId> = Vec::new();

    for (initializer, &(offset, field_shape, expected_scalar)) in
        initializers.iter().zip(fields.iter())
    {
        match &initializer.value {
            terminal_psi::RecordFieldValue::Uninitialized => continue,
            terminal_psi::RecordFieldValue::Scalar { value, .. }
            | terminal_psi::RecordFieldValue::PendingScalar { value } => {
                if builder.resolve_wide(*value).is_some() {
                    return Ok(false);
                }
                let Some((_, register, _, scalar)) = builder
                    .resolve(*value)
                    .or_else(|| builder.resolve_float64(*value))
                else {
                    return Ok(false);
                };
                let matches_expected = Some(scalar.as_checking()) == expected_scalar
                    || matches!(
                        (scalar.as_checking(), expected_scalar),
                        (
                            semantic_vocabulary::ScalarType::Callable(_),
                            Some(semantic_vocabulary::ScalarType::Callable(_))
                        )
                    );
                if !matches_expected {
                    return Ok(false);
                }
                if scalar_field_fragments(
                    result.structural_type,
                    &[],
                    initializer.field,
                    declarations,
                )
                .is_some()
                {
                    return Ok(false);
                }
                if let Some(codec) =
                    scalar_field_codec(result.structural_type, &[], initializer.field, declarations)
                {
                    let Some(canonical) =
                        runtime_abi::ScalarStorageCodec::from_scalar(scalar.as_checking())
                    else {
                        return Ok(false);
                    };
                    if u32::from(codec.byte_size()) != field_shape.byte_size
                        || codec != canonical
                        || !matches!(codec.byte_size(), 1 | 2 | 4 | 8)
                    {
                        return Ok(false);
                    }
                } else if calling_conventions::terminal_layout::register_storage_shape(scalar)
                    != Some(field_shape)
                    || !matches!(field_shape.byte_size, 1 | 2 | 4 | 8)
                {
                    return Ok(false);
                }
                if builder.registers[register.0 as usize].class != builder.class
                    && crate::instruction_selection::selection::scalar_call_abi::incoming_float_transfer(
                        scalar.as_checking(),
                        builder.constraints,
                    )
                    .is_none()
                {
                    return Ok(false);
                }
                let Some(end) = offset.checked_add(field_shape.byte_size) else {
                    return Ok(false);
                };
                // Each transport fragment is a single 8-byte GPR lane, so a field that straddles the
                // 8-byte boundary cannot be packed into one bucket without splitting it across registers.
                if end > shape.byte_size || offset / 8 != (end - 1) / 8 {
                    return Ok(false);
                }
                let bucket = (offset / 8) as usize;
                if bucket >= fragment_count {
                    return Ok(false);
                }
                buckets[bucket].push((
                    offset - (bucket as u32) * 8,
                    field_shape.byte_size,
                    register,
                    scalar,
                ));
                provenance_values.push(*value);
                if let Some(obligation) = initializer.value.range_obligation() {
                    provenance_obligations.push(obligation);
                }
            }
            terminal_psi::RecordFieldValue::Structural(_) => return Ok(false),
        }
    }

    builder
        .pending_provenance
        .extend_operations([row.operation]);
    builder.pending_provenance.extend_values(provenance_values);
    builder
        .pending_provenance
        .extend_obligations(provenance_obligations);
    builder
        .pending_provenance
        .extend_work(row.work.iter().cloned());

    for (bucket_index, entries) in buckets.into_iter().take(fragment_count).enumerate() {
        let frag_offset = (bucket_index as u32) * 8;
        let frag_size = if bucket_index == 0 {
            shape.byte_size.min(8)
        } else {
            shape.byte_size - 8
        };
        let frag_register = if entries.is_empty() {
            super::super::fragmented_scalar::constant(builder, row, result.place, 0)?
        } else if let [(0, 8, reg, scalar)] = entries.as_slice() {
            if builder.registers[reg.0 as usize].class != builder.class {
                let (kind, key) =
                    crate::instruction_selection::selection::scalar_call_abi::incoming_float_transfer(
                        scalar.as_checking(),
                        builder.constraints,
                    )
                    .ok_or_else(invalid)?;
                let bits = transport_register(builder, result.place, frag_offset)?;
                let row_provenance = super::super::provenance_for(builder, row);
                builder.emit(kind, key, &[*reg, bits], row_provenance)?;
                bits
            } else {
                *reg
            }
        } else {
            let mut accumulator: Option<VirtualRegisterId> = None;
            for (rel_offset, width, reg, scalar) in entries {
                let gpr = if builder.registers[reg.0 as usize].class != builder.class {
                    let (kind, key) =
                        crate::instruction_selection::selection::scalar_call_abi::incoming_float_transfer(
                            scalar.as_checking(),
                            builder.constraints,
                        )
                        .ok_or_else(invalid)?;
                    let bits = transport_register(builder, result.place, frag_offset)?;
                    let row_provenance = super::super::provenance_for(builder, row);
                    builder.emit(kind, key, &[reg, bits], row_provenance)?;
                    bits
                } else {
                    reg
                };
                let masked = if width == 8 {
                    gpr
                } else {
                    super::super::fragmented_scalar::mask_low_bits(
                        builder,
                        row,
                        result.place,
                        gpr,
                        u64::from(width) * 8,
                    )?
                };
                let positioned = if rel_offset == 0 {
                    masked
                } else {
                    super::super::fragmented_scalar::shift(
                        builder,
                        row,
                        result.place,
                        masked,
                        u64::from(rel_offset) * 8,
                        true,
                    )?
                };
                accumulator = Some(match accumulator {
                    None => positioned,
                    Some(prev) => super::super::fragmented_scalar::binary(
                        builder,
                        row,
                        result.place,
                        selected_instructions::SelectedInstructionKind::BitwiseOrI64,
                        prev,
                        positioned,
                    )?,
                });
            }
            accumulator.ok_or_else(invalid)?
        };
        builder
            .transport
            .fragments
            .push(super::super::TransportFragment {
                place: result.place,
                byte_offset: frag_offset,
                byte_size: frag_size,
                register: frag_register,
            });
    }
    Ok(true)
}

pub(crate) fn covered_field_ranges(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &Builder<'_>,
    parent: semantic_vocabulary::StructuralTypeId,
    initializers: &[terminal_psi::RecordFieldInitializer],
    fields: &[(
        u32,
        calling_conventions::ValueShape,
        Option<semantic_vocabulary::ScalarType>,
    )],
    total_bytes: u32,
) -> Vec<(u32, u32)> {
    if initializers.len() != fields.len() || total_bytes == 0 {
        return Vec::new();
    }
    let declarations = source.structural.as_ref().map(|_| source.geometry());
    let mut covered = Vec::with_capacity(initializers.len());
    for (initializer, &(offset, field_shape, _)) in initializers.iter().zip(fields.iter()) {
        if field_shape.byte_size == 0 {
            continue;
        }
        let Some(end) = offset.checked_add(field_shape.byte_size) else {
            continue;
        };
        if end > total_bytes {
            continue;
        }
        match &initializer.value {
            terminal_psi::RecordFieldValue::Uninitialized => {}
            terminal_psi::RecordFieldValue::Scalar { .. }
            | terminal_psi::RecordFieldValue::PendingScalar { .. } => {
                // Only mark whole-field coverage when the scalar field is not
                // split into disjoint sub-fragments.
                let fragmented = declarations.is_none_or(|declarations| {
                    scalar_field_fragments(parent, &[], initializer.field, declarations).is_some()
                });
                if !fragmented {
                    covered.push((offset, end));
                }
            }
            terminal_psi::RecordFieldValue::Structural(argument) => {
                if structural_operand_writes_whole_shape(builder, argument, field_shape) {
                    covered.push((offset, end));
                }
            }
        }
    }
    covered
}

fn merge_covered_ranges(ranges: &[(u32, u32)], byte_size: u32) -> Vec<(u32, u32)> {
    if ranges.is_empty() || byte_size == 0 {
        return Vec::new();
    }
    let mut merged: Vec<(u32, u32)> = ranges
        .iter()
        .copied()
        .filter_map(|(start, end)| {
            let clamped_end = end.min(byte_size);
            (start < clamped_end).then_some((start, clamped_end))
        })
        .collect();
    if merged.len() <= 1 {
        return merged;
    }
    if !merged.is_sorted() {
        merged.sort_unstable();
    }
    let mut write = 0usize;
    for read in 1..merged.len() {
        let (start, end) = merged[read];
        if start <= merged[write].1 {
            merged[write].1 = merged[write].1.max(end);
        } else {
            write += 1;
            merged[write] = (start, end);
        }
    }
    merged.truncate(write + 1);
    merged
}

fn is_fully_covered(merged: &[(u32, u32)], start: u32, end: u32) -> bool {
    let entry_index = merged.partition_point(|&(interval_start, _)| interval_start <= start);
    entry_index > 0 && merged[entry_index - 1].1 >= end
}

/// Complement of sorted, merged half-open ranges, including any tail padding.
fn uncovered_ranges(
    byte_size: u32,
    merged: &[(u32, u32)],
) -> impl Iterator<Item = (u32, u32)> + Clone + '_ {
    std::iter::once(0)
        .chain(merged.iter().map(|&(_, end)| end))
        .zip(
            merged
                .iter()
                .map(|&(start, _)| start)
                .chain(std::iter::once(byte_size)),
        )
        .filter(|&(start, end)| start < end)
}

fn uncovered_zero_chunks(byte_size: u32, merged: &[(u32, u32)]) -> Vec<(u32, u8)> {
    let mut chunks = Vec::new();
    for (mut offset, end) in uncovered_ranges(byte_size, merged) {
        while offset < end {
            let width = chunk(end - offset, offset, offset);
            chunks.push((offset, width));
            offset += u32::from(width);
        }
    }
    chunks
}
pub(crate) fn write_fields(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    destination: PlaceId,
    parent: semantic_vocabulary::StructuralTypeId,
    pointer: VirtualRegisterId,
    initializers: &[terminal_psi::RecordFieldInitializer],
    fields: &[(
        u32,
        calling_conventions::ValueShape,
        Option<semantic_vocabulary::ScalarType>,
    )],
) -> Result<(), SelectedInstructionError> {
    if initializers.len() != fields.len() {
        return Err(invalid());
    }
    for (initializer, (offset, field_shape, expected_scalar)) in
        initializers.iter().zip(fields.iter().copied())
    {
        match &initializer.value {
            terminal_psi::RecordFieldValue::Uninitialized => continue,
            terminal_psi::RecordFieldValue::Scalar { value, .. }
            | terminal_psi::RecordFieldValue::PendingScalar { value } => {
                let range_obligation = initializer.value.range_obligation();
                if let Some((src_slot, integer)) = builder.resolve_wide(*value) {
                    if Some(semantic_vocabulary::ClosedScalarType::Integer(integer).as_checking())
                        != expected_scalar
                    {
                        return Err(invalid());
                    }
                    crate::instruction_selection::selection::construction::scalar_graph::wide_integer::storage::store_wide_to_memory(
                        builder, row, src_slot, integer, pointer, offset,
                    )?;
                    continue;
                }
                let (_, register, _, scalar) = builder
                    .resolve_or_materialize_gpr(*value)?
                    .ok_or_else(|| invalid())?;
                let matches_expected = Some(scalar.as_checking()) == expected_scalar
                    || matches!(
                        (scalar.as_checking(), expected_scalar),
                        (
                            semantic_vocabulary::ScalarType::Callable(_),
                            Some(semantic_vocabulary::ScalarType::Callable(_))
                        )
                    );
                if !matches_expected {
                    return Err(invalid());
                }
                source.structural.as_ref().ok_or_else(invalid)?;
                let declarations = source.geometry();
                if let Some(fragments) =
                    scalar_field_fragments(parent, &[], initializer.field, declarations)
                {
                    super::super::fragmented_scalar::write(
                        builder,
                        row,
                        super::super::fragmented_scalar::StorageTarget::place(
                            destination,
                            pointer,
                            &[],
                        ),
                        offset,
                        fragments,
                        *value,
                    )?;
                    continue;
                }
                let codec = scalar_field_codec(parent, &[], initializer.field, declarations);
                if let Some(codec) = codec {
                    let canonical =
                        runtime_abi::ScalarStorageCodec::from_scalar(scalar.as_checking())
                            .ok_or_else(invalid)?;
                    if u32::from(codec.byte_size()) != field_shape.byte_size {
                        return Err(invalid());
                    }
                    if codec != canonical || matches!(codec.byte_size(), 3 | 5 | 6 | 7) {
                        let address = backing_address(builder, row, destination, pointer, offset)?;
                        let codec = constant_codec(builder, row, destination, codec)?;
                        super::super::encoded_scalar::write(
                            builder,
                            row,
                            destination,
                            address,
                            codec,
                            operation_operands::values::AbstractResult {
                                value: *value,
                                scalar_type: scalar.as_checking(),
                            },
                        )?;
                        continue;
                    }
                }
                if codec.is_none()
                    && calling_conventions::terminal_layout::register_storage_shape(scalar)
                        != Some(field_shape)
                {
                    return Err(invalid());
                }
                let width = u8::try_from(field_shape.byte_size).map_err(|_| invalid())?;
                store(
                    builder,
                    row,
                    destination,
                    pointer,
                    offset,
                    width,
                    register,
                    vec![*value],
                    range_obligation.iter().copied().collect(),
                )?;
            }
            terminal_psi::RecordFieldValue::Structural(argument) => {
                write_structural_operand(
                    source,
                    row,
                    builder,
                    destination,
                    pointer,
                    argument,
                    offset,
                    field_shape,
                )?;
            }
        }
    }
    Ok(())
}

pub(crate) fn chunk(remaining: u32, source_offset: u32, destination_offset: u32) -> u8 {
    [8u8, 4, 2, 1]
        .into_iter()
        .find(|width| {
            let width = u32::from(*width);
            width <= remaining
                && source_offset.is_multiple_of(width)
                && destination_offset.is_multiple_of(width)
        })
        .unwrap_or(1)
}
pub(crate) fn store(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    place: PlaceId,
    pointer: VirtualRegisterId,
    offset: u32,
    width: u8,
    value: VirtualRegisterId,
    values: Vec<ValueId>,
    obligations: Vec<semantic_vocabulary::ObligationId>,
) -> Result<(), SelectedInstructionError> {
    let (pointer, displacement) =
        super::super::memory_pointer(builder, row, place, pointer, offset, u32::from(width))?;
    memory(
        builder,
        row,
        place,
        offset,
        u32::from(width),
        SelectedMemoryAccessRole::WritePlace,
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::aggregate_memory::store(
        builder,
        pointer,
        value,
        displacement,
        u32::from(width),
        {
            let mut evidence = provenance(row);
            evidence.set_values(values);
            evidence.set_obligations(obligations);
            evidence
        },
    )?;
    Ok(())
}

pub(crate) fn write_structural_operand(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    destination: PlaceId,
    pointer: VirtualRegisterId,
    argument: &terminal_psi::StructuralArgument,
    offset: u32,
    field_shape: calling_conventions::ValueShape,
) -> Result<(), SelectedInstructionError> {
    super::super::leaf_copy::copy_operand(
        source,
        row,
        builder,
        argument,
        &[],
        super::super::leaf_copy::CopyEnd {
            place: destination,
            pointer,
            byte_offset: offset,
            elements: &[],
        },
        field_shape,
    )
}

#[cfg(test)]
mod zero_init_tests {
    use super::{is_fully_covered, merge_covered_ranges, uncovered_ranges, uncovered_zero_chunks};

    #[test]
    fn large_homes_clear_only_the_gaps_between_complete_writes() {
        let size = 1 << 20;
        let merged = merge_covered_ranges(&[(size - 8, size), (0, 8192), (16384, 32768)], size);
        assert_eq!(
            uncovered_ranges(size, &merged).collect::<Vec<_>>(),
            [(8192, 16384), (32768, size - 8)]
        );
        assert_eq!(
            uncovered_zero_chunks(u32::MAX, &[(0, u32::MAX - 1)]),
            [(u32::MAX - 1, 1)]
        );
    }

    #[test]
    fn dense_record_emits_no_zero_chunks() {
        let merged = merge_covered_ranges(&[(0, 8), (8, 16), (16, 24), (24, 32), (32, 40)], 40);
        assert!(is_fully_covered(&merged, 0, 40));
        assert!(uncovered_zero_chunks(40, &merged).is_empty());
    }

    #[test]
    fn padded_record_zeroes_only_chunks_containing_padding() {
        // u32 at 0..4, 4 bytes padding at 4..8, u64 at 8..16, u64 at 16..24.
        let merged = merge_covered_ranges(&[(0, 4), (8, 16), (16, 24)], 24);
        assert!(!is_fully_covered(&merged, 0, 24));
        assert_eq!(uncovered_zero_chunks(24, &merged), vec![(4, 4)]);
    }

    #[test]
    fn sum_with_one_byte_tag_and_payload_skips_covered_payload_words() {
        // 1-byte tag at 0..1, padding 1..8, 16-byte payload at 8..24.
        let merged = merge_covered_ranges(&[(0, 1), (8, 16), (16, 24)], 24);
        assert_eq!(
            uncovered_zero_chunks(24, &merged),
            vec![(1, 1), (2, 2), (4, 4)]
        );
    }

    #[test]
    fn uninitialized_tail_preserves_zero_stores() {
        // 8-byte first field covered, second 8-byte field uninitialized, plus 4-byte tail.
        let merged = merge_covered_ranges(&[(0, 8)], 20);
        assert_eq!(uncovered_zero_chunks(20, &merged), vec![(8, 8), (16, 4)]);
    }
}
