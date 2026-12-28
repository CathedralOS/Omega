// Successor edge binding, known-condition Boolean materialization, vector edge promotion,
// and block-storage projection for control-flow terminators.

use super::super::{Builder, SelectedBlockId, SelectedInstructionProvenance, VirtualRegisterId};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::row;
use legalized_operations::LegalizedScalarSuccessor;
use selected_instructions::{SelectedSuccessor, SelectedValueBinding, SelectedValueTransport};

pub(crate) fn successor(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    selected_positions: &[usize],
    builder: &mut Builder<'_>,
    next: &LegalizedScalarSuccessor,
) -> Result<SelectedSuccessor, SelectedInstructionError> {
    successor_with_known_condition(source, selected_positions, builder, next, None)
}

pub(super) fn successor_with_known_condition(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    selected_positions: &[usize],
    builder: &mut Builder<'_>,
    next: &LegalizedScalarSuccessor,
    known_condition: Option<(semantic_vocabulary::ValueId, bool)>,
) -> Result<SelectedSuccessor, SelectedInstructionError> {
    let preparation_start = builder.instructions.len();
    builder.block_body_end.get_or_insert(preparation_start);
    let pending_provenance = std::mem::take(&mut builder.pending_provenance);
    let position = source
        .block_index(next.target)
        .and_then(|index| selected_positions.get(index).copied())
        .ok_or(SelectedInstructionError::custody())?;
    let mut promoted_vector_bindings: Vec<selected_instructions::SelectedValueBinding> = Vec::new();
    let mut structural_bindings = Vec::with_capacity(next.structural_bindings.len());
    for binding in &next.structural_bindings {
        let semantic = &binding.semantic;
        if let Some(promoted) = builder
            .transport
            .vector_ssa
            .block_parameter(next.target, semantic.parameter)
            .copied()
        {
            let chunk_count = usize::from(promoted.chunk_count);
            let mut argument_registers =
                [VirtualRegisterId(0); super::super::structural::vector_ssa::MAX_VECTOR_CHUNKS];
            if builder.transport.has_packed_vector(semantic.argument.place) {
                for (chunk_idx, slot) in argument_registers.iter_mut().take(chunk_count).enumerate()
                {
                    let cursor = (chunk_idx as u32) * promoted.spec.chunk_bytes;
                    *slot = builder
                        .transport
                        .packed_vector_chunk(
                            semantic.argument.place,
                            cursor,
                            promoted.spec.chunk_bytes,
                        )
                        .ok_or_else(SelectedInstructionError::custody)?;
                }
            } else {
                let root_pointer = builder
                    .transport
                    .pointers
                    .iter()
                    .find(|(place, _)| *place == semantic.argument.place)
                    .map(|(_, pointer_reg)| *pointer_reg)
                    .ok_or_else(SelectedInstructionError::custody)?;
                argument_registers = super::super::structural::vector_ssa::load_chunks_from_memory(
                    builder,
                    selected_instructions::SelectedMemoryAccessOrigin::Edge(next.edge),
                    SelectedInstructionProvenance::from_data(
                        selected_instructions::SelectedInstructionProvenanceData {
                            edges: vec![next.edge],
                            ..Default::default()
                        },
                    ),
                    semantic.argument.place,
                    root_pointer,
                    0,
                    promoted.spec,
                )?;
            }
            let scalar_type = super::super::structural::vector_ssa::vector_scalar_type(
                promoted.spec.chunk_bytes,
            )?;
            for chunk_idx in 0..chunk_count {
                let (parameter_value, parameter_vreg) = promoted.chunks[chunk_idx];
                promoted_vector_bindings.push(selected_instructions::SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        parameter: parameter_value,
                        argument: parameter_value,
                        scalar_type,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: argument_registers[chunk_idx],
                        parameter: parameter_vreg,
                    },
                });
            }
            continue;
        }
        let projection = if let Some((_, parameter)) =
                    crate::instruction_selection::selection::address_join_input::join(source, semantic.parameter)
                {
                    crate::instruction_selection::selection::address_join_input::projection(
                        source,
                        next.target,
                        parameter,
                        &semantic.argument,
                        &binding.indices,
                        &builder.transport.pointers,
                        &builder.transport.local_slots,
                        &builder.transport.element_views,
                        &builder.transport.views,
                    )
                } else {
                    let parameter = source
                        .block(next.target)
                        .and_then(|block| block.structural_parameter(semantic.parameter))
                        .ok_or(SelectedInstructionError::custody())?;
                    crate::instruction_selection::selection::aggregate_result_input::block_parameter_transport(
                        source,
                        next.target,
                        parameter,
                        &semantic.argument,
                        &binding.indices,
                        &builder.transport.pointers,
                        &builder.transport.local_slots,
                        &builder.transport.element_views,
                        &builder.transport.views,
                    )
                }
                .ok_or_else(|| {
                    SelectedInstructionError::custody_because(
                        "structural edge argument has no transport from its retained source storage",
                    )
                })?;
        let (transport, source_indices) =
            project_block_storage(builder, next.edge, semantic.argument.place, projection)?;
        structural_bindings.push(selected_instructions::SelectedStructuralBinding {
            semantic: semantic.clone(),
            transport,
            source_indices,
        });
    }
    let mut bindings: Vec<selected_instructions::SelectedValueBinding> = next
            .bindings
            .iter()
            .map(|semantic| {
                let transport = if builder.required_values.contains(&semantic.parameter) {
                    if builder.resolve_wide(semantic.parameter).is_some() {
                        super::super::wide_integer::abi::emit_edge_copy(
                            next.edge,
                            semantic.argument,
                            semantic.parameter,
                            builder,
                        )?;
                        SelectedValueTransport::Unused
                    } else if let Some((cond_val, bool_val)) = known_condition
                        && semantic.argument == cond_val
                        && matches!(semantic.scalar_type,semantic_vocabulary::ScalarType::BooleanBits(_))
                        && builder.resolve(semantic.argument).is_none()
                    {
                        let (_, parameter, _, parameter_type) = builder
                            .resolve(semantic.parameter)
                            .ok_or(SelectedInstructionError::custody())?;
                        if parameter_type.as_checking() != semantic.scalar_type {
                            return Err(SelectedInstructionError::custody());
                        }
                        let argument = VirtualRegisterId(
                            builder
                                .registers
                                .len()
                                .try_into()
                                .map_err(|_| SelectedInstructionError::custody())?,
                        );
                        let instruction = selected_instructions::SelectedInstructionId(
                            builder
                                .instructions
                                .len()
                                .try_into()
                                .map_err(|_| SelectedInstructionError::custody())?,
                        );
                        builder.registers.push(selected_instructions::VirtualRegister {
                            id: argument,
                            scalar_type: semantic.scalar_type,
                            class: builder.class,
                            origin: selected_instructions::VirtualRegisterOrigin::InstructionScratch {
                                instruction,
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        builder.emit_materialize_i64(
                            semantic_vocabulary::IntegerValue::Unsigned(u128::from(bool_val)),
                            argument,
                            SelectedInstructionProvenance::from_data(
                                selected_instructions::SelectedInstructionProvenanceData {
                                    edges: vec![next.edge],
                                    values: vec![semantic.argument],
                                    ..Default::default()
                                },
                            ),
                        )?;
                        SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        }
                    } else if let Some((_, parameter, _, parameter_type)) =
                        builder.resolve_float64(semantic.parameter)
                    {
                        if parameter_type.as_checking() != semantic.scalar_type {
                            return Err(SelectedInstructionError::custody());
                        }
                        let argument = if let Some((_, argument, _, argument_type)) =
                            builder.resolve_float64(semantic.argument)
                        {
                            if argument_type.as_checking() != semantic.scalar_type {
                                return Err(SelectedInstructionError::custody());
                            }
                            argument
                        } else {
                            let (_, gpr_argument, site, argument_type) = builder
                                .resolve(semantic.argument)
                                .ok_or(SelectedInstructionError::custody())?;
                            if argument_type.as_checking() != semantic.scalar_type {
                                return Err(SelectedInstructionError::custody());
                            }
                            let (kind, transfer_key) = crate::instruction_selection::selection::scalar_call_abi::outgoing_float_transfer(
                                argument_type.as_checking(),
                                builder.constraints,
                            )
                            .ok_or(SelectedInstructionError::custody())?;
                            let converted =
                                builder.register(semantic.argument, site, argument_type)?;
                            builder.registers[converted.0 as usize].class =
                                row(builder.catalog, transfer_key)?
                                    .operands
                                    .get(1)
                                    .ok_or(SelectedInstructionError::custody())?
                                    .class;
                            builder.emit(
                                kind,
                                transfer_key,
                                &[gpr_argument, converted],
                                SelectedInstructionProvenance::from_data(
                                    selected_instructions::SelectedInstructionProvenanceData {
                                        edges: vec![next.edge],
                                        values: vec![semantic.argument],
                                        ..Default::default()
                                    },
                                ),
                            )?;
                            converted
                        };
                        SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        }
                    } else {
                        let (_, argument, _, argument_type) = builder
                            .resolve_or_materialize_gpr(semantic.argument)?
                            .ok_or(SelectedInstructionError::custody())?;
                        let (_, parameter, _, parameter_type) = builder
                            .resolve(semantic.parameter)
                            .ok_or(SelectedInstructionError::custody())?;
                        if argument_type.as_checking() != semantic.scalar_type
                            || parameter_type.as_checking() != semantic.scalar_type
                        {
                            return Err(SelectedInstructionError::custody());
                        }
                        SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        }
                    }
                } else {
                    SelectedValueTransport::Unused
                };
                Ok(SelectedValueBinding {
                    semantic: *semantic,
                    transport,
                })
            })
            .collect::<Result<Vec<_>, SelectedInstructionError>>()?;
    bindings.extend(promoted_vector_bindings);
    let successor = SelectedSuccessor {
        structural_case: None,
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        psi_edge: Some(next.edge),
        block: SelectedBlockId(
            u32::try_from(position).map_err(|_| SelectedInstructionError::custody())?,
        ),
        source_target: next.target,
        structural_bindings,
        bindings,
        work: next.work.to_vec(),
    };
    if preparation_start < builder.instructions.len() {
        let preparation = builder.instructions[preparation_start..].to_vec();
        builder
            .edge_work_at(next.edge)?
            .preparation
            .extend(preparation);
    }
    builder.pending_provenance = pending_provenance;
    Ok(successor)
}

fn project_block_storage(
    builder: &mut Builder<'_>,
    edge: semantic_vocabulary::EdgeId,
    place: semantic_vocabulary::PlaceId,
    projection: crate::instruction_selection::selection::aggregate_result_input::BlockParameterProjection,
) -> Result<
    (
        selected_instructions::SelectedStructuralTransport,
        Vec<legalized_operations::LegalizedRuntimeIndexOperand>,
    ),
    SelectedInstructionError,
> {
    use selected_instructions::{SelectedAddressBase, SelectedStructuralTransport};
    let mut transport = projection.transport;
    if transport == SelectedStructuralTransport::Unused
        || (projection.pointer_slots.is_empty()
            && projection.indices.is_empty()
            && projection.base_byte_offset.is_none())
    {
        return Ok((transport, Vec::new()));
    }
    let mut base = match transport {
        SelectedStructuralTransport::Address { base, .. }
        | SelectedStructuralTransport::ScalarReference { base, .. } => base,
        SelectedStructuralTransport::WholeValue { argument, .. } => {
            SelectedAddressBase::Register(argument)
        }
        _ => return Err(SelectedInstructionError::custody()),
    };
    let provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            edges: vec![edge],
            ..Default::default()
        },
    );
    let mut pointer = match base {
        SelectedAddressBase::Register(pointer) => pointer,
        SelectedAddressBase::Local(slot) => {
            let pointer = super::super::structural::transport_register(builder, place, 0)?;
            builder.emit_local_frame_address(slot, pointer, provenance.clone())?;
            pointer
        }
    };
    if let Some(offset) = projection.base_byte_offset {
        let output = super::super::structural::transport_register(builder, place, 0)?;
        builder.emit_byte_view_address(pointer, offset, output, provenance.clone())?;
        pointer = output;
    }
    let (pointer, tail_start) =
        super::super::structural::runtime_address::cross_references_at_site(
            builder,
            provenance.clone(),
            selected_instructions::SelectedMemoryAccessOrigin::Edge(edge),
            place,
            pointer,
            &projection.indices,
            &projection.pointer_slots,
        )?;
    let source_indices = projection
        .indices
        .get(tail_start..)
        .ok_or(SelectedInstructionError::custody())?;
    let pointer = super::super::structural::runtime_address::scale_at_site(
        builder,
        provenance,
        place,
        0,
        pointer,
        source_indices,
    )?;
    base = SelectedAddressBase::Register(pointer);
    match &mut transport {
        SelectedStructuralTransport::Address {
            base: destination, ..
        }
        | SelectedStructuralTransport::ScalarReference {
            base: destination, ..
        } => *destination = base,
        SelectedStructuralTransport::WholeValue { argument, .. } => *argument = pointer,
        _ => return Err(SelectedInstructionError::custody()),
    }
    Ok((transport, source_indices.to_vec()))
}
