// Instruction selection for `StructuralCase` terminators: tag reads, dispatch chains, and case payload transport.

use super::super::{
    Builder, IntegerSign, ScalarType, SelectedBlockId, SelectedInstructionId,
    SelectedInstructionKind, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use super::operation_control::{OpenBlock, record_block};
use crate::instruction_selection::SelectedInstructionError;
use legalized_operations::{
    LegalizedScalarBlock, LegalizedScalarTerminator, LegalizedStructuralCaseSuccessor,
};
use selected_instructions::{
    LocalStorageSlotId, SelectedCasePayloadBinding, SelectedCasePayloadTransport,
    SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedStructuralCaseEdge,
};
use selected_instructions::{SelectedSuccessor, SelectedTerminator};
use semantic_vocabulary::{IntegerType, PlaceId};

#[track_caller]
fn invalid() -> SelectedInstructionError {
    SelectedInstructionError::custody()
}

pub(crate) fn build(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    block: &LegalizedScalarBlock,
    selected_positions: &[usize],
    builder: &mut Builder<'_>,
) -> Result<SelectedTerminator, SelectedInstructionError> {
    let LegalizedScalarTerminator::StructuralCase {
        psi_block,
        indices,
        source: subject,
        root_shape,
        byte_offset,
        layout,
        pointer_slots,
        region_byte_size,
        cases,
        ..
    } = &block.terminator
    else {
        return Err(invalid());
    };
    let Some((last, tested)) = cases.split_last() else {
        return Err(invalid());
    };
    let tag_byte_size = match layout.discriminant {
        calling_conventions::SumDiscriminantEncoding::Tagged => {
            if !(1..=8).contains(&layout.tag_shape.byte_size)
                || layout
                    .tag_byte_offset
                    .checked_add(layout.tag_shape.byte_size)
                    .is_none_or(|end| end > layout.shape.byte_size)
            {
                return Err(invalid());
            }
            layout.tag_shape.byte_size
        }
        calling_conventions::SumDiscriminantEncoding::ZeroSentinel => {
            if cases.len() != 2
                || layout.tag_byte_offset != 0
                || !matches!(layout.tag_shape.byte_size, 1 | 2 | 4 | 8)
            {
                return Err(invalid());
            }
            layout.tag_shape.byte_size
        }
    };
    if cases
        .iter()
        .enumerate()
        .any(|(ordinal, case)| Some(case.case_tag) != layout.case_selector(ordinal))
    {
        return Err(invalid());
    }
    let mut remaining_slots = pointer_slots.as_ref();
    let mut dispatch_source = match subject {
        legalized_operations::LegalizedStructuralCaseSource::OperationResult {
            operation,
            result,
        } => operation_result_dispatch_source(
            *operation,
            result.place,
            root_shape.byte_size,
            &builder.transport.pointers,
        ),
        legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
            block,
            declaration,
        } => selected_instructions::SelectedCaseDispatchSource::Local {
            slot: LocalStorageSlotId::StructuralBlockParameter {
                block: *block,
                place: declaration.place,
            },
        },
        legalized_operations::LegalizedStructuralCaseSource::Parameter { declaration }
            if crate::instruction_selection::selection::aggregate_result_input::owned_parameter_uses_local_home(
                source,
                declaration,
                &builder.transport.parameter_homes,
            )
            .ok_or(invalid())? =>
        {
            selected_instructions::SelectedCaseDispatchSource::Local {
                slot: LocalStorageSlotId::StructuralParameter {
                    place: declaration.place,
                },
            }
        }
        legalized_operations::LegalizedStructuralCaseSource::Parameter { declaration }
        | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
            declaration,
        } => {
            let pointer = if let Some([data, _]) = builder.transport.slice_words(declaration.place) {
                // Direct slice arguments already carry the backing pointer. Only
                // memory-resident descriptors need the initial pointer load.
                let (root, tail) = remaining_slots.split_first().ok_or_else(invalid)?;
                if root.byte_offset != 0 || root.index_start != 0 || root.index_end != 0 || root.scalar_descriptor {
                    return Err(invalid());
                }
                remaining_slots = tail;
                data
            } else {
                builder.transport.pointers.iter()
                    .find(|(stored, _)| *stored == declaration.place)
                    .map(|(_, pointer)| *pointer)
                    .ok_or_else(invalid)?
            };
            selected_instructions::SelectedCaseDispatchSource::Borrowed {
                place: declaration.place,
                pointer,
                byte_size: root_shape.byte_size,
            }
        }
    };
    match dispatch_source {
        selected_instructions::SelectedCaseDispatchSource::Local { slot } => {
            let storage_shape =
                crate::instruction_selection::selection::activation_storage_input::local_shape(
                    source,
                    slot,
                    *root_shape,
                )
                .ok_or_else(invalid)?;
            if builder
                .transport
                .local_slots
                .iter()
                .filter(|candidate| {
                    candidate.id == slot
                        && candidate.byte_size == storage_shape.byte_size
                        && candidate.alignment == storage_shape.alignment
                })
                .count()
                != 1
            {
                return Err(invalid());
            }
        }
        selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
            if builder
                .registers
                .get(pointer.0 as usize)
                .is_none_or(|register| {
                    register.scalar_type
                        != ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 pointer type"),
                        )
                })
            {
                return Err(invalid());
            }
        }
    }
    if !pointer_slots.is_empty() || !indices.is_empty() {
        let pointer = match dispatch_source {
            selected_instructions::SelectedCaseDispatchSource::Local { slot } => {
                frame_address_pointer(
                    builder,
                    block.id,
                    subject.place(),
                    slot,
                    root_shape.byte_size,
                )?
            }
            selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } => pointer,
        };
        let (pointer, leaf) = super::super::structural::runtime_address::cross_references_at_site(
            builder,
            Default::default(),
            SelectedMemoryAccessOrigin::Block(*psi_block),
            subject.place(),
            pointer,
            indices,
            remaining_slots,
        )?;
        let pointer = super::super::structural::runtime_address::scale_at_site(
            builder,
            Default::default(),
            subject.place(),
            *byte_offset,
            pointer,
            indices.get(leaf..).ok_or_else(invalid)?,
        )?;
        dispatch_source = selected_instructions::SelectedCaseDispatchSource::Borrowed {
            place: subject.place(),
            pointer,
            byte_size: *region_byte_size,
        };
    }
    if tested.is_empty() {
        let successor = successor(source, selected_positions, builder, dispatch_source, last)?;
        builder.emit(
            SelectedInstructionKind::Jump,
            builder.constraints.jump,
            &[],
            Default::default(),
        )?;
        return Ok(SelectedTerminator::Jump {
            instruction: builder
                .instructions
                .last()
                .cloned()
                .ok_or_else(|| invalid())?,
            successor,
        });
    }
    let pointer = match dispatch_source {
        selected_instructions::SelectedCaseDispatchSource::Local { slot } => frame_address_pointer(
            builder,
            block.id,
            subject.place(),
            slot,
            root_shape.byte_size,
        )?,
        selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } => pointer,
    };
    let tag_byte_offset = byte_offset
        .checked_add(layout.tag_byte_offset)
        .ok_or_else(invalid)?;
    let tag = super::super::structural::aggregates::tag_storage::TagRead {
        place: subject.place(),
        offset: tag_byte_offset,
        width: tag_byte_size,
        indices,
        origin: SelectedMemoryAccessOrigin::Block(*psi_block),
        provenance: Default::default(),
    }
    .read_memory(builder, pointer, true)?;
    let extra_base = builder.next_block as usize;
    builder.next_block = builder
        .next_block
        .checked_add(
            tested
                .len()
                .saturating_sub(1)
                .try_into()
                .map_err(|_| invalid())?,
        )
        .ok_or_else(invalid)?;
    let mut first = None;
    for ordinal in 0..tested.len() {
        let start = builder.instructions.len();
        let selector = tested[ordinal].case_tag;
        if selector == 0 {
            builder.emit(
                SelectedInstructionKind::CompareI64Zero,
                builder.constraints.compare_i64_zero,
                &[tag],
                Default::default(),
            )?;
        } else {
            let expected = register(builder, subject.place(), 0, 64, false)?;
            builder.emit_materialize_i64(
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(selector)),
                expected,
                Default::default(),
            )?;
            builder.emit(
                SelectedInstructionKind::CompareI64,
                builder.constraints.compare_i64,
                &[tag, expected],
                Default::default(),
            )?;
        }
        let when_zero = successor(
            source,
            selected_positions,
            builder,
            dispatch_source,
            &tested[ordinal],
        )?;
        let when_nonzero = if ordinal + 1 == tested.len() {
            successor(source, selected_positions, builder, dispatch_source, last)?
        } else {
            SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::CaseDispatchContinuation,
                psi_edge: Some(cases[ordinal + 1].edge),
                source_target: block.id,
                block: SelectedBlockId((extra_base + ordinal).try_into().map_err(|_| invalid())?),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                work: Vec::new(),
                structural_case: None,
            }
        };
        builder.emit(
            SelectedInstructionKind::ConditionalBranchNonZero,
            builder.constraints.conditional_branch,
            &[],
            Default::default(),
        )?;
        let terminator = SelectedTerminator::ConditionalBranch {
            instruction: builder
                .instructions
                .last()
                .cloned()
                .ok_or_else(|| invalid())?,
            when_zero,
            when_nonzero,
        };
        let body_end = builder
            .instructions
            .len()
            .checked_sub(1)
            .ok_or_else(invalid)?;
        if ordinal == 0 {
            builder.block_body_end = Some(body_end);
            first = Some(terminator);
        } else {
            record_block(
                builder,
                OpenBlock {
                    id: SelectedBlockId(
                        (extra_base + ordinal - 1)
                            .try_into()
                            .map_err(|_| invalid())?,
                    ),
                    origin: selected_instructions::SelectedBlockOrigin::CaseDispatch {
                        source: block.id,
                        case_ordinal: ordinal.try_into().map_err(|_| invalid())?,
                    },
                    start,
                },
                body_end,
                terminator,
            )?;
        }
    }
    first.ok_or_else(|| invalid())
}

pub(crate) fn register(
    builder: &mut Builder<'_>,
    place: PlaceId,
    byte_offset: u32,
    bits: u16,
    observation: bool,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let id = VirtualRegisterId(builder.registers.len().try_into().map_err(|_| invalid())?);
    let instruction = SelectedInstructionId(
        builder
            .instructions
            .len()
            .try_into()
            .map_err(|_| invalid())?,
    );
    builder.registers.push(VirtualRegister {
        id,
        scalar_type: ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, bits).map_err(|_| invalid())?,
        ),
        class: builder.class,
        origin: if observation {
            VirtualRegisterOrigin::StructuralObservation {
                instruction,
                place,
                byte_offset,
            }
        } else {
            VirtualRegisterOrigin::AbiTransport {
                instruction,
                place,
                byte_offset,
            }
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Ok(id)
}

pub(crate) fn memory(
    builder: &mut Builder<'_>,
    block: semantic_vocabulary::BlockId,
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
    role: SelectedMemoryAccessRole,
) -> Result<(), SelectedInstructionError> {
    super::super::structural::memory_at_origin(
        builder,
        SelectedMemoryAccessOrigin::Block(block),
        place,
        byte_offset,
        byte_count,
        role,
    )
}

#[track_caller]
pub(crate) fn frame_address_pointer(
    builder: &mut Builder<'_>,
    block: semantic_vocabulary::BlockId,
    place: PlaceId,
    slot: LocalStorageSlotId,
    byte_size: u32,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let pointer = register(builder, place, 0, 64, false)?;
    memory(
        builder,
        block,
        place,
        0,
        byte_size,
        SelectedMemoryAccessRole::AddressLocal { slot },
    )?;
    builder.emit_local_frame_address(slot, pointer, Default::default())?;
    Ok(pointer)
}

fn successor(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    selected_positions: &[usize],
    builder: &mut Builder<'_>,
    dispatch_source: selected_instructions::SelectedCaseDispatchSource,
    case: &LegalizedStructuralCaseSuccessor,
) -> Result<SelectedSuccessor, SelectedInstructionError> {
    let mut payloads = Vec::with_capacity(case.payloads.len());
    for payload in case.payloads.iter() {
        let transport = if let Some((_, integer)) = builder.resolve_wide(payload.parameter.value) {
            if integer.bits() != 128 {
                return Err(invalid());
            }
            // The edge bridge copies this payload into its wide stack slot.
            // Register payload transport is reserved for register-backed arrivals.
            builder.edge_work_at(case.edge)?.wide_case_payload = true;
            SelectedCasePayloadTransport::Unused
        } else if builder.required_values.contains(&payload.parameter.value) {
            let (_, parameter, site, scalar_type) = builder
                .resolve(payload.parameter.value)
                .or_else(|| builder.resolve_float64(payload.parameter.value))
                .ok_or_else(|| invalid())?;
            if site != payload.parameter.definition_site
                || scalar_type != payload.parameter.scalar_type
            {
                return Err(invalid());
            }
            SelectedCasePayloadTransport::Unmaterialized { parameter }
        } else {
            SelectedCasePayloadTransport::Unused
        };
        payloads.push(SelectedCasePayloadBinding {
            semantic: *payload,
            transport,
        });
    }
    let mut successor = super::super::control::successor(
        source,
        selected_positions,
        builder,
        &legalized_operations::LegalizedScalarSuccessor {
            edge: case.edge,
            target: case.target,
            bindings: Vec::new(),
            structural_bindings: case.structural_bindings.to_vec(),
            work: std::sync::Arc::clone(&case.work),
            cleanup_calls: std::sync::Arc::clone(&case.cleanup_calls),
        },
    )?;
    successor.structural_case = Some(SelectedStructuralCaseEdge {
        source: dispatch_source,
        case: case.case,
        case_tag: case.case_tag,
        payloads,
        cleanup_actions: case.cleanup_actions.to_vec(),
    });
    Ok(successor)
}

fn operation_result_dispatch_source(
    operation: semantic_vocabulary::OperationId,
    place: PlaceId,
    byte_size: u32,
    pointers: &[(PlaceId, VirtualRegisterId)],
) -> selected_instructions::SelectedCaseDispatchSource {
    if let Some((_, pointer)) = pointers.iter().find(|(stored, _)| *stored == place) {
        selected_instructions::SelectedCaseDispatchSource::Borrowed {
            place,
            pointer: *pointer,
            byte_size,
        }
    } else {
        selected_instructions::SelectedCaseDispatchSource::Local {
            slot: LocalStorageSlotId::Structural { operation, place },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::operation_result_dispatch_source;
    use selected_instructions::{
        LocalStorageSlotId, SelectedCaseDispatchSource, VirtualRegisterId,
    };
    use semantic_vocabulary::{OperationId, PlaceId};

    #[test]
    fn operation_result_dispatch_uses_aliased_pointer_when_present_and_local_slot_otherwise() {
        let operation = OperationId::new(7).unwrap();
        let aliased = PlaceId::new(11).unwrap();
        let unaliased = PlaceId::new(12).unwrap();
        let pointer_register = VirtualRegisterId(3);
        let pointers = [(aliased, pointer_register)];

        assert_eq!(
            operation_result_dispatch_source(operation, aliased, 16, &pointers),
            SelectedCaseDispatchSource::Borrowed {
                place: aliased,
                pointer: pointer_register,
                byte_size: 16,
            }
        );
        assert_eq!(
            operation_result_dispatch_source(operation, unaliased, 16, &pointers),
            SelectedCaseDispatchSource::Local {
                slot: LocalStorageSlotId::Structural {
                    operation,
                    place: unaliased,
                },
            }
        );
    }
}
