// Resolves and verifies stack-slot locations for established byte/element views and structural block parameters passed to internal calls.

use super::PlanningSource;
use super::{Error, source};
use calling_conventions::ValueShape;
use machine_code::StructuralSourceLocation;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedFunction, SelectedInstructionKind,
    SelectedMemoryAccessRole, VirtualRegisterOrigin,
};
use semantic_vocabulary::{BlockId, OperationId, PlaceId};
use target_vocabulary::TargetStructuralArgument;
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape};

pub(super) fn location(
    source: &PlanningSource<'_>,
    selected: &SelectedFunction,
    argument: &TargetStructuralArgument,
    producer: OperationId,
) -> Result<StructuralSourceLocation, Error> {
    let invalid = || Error::Mismatch("established view differs from current descriptor custody");
    let abstracted = source::function_facts(source, selected.machine)?;
    let types = &selected
        .structural
        .as_ref()
        .ok_or_else(invalid)?
        .structural_types;
    let mut producers = abstracted
        .descriptors
        .iter()
        .filter(|row| row.operation == producer)
        .map(|row| &row.descriptor);
    match producers.next() {
        Some(target_vocabulary::publication::DescriptorProducer::ByteSubslice(result))
            if result.place == argument.place
                && result.structural_type == argument.root_structural_type
                && matches!(
                    result.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                )
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.claims.is_empty() => {}
        Some(target_vocabulary::publication::DescriptorProducer::ElementView(result))
            if result.place == argument.place
                && result.structural_type == argument.root_structural_type
                && matches!(
                    result.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                )
                && result.qualifications.is_empty()
                && terminal_semantics::view_descriptor_projected_qualifications(
                    types.iter(),
                    result.structural_type,
                    &result.projected_qualifications,
                )
                && result.claims.is_empty() => {}
        Some(target_vocabulary::publication::DescriptorProducer::ByteLiteral {
            place,
            structural_type,
        }) if *place == argument.place && *structural_type == argument.root_structural_type => {}
        _ => return Err(invalid()),
    };
    if producers.next().is_some() {
        return Err(invalid());
    }
    local_location(
        source,
        selected,
        argument,
        LocalStorageSlotId::Structural {
            operation: producer,
            place: argument.place,
        },
        selected_instructions::SelectedMemoryAccessOrigin::Operation(producer),
    )
}

pub(super) fn block_location(
    source: &PlanningSource<'_>,
    selected: &SelectedFunction,
    argument: &TargetStructuralArgument,
    block: BlockId,
    place: PlaceId,
) -> Result<StructuralSourceLocation, Error> {
    let invalid = |detail: &'static str| Error::Mismatch(detail);
    let parameter = selected
        .structural_block_parameter(block, place)
        .ok_or_else(|| {
            invalid("block view differs from current descriptor custody: missing block parameter")
        })?;
    let signature = selected.structural.as_ref().ok_or_else(|| {
        invalid("block view differs from current descriptor custody: missing structural signature")
    })?;
    let access = terminal_semantics::descriptor_parameter_access(
        parameter,
        signature.structural_types.iter(),
    )
    .ok_or_else(|| invalid("block view differs from current descriptor custody: missing descriptor parameter access"))?;
    let owned_transfer = argument.access == StructuralAccess::Owned
        && parameter.access == StructuralAccess::Owned
        && terminal_semantics::descriptor_value_transfer_matches(
            signature.structural_types.iter(),
            parameter.structural_type,
            argument.structural_type,
            parameter.multiplicity,
        );
    if place != argument.place
        || parameter.structural_type != argument.root_structural_type
        || !(owned_transfer
            || matches!(
                (access, argument.access),
                (
                    StructuralAccess::SharedBorrow,
                    StructuralAccess::SharedBorrow
                ) | (
                    StructuralAccess::MutableBorrow,
                    terminal_psi::reading_borrow_pair_pattern!()
                )
            ))
    {
        return Err(invalid(
            "block view differs from current descriptor custody: place, type, or access mismatch",
        ));
    }
    if !(parameter.qualifications.is_empty() || access == StructuralAccess::SharedBorrow) {
        return Err(invalid(
            "block view differs from current descriptor custody: non-shared qualified parameter",
        ));
    }
    // A block parameter may share the slot of the parameter every incoming
    // edge passes to it; its block entry addresses the slot it lives in.
    let origin = selected_instructions::SelectedMemoryAccessOrigin::Block(block);
    let mut homes = selected
        .memory_accesses
        .iter()
        .filter_map(|access| match access.role {
            SelectedMemoryAccessRole::AddressLocal {
                slot:
                    slot @ (LocalStorageSlotId::StructuralBlockParameter { .. }
                    | LocalStorageSlotId::StructuralParameter { .. }
                    | LocalStorageSlotId::Structural { .. }
                    | LocalStorageSlotId::Inlined { .. }),
            } if access.origin == origin && access.place == place => Some(slot),
            SelectedMemoryAccessRole::ReadReturnedView { .. }
            | SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::ReadPlace
            | SelectedMemoryAccessRole::WritePlace
            | SelectedMemoryAccessRole::ReadBacking
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::ReadBackingSpan
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::ReadLocal { .. }
            | SelectedMemoryAccessRole::WriteLocal { .. }
            | SelectedMemoryAccessRole::AddressLocal { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => None,
        });
    let slot = homes.next().ok_or_else(|| {
        invalid("block view differs from current descriptor custody: no AddressLocal home")
    })?;
    if homes.next().is_some() {
        return Err(invalid(
            "block view differs from current descriptor custody: multiple AddressLocal homes",
        ));
    }
    local_location(source, selected, argument, slot, origin)
}

fn local_location(
    source: &PlanningSource<'_>,
    selected: &SelectedFunction,
    argument: &TargetStructuralArgument,
    slot: LocalStorageSlotId,
    origin: selected_instructions::SelectedMemoryAccessOrigin,
) -> Result<StructuralSourceLocation, Error> {
    let invalid = || Error::Mismatch("local view differs from current descriptor custody");
    let declarations = &selected
        .structural
        .as_ref()
        .ok_or_else(invalid)?
        .structural_types;
    let declaration =
        terminal_psi::find_structural_type(declarations, argument.root_structural_type)
            .ok_or_else(invalid)?;
    // Fat views (`BorrowedView`, `ElementView`) carry a 16-byte pointer+length
    // descriptor; `BoundedView` carries an 8-byte pointer whose bound is static.
    let byte_size = match declaration.shape {
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        | StructuralTypeShape::ElementView { .. } => 16,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView { .. }) => 8,
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return Err(invalid()),
    };
    let element_loan = !argument.path.is_empty();
    if element_loan {
        if argument.access == StructuralAccess::Owned
            || !argument.path.iter().all(|segment| {
                matches!(
                    segment,
                    terminal_psi::StructuralPathSegment::Field(_)
                        | terminal_psi::StructuralPathSegment::FixedIndex(_)
                        | terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
                )
            })
            || argument.shape.alignment == 0
            || argument.fixed_array_length.is_some()
            || argument.element_stride.is_some()
        {
            return Err(invalid());
        }
    } else if !matches!(
        argument.access,
        terminal_psi::reading_borrow_pair_pattern!()
    ) || !matches!(
        terminal_semantics::borrowed_referent_presentation(
            declarations.iter(),
            argument.root_structural_type,
            argument.structural_type,
        ),
        Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
    ) || argument.shape != ValueShape::borrowed_reference(byte_size, 8)
        || argument.source_byte_offset != 0
        || argument.fixed_array_length.is_some()
        || argument.element_stride.is_some()
    {
        return Err(invalid());
    }
    let mut selected_slots = selected
        .local_storage_slots
        .iter()
        .filter(|candidate| candidate.id == slot);
    let selected_slot = selected_slots.next().ok_or_else(invalid)?;
    if selected_slots.next().is_some()
        || selected_slot.byte_size != byte_size
        || selected_slot.alignment != 8
    {
        return Err(invalid());
    }
    let frame = source::frame(source, selected.machine)?.ok_or_else(invalid)?;
    let mut slots = frame
        .local_storage_slots
        .iter()
        .filter(|candidate| candidate.id == slot);
    let local = slots.next().ok_or_else(invalid)?;
    // Structural views must live in committed frame slots, never in a System V
    // red-zone-only spill frame.
    if frame.red_zone_resident_bytes != 0
        || slots.next().is_some()
        || local.size_bytes != byte_size
        || local.alignment_bytes != 8
        || local.frame_offset_bytes % 8 != 0
        || local
            .frame_offset_bytes
            .checked_add(u64::from(byte_size))
            .is_none_or(|end| end > frame.frame_size_bytes)
    {
        return Err(invalid());
    }
    let mut accesses = selected.memory_accesses.iter().filter(|access| {
        access.origin == origin
            && access.place == argument.place
            && access.role == (SelectedMemoryAccessRole::AddressLocal { slot })
            && access.byte_offset == 0
    });
    let access = accesses.next().ok_or_else(invalid)?;
    if accesses.next().is_some() || access.byte_offset != 0 || access.byte_count != byte_size {
        return Err(invalid());
    }
    let mut instructions = selected.blocks.iter().flat_map(|block| {
        block
            .instructions
            .iter()
            .filter(|instruction| instruction.id == access.instruction)
            .map(move |instruction| (block, instruction))
    });
    let (owner_block, instruction) = instructions.next().ok_or_else(invalid)?;
    if instructions.next().is_some()
        || instruction.kind
            != (SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            })
        || match origin {
            selected_instructions::SelectedMemoryAccessOrigin::Operation(producer) => {
                instruction.provenance.operations_slice().last() != Some(&producer)
            }
            selected_instructions::SelectedMemoryAccessOrigin::Block(owner) => {
                instruction.provenance != Default::default()
                    || !(matches!(
                        owner_block.origin,
                        selected_instructions::SelectedBlockOrigin::Source(source)
                            | selected_instructions::SelectedBlockOrigin::Operation {
                                source,
                                ..
                            }
                            if source == owner
                    ) || block_dominates_source_block(selected, owner_block.id, owner))
            }
            selected_instructions::SelectedMemoryAccessOrigin::Edge(_) => true,
        }
        || instruction.operands.len() != 1
    {
        return Err(invalid());
    }
    let pointer = instruction.operands[0].virtual_register;
    let mut registers = selected
        .virtual_registers
        .iter()
        .filter(|register| register.id == pointer);
    let register = registers.next().ok_or_else(invalid)?;
    if registers.next().is_some()
        || register.origin
            != (VirtualRegisterOrigin::AbiTransport {
                instruction: instruction.id,
                place: argument.place,
                byte_offset: 0,
            })
    {
        return Err(invalid());
    }
    Ok(StructuralSourceLocation::Stack {
        byte_offset: u32::try_from(local.frame_offset_bytes).map_err(|_| Error::Overflow)?,
    })
}

/// Returns whether `dominator` dominates every `Source(owner)` / `Operation { source: owner, .. }`
/// block in `selected` (e.g. when `LoopInvariantScalarMotion` hoists a pure `FrameAddress`
/// from a loop header into its dominating preheader).
fn block_dominates_source_block(
    selected: &SelectedFunction,
    dominator: selected_instructions::SelectedBlockId,
    owner: BlockId,
) -> bool {
    let Some(entry_index) = selected.block_index(selected.entry_block) else {
        return false;
    };
    let Some(dominator_index) = selected.block_index(dominator) else {
        return false;
    };
    let is_owner_block = |block: &selected_instructions::SelectedBlock| {
        matches!(
            block.origin,
            selected_instructions::SelectedBlockOrigin::Source(source)
                | selected_instructions::SelectedBlockOrigin::Operation { source, .. }
                if source == owner
        )
    };
    if !selected.blocks.iter().any(is_owner_block) {
        return false;
    }
    let mut visited = vec![false; selected.blocks.len()];
    let mut worklist = Vec::with_capacity(selected.blocks.len().min(64));
    if entry_index != dominator_index {
        visited[entry_index] = true;
        worklist.push(entry_index);
    }
    while let Some(block_index) = worklist.pop() {
        if is_owner_block(&selected.blocks[block_index]) {
            return false;
        }
        for successor in
            selected_instructions::terminator_successors(&selected.blocks[block_index].terminator)
        {
            let Some(successor_index) = selected.block_index(successor.block) else {
                return false;
            };
            if successor_index != dominator_index && !visited[successor_index] {
                visited[successor_index] = true;
                worklist.push(successor_index);
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionId, SelectedInstructionProvenance,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::{EdgeId, MachineId};
    use std::sync::Arc;

    fn make_terminator_instruction(id: u32, kind: SelectedInstructionKind) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: register_model::RegisterConstraintKey::instruction(0),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn make_successor(target: u32, source_target: u64) -> SelectedSuccessor {
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(1).unwrap()),
            source_target: BlockId::new(source_target).unwrap(),
            block: SelectedBlockId(target),
            work: Vec::new(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
        }
    }

    #[test]
    fn hoisted_frame_address_dominator_admits_preheader_and_refuses_back_edge() {
        let loop_header_source = BlockId::new(2).unwrap();
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                // b0 (entry) -> b1 (EdgeTransfer preheader)
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: make_terminator_instruction(1, SelectedInstructionKind::Jump),
                        successor: make_successor(1, 2),
                    },
                },
                // b1 (EdgeTransfer preheader for BlockId(2)) -> b2 (loop header)
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::EdgeTransfer {
                        edge: EdgeId::new(1).unwrap(),
                        target: loop_header_source,
                    },
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: make_terminator_instruction(2, SelectedInstructionKind::Jump),
                        successor: make_successor(2, 2),
                    },
                },
                // b2 (loop header, Source(BlockId(2))) -> {b3 (latch), b4 (exit)}
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(loop_header_source),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: make_terminator_instruction(3, SelectedInstructionKind::Jump),
                        when_nonzero: make_successor(3, 3),
                        when_zero: make_successor(4, 4),
                    },
                },
                // b3 (back-edge latch) -> b2
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::EdgeTransfer {
                        edge: EdgeId::new(2).unwrap(),
                        target: loop_header_source,
                    },
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: make_terminator_instruction(4, SelectedInstructionKind::Jump),
                        successor: make_successor(2, 2),
                    },
                },
                // b4 (exit)
                SelectedBlock {
                    id: SelectedBlockId(4),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        psi_return_edge: EdgeId::new(3).unwrap(),
                        instruction: make_terminator_instruction(
                            5,
                            SelectedInstructionKind::ReturnUnit,
                        ),
                    },
                },
            ]
            .into(),
        };

        // Positive: entry (b0) and preheader (b1) dominate loop header BlockId(2).
        assert!(block_dominates_source_block(
            &function,
            SelectedBlockId(0),
            loop_header_source
        ));
        assert!(block_dominates_source_block(
            &function,
            SelectedBlockId(1),
            loop_header_source
        ));
        // Negative: loop latch (b3) and exit (b4) do NOT dominate BlockId(2).
        assert!(!block_dominates_source_block(
            &function,
            SelectedBlockId(3),
            loop_header_source
        ));
        assert!(!block_dominates_source_block(
            &function,
            SelectedBlockId(4),
            loop_header_source
        ));
    }
}
