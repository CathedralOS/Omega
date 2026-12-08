use super::emission::Emission;
use super::{
    SelectedBlockOrigin, SelectedFunction, SelectedSuccessorRole, SelectedValueTransport,
    VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::value_provenance;
use crate::instruction_selection::selection::edge_transfers::instruction_count;
use crate::instruction_selection::selection::edge_transfers::invalid;
use register_model::PreparedRegisterConstraintCatalog;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedSelectionConstraints, SelectedSuccessor,
    SelectedTerminator, VirtualRegister, VirtualRegisterOrigin, terminator_successors,
    terminator_successors_mut,
};
pub(crate) mod structural_case;

pub(crate) fn prepare(
    function_index: usize,
    function: &mut SelectedFunction,
    constraints: &SelectedSelectionConstraints,
    catalog: &PreparedRegisterConstraintCatalog,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    mut edge_work: Vec<super::EdgeWork>,
) -> Result<(), SelectedInstructionError> {
    let source_count = function.blocks.len();
    let mut next_instruction = instruction_count(function)
        + edge_work
            .iter()
            .map(|work| work.preparation.len() + work.cleanup.len())
            .sum::<usize>();
    let mut bridges = Vec::new();
    let mut unbridged_fallthroughs = Vec::new();
    let mut fallthrough_next = Vec::<(SelectedBlockId, SelectedBlockId)>::new();
    let entry_block = function.entry_block;
    let exits_function = compute_exit_blocks(&function.blocks);
    let copy_float64 = constraints.keys.copy_float64.and_then(|key| {
        let class = crate::instruction_selection::selection::constraints::row(catalog, key)
            .ok()?
            .operands
            .first()?
            .class;
        Some((key, class))
    });
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    for source in &mut function.blocks {
        maybe_invert_branch_for_fallthrough(
            source,
            entry_block,
            &edge_work,
            &unbridged_fallthroughs,
            &fallthrough_next,
            &exits_function,
        );
        let conditional = matches!(
            source.terminator,
            SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
                | selected_instructions::conditional_branch_less_pair_pattern!(..)
                | selected_instructions::conditional_branch_greater_or_equal_pair_pattern!(..)
        );
        for (position, successor) in terminator_successors_mut(&mut source.terminator)
            .into_iter()
            .enumerate()
        {
            let work = edge_work
                .iter()
                .position(|work| {
                    successor.role == SelectedSuccessorRole::Semantic
                        && Some(work.edge) == successor.psi_edge
                })
                .map(|position| edge_work.remove(position));
            let (preparation, mut cleanup) = work.map_or_else(
                || (Vec::new(), Vec::new()),
                |work| (work.preparation, work.cleanup),
            );
            if successor.structural_case.is_some() && !successor.bindings.is_empty() {
                return Err(invalid(function_index));
            }
            let payload_work = successor.structural_case.as_ref().is_some_and(|case| {
                case.payloads.iter().any(|payload| {
                    payload.transport != selected_instructions::SelectedCasePayloadTransport::Unused
                })
            });
            let active = successor
                .bindings
                .iter()
                .filter_map(|binding| match binding.transport {
                    SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } => Some((binding.semantic, argument, parameter)),
                    SelectedValueTransport::Unused => None,
                })
                .collect::<Vec<_>>();
            if preparation.is_empty()
                && cleanup.is_empty()
                && active.is_empty()
                && !payload_work
                && successor.structural_bindings.iter().all(|binding| {
                    binding.transport == selected_instructions::SelectedStructuralTransport::Unused
                })
            {
                if !conditional || position != 1 {
                    continue;
                }
                let mut current = successor.block;
                let mut closes_cycle = current == source.id;
                while !closes_cycle {
                    let Some((_, next)) = fallthrough_next
                        .iter()
                        .find(|(origin, _)| *origin == current)
                    else {
                        break;
                    };
                    current = *next;
                    closes_cycle = current == source.id;
                }
                if successor.block != entry_block
                    && !unbridged_fallthroughs.contains(&successor.block)
                    && !closes_cycle
                {
                    unbridged_fallthroughs.push(successor.block);
                    fallthrough_next.push((source.id, successor.block));
                    continue;
                }
            }
            let bridge_id = SelectedBlockId(
                u32::try_from(source_count + bridges.len()).map_err(|_| invalid(function_index))?,
            );
            if let SelectedSuccessorRole::OperationContinuation { operation } = successor.role {
                if successor.psi_edge.is_some()
                    || !successor.work.is_empty()
                    || !successor.bindings.is_empty()
                    || !successor.structural_bindings.is_empty()
                    || successor.structural_case.is_some()
                    || !preparation.is_empty()
                    || !cleanup.is_empty()
                {
                    return Err(invalid(function_index));
                }
                let jump_id = SelectedInstructionId(
                    u32::try_from(next_instruction).map_err(|_| invalid(function_index))?,
                );
                next_instruction += 1;
                let jump = crate::instruction_selection::selection::constraints::instruction(
                    jump_id,
                    SelectedInstructionKind::Jump,
                    constraints.keys.jump,
                    &[],
                    SelectedInstructionProvenance::from_data(
                        selected_instructions::SelectedInstructionProvenanceData {
                            operations: vec![operation],
                            ..Default::default()
                        },
                    ),
                    catalog,
                )?;
                bridges.push(SelectedBlock {
                    id: bridge_id,
                    origin: SelectedBlockOrigin::Operation {
                        source: successor.source_target,
                        operation,
                    },
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: jump,
                        successor: successor.clone(),
                    },
                });
                successor.block = bridge_id;
                continue;
            }
            let psi_edge = successor.psi_edge.ok_or_else(|| invalid(function_index))?;
            let mut continuation = successor.clone();
            continuation.role = SelectedSuccessorRole::EdgeTransferContinuation;
            continuation.work.clear();
            let mut instructions = preparation;
            if continuation.structural_case.is_some() {
                structural_case::snapshot(
                    function_index,
                    &mut continuation,
                    &mut contracts.virtual_registers,
                    &mut contracts.memory_accesses,
                    &contracts.local_storage_slots,
                    &mut next_instruction,
                    constraints,
                    catalog,
                    environment,
                    &mut instructions,
                )?;
                continuation
                    .structural_case
                    .as_mut()
                    .ok_or_else(|| invalid(function_index))?
                    .cleanup_actions
                    .clear();
            }
            let mut snapshots = Vec::new();
            let mut transfers = Vec::new();
            let mut descriptors = Vec::new();
            let direct_descriptors = cleanup.is_empty()
                && super::descriptors::sources_are_disjoint(
                    &contracts.virtual_registers,
                    &contracts.memory_accesses,
                    &successor.structural_bindings,
                );
            let mut scalar_references = Vec::new();
            for phase in 0..2 {
                if phase == 1 {
                    let mut emission = Emission {
                        function: function_index,
                        registers: &mut contracts.virtual_registers,
                        memory: &mut contracts.memory_accesses,
                        instructions: &mut instructions,
                        next_instruction: &mut next_instruction,
                        edge: psi_edge,
                        environment,
                        constraints,
                        catalog,
                    };
                    if !direct_descriptors {
                        descriptors = super::descriptors::snapshot(
                            &mut emission,
                            &mut contracts.local_storage_slots,
                            &successor.structural_bindings,
                        )?;
                    }
                    scalar_references = super::scalar_references::snapshot(
                        &mut emission,
                        &successor.structural_bindings,
                    )?;
                    instructions.append(&mut cleanup);
                }
                for (position, (semantic, argument, _)) in active.iter().enumerate() {
                    let input = if phase == 0 {
                        *argument
                    } else {
                        snapshots[position]
                    };
                    let source_register = contracts
                        .virtual_registers
                        .get(argument.0 as usize)
                        .cloned()
                        .ok_or_else(|| invalid(function_index))?;
                    let output = VirtualRegisterId(
                        u32::try_from(contracts.virtual_registers.len())
                            .map_err(|_| invalid(function_index))?,
                    );
                    let instruction_id = SelectedInstructionId(
                        u32::try_from(next_instruction).map_err(|_| invalid(function_index))?,
                    );
                    next_instruction += 1;
                    contracts.virtual_registers.push(VirtualRegister {
                        id: output,
                        scalar_type: source_register.scalar_type,
                        class: source_register.class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: instruction_id,
                            source_value: semantic.argument,
                        },
                        definition_site: source_register.definition_site,
                        entry_fixed_view: None,
                    });
                    let (copy_kind, copy_key) = if let Some((key, float_class)) = copy_float64
                        && source_register.class == float_class
                    {
                        (SelectedInstructionKind::CopyFloat64, key)
                    } else {
                        (SelectedInstructionKind::CopyI64, constraints.keys.copy_i64)
                    };
                    instructions.push(
                        crate::instruction_selection::selection::constraints::instruction(
                            instruction_id,
                            copy_kind,
                            copy_key,
                            &[input, output],
                            value_provenance(semantic.argument),
                            catalog,
                        )?,
                    );
                    if phase == 0 {
                        snapshots.push(output);
                    } else {
                        transfers.push(output);
                    }
                }
            }
            {
                let mut emission = Emission {
                    function: function_index,
                    registers: &mut contracts.virtual_registers,
                    memory: &mut contracts.memory_accesses,
                    instructions: &mut instructions,
                    next_instruction: &mut next_instruction,
                    edge: psi_edge,
                    environment,
                    constraints,
                    catalog,
                };
                if direct_descriptors {
                    super::descriptors::store_direct(
                        &mut emission,
                        &successor.structural_bindings,
                    )?;
                } else {
                    super::descriptors::store(
                        &mut emission,
                        &successor.structural_bindings,
                        &descriptors,
                    )?;
                }
                super::scalar_references::store(&mut emission, &scalar_references)?;
                super::addresses::store(&mut emission, &successor.structural_bindings)?;
            }
            let mut position = 0;
            for binding in &mut continuation.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
                    *argument = transfers[position];
                    position += 1;
                }
            }
            let jump_id = SelectedInstructionId(
                u32::try_from(next_instruction).map_err(|_| invalid(function_index))?,
            );
            next_instruction += 1;
            let jump = crate::instruction_selection::selection::constraints::instruction(
                jump_id,
                SelectedInstructionKind::Jump,
                constraints.keys.jump,
                &[],
                SelectedInstructionProvenance::default(),
                catalog,
            )?;
            bridges.push(SelectedBlock {
                id: bridge_id,
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: psi_edge,
                    target: successor.source_target,
                },
                instructions,
                terminator: SelectedTerminator::Jump {
                    instruction: jump,
                    successor: continuation,
                },
            });
            successor.block = bridge_id;
            for binding in &mut successor.bindings {
                binding.transport = SelectedValueTransport::Unused;
            }
            for binding in &mut successor.structural_bindings {
                binding.transport = selected_instructions::SelectedStructuralTransport::Unused;
            }
            if let Some(case) = &mut successor.structural_case {
                for payload in &mut case.payloads {
                    payload.transport = selected_instructions::SelectedCasePayloadTransport::Unused;
                }
            }
        }
    }
    if !edge_work.is_empty() {
        return Err(invalid(function_index));
    }
    function.blocks.extend(bridges);
    Ok(())
}

fn successor_needs_no_work(successor: &SelectedSuccessor, edge_work: &[super::EdgeWork]) -> bool {
    let has_work = edge_work.iter().any(|work| {
        successor.role == SelectedSuccessorRole::Semantic
            && Some(work.edge) == successor.psi_edge
            && (!work.preparation.is_empty() || !work.cleanup.is_empty())
    });
    let payload_work = successor.structural_case.as_ref().is_some_and(|case| {
        case.payloads.iter().any(|payload| {
            payload.transport != selected_instructions::SelectedCasePayloadTransport::Unused
        })
    });
    let has_active_bindings = successor
        .bindings
        .iter()
        .any(|binding| matches!(binding.transport, SelectedValueTransport::Registers { .. }));
    let has_active_structural = successor.structural_bindings.iter().any(|binding| {
        binding.transport != selected_instructions::SelectedStructuralTransport::Unused
    });
    !has_work && !payload_work && !has_active_bindings && !has_active_structural
}

fn can_fall_through_directly(
    source_id: SelectedBlockId,
    target: SelectedBlockId,
    entry_block: SelectedBlockId,
    unbridged_fallthroughs: &[SelectedBlockId],
    fallthrough_next: &[(SelectedBlockId, SelectedBlockId)],
) -> bool {
    if target == entry_block || unbridged_fallthroughs.contains(&target) {
        return false;
    }
    let mut current = target;
    let mut closes_cycle = current == source_id;
    while !closes_cycle {
        let Some((_, next)) = fallthrough_next
            .iter()
            .find(|(origin, _)| *origin == current)
        else {
            break;
        };
        current = *next;
        closes_cycle = current == source_id;
    }
    !closes_cycle
}

// Identify blocks that unconditionally exit the function (no intra-function
// successors, or an unconditional jump chain to such a block). Conditional
// branches prefer falling through into non-exit continuations rather than
// cold return/tail-call/trap epilogues.
fn compute_exit_blocks(blocks: &selected_instructions::SelectedBlocks) -> Vec<bool> {
    let max_id = blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .map_or(0, |m| m + 1);
    let mut exits = vec![false; max_id];
    for block in blocks {
        if terminator_successors(&block.terminator).is_empty() {
            exits[block.id.0 as usize] = true;
        }
    }
    loop {
        let mut changed = false;
        for block in blocks {
            let idx = block.id.0 as usize;
            if exits[idx] {
                continue;
            }
            if let SelectedTerminator::Jump { successor, .. } = &block.terminator
                && exits
                    .get(successor.block.0 as usize)
                    .copied()
                    .unwrap_or(false)
            {
                exits[idx] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    exits
}

// When a conditional branch (`b.ne`/`b.eq`/`b.lo`/`b.hs`/`b.lt`/`b.ge` and
// x86-64 equivalents) would otherwise insert a trampoline bridge on its
// fallthrough edge, or would fall through into an unconditional function exit
// while its taken successor continues inside the function, flip it to its exact
// inverse whenever doing so does not add a bridge or close a fallthrough cycle.
fn maybe_invert_branch_for_fallthrough(
    source: &mut SelectedBlock,
    entry_block: SelectedBlockId,
    edge_work: &[super::EdgeWork],
    unbridged_fallthroughs: &[SelectedBlockId],
    fallthrough_next: &[(SelectedBlockId, SelectedBlockId)],
    exits_function: &[bool],
) {
    let pair = match &source.terminator {
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero: taken,
            when_zero: fallthrough,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero => {
            Some((taken, fallthrough))
        }
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero: taken,
            when_nonzero: fallthrough,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchZero => {
            Some((taken, fallthrough))
        }
        SelectedTerminator::ConditionalBranchU64LessThan {
            instruction,
            when_less: taken,
            when_not_less: fallthrough,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchU64LessThan => {
            Some((taken, fallthrough))
        }
        SelectedTerminator::ConditionalBranchI64LessThan {
            instruction,
            when_less: taken,
            when_not_less: fallthrough,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchI64LessThan => {
            Some((taken, fallthrough))
        }
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less: taken,
            when_less: fallthrough,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual => {
            Some((taken, fallthrough))
        }
        SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction,
            when_not_less: taken,
            when_less: fallthrough,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual => {
            Some((taken, fallthrough))
        }
        _ => None,
    };
    let Some((taken, fallthrough)) = pair else {
        return;
    };
    let fallthrough_no_work = successor_needs_no_work(fallthrough, edge_work);
    let fallthrough_ok = fallthrough_no_work
        && can_fall_through_directly(
            source.id,
            fallthrough.block,
            entry_block,
            unbridged_fallthroughs,
            fallthrough_next,
        );
    let taken_no_work = successor_needs_no_work(taken, edge_work);
    let taken_direct_ok = taken_no_work
        && can_fall_through_directly(
            source.id,
            taken.block,
            entry_block,
            unbridged_fallthroughs,
            fallthrough_next,
        );
    let avoid_fallthrough_bridge = !fallthrough_ok && taken_direct_ok;
    let fallthrough_exits = exits_function
        .get(fallthrough.block.0 as usize)
        .copied()
        .unwrap_or(false);
    let taken_exits = exits_function
        .get(taken.block.0 as usize)
        .copied()
        .unwrap_or(false);
    // When the fallthrough exits the function (cold epilogue/tail-call/trap)
    // and the taken target continues in the function (loop body or hot path),
    // invert so the continuation falls through — either directly or via its
    // already-required edge-transfer bridge — without adding any bridge.
    let prefer_hot_fallthrough = fallthrough_exits
        && !taken_exits
        && fallthrough_no_work
        && (taken_direct_ok || !taken_no_work);
    if !avoid_fallthrough_bridge && !prefer_hot_fallthrough {
        return;
    }

    let placeholder = SelectedTerminator::Jump {
        instruction: selected_instructions::terminator_instruction(&source.terminator).clone(),
        successor: fallthrough.clone(),
    };
    let old = std::mem::replace(&mut source.terminator, placeholder);
    source.terminator = match old {
        SelectedTerminator::ConditionalBranch {
            mut instruction,
            when_nonzero,
            when_zero,
        } => {
            instruction.kind = SelectedInstructionKind::ConditionalBranchZero;
            SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero,
                when_nonzero,
            }
        }
        SelectedTerminator::ConditionalBranchZero {
            mut instruction,
            when_zero,
            when_nonzero,
        } => {
            instruction.kind = SelectedInstructionKind::ConditionalBranchNonZero;
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero,
                when_zero,
            }
        }
        SelectedTerminator::ConditionalBranchU64LessThan {
            mut instruction,
            when_less,
            when_not_less,
        } => {
            instruction.kind = SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual;
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction,
                when_not_less,
                when_less,
            }
        }
        SelectedTerminator::ConditionalBranchI64LessThan {
            mut instruction,
            when_less,
            when_not_less,
        } => {
            instruction.kind = SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual;
            SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                instruction,
                when_not_less,
                when_less,
            }
        }
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            mut instruction,
            when_not_less,
            when_less,
        } => {
            instruction.kind = SelectedInstructionKind::ConditionalBranchU64LessThan;
            SelectedTerminator::ConditionalBranchU64LessThan {
                instruction,
                when_less,
                when_not_less,
            }
        }
        SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            mut instruction,
            when_not_less,
            when_less,
        } => {
            instruction.kind = SelectedInstructionKind::ConditionalBranchI64LessThan;
            SelectedTerminator::ConditionalBranchI64LessThan {
                instruction,
                when_less,
                when_not_less,
            }
        }
        _ => unreachable!(),
    };
}

#[cfg(test)]
mod tests {
    use super::maybe_invert_branch_for_fallthrough;
    use register_model::RegisterConstraintKey;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedInstruction,
        SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::BlockId;

    fn branch_instruction(id: u32, kind: SelectedInstructionKind) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn plain_successor(block: u32) -> SelectedSuccessor {
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block) + 1).expect("nonzero block"),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        }
    }

    #[test]
    fn flips_nonzero_branch_when_fallthrough_is_already_claimed() {
        let mut block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: branch_instruction(
                    0,
                    SelectedInstructionKind::ConditionalBranchNonZero,
                ),
                when_nonzero: plain_successor(2),
                when_zero: plain_successor(3),
            },
        };
        let entry = SelectedBlockId(0);
        let claimed = vec![SelectedBlockId(3)];
        let next = vec![(SelectedBlockId(0), SelectedBlockId(3))];

        maybe_invert_branch_for_fallthrough(&mut block, entry, &[], &claimed, &next, &[]);

        match block.terminator {
            SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero,
                when_nonzero,
            } => {
                assert_eq!(
                    instruction.kind,
                    SelectedInstructionKind::ConditionalBranchZero
                );
                assert_eq!(when_zero.block, SelectedBlockId(3));
                assert_eq!(when_nonzero.block, SelectedBlockId(2));
            }
            other => panic!("expected flipped ConditionalBranchZero, got {other:?}"),
        }
    }

    #[test]
    fn keeps_original_direction_when_taken_target_would_close_fallthrough_cycle() {
        let mut block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: branch_instruction(0, SelectedInstructionKind::ConditionalBranchZero),
                when_zero: plain_successor(1),
                when_nonzero: plain_successor(0),
            },
        };
        let entry = SelectedBlockId(0);

        maybe_invert_branch_for_fallthrough(&mut block, entry, &[], &[], &[], &[]);

        assert!(matches!(
            block.terminator,
            SelectedTerminator::ConditionalBranchZero { .. }
        ));
    }

    #[test]
    fn flips_u64_less_than_branch_to_greater_or_equal_when_fallthrough_is_claimed() {
        let mut block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: branch_instruction(
                    0,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                ),
                when_less: plain_successor(2),
                when_not_less: plain_successor(3),
            },
        };
        let entry = SelectedBlockId(0);
        let claimed = vec![SelectedBlockId(3)];
        let next = vec![(SelectedBlockId(0), SelectedBlockId(3))];

        maybe_invert_branch_for_fallthrough(&mut block, entry, &[], &claimed, &next, &[]);

        match block.terminator {
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction,
                when_not_less,
                when_less,
            } => {
                assert_eq!(
                    instruction.kind,
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                );
                assert_eq!(when_not_less.block, SelectedBlockId(3));
                assert_eq!(when_less.block, SelectedBlockId(2));
            }
            other => panic!("expected flipped ConditionalBranchU64GreaterOrEqual, got {other:?}"),
        }
    }

    #[test]
    fn flips_branch_when_fallthrough_exits_and_taken_continues() {
        let mut block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: branch_instruction(
                    0,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                ),
                when_less: plain_successor(2),
                when_not_less: plain_successor(3),
            },
        };
        let entry = SelectedBlockId(0);
        // Block 3 unconditionally exits; block 2 continues inside the function.
        let exits = [false, false, false, true];

        maybe_invert_branch_for_fallthrough(&mut block, entry, &[], &[], &[], &exits);

        match block.terminator {
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction,
                when_not_less,
                when_less,
            } => {
                assert_eq!(
                    instruction.kind,
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                );
                assert_eq!(when_not_less.block, SelectedBlockId(3));
                assert_eq!(when_less.block, SelectedBlockId(2));
            }
            other => panic!("expected flipped ConditionalBranchU64GreaterOrEqual, got {other:?}"),
        }
    }

    #[test]
    fn keeps_branch_when_both_targets_exit_or_taken_is_entry_backedge() {
        let mut both_exit = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: branch_instruction(
                    0,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                ),
                when_less: plain_successor(2),
                when_not_less: plain_successor(3),
            },
        };
        let entry = SelectedBlockId(0);
        maybe_invert_branch_for_fallthrough(
            &mut both_exit,
            entry,
            &[],
            &[],
            &[],
            &[false, false, true, true],
        );
        assert!(matches!(
            both_exit.terminator,
            SelectedTerminator::ConditionalBranchU64LessThan { .. }
        ));

        // Taken target is entry block (direct zero-work backedge): do not invert
        // because inverting would introduce a new jump bridge.
        let mut backedge = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: branch_instruction(
                    0,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                ),
                when_less: plain_successor(0),
                when_not_less: plain_successor(3),
            },
        };
        maybe_invert_branch_for_fallthrough(
            &mut backedge,
            entry,
            &[],
            &[],
            &[],
            &[false, false, false, true],
        );
        assert!(matches!(
            backedge.terminator,
            SelectedTerminator::ConditionalBranchU64LessThan { .. }
        ));
    }
}
