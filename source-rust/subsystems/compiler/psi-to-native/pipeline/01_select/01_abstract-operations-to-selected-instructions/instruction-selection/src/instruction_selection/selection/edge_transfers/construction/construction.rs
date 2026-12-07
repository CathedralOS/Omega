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
    SelectedInstructionProvenance, SelectedSelectionConstraints, SelectedTerminator,
    VirtualRegister, VirtualRegisterOrigin, terminator_successors_mut,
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
        let conditional = matches!(
            source.terminator,
            SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
                | selected_instructions::conditional_branch_less_pair_pattern!(..)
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
