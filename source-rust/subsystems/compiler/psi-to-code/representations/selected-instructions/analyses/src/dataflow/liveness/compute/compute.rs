// Anchor for backward liveness computation over `SelectedFunction`s.
//
// `compute_terminal_liveness` runs `compute_function` sequentially across a program. Each function
// first rejects unsupported operand constraints (`UseDef`, malformed ties, and incompatible
// early-clobbers) and validates edge value transports, then solves backward block-level
// liveness in `flow::FunctionFlow`. Full `compute_function` assigns dense `LivenessPosition`s
// across each block's instructions plus terminator and materializes `BlockLiveness` and
// `SuccessorLiveness`; `compute_function_flow_compact` stops at the bitset `FunctionFlow`
// so `live_ranges::compute::from_flow` can build live ranges directly without materializing
// per-block vectors. `compute_function_units_filtered` computes per-instruction liveness
// restricted to a caller-supplied subset of architectural register units and blocks.

use std::sync::Arc;

use crate::liveness::LivenessError;
use register_model::{RegisterMask, RegisterOperandAccess, RegisterUnitId, UnitBitSet};
use selected_instructions::{
    BlockLiveness, EntryDefinition, FunctionLiveness, InstructionLiveness, LivenessPlan,
    LivenessPosition, OperandPosition, SelectedBlock, SelectedFunction, SelectedInstruction,
    SuccessorLiveness,
};

mod control;
mod flow;

pub(crate) use flow::FunctionFlow;

pub(crate) fn compute_terminal_liveness(
    selected: &impl crate::SelectedProgramView,
) -> Result<LivenessPlan, LivenessError> {
    let plan = selected.selected_plan();
    let rows = &plan.functions;
    let compute = |index| compute_function(index, &rows[index]).map(Arc::new);
    let functions = (0..rows.len())
        .map(compute)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(LivenessPlan {
        selected: selected.shared_selected_plan(),
        optimization_unit: selected.optimization_unit_identity(),
        work_schedule: selected.work_schedule_identity(),
        target: plan.target,
        functions,
    })
}

pub struct UnitInstructionLiveness {
    pub instruction: selected_instructions::SelectedInstructionId,
    pub unit_live_in: Vec<RegisterUnitId>,
    pub unit_live_out: Vec<RegisterUnitId>,
}
pub struct UnitBlockLiveness {
    pub unit_live_in: Vec<RegisterUnitId>,
    pub instructions: Vec<UnitInstructionLiveness>,
}
pub struct UnitFunctionLiveness {
    pub blocks: Vec<UnitBlockLiveness>,
}
pub fn compute_function_units_filtered(
    function_index: usize,
    function: &SelectedFunction,
    unit_filter: &[RegisterUnitId],
    needed_blocks: &[bool],
) -> Result<UnitFunctionLiveness, LivenessError> {
    let filter = UnitBitSet::from_units(unit_filter);
    let flow = flow::FunctionFlow::compute_units_filtered(function_index, function, &filter)?;
    let filter_mask = filter.inline();
    let blocks = function
        .blocks
        .iter()
        .enumerate()
        .map(|(index, block)| {
            if !needed_blocks.get(index).copied().unwrap_or(false) {
                return UnitBlockLiveness {
                    unit_live_in: Vec::new(),
                    instructions: Vec::new(),
                };
            }
            let state = &flow.blocks[index];
            let has_local_unit_use = if flow.can_use_unit_masks {
                function
                    .blocks
                    .block_unit_masks(index)
                    .is_some_and(|(uses, ..)| uses.intersects(filter_mask))
            } else {
                function
                    .blocks
                    .block_implicit_units_and_fixed_views(index)
                    .is_some_and(|(units, _)| units.iter().any(|unit| filter.contains(*unit)))
            };
            let unit_exit = flow.block_unit_exit(index);
            if unit_exit.is_empty() && !has_local_unit_use {
                return UnitBlockLiveness {
                    unit_live_in: Vec::new(),
                    instructions: Vec::new(),
                };
            }
            let mut instructions = Vec::with_capacity(block.instructions.len() + 1);
            if flow.can_use_unit_masks {
                let mut live_mask = state.unit_exit_mask;
                for instruction in block_instructions(block).rev() {
                    let unit_live_out = flow::mask_to_units(live_mask);
                    for killed in instruction
                        .implicit_defs
                        .iter()
                        .chain(&instruction.clobbers)
                    {
                        if filter_mask.contains(usize::from(killed.0)) {
                            live_mask &= !RegisterMask::bit(usize::from(killed.0));
                        }
                    }
                    for used in &instruction.implicit_uses {
                        if filter_mask.contains(usize::from(used.0)) {
                            live_mask.set(usize::from(used.0));
                        }
                    }
                    instructions.push(UnitInstructionLiveness {
                        instruction: instruction.id,
                        unit_live_in: flow::mask_to_units(live_mask),
                        unit_live_out,
                    });
                }
            } else {
                let mut live = UnitBitSet::from_units(unit_exit);
                for instruction in block_instructions(block).rev() {
                    let unit_live_out = live.to_sorted_vec();
                    for killed in instruction
                        .implicit_defs
                        .iter()
                        .chain(&instruction.clobbers)
                    {
                        if filter.contains(*killed) {
                            live.remove(*killed);
                        }
                    }
                    for used in &instruction.implicit_uses {
                        if filter.contains(*used) {
                            live.insert(*used);
                        }
                    }
                    instructions.push(UnitInstructionLiveness {
                        instruction: instruction.id,
                        unit_live_in: live.to_sorted_vec(),
                        unit_live_out,
                    });
                }
            }
            instructions.reverse();
            UnitBlockLiveness {
                unit_live_in: flow.block_unit_entry(index).to_vec(),
                instructions,
            }
        })
        .collect();
    Ok(UnitFunctionLiveness { blocks })
}

pub(crate) fn compute_function_flow(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<flow::FunctionFlow, LivenessError> {
    reject_unsupported_constraints(function_index, function)?;
    super::edge_values::validate_transports(function_index, function)?;
    flow::FunctionFlow::compute(function_index, function)
}

pub use flow::FlowScratch;

pub(crate) fn compute_function_flow_compact(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<flow::FunctionFlow, LivenessError> {
    let mut scratch = FlowScratch::default();
    compute_function_flow_compact_with_scratch(function_index, function, &mut scratch)
}

pub(crate) fn compute_function_flow_compact_with_scratch(
    function_index: usize,
    function: &SelectedFunction,
    scratch: &mut FlowScratch,
) -> Result<flow::FunctionFlow, LivenessError> {
    let mut flow = scratch.take_flow();
    compute_function_flow_compact_into(&mut flow, function_index, function, scratch)?;
    Ok(flow)
}

pub(crate) fn compute_function_flow_compact_into(
    flow: &mut flow::FunctionFlow,
    function_index: usize,
    function: &SelectedFunction,
    scratch: &mut FlowScratch,
) -> Result<(), LivenessError> {
    reject_unsupported_constraints(function_index, function)?;
    super::edge_values::validate_transports_reusing(
        function_index,
        function,
        &mut scratch.parameters_buf,
        &mut scratch.operations_buf,
        &mut scratch.calls_buf,
    )?;
    flow::FunctionFlow::compute_compact_into(flow, function_index, function, scratch)
}

pub(crate) fn recycle_function_flow(scratch: &mut FlowScratch, flow: flow::FunctionFlow) {
    scratch.recycle_flow(flow);
}

pub(crate) fn compute_function(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<FunctionLiveness, LivenessError> {
    compute_function_inner(function_index, function)
}

fn compute_function_inner(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<FunctionLiveness, LivenessError> {
    let mut flow = compute_function_flow(function_index, function)?;

    let mut block_first_pos = Vec::with_capacity(function.blocks.len());
    let mut next_position = 0_u32;
    for block in &function.blocks {
        block_first_pos.push(next_position);
        let count = u32::try_from(block.instructions.len() + 1).map_err(|_| {
            LivenessError::NonDensePositions {
                function: function_index,
            }
        })?;
        next_position =
            next_position
                .checked_add(count)
                .ok_or(LivenessError::NonDensePositions {
                    function: function_index,
                })?;
    }

    let entry_definitions = function
        .virtual_registers
        .iter()
        .filter(|register| function.is_entry_register(register))
        .map(|register| EntryDefinition {
            virtual_register: register.id,
            class: register.class,
            fixed_view: register.entry_fixed_view,
        })
        .collect();
    let total_operands = function.blocks.total_operand_count().unwrap_or(0);
    let mut operand_positions = arena::Arena::with_capacity(total_operands);
    let mut operand_spans = Vec::with_capacity(next_position as usize);
    let mut pos_cursor = 0_u32;
    for block in &function.blocks {
        for instruction in block_instructions(block) {
            let instruction_position = LivenessPosition(pos_cursor);
            pos_cursor += 1;
            operand_spans.push(
                operand_positions.insert_many(instruction.operands.iter().map(|operand| {
                    OperandPosition {
                        position: instruction_position,
                        instruction: instruction.id,
                        operand: operand.operand,
                        virtual_register: operand.virtual_register,
                        access: operand.access,
                        class: operand.class,
                        fixed_view: operand.fixed_view,
                        tied_to: operand.tied_to,
                        early_clobber: operand.early_clobber,
                    }
                })),
            );
        }
    }
    let blocks = function
        .blocks
        .iter()
        .enumerate()
        .map(|(block_index, block)| {
            materialize_block(
                function_index,
                block,
                block_first_pos[block_index],
                &operand_spans,
                &mut flow,
                block_index,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(FunctionLiveness {
        machine: function.machine,
        entry_definitions,
        operand_positions,
        blocks,
    })
}

pub(super) fn reject_unsupported_constraints(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<(), LivenessError> {
    let mut tied_edges = Vec::new();
    let mut early_rows = Vec::new();
    for instruction in function
        .blocks
        .iter()
        .enumerate()
        .filter(|&(block_index, _)| function.blocks.block_has_constraint_operands(block_index))
        .flat_map(|(_, block)| block_instructions(block))
    {
        let mut has_early = false;
        let mut has_tied = false;
        for operand in &instruction.operands {
            if operand.access == RegisterOperandAccess::UseDef {
                return Err(LivenessError::UnsupportedUseDef {
                    function: function_index,
                    instruction: instruction.id.0,
                    operand: operand.operand,
                });
            }
            has_early |= operand.early_clobber;
            has_tied |= operand.tied_to.is_some();
        }
        if has_early {
            let early = instruction
                .operands
                .iter()
                .filter(|operand| operand.early_clobber)
                .collect::<Vec<_>>();
            let compatible = crate::dataflow::early_clobber_operands_compatible(
                &instruction.operands,
                early.first().and_then(|definition| definition.tied_to),
                |operand| {
                    (
                        operand.operand,
                        operand.virtual_register,
                        operand.access,
                        operand.class,
                    )
                },
            );
            if early.len() > 1 {
                let valid = compatible
                    && instruction.operands.iter().all(|operand| {
                        operand.tied_to.is_none()
                            && matches!(
                                (operand.access, operand.early_clobber),
                                (RegisterOperandAccess::Use, false)
                                    | (RegisterOperandAccess::Def, true)
                            )
                    })
                    && instruction
                        .operands
                        .iter()
                        .any(|operand| operand.access == RegisterOperandAccess::Use);
                if !valid {
                    return Err(LivenessError::UnsupportedEarlyClobber {
                        function: function_index,
                        instruction: instruction.id.0,
                        operand: early[1].operand,
                    });
                }
                for definition in early {
                    early_rows.push((
                        instruction.id.0,
                        definition.operand,
                        definition.virtual_register,
                        None,
                        instruction
                            .operands
                            .iter()
                            .filter(|operand| operand.access == RegisterOperandAccess::Use)
                            .map(|operand| (operand.virtual_register, operand.operand))
                            .collect::<Vec<_>>(),
                    ));
                }
            } else if !early.is_empty() {
                let definition = early[0];
                let tied_source = definition
                    .tied_to
                    .and_then(|operand| instruction.operand(operand));
                let valid_source = tied_source.is_none_or(|source| {
                    source.access == RegisterOperandAccess::Use
                        && source.operand < definition.operand
                        && source.virtual_register != definition.virtual_register
                        && source.class == definition.class
                        && source.tied_to.is_none()
                });
                let valid = compatible
                    && early.len() == 1
                    && definition.access == RegisterOperandAccess::Def
                    && instruction.operands.len() > 1
                    && valid_source
                    && instruction.operands.iter().all(|operand| {
                        operand.operand == definition.operand
                            || (tied_source.is_some_and(|source| source.operand == operand.operand)
                                && operand.tied_to.is_none())
                            || (operand.tied_to.is_none()
                                && operand.access == RegisterOperandAccess::Use)
                    });
                let unrelated_use_count = instruction
                    .operands
                    .iter()
                    .filter(|operand| {
                        operand.operand != definition.operand
                            && tied_source.is_none_or(|source| source.operand != operand.operand)
                    })
                    .count();
                if !valid || tied_source.is_some() && unrelated_use_count == 0 {
                    let operand = early.get(1).copied().unwrap_or(definition).operand;
                    return Err(LivenessError::UnsupportedEarlyClobber {
                        function: function_index,
                        instruction: instruction.id.0,
                        operand,
                    });
                }
                early_rows.push((
                    instruction.id.0,
                    definition.operand,
                    definition.virtual_register,
                    tied_source.map(|source| source.virtual_register),
                    instruction
                        .operands
                        .iter()
                        .filter(|operand| {
                            operand.operand != definition.operand
                                && tied_source
                                    .is_none_or(|source| source.operand != operand.operand)
                        })
                        .map(|operand| (operand.virtual_register, operand.operand))
                        .collect::<Vec<_>>(),
                ));
            }
        }
        if has_tied {
            for definition in instruction
                .operands
                .iter()
                .filter(|operand| operand.tied_to.is_some())
            {
                let Some(use_operand) = instruction
                    .operands
                    .iter()
                    .find(|operand| Some(operand.operand) == definition.tied_to)
                else {
                    return Err(LivenessError::UnsupportedTiedOperand {
                        function: function_index,
                        instruction: instruction.id.0,
                        operand: definition.operand,
                    });
                };
                if definition.access != RegisterOperandAccess::Def
                    || use_operand.access != RegisterOperandAccess::Use
                    || definition.operand <= use_operand.operand
                    || definition.virtual_register == use_operand.virtual_register
                    || definition.class != use_operand.class
                    || use_operand.tied_to.is_some()
                {
                    return Err(LivenessError::UnsupportedTiedOperand {
                        function: function_index,
                        instruction: instruction.id.0,
                        operand: definition.operand,
                    });
                }
                tied_edges.push((use_operand.virtual_register, definition.virtual_register));
            }
        }
    }
    if early_rows.is_empty() {
        return Ok(());
    }
    let ties = crate::tied_registers::TiedRegisters::new(
        tied_edges,
        early_rows
            .iter()
            .filter_map(|(_, _, definition, source, _)| source.map(|_| *definition)),
    );
    for (instruction, def_operand, definition, tied_source, unrelated) in &early_rows {
        let valid_definition = match tied_source {
            Some(source) => ties.is_only_early_definition(*source, *definition),
            None => !ties.contains(*definition),
        };
        let tied_unrelated = unrelated
            .iter()
            .find(|(register, _)| ties.contains(*register));
        if !valid_definition || tied_unrelated.is_some() {
            return Err(LivenessError::UnsupportedEarlyClobber {
                function: function_index,
                instruction: *instruction,
                operand: tied_unrelated.map_or(*def_operand, |(_, operand)| *operand),
            });
        }
    }
    Ok(())
}

fn materialize_block(
    function_index: usize,
    block: &SelectedBlock,
    block_first_pos: u32,
    operand_spans: &[arena::HandleSpan<OperandPosition>],
    flow: &mut flow::FunctionFlow,
    block_index: usize,
) -> Result<BlockLiveness, LivenessError> {
    let inst_count = block.instructions.len() + 1;
    let mut instructions = Vec::with_capacity(inst_count);
    for (inst_index, instruction) in block_instructions(block).enumerate() {
        let position = block_first_pos + inst_index as u32;
        instructions.push(InstructionLiveness {
            position: LivenessPosition(position),
            instruction: instruction.id,
            operands: operand_spans[position as usize],
        });
    }
    let terminator = selected_instructions::terminator_instruction(&block.terminator);
    let successors = control::successors(&block.terminator)
        .enumerate()
        .map(|(ordinal, successor)| {
            let (target, substitutions) = flow.edge_target_and_subs(block_index, ordinal);
            let target_entry = flow.block_virtual_entry(target);
            let virtual_live = if substitutions.is_empty() {
                target_entry.to_vec()
            } else {
                let mut virtual_live = target_entry
                    .iter()
                    .map(|register| {
                        flow.incoming_argument(function_index, substitutions, *register)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                if virtual_live.len() > 1 {
                    virtual_live.sort_unstable();
                    virtual_live.dedup();
                }
                virtual_live
            };
            Ok(SuccessorLiveness {
                terminator: terminator.id,
                polarity_ordinal: ordinal as u8,
                psi_edge: successor.psi_edge,
                target: successor.block,
                virtual_live,
                unit_live: flow.block_unit_entry(target).to_vec(),
            })
        })
        .collect::<Result<Vec<_>, LivenessError>>()?;
    Ok(BlockLiveness {
        block: block.id,
        source_block: block.source_block(),
        virtual_live_in: flow.block_virtual_entry(block_index).to_vec(),
        virtual_live_out: flow.block_virtual_exit(block_index).to_vec(),
        unit_live_in: flow.block_unit_entry(block_index).to_vec(),
        unit_live_out: flow.block_unit_exit(block_index).to_vec(),
        instructions,
        successors,
    })
}

fn block_instructions(
    block: &SelectedBlock,
) -> impl DoubleEndedIterator<Item = &SelectedInstruction> {
    block.instructions.iter().chain(std::iter::once(
        selected_instructions::terminator_instruction(&block.terminator),
    ))
}

#[cfg(test)]
mod unit_live_set_tests {
    use super::*;

    #[test]
    fn unit_live_set_handles_low_high_and_max_u16_units_in_order() {
        let mut set = UnitBitSet::from_units(&[
            RegisterUnitId(3),
            RegisterUnitId(130),
            RegisterUnitId(u16::MAX),
        ]);
        set.insert(RegisterUnitId(256));
        set.insert(RegisterUnitId(64));
        set.insert(RegisterUnitId(u16::MAX));
        set.remove(RegisterUnitId(130));
        set.insert(RegisterUnitId(1024));
        assert_eq!(
            set.to_sorted_vec(),
            vec![
                RegisterUnitId(3),
                RegisterUnitId(64),
                RegisterUnitId(256),
                RegisterUnitId(1024),
                RegisterUnitId(u16::MAX),
            ]
        );
        set.remove(RegisterUnitId(u16::MAX));
        assert_eq!(
            set.to_sorted_vec(),
            vec![
                RegisterUnitId(3),
                RegisterUnitId(64),
                RegisterUnitId(256),
                RegisterUnitId(1024),
            ]
        );
    }
}
