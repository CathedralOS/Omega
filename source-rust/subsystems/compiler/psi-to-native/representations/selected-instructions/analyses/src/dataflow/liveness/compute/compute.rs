use std::collections::BTreeSet;
use std::sync::Arc;

use crate::liveness::LivenessError;
use register_model::{RegisterOperandAccess, RegisterUnitId};
use selected_instructions::{
    BlockLiveness, EntryDefinition, FunctionLiveness, InstructionLiveness, LivenessPlan,
    LivenessPosition, OperandPosition, SelectedBlock, SelectedFunction, SelectedInstruction,
    SuccessorLiveness, VirtualRegisterId,
};

mod control;
mod flow;

pub(crate) fn compute_terminal_liveness(
    selected: &impl crate::SelectedProgramView,
) -> Result<LivenessPlan, LivenessError> {
    let plan = selected.selected_plan();
    let rows = &plan.functions;
    let compute = |index| compute_function(index, &rows[index]).map(Arc::new);
    let functions = if rows.len() > 1 && worker_budget::current_workers() > 1 {
        use rayon::prelude::*;
        let results: Vec<_> = (0..rows.len()).into_par_iter().map(compute).collect();
        results.into_iter().collect::<Result<Vec<_>, _>>()?
    } else {
        (0..rows.len())
            .map(compute)
            .collect::<Result<Vec<_>, _>>()?
    };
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
    let flow = flow::FunctionFlow::compute_units_filtered(function_index, function, unit_filter)?;
    let mut filter_mask = 0u128;
    let mut can_use_mask = true;
    for &u in unit_filter {
        if (u.0 as usize) < 128 {
            filter_mask |= 1u128 << u.0;
        } else {
            can_use_mask = false;
        }
    }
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
            let mask_info = function.blocks.block_unit_masks(index);
            let block_use_mask = can_use_mask
                && mask_info.is_some_and(|(_, _, _, _, has_high_units, _)| !has_high_units);
            let has_local_unit_use = if block_use_mask {
                let (implicit_mask, _, _, _, _, _) = mask_info.unwrap();
                (implicit_mask & filter_mask) != 0
            } else {
                function
                    .blocks
                    .block_implicit_units_and_fixed_views(index)
                    .is_some_and(|(units, _)| units.iter().any(|u| unit_filter.contains(u)))
            };
            if state.unit_exit.is_empty() && !has_local_unit_use {
                return UnitBlockLiveness {
                    unit_live_in: Vec::new(),
                    instructions: Vec::new(),
                };
            }
            let mut instructions = Vec::with_capacity(block.instructions.len() + 1);
            if block_use_mask {
                let mut live_mask = state.unit_exit_mask;
                for instruction in block_instructions(block).rev() {
                    let unit_live_out = flow::mask_to_units(live_mask);
                    for killed in instruction
                        .implicit_defs
                        .iter()
                        .chain(&instruction.clobbers)
                    {
                        let bit = 1u128 << killed.0;
                        if (filter_mask & bit) != 0 {
                            live_mask &= !bit;
                        }
                    }
                    for used in &instruction.implicit_uses {
                        let bit = 1u128 << used.0;
                        if (filter_mask & bit) != 0 {
                            live_mask |= bit;
                        }
                    }
                    instructions.push(UnitInstructionLiveness {
                        instruction: instruction.id,
                        unit_live_in: flow::mask_to_units(live_mask),
                        unit_live_out,
                    });
                }
            } else {
                let mut live: BTreeSet<_> = state.unit_exit.iter().copied().collect();
                for instruction in block_instructions(block).rev() {
                    let unit_live_out = sorted(&live);
                    for killed in instruction
                        .implicit_defs
                        .iter()
                        .chain(&instruction.clobbers)
                    {
                        if unit_filter.contains(killed) {
                            live.remove(killed);
                        }
                    }
                    for used in &instruction.implicit_uses {
                        if unit_filter.contains(used) {
                            live.insert(*used);
                        }
                    }
                    instructions.push(UnitInstructionLiveness {
                        instruction: instruction.id,
                        unit_live_in: sorted(&live),
                        unit_live_out,
                    });
                }
            }
            instructions.reverse();
            UnitBlockLiveness {
                unit_live_in: state.unit_entry.clone(),
                instructions,
            }
        })
        .collect();
    Ok(UnitFunctionLiveness { blocks })
}
fn transfer_units(live: &mut BTreeSet<RegisterUnitId>, instruction: &SelectedInstruction) {
    for killed in instruction
        .implicit_defs
        .iter()
        .chain(&instruction.clobbers)
    {
        live.remove(killed);
    }
    live.extend(instruction.implicit_uses.iter().copied());
}

pub(crate) fn compute_function(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<FunctionLiveness, LivenessError> {
    compute_function_inner(function_index, function, true)
}

pub(crate) fn compute_function_for_ranges(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<FunctionLiveness, LivenessError> {
    compute_function_inner(function_index, function, false)
}

fn compute_function_inner(
    function_index: usize,
    function: &SelectedFunction,
    materialize_instruction_live_sets: bool,
) -> Result<FunctionLiveness, LivenessError> {
    reject_unsupported_constraints(function_index, function)?;
    super::edge_values::validate_transports(function_index, function)?;
    let mut flow = flow::FunctionFlow::compute(function_index, function)?;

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
                materialize_instruction_live_sets,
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
        for operand in &instruction.operands {
            if operand.access == RegisterOperandAccess::UseDef {
                return Err(LivenessError::UnsupportedUseDef {
                    function: function_index,
                    instruction: instruction.id.0,
                    operand: operand.operand,
                });
            }
        }
        if instruction
            .operands
            .iter()
            .any(|operand| operand.early_clobber)
        {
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
        if instruction
            .operands
            .iter()
            .any(|operand| operand.tied_to.is_some())
        {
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
    materialize_instruction_live_sets: bool,
) -> Result<BlockLiveness, LivenessError> {
    let inst_count = block.instructions.len() + 1;
    let instructions = if materialize_instruction_live_sets {
        let state = &flow.blocks[block_index];
        let mut instructions = Vec::with_capacity(inst_count);
        if flow.can_use_unit_masks {
            let mut live_mask = state.unit_exit_mask;
            let mut current_unit_live = state.unit_exit.clone();
            for (rev_idx, instruction) in block_instructions(block).rev().enumerate() {
                let unit_live_out = current_unit_live.clone();
                let (uses, defs) = virtual_uses_defs_vec(instruction);
                if !instruction.implicit_defs.is_empty()
                    || !instruction.clobbers.is_empty()
                    || !instruction.implicit_uses.is_empty()
                {
                    let prev_mask = live_mask;
                    for killed in instruction
                        .implicit_defs
                        .iter()
                        .chain(&instruction.clobbers)
                    {
                        live_mask &= !(1u128 << killed.0);
                    }
                    for used in &instruction.implicit_uses {
                        live_mask |= 1u128 << used.0;
                    }
                    if live_mask != prev_mask {
                        current_unit_live = flow::mask_to_units(live_mask);
                    }
                }
                let pos = block_first_pos + (inst_count - 1 - rev_idx) as u32;
                instructions.push(InstructionLiveness {
                    position: LivenessPosition(pos),
                    instruction: instruction.id,
                    operands: operand_spans[pos as usize],
                    virtual_uses: uses,
                    virtual_defs: defs,
                    unit_uses: instruction.implicit_uses.clone(),
                    unit_defs: instruction.implicit_defs.clone(),
                    unit_clobbers: instruction.clobbers.clone(),
                    unit_live_in: current_unit_live.clone(),
                    unit_live_out,
                });
            }
        } else {
            let mut unit_live: BTreeSet<_> = state.unit_exit.iter().copied().collect();
            let mut current_unit_live = state.unit_exit.clone();
            for (rev_idx, instruction) in block_instructions(block).rev().enumerate() {
                let unit_live_out = current_unit_live.clone();
                let (uses, defs) = virtual_uses_defs_vec(instruction);
                if !instruction.implicit_defs.is_empty()
                    || !instruction.clobbers.is_empty()
                    || !instruction.implicit_uses.is_empty()
                {
                    transfer_units(&mut unit_live, instruction);
                    current_unit_live = sorted(&unit_live);
                }
                let pos = block_first_pos + (inst_count - 1 - rev_idx) as u32;
                instructions.push(InstructionLiveness {
                    position: LivenessPosition(pos),
                    instruction: instruction.id,
                    operands: operand_spans[pos as usize],
                    virtual_uses: uses,
                    virtual_defs: defs,
                    unit_uses: instruction.implicit_uses.clone(),
                    unit_defs: instruction.implicit_defs.clone(),
                    unit_clobbers: instruction.clobbers.clone(),
                    unit_live_in: current_unit_live.clone(),
                    unit_live_out,
                });
            }
        }
        instructions.reverse();
        instructions
    } else {
        let mut instructions = Vec::with_capacity(inst_count);
        for (idx, instruction) in block_instructions(block).enumerate() {
            let pos = block_first_pos + idx as u32;
            instructions.push(InstructionLiveness {
                position: LivenessPosition(pos),
                instruction: instruction.id,
                operands: operand_spans[pos as usize],
                virtual_uses: Vec::new(),
                virtual_defs: Vec::new(),
                unit_uses: Vec::new(),
                unit_defs: Vec::new(),
                unit_clobbers: Vec::new(),
                unit_live_in: Vec::new(),
                unit_live_out: Vec::new(),
            });
        }
        instructions
    };
    let terminator = selected_instructions::terminator_instruction(&block.terminator);
    let successors = control::successors(&block.terminator)
        .enumerate()
        .map(|(ordinal, successor)| {
            let (target, substitutions) = flow.edge_target_and_subs(block_index, ordinal);
            let target_entry = &flow.blocks[target].virtual_entry;
            let virtual_live = if substitutions.is_empty() {
                target_entry.clone()
            } else {
                let mut virtual_live = target_entry
                    .iter()
                    .map(|register| {
                        flow.incoming_argument(function_index, substitutions, *register)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                virtual_live.sort_unstable();
                virtual_live.dedup();
                virtual_live
            };
            Ok(SuccessorLiveness {
                terminator: terminator.id,
                polarity_ordinal: ordinal as u8,
                psi_edge: successor.psi_edge,
                target: successor.block,
                virtual_live,
                unit_live: flow.blocks[target].unit_entry.clone(),
            })
        })
        .collect::<Result<Vec<_>, LivenessError>>()?;
    let state = &mut flow.blocks[block_index];
    Ok(BlockLiveness {
        block: block.id,
        source_block: block.source_block(),
        virtual_live_in: state.virtual_entry.clone(),
        virtual_live_out: std::mem::take(&mut state.virtual_exit),
        unit_live_in: state.unit_entry.clone(),
        unit_live_out: std::mem::take(&mut state.unit_exit),
        instructions,
        successors,
    })
}

fn virtual_uses_defs_vec(
    instruction: &SelectedInstruction,
) -> (Vec<VirtualRegisterId>, Vec<VirtualRegisterId>) {
    let mut uses = Vec::new();
    let mut defs = Vec::new();
    for operand in &instruction.operands {
        match operand.access {
            RegisterOperandAccess::Use => {
                uses.push(operand.virtual_register);
            }
            RegisterOperandAccess::Def => {
                defs.push(operand.virtual_register);
            }
            RegisterOperandAccess::UseDef => {
                uses.push(operand.virtual_register);
                defs.push(operand.virtual_register);
            }
        }
    }
    if uses.len() > 1 {
        uses.sort_unstable();
        uses.dedup();
    }
    if defs.len() > 1 {
        defs.sort_unstable();
        defs.dedup();
    }
    (uses, defs)
}

fn block_instructions(
    block: &SelectedBlock,
) -> impl DoubleEndedIterator<Item = &SelectedInstruction> {
    block.instructions.iter().chain(std::iter::once(
        selected_instructions::terminator_instruction(&block.terminator),
    ))
}

fn sorted<T: Copy + Ord>(values: &BTreeSet<T>) -> Vec<T> {
    values.iter().copied().collect()
}
