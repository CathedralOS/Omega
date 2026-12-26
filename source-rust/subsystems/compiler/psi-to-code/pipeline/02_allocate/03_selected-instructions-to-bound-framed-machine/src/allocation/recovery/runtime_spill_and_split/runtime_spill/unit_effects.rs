// Verifies that inserted spill stores and reloads do not clobber live physical
// register units (such as condition flags), optionally deferring spill stores
// past a live-flag span.

use crate::register_mask::UnitBitSet;
use register_model::RegisterUnitId;
use selected_instructions::{SelectedFunction, VirtualRegisterId};

use super::{
    RuntimeSpillError, SelfPassBackEdge, StorageDefinition, StoragePosition,
    slot::BlockUsePositions,
};

#[derive(Clone, Copy)]
pub(crate) struct StoreDeferral<'a> {
    pub(crate) victim: VirtualRegisterId,
    pub(crate) self_pass_edges: &'a [SelfPassBackEdge],
}

#[derive(Clone, Copy)]
struct UnitClobbers<'a> {
    reload: &'a [RegisterUnitId],
    store: &'a [RegisterUnitId],
}

struct DeferredStoreTarget<'a> {
    deferral: StoreDeferral<'a>,
    updates: &'a mut Vec<(usize, selected_instructions::SelectedInstructionId, usize)>,
}

/// Refuse a rewrite whose inserted code would overwrite a live unit:
/// `reload_clobbers` are the units written by what goes before each use,
/// `store_clobbers` by what goes after each definition.
pub(crate) fn preserve_live_units(
    function_index: usize,
    function: &SelectedFunction,
    definitions: &[StorageDefinition],
    uses: &[BlockUsePositions],
    reload_clobbers: &[RegisterUnitId],
    store_clobbers: &[RegisterUnitId],
) -> Result<(), RuntimeSpillError> {
    preserve_live_units_inner(
        function_index,
        function,
        definitions,
        uses,
        UnitClobbers {
            reload: reload_clobbers,
            store: store_clobbers,
        },
        None,
    )
}

/// Like [`preserve_live_units`], but when a definition falls inside a live
/// condition-flag span (such as a chain of `SelectI64` instructions fed by one
/// `Compare`), defers the spill store to after the first later instruction in
/// the same block where `store_clobbers` are no longer live, provided the
/// spilled register is not read or redefined in the intervening instructions
/// and the chosen anchor is neither removed by a self-pass elision nor owned
/// by another spill definition.
pub(crate) fn preserve_or_defer_live_units(
    function_index: usize,
    function: &SelectedFunction,
    definitions: &mut [StorageDefinition],
    uses: &[BlockUsePositions],
    reload_clobbers: &[RegisterUnitId],
    store_clobbers: &[RegisterUnitId],
    deferral: StoreDeferral<'_>,
) -> Result<(), RuntimeSpillError> {
    let mut deferred_updates: Vec<(usize, selected_instructions::SelectedInstructionId, usize)> =
        Vec::new();
    preserve_live_units_inner(
        function_index,
        function,
        definitions,
        uses,
        UnitClobbers {
            reload: reload_clobbers,
            store: store_clobbers,
        },
        Some(DeferredStoreTarget {
            deferral,
            updates: &mut deferred_updates,
        }),
    )?;
    for (def_ordinal, inst_id, anchor_idx) in deferred_updates {
        definitions[def_ordinal].position = StoragePosition::AfterInstruction(inst_id);
        definitions[def_ordinal].anchor =
            super::derivation::encode_definition_anchor(Some(anchor_idx))?;
    }
    Ok(())
}

fn preserve_live_units_inner(
    function_index: usize,
    function: &SelectedFunction,
    definitions: &[StorageDefinition],
    uses: &[BlockUsePositions],
    unit_clobbers: UnitClobbers<'_>,
    mut deferred_store: Option<DeferredStoreTarget<'_>>,
) -> Result<(), RuntimeSpillError> {
    let UnitClobbers {
        reload: reload_clobbers,
        store: store_clobbers,
    } = unit_clobbers;
    if reload_clobbers.is_empty() && store_clobbers.is_empty() {
        return Ok(());
    }
    let mut clobbers = UnitBitSet::default();
    clobbers.extend_slice(reload_clobbers);
    clobbers.extend_slice(store_clobbers);
    let any_clobber_used = (0..function.blocks.len()).any(|block_index| {
        // Block masks cover the inline units. Consult the full list for
        // high IDs only when the clobber set could also reach them.
        if let Some((implicit_mask, _, _, _, has_high_units, _)) =
            function.blocks.block_unit_masks(block_index)
        {
            if clobbers.inline().intersects(implicit_mask) {
                return true;
            }
            if !has_high_units || !clobbers.has_high_units() {
                return false;
            }
        }
        function
            .blocks
            .block_implicit_units_and_fixed_views(block_index)
            .is_some_and(|(units, _)| units.iter().any(|&unit| clobbers.contains(unit)))
    });
    if !any_clobber_used {
        return Ok(());
    }
    let all_clobbers: Vec<_> = reload_clobbers
        .iter()
        .chain(store_clobbers)
        .copied()
        .collect();
    let mut needed_blocks = vec![false; function.blocks.len()];
    for definition in definitions {
        if let Some(slot) = needed_blocks.get_mut(definition.block_index) {
            *slot = true;
        }
    }
    for (block_index, positions) in uses.iter().enumerate() {
        if (!positions.unpinned.is_empty()
            || !positions.pinned.is_empty()
            || !positions.dedicated.is_empty()
            || positions.end_of_block)
            && let Some(slot) = needed_blocks.get_mut(block_index)
        {
            *slot = true;
        }
    }
    let liveness = crate::allocation::analyses::liveness::compute::compute_function_units_filtered(
        function_index,
        function,
        &all_clobbers,
        &needed_blocks,
    )
    .map_err(|_| RuntimeSpillError::SourceMismatch)?;
    for (def_ordinal, definition) in definitions.iter().enumerate() {
        let block = liveness
            .blocks
            .get(definition.block_index)
            .ok_or(RuntimeSpillError::SourceMismatch)?;
        if block.instructions.is_empty() {
            match definition.position {
                StoragePosition::BlockStart => {}
                StoragePosition::AfterInstruction(instruction)
                | StoragePosition::AfterUseDef { instruction, .. } => {
                    let exists = function
                        .blocks
                        .instruction_index_in_block(definition.block_index, instruction)
                        .is_some()
                        || super::control(
                            &function
                                .blocks
                                .get(definition.block_index)
                                .ok_or(RuntimeSpillError::SourceMismatch)?
                                .terminator,
                        )
                        .0
                        .id == instruction;
                    if !exists {
                        return Err(RuntimeSpillError::SourceMismatch);
                    }
                }
            }
            continue;
        }
        let live = match definition.position {
            StoragePosition::BlockStart => &block.unit_live_in,
            StoragePosition::AfterInstruction(instruction)
            | StoragePosition::AfterUseDef { instruction, .. } => {
                let row = function
                    .blocks
                    .instruction_index_in_block(definition.block_index, instruction)
                    .and_then(|inst_index| block.instructions.get(inst_index))
                    .filter(|row| row.instruction == instruction)
                    .or_else(|| {
                        block
                            .instructions
                            .last()
                            .filter(|row| row.instruction == instruction)
                    })
                    .or_else(|| {
                        block
                            .instructions
                            .iter()
                            .find(|row| row.instruction == instruction)
                    })
                    .ok_or(RuntimeSpillError::SourceMismatch)?;
                &row.unit_live_out
            }
        };
        if store_clobbers.iter().any(|unit| live.contains(unit)) {
            let mut deferred = false;
            if let Some(target) = deferred_store.as_mut()
                && let StoragePosition::AfterInstruction(def_inst) = definition.position
                && let Some(def_idx) = function
                    .blocks
                    .instruction_index_in_block(definition.block_index, def_inst)
            {
                let func_insts = &function.blocks[definition.block_index].instructions;
                // Stop scanning as soon as any intervening instruction is a call
                // or barrier, reads or redefines the stored register or spilled
                // victim, or anchors another spill definition in this block:
                // deferring past a call/barrier would extend the spilled value's
                // live range across it, deferring past a use would leave the slot
                // stale, and deferring past a redef or another store would
                // overwrite the newer value. Never anchor a deferred store to an
                // instruction removed by `self_pass_edges`.
                for (inst_index, inst) in func_insts.iter().enumerate().skip(def_idx + 1) {
                    if inst.kind.is_call_or_barrier()
                        || inst.operands.iter().any(|operand| {
                            operand.virtual_register == definition.register
                                || operand.virtual_register == target.deferral.victim
                        })
                    {
                        break;
                    }
                    let anchors_other_definition =
                        definitions
                            .iter()
                            .enumerate()
                            .any(|(other_ordinal, other_def)| {
                                other_ordinal != def_ordinal
                                    && other_def.block_index == definition.block_index
                                    && matches!(
                                        other_def.position,
                                        StoragePosition::AfterInstruction(anchor)
                                            | StoragePosition::AfterUseDef {
                                                instruction: anchor,
                                                ..
                                            } if anchor == inst.id
                                    )
                            });
                    if anchors_other_definition {
                        break;
                    }
                    let removed_by_self_pass = target.deferral.self_pass_edges.iter().any(|edge| {
                        edge.block_index == definition.block_index
                            && edge.removed_instructions.contains(&inst.id)
                    });
                    if removed_by_self_pass {
                        continue;
                    }
                    if let Some(row) = block.instructions.get(inst_index)
                        && row.instruction == inst.id
                        && !store_clobbers
                            .iter()
                            .any(|unit| row.unit_live_out.contains(unit))
                    {
                        target.updates.push((def_ordinal, inst.id, inst_index));
                        deferred = true;
                        break;
                    }
                }
            }
            if !deferred {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
        }
    }
    for (block_index, positions) in uses.iter().enumerate() {
        let block = liveness
            .blocks
            .get(block_index)
            .ok_or(RuntimeSpillError::SourceMismatch)?;
        if block.instructions.is_empty() {
            let max_pos = function
                .blocks
                .get(block_index)
                .ok_or(RuntimeSpillError::SourceMismatch)?
                .instructions
                .len();
            if positions
                .unpinned
                .iter()
                .chain(&positions.pinned)
                .chain(&positions.dedicated)
                .any(|&use_position| use_position > max_pos)
            {
                return Err(RuntimeSpillError::SourceMismatch);
            }
            continue;
        }
        for position in positions
            .unpinned
            .iter()
            .chain(&positions.pinned)
            .chain(&positions.dedicated)
        {
            let instruction = block
                .instructions
                .get(*position)
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            if reload_clobbers
                .iter()
                .any(|unit| instruction.unit_live_in.contains(unit))
            {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
        }
        if positions.end_of_block {
            let terminator = block
                .instructions
                .last()
                .ok_or(RuntimeSpillError::SourceMismatch)?;
            if reload_clobbers.iter().any(|unit| {
                terminator.unit_live_in.contains(unit) || terminator.unit_live_out.contains(unit)
            }) {
                return Err(RuntimeSpillError::UnsupportedUse);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand,
        SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType};
    use std::sync::Arc;

    #[test]
    fn preserve_or_defer_live_units_skips_removed_self_pass_and_stops_at_victim_or_other_def() {
        let flags = RegisterUnitId(96);
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        let mk_reg = |id: u32| VirtualRegister {
            id: VirtualRegisterId(id),
            class: RegisterClassId(0),
            scalar_type: i64_ty,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: semantic_vocabulary::ValueId::new(u64::from(id) + 1).unwrap(),
            },
            entry_fixed_view: None,
            definition_site: None,
        };
        let make_operand =
            |operand: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
                operand,
                virtual_register: VirtualRegisterId(reg),
                class: RegisterClassId(0),
                access,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            };
        let mk_inst =
            |id: u32,
             operands: Vec<SelectedOperand>,
             implicit_uses: Vec<RegisterUnitId>,
             implicit_defs: Vec<RegisterUnitId>| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::CopyI64,
                constraint: RegisterConstraintKey::instruction(0),
                operands: operands.into(),
                implicit_uses: implicit_uses.into(),
                implicit_defs: implicit_defs.into(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            };

        // inst 0: produces live flags
        // inst 1: defines arg r1 (spill store wants to run after inst 1, while flags are live)
        // inst 2: consumes flags AND is removed by `self_pass_edges` -> must NOT be chosen as anchor
        // inst 3: unrelated surviving instruction (flags are dead here) -> valid deferred anchor
        let instructions = vec![
            mk_inst(
                0,
                vec![make_operand(0, 5, RegisterOperandAccess::Def)],
                vec![],
                vec![flags],
            ),
            mk_inst(
                1,
                vec![make_operand(0, 1, RegisterOperandAccess::Def)],
                vec![],
                vec![],
            ),
            mk_inst(
                2,
                vec![
                    make_operand(0, 3, RegisterOperandAccess::Use),
                    make_operand(1, 4, RegisterOperandAccess::Def),
                ],
                vec![flags],
                vec![],
            ),
            mk_inst(
                3,
                vec![
                    make_operand(0, 5, RegisterOperandAccess::Use),
                    make_operand(1, 6, RegisterOperandAccess::Def),
                ],
                vec![],
                vec![],
            ),
        ];
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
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
                virtual_registers: (0..7).map(mk_reg).collect(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(10),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: RegisterConstraintKey::instruction(0),
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        // 1. With inst 2 removed by `self_pass_edges`, deferral must skip inst 2 and land on inst 3.
        let mut defs = vec![StorageDefinition {
            block_index: 0,
            position: StoragePosition::AfterInstruction(SelectedInstructionId(1)),
            register: VirtualRegisterId(1),
            anchor: super::super::derivation::encode_definition_anchor(Some(1)).unwrap(),
        }];
        let self_pass = vec![SelfPassBackEdge {
            block_index: 0,
            removed_instructions: vec![SelectedInstructionId(2)],
        }];
        let uses = vec![BlockUsePositions::default()];
        preserve_or_defer_live_units(
            0,
            &function,
            &mut defs,
            &uses,
            &[],
            &[flags],
            StoreDeferral {
                victim: VirtualRegisterId(0),
                self_pass_edges: &self_pass,
            },
        )
        .expect("should defer past removed inst 2 to surviving inst 3");
        assert_eq!(
            defs[0].position,
            StoragePosition::AfterInstruction(SelectedInstructionId(3))
        );

        // 2. If inst 2 anchors another spill definition, deferral must stop and reject.
        let mut two_defs = vec![
            StorageDefinition {
                block_index: 0,
                position: StoragePosition::AfterInstruction(SelectedInstructionId(1)),
                register: VirtualRegisterId(1),
                anchor: super::super::derivation::encode_definition_anchor(Some(1)).unwrap(),
            },
            StorageDefinition {
                block_index: 0,
                position: StoragePosition::AfterInstruction(SelectedInstructionId(2)),
                register: VirtualRegisterId(4),
                anchor: super::super::derivation::encode_definition_anchor(Some(2)).unwrap(),
            },
        ];
        let error = preserve_or_defer_live_units(
            0,
            &function,
            &mut two_defs,
            &uses,
            &[],
            &[flags],
            StoreDeferral {
                victim: VirtualRegisterId(0),
                self_pass_edges: &[],
            },
        )
        .expect_err("must not defer one spill store across another spill definition anchor");
        assert_eq!(error, RuntimeSpillError::UnsupportedUse);

        // 3. If inst 2 touches the distinct `victim` register (r3), deferral must stop and reject.
        let mut victim_defs = vec![StorageDefinition {
            block_index: 0,
            position: StoragePosition::AfterInstruction(SelectedInstructionId(1)),
            register: VirtualRegisterId(1),
            anchor: super::super::derivation::encode_definition_anchor(Some(1)).unwrap(),
        }];
        let error = preserve_or_defer_live_units(
            0,
            &function,
            &mut victim_defs,
            &uses,
            &[],
            &[flags],
            StoreDeferral {
                victim: VirtualRegisterId(3),
                self_pass_edges: &[],
            },
        )
        .expect_err("must not defer a parameter store across a victim reference");
        assert_eq!(error, RuntimeSpillError::UnsupportedUse);

        // 4. If inst 2 is a barrier while flags remain live until inst 3, deferral must not cross it.
        let mut barrier_function = function.clone();
        barrier_function.blocks[0].instructions[2].kind = SelectedInstructionKind::AtomicFence;
        barrier_function.blocks[0].instructions[2].operands.clear();
        barrier_function.blocks[0].instructions[2]
            .implicit_uses
            .clear();
        barrier_function.blocks[0].instructions[3].implicit_uses = (vec![flags]).into();
        let mut barrier_defs = vec![StorageDefinition {
            block_index: 0,
            position: StoragePosition::AfterInstruction(SelectedInstructionId(1)),
            register: VirtualRegisterId(1),
            anchor: super::super::derivation::encode_definition_anchor(Some(1)).unwrap(),
        }];
        let error = preserve_or_defer_live_units(
            0,
            &barrier_function,
            &mut barrier_defs,
            &uses,
            &[],
            &[flags],
            StoreDeferral {
                victim: VirtualRegisterId(0),
                self_pass_edges: &[],
            },
        )
        .expect_err("must not defer a spill store across a barrier");
        assert_eq!(error, RuntimeSpillError::UnsupportedUse);
    }
}
