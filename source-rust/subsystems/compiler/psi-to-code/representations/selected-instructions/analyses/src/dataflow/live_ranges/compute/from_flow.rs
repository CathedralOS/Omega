// Computes `FunctionLiveRanges` directly from compact `FunctionFlow` bitsets and `SelectedFunction`, bypassing full `FunctionLiveness` materialization.

use super::{
    ArchitecturalUnitAction, ArchitecturalUnitActionKind, ArchitecturalUnitLiveRange,
    BlockPointDomain, DistinctUseDefTie, EarlyClobberConstraint, EarlyClobberUse,
    FunctionLiveRanges, LiveRangeEdgeConnector, LiveRangeError, LiveRangeFragment, LiveRangePoint,
    LiveRangeSlice, LivenessPosition, RegisterOperandAccess, VirtualFixedConstraint,
    VirtualFixedConstraintSite, VirtualLiveRange, VirtualOccurrence, after_point, before_point,
};
use crate::liveness::compute::FunctionFlow;
use register_model::{RegisterMask, RegisterUnitId};
use selected_instructions::{
    EdgeRegisterTransfer, SelectedBlock, SelectedFunction, SelectedInstruction, VirtualRegisterId,
    terminator_instruction, terminator_successors,
};

/// Caller-owned reusable buffers for [`FromFlowScratch::compute_function`].
#[derive(Default)]
pub struct FromFlowScratch {
    block_first_pos: Vec<u32>,
    register_index: Vec<u32>,
    occ_events: Vec<(u32, VirtualOccurrence)>,
    csr_heads: Vec<u32>,
    fixed_events: Vec<(u32, VirtualFixedConstraint)>,
    scratch_live: Vec<VirtualRegisterId>,
    edge_parameters: Vec<(selected_instructions::SelectedBlockId, usize)>,
    open_end: Vec<u32>,
    frag_events: Vec<(u32, LiveRangeFragment)>,
    edge_events: Vec<(u32, LiveRangeEdgeConnector)>,
    frag_word_scratch: Vec<u64>,
    arch_unit_indices: Vec<u32>,
    arch_action_events: Vec<(u32, ArchitecturalUnitAction)>,
    interference: super::interference::InterferenceScratch,
}
impl FromFlowScratch {
    pub(crate) fn buffer_bytes(&self) -> usize {
        self.block_first_pos.capacity() * size_of::<u32>()
            + self.register_index.capacity() * size_of::<u32>()
            + self.occ_events.capacity() * size_of::<(u32, VirtualOccurrence)>()
            + self.csr_heads.capacity() * size_of::<u32>()
            + self.fixed_events.capacity() * size_of::<(u32, VirtualFixedConstraint)>()
            + self.scratch_live.capacity() * size_of::<VirtualRegisterId>()
            + self.edge_parameters.capacity()
                * size_of::<(selected_instructions::SelectedBlockId, usize)>()
            + self.open_end.capacity() * size_of::<u32>()
            + self.frag_events.capacity() * size_of::<(u32, LiveRangeFragment)>()
            + self.edge_events.capacity() * size_of::<(u32, LiveRangeEdgeConnector)>()
            + self.frag_word_scratch.capacity() * size_of::<u64>()
            + self.arch_unit_indices.capacity() * size_of::<u32>()
            + self.arch_action_events.capacity() * size_of::<(u32, ArchitecturalUnitAction)>()
            + self.interference.buffer_bytes()
    }
}

#[inline]
fn lookup_reg(
    regs_identity: bool,
    register_count: usize,
    register_index: &[u32],
    virtual_register_id: VirtualRegisterId,
) -> Option<usize> {
    let id = virtual_register_id.0 as usize;
    if regs_identity {
        (id < register_count).then_some(id)
    } else {
        register_index
            .get(id)
            .copied()
            .filter(|&canonical_index| canonical_index != u32::MAX)
            .map(|canonical_index| canonical_index as usize)
    }
}

/// Two-pass counting CSR scatter: reads `events` linearly (avoiding linked-list
/// pointer-chasing latency chains) while preserving program order within every row
/// and arbitrary row permutations.
fn gather_csr<T: Copy>(
    rows: impl ExactSizeIterator<Item = usize>,
    events: &mut [(u32, T)],
    counts: &mut Vec<u32>,
    mut assign: impl FnMut(usize, LiveRangeSlice),
) -> Box<[T]> {
    if events.is_empty() {
        return Box::new([]);
    }
    let row_count = rows.len();
    counts.clear();
    counts.resize(row_count, 0u32);
    let _ = u32::try_from(events.len()).expect("live-range event indices fit in u32");
    for &(row, _) in events.iter() {
        counts[row as usize] += 1;
    }
    let mut offset = 0u32;
    for (destination, source) in rows.enumerate() {
        let count = counts[source];
        if count == 0 {
            continue;
        }
        let start = offset;
        offset += count;
        counts[source] = start;
        assign(
            destination,
            LiveRangeSlice::from_parts(start as usize, count as usize),
        );
    }
    debug_assert_eq!(offset as usize, events.len());
    let mut output = vec![events[0].1; events.len()];
    for &(row, value) in events.iter() {
        let cursor = &mut counts[row as usize];
        let position = *cursor as usize;
        *cursor = (position + 1) as u32;
        output[position] = value;
    }
    output.into_boxed_slice()
}

#[cfg(test)]
pub(crate) fn compute_function_from_flow(
    function_index: usize,
    selected: &SelectedFunction,
    flow: &FunctionFlow,
    abi: Option<&target_vocabulary::LegalizedFunctionAbi>,
) -> Result<FunctionLiveRanges, LiveRangeError> {
    let mut scratch = FromFlowScratch::default();
    scratch.compute_function(function_index, selected, flow, abi)
}

impl FromFlowScratch {
    pub(crate) fn compute_function(
        &mut self,
        function_index: usize,
        selected: &SelectedFunction,
        flow: &FunctionFlow,
        abi: Option<&target_vocabulary::LegalizedFunctionAbi>,
    ) -> Result<FunctionLiveRanges, LiveRangeError> {
        self.compute_function_with_unit_filter(function_index, selected, flow, abi, None, false)
    }

    pub(crate) fn interference<'a>(
        &'a self,
        ranges: &'a FunctionLiveRanges,
    ) -> super::InterferenceView<'a> {
        self.interference.view(&ranges.virtual_registers)
    }

    pub(crate) fn compute_function_with_unit_filter(
        &mut self,
        function_index: usize,
        selected: &SelectedFunction,
        flow: &FunctionFlow,
        abi: Option<&target_vocabulary::LegalizedFunctionAbi>,
        unit_filter: Option<RegisterMask>,
        defer_interference: bool,
    ) -> Result<FunctionLiveRanges, LiveRangeError> {
        let scratch = self;
        if selected.blocks.len() != flow.blocks.len() {
            return Err(LiveRangeError::FunctionMismatch {
                function: function_index,
            });
        }
        scratch.block_first_pos.clear();
        scratch.block_first_pos.reserve(selected.blocks.len());
        let mut block_domains = Vec::with_capacity(selected.blocks.len());
        let mut next_position = 0_u32;
        for block in &selected.blocks {
            let first_pos = next_position;
            scratch.block_first_pos.push(first_pos);
            let count = u32::try_from(block.instructions.len() + 1).map_err(|_| {
                LiveRangeError::PointOverflow {
                    function: function_index,
                }
            })?;
            let last_pos = first_pos + count - 1;
            next_position = first_pos
                .checked_add(count)
                .ok_or(LiveRangeError::PointOverflow {
                    function: function_index,
                })?;
            block_domains.push(BlockPointDomain {
                block: block.id,
                source_block: block.source_block(),
                start: before_point(function_index, LivenessPosition(first_pos))?,
                end: after_point(function_index, LivenessPosition(last_pos))?
                    .0
                    .checked_add(1)
                    .map(LiveRangePoint)
                    .ok_or(LiveRangeError::PointOverflow {
                        function: function_index,
                    })?,
            });
        }

        let edge_transfers = derive_edge_transfers_from_flow(
            function_index,
            selected,
            flow,
            &mut scratch.edge_parameters,
        )?;

        let (assembly_view, observed_values) = if let Some(abi) =
            abi.filter(|abi| abi.assembly_return.is_some())
        {
            let mut observed_values: Vec<_> = abi
                .assembly_register_versions
                .iter()
                .map(|row| row.value)
                .collect();
            observed_values.sort_unstable();
            observed_values.dedup();
            let view = selected
                .blocks
                .iter()
                .find_map(|block| {
                    let selected_instructions::SelectedTerminator::Return { instruction, .. } =
                        &block.terminator
                    else {
                        return None;
                    };
                    let [result] = instruction.operands.as_slice() else {
                        return None;
                    };
                    result.fixed_view
                })
                .ok_or(LiveRangeError::FunctionMismatch {
                    function: function_index,
                })?;
            (Some(view), observed_values)
        } else {
            (None, Vec::new())
        };

        let register_count = selected.virtual_registers.len();
        let mut regs_identity = true;
        let mut max_reg_id = 0usize;
        for (register_index_slot, register) in selected.virtual_registers.iter().enumerate() {
            let id = register.id.0 as usize;
            if id != register_index_slot {
                regs_identity = false;
            }
            if id > max_reg_id {
                max_reg_id = id;
            }
        }
        scratch.register_index.clear();
        let mut has_duplicate_register_ids = false;
        if !regs_identity {
            scratch.register_index.resize(max_reg_id + 1, u32::MAX);
            for (register_slot, register) in selected.virtual_registers.iter().enumerate() {
                let slot = &mut scratch.register_index[register.id.0 as usize];
                if *slot == u32::MAX {
                    *slot = register_slot as u32;
                } else {
                    has_duplicate_register_ids = true;
                }
            }
        }

        let has_edges = selected
            .blocks
            .iter()
            .any(|block| !terminator_successors(&block.terminator).is_empty());

        let mut virtual_rows = Vec::with_capacity(register_count);
        for register in &selected.virtual_registers {
            virtual_rows.push(VirtualLiveRange {
                virtual_register: register.id,
                class: register.class,
                occurrences: LiveRangeSlice::EMPTY,
                fixed_constraints: LiveRangeSlice::EMPTY,
                fragments: LiveRangeSlice::EMPTY,
                edge_connectors: LiveRangeSlice::EMPTY,
            });
        }

        let direct_interference_ready = scratch.register_fragments(
            selected,
            flow,
            &block_domains,
            register_count,
            regs_identity,
            !has_duplicate_register_ids,
        );
        let virtual_fragments = gather_csr(
            0..register_count,
            &mut scratch.frag_events,
            &mut scratch.csr_heads,
            |register_slot, slice| {
                virtual_rows[register_slot].fragments = slice;
            },
        );

        let entry_block_index =
            selected
                .block_index(selected.entry_block)
                .ok_or(LiveRangeError::FunctionMismatch {
                    function: function_index,
                })?;

        let mut observed_definitions: Vec<Option<selected_instructions::SelectedInstructionId>> =
            if assembly_view.is_some() {
                selected
                    .virtual_registers
                    .iter()
                    .map(|register| match register.origin {
                        selected_instructions::VirtualRegisterOrigin::InstructionResult {
                            instruction,
                            source_value,
                        } if observed_values.binary_search(&source_value).is_ok() => {
                            Some(instruction)
                        }
                        selected_instructions::VirtualRegisterOrigin::ActivationOwner
                        | selected_instructions::VirtualRegisterOrigin::InstructionScratch {
                            ..
                        }
                        | selected_instructions::VirtualRegisterOrigin::StructuralObservation {
                            ..
                        }
                        | selected_instructions::VirtualRegisterOrigin::ScalarAbiAddress {
                            ..
                        }
                        | selected_instructions::VirtualRegisterOrigin::SpillAddress { .. }
                        | selected_instructions::VirtualRegisterOrigin::StructuralParameter {
                            ..
                        }
                        | selected_instructions::VirtualRegisterOrigin::AbiTransport { .. }
                        | selected_instructions::VirtualRegisterOrigin::EntryParameter { .. }
                        | selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
                        | selected_instructions::VirtualRegisterOrigin::InstructionResult {
                            ..
                        } => None,
                    })
                    .collect()
            } else {
                Vec::new()
            };

        scratch.fixed_events.clear();
        let fixed_events = &mut scratch.fixed_events;
        for (register_position, register) in selected.virtual_registers.iter().enumerate() {
            let canonical_idx = if regs_identity {
                register_position
            } else {
                scratch.register_index[register.id.0 as usize] as usize
            };
            if register_position == canonical_idx
                && let Some(view) = register.entry_fixed_view
                && flow.virtual_entry_contains(entry_block_index, register.id)
            {
                fixed_events.push((
                    canonical_idx as u32,
                    VirtualFixedConstraint {
                        site: VirtualFixedConstraintSite::Entry,
                        view,
                    },
                ));
            }
        }

        let (tied_pairs, early_clobbers, copy_affinities, consecutive_tuples, virtual_occurrences) = {
            let mut tied_pairs = Vec::new();
            let mut early_definitions = Vec::new();
            let mut tied_edges = Vec::new();
            let mut copy_affinities = Vec::new();
            let mut consecutive_tuples = Vec::new();
            scratch.occ_events.clear();
            let occ_events = &mut scratch.occ_events;
            let has_assembly_view = assembly_view.is_some();
            let has_packed_ops = selected
                .opt_flags()
                .contains(selected_instructions::FunctionOptFlags::HAS_PACKED);
            for (block_index, block) in selected.blocks.iter().enumerate() {
                let first_pos = scratch.block_first_pos[block_index];
                let body_len = block.instructions.len();
                let check_constraints = selected.blocks.block_has_constraint_operands(block_index);
                let block_has_fixed_views = has_assembly_view
                    || !matches!(
                        selected.blocks.block_unit_masks(block_index),
                        Some((_, _, _, fixed_views_mask, _, false))
                            if fixed_views_mask == RegisterMask::EMPTY
                    );
                let block_affinities_entry = selected.blocks.block_copy_affinities(block_index);
                let has_precomputed_affinities =
                    if let Some((block_affinities, has_malformed_copy)) = block_affinities_entry {
                        if has_malformed_copy {
                            return Err(LiveRangeError::FunctionMismatch {
                                function: function_index,
                            });
                        }
                        copy_affinities.extend_from_slice(block_affinities);
                        true
                    } else {
                        false
                    };
                for (instruction_index, instruction) in block_instructions(block).enumerate() {
                    let pos_raw = first_pos + instruction_index as u32;
                    let position = LivenessPosition(pos_raw);
                    let before_raw = pos_raw * 2;
                    if instruction_index < body_len {
                        if has_packed_ops {
                            super::copy_affinities::push_consecutive_tuple(
                                instruction,
                                &mut consecutive_tuples,
                            );
                        }
                        if !has_precomputed_affinities {
                            super::copy_affinities::push_instruction_affinity(
                                function_index,
                                block.id,
                                instruction,
                                &mut copy_affinities,
                            )?;
                        }
                    }
                    let operands = instruction.operands.as_slice();
                    for operand in operands {
                        if check_constraints {
                            if operand.access == RegisterOperandAccess::UseDef {
                                return Err(LiveRangeError::UnsupportedUseDef {
                                    function: function_index,
                                    instruction: instruction.id.0,
                                    operand: operand.operand,
                                });
                            }
                            if operand.early_clobber {
                                early_definitions.push((block.id, position, instruction, operand));
                            }
                            if let Some(tied_to) = operand.tied_to {
                                let Some(use_operand) = operands
                                    .iter()
                                    .find(|candidate| candidate.operand == tied_to)
                                else {
                                    return Err(LiveRangeError::UnsupportedTiedOperand {
                                        function: function_index,
                                        instruction: instruction.id.0,
                                        operand: operand.operand,
                                    });
                                };
                                if operand.access != RegisterOperandAccess::Def
                                    || use_operand.access != RegisterOperandAccess::Use
                                    || operand.operand <= use_operand.operand
                                    || operand.virtual_register == use_operand.virtual_register
                                    || operand.class != use_operand.class
                                    || use_operand.tied_to.is_some()
                                {
                                    return Err(LiveRangeError::UnsupportedTiedOperand {
                                        function: function_index,
                                        instruction: instruction.id.0,
                                        operand: operand.operand,
                                    });
                                }
                                tied_edges
                                    .push((use_operand.virtual_register, operand.virtual_register));
                                tied_pairs.push(DistinctUseDefTie {
                                    block: block.id,
                                    position,
                                    instruction: instruction.id,
                                    use_operand: use_operand.operand,
                                    use_virtual_register: use_operand.virtual_register,
                                    use_point: before_point(function_index, position)?,
                                    def_operand: operand.operand,
                                    def_virtual_register: operand.virtual_register,
                                    def_point: after_point(function_index, position)?,
                                    class: operand.class,
                                });
                            }
                        }
                        let Some(canonical_index) = lookup_reg(
                            regs_identity,
                            register_count,
                            &scratch.register_index,
                            operand.virtual_register,
                        ) else {
                            continue;
                        };
                        // `block_domains` already validated `after_point` for every block's last position.
                        let point = LiveRangePoint(match operand.access {
                            RegisterOperandAccess::Use => before_raw,
                            RegisterOperandAccess::Def => before_raw + 1,
                            RegisterOperandAccess::UseDef => {
                                return Err(LiveRangeError::UnsupportedUseDef {
                                    function: function_index,
                                    instruction: 0,
                                    operand: 0,
                                });
                            }
                        });
                        occ_events.push((
                            canonical_index as u32,
                            VirtualOccurrence {
                                position,
                                point,
                                instruction: instruction.id,
                                operand: operand.operand,
                                access: operand.access,
                            },
                        ));
                        if block_has_fixed_views {
                            let authored = if has_assembly_view
                                && operand.access == RegisterOperandAccess::Def
                                && observed_definitions[canonical_index] == Some(instruction.id)
                            {
                                assembly_view
                            } else {
                                None
                            };
                            if has_assembly_view
                                && operand
                                    .fixed_view
                                    .zip(authored)
                                    .is_some_and(|(catalog, authored)| catalog != authored)
                            {
                                return Err(LiveRangeError::VirtualRegisterMismatch {
                                    function: function_index,
                                    register: operand.virtual_register.0,
                                });
                            }
                            if let Some(view) = if has_assembly_view {
                                authored.or(operand.fixed_view)
                            } else {
                                operand.fixed_view
                            } {
                                fixed_events.push((
                                    canonical_index as u32,
                                    VirtualFixedConstraint {
                                        site: VirtualFixedConstraintSite::Operand {
                                            position,
                                            point,
                                            instruction: instruction.id,
                                            operand: operand.operand,
                                            access: operand.access,
                                        },
                                        view,
                                    },
                                ));
                            }
                        }
                    }
                }
            }
            tied_pairs.sort_unstable();
            let early_clobbers =
                finalize_early_clobbers(function_index, tied_edges, &early_definitions)?;
            super::copy_affinities::finalize_affinities(&mut copy_affinities);
            super::copy_affinities::finalize_consecutive_tuples(&mut consecutive_tuples);
            observed_definitions.clear();
            let virtual_occurrences = gather_csr(
                0..register_count,
                occ_events,
                &mut scratch.csr_heads,
                |register_slot, slice| {
                    virtual_rows[register_slot].occurrences = slice;
                },
            );
            (
                tied_pairs,
                early_clobbers,
                copy_affinities,
                consecutive_tuples,
                virtual_occurrences,
            )
        };

        scratch.edge_events.clear();
        if has_edges {
            let edge_events = &mut scratch.edge_events;
            scratch.scratch_live.clear();
            let scratch_live = &mut scratch.scratch_live;
            let register_index = &scratch.register_index;
            for (block_index, block) in selected.blocks.iter().enumerate() {
                let term = terminator_instruction(&block.terminator);
                for (ordinal, successor) in
                    terminator_successors(&block.terminator).iter().enumerate()
                {
                    let (target, substitutions) = flow.edge_target_and_subs(block_index, ordinal);
                    let conn = LiveRangeEdgeConnector {
                        source: block.id,
                        terminator: term.id,
                        polarity_ordinal: ordinal as u8,
                        psi_edge: successor.psi_edge,
                        target: successor.block,
                    };
                    if substitutions.is_empty() {
                        if regs_identity && flow.is_compact_virtual() {
                            let (low_word, words) = flow.compact_virtual_entry_slice(target);
                            for (offset, &word) in words.iter().enumerate() {
                                let mut bits = word;
                                if bits == 0 {
                                    continue;
                                }
                                let base_register = (low_word + offset) << 6;
                                if base_register >= register_count {
                                    break;
                                }
                                let remaining = register_count - base_register;
                                if remaining < 64 {
                                    bits &= (1u64 << remaining) - 1;
                                }
                                while bits != 0 {
                                    let bit = bits.trailing_zeros() as usize;
                                    bits &= bits - 1;
                                    edge_events.push(((base_register + bit) as u32, conn));
                                }
                            }
                        } else if regs_identity {
                            flow.for_each_virtual_entry(target, |register| {
                                let register_slot = register.0 as usize;
                                if register_slot < register_count {
                                    edge_events.push((register_slot as u32, conn));
                                }
                            });
                        } else {
                            flow.for_each_virtual_entry(target, |register| {
                                if let Some(&canonical_index) =
                                    register_index.get(register.0 as usize)
                                    && canonical_index != u32::MAX
                                {
                                    edge_events.push((canonical_index, conn));
                                }
                            });
                        }
                    } else {
                        scratch_live.clear();
                        let mut sub_err = None;
                        flow.for_each_virtual_entry(target, |register| {
                            if sub_err.is_some() {
                                return;
                            }
                            match flow.incoming_argument(function_index, substitutions, register) {
                                Ok(arg) => scratch_live.push(arg),
                                Err(error) => sub_err = Some(error),
                            }
                        });
                        if let Some(error) = sub_err {
                            return Err(LiveRangeError::LivenessRevalidation(error));
                        }
                        scratch_live.sort_unstable();
                        scratch_live.dedup();
                        for &register in scratch_live.iter() {
                            if let Some(canonical_index) =
                                lookup_reg(regs_identity, register_count, register_index, register)
                            {
                                edge_events.push((canonical_index as u32, conn));
                            }
                        }
                    }
                }
            }
        }
        let virtual_edge_connectors = gather_csr(
            0..register_count,
            &mut scratch.edge_events,
            &mut scratch.csr_heads,
            |register_slot, slice| {
                virtual_rows[register_slot].edge_connectors = slice;
            },
        );

        let canonical_fixed = gather_csr(
            0..register_count,
            &mut scratch.fixed_events,
            &mut scratch.csr_heads,
            |register_slot, slice| {
                virtual_rows[register_slot].fixed_constraints = slice;
            },
        );
        let virtual_fixed_constraints = if !has_duplicate_register_ids {
            canonical_fixed
        } else {
            let mut fixed_slab = Vec::with_capacity(canonical_fixed.len());
            for (register_position, register) in selected.virtual_registers.iter().enumerate() {
                let canonical_idx = scratch.register_index[register.id.0 as usize] as usize;
                let start = fixed_slab.len();
                if register_position == canonical_idx {
                    let slice = virtual_rows[canonical_idx].fixed_constraints;
                    fixed_slab.extend_from_slice(&canonical_fixed[slice.as_range()]);
                    let fixed_constraint_count = fixed_slab.len() - start;
                    virtual_rows[register_position].fixed_constraints =
                        if fixed_constraint_count == 0 {
                            LiveRangeSlice::EMPTY
                        } else {
                            LiveRangeSlice::from_parts(start, fixed_constraint_count)
                        };
                } else {
                    if let Some(view) = register.entry_fixed_view
                        && flow.virtual_entry_contains(entry_block_index, register.id)
                    {
                        fixed_slab.push(VirtualFixedConstraint {
                            site: VirtualFixedConstraintSite::Entry,
                            view,
                        });
                    }
                    let canonical_range = virtual_rows[canonical_idx].fixed_constraints.as_range();
                    for pos in canonical_range {
                        let item = fixed_slab[pos];
                        if !matches!(item.site, VirtualFixedConstraintSite::Entry) {
                            fixed_slab.push(item);
                        }
                    }
                    let fixed_constraint_count = fixed_slab.len() - start;
                    let occ_slice = virtual_rows[canonical_idx].occurrences;
                    let edge_slice = virtual_rows[canonical_idx].edge_connectors;
                    let row = &mut virtual_rows[register_position];
                    row.occurrences = occ_slice;
                    row.edge_connectors = edge_slice;
                    row.fixed_constraints = if fixed_constraint_count == 0 {
                        LiveRangeSlice::EMPTY
                    } else {
                        LiveRangeSlice::from_parts(start, fixed_constraint_count)
                    };
                }
            }
            fixed_slab.into_boxed_slice()
        };

        let (architectural_units, arch_actions, arch_fragments, arch_edge_connectors) =
            scratch.architectural_units(selected, flow, &block_domains, unit_filter)?;

        let copy_inputs = super::interference::CopyEquivalenceInputs {
            selected,
            virtual_rows: &virtual_rows,
            virtual_occurrences: &virtual_occurrences,
            virtual_fixed_constraints: &virtual_fixed_constraints,
            virtual_fragments: &virtual_fragments,
            block_domains: &block_domains,
            edge_transfers: &edge_transfers,
        };
        if direct_interference_ready {
            scratch
                .interference
                .finish_direct(copy_inputs, flow.has_edge_subs());
        } else {
            scratch
                .interference
                .build_with_edge_subs(copy_inputs, flow.has_edge_subs());
        }
        let interference = if defer_interference {
            selected_instructions::VirtualInterferences::new()
        } else {
            scratch.interference.view(&virtual_rows).materialize()
        };
        Ok(FunctionLiveRanges {
            machine: selected.machine,
            block_domains: block_domains.into(),
            virtual_registers: virtual_rows,
            virtual_occurrences,
            virtual_fixed_constraints,
            virtual_fragments,
            virtual_edge_connectors,
            tied_pairs,
            edge_transfers,
            copy_affinities,
            consecutive_tuples,
            early_clobbers,
            architectural_units,
            arch_actions,
            arch_fragments,
            arch_edge_connectors,
            interference,
        })
    }
}

fn block_instructions(
    block: &SelectedBlock,
) -> impl DoubleEndedIterator<Item = &SelectedInstruction> {
    block
        .instructions
        .iter()
        .chain(std::iter::once(terminator_instruction(&block.terminator)))
}

fn finalize_early_clobbers(
    function: usize,
    tied_edges: Vec<(VirtualRegisterId, VirtualRegisterId)>,
    early_definitions: &[(
        selected_instructions::SelectedBlockId,
        LivenessPosition,
        &SelectedInstruction,
        &selected_instructions::SelectedOperand,
    )],
) -> Result<Vec<EarlyClobberConstraint>, LiveRangeError> {
    if early_definitions.is_empty() {
        return Ok(Vec::new());
    }

    let ties = crate::tied_registers::TiedRegisters::new(
        tied_edges,
        early_definitions
            .iter()
            .filter_map(|(_, _, _, definition)| {
                definition.tied_to.map(|_| definition.virtual_register)
            }),
    );
    let mut early_clobbers = Vec::with_capacity(early_definitions.len());
    for (block_id, position, instruction, definition) in early_definitions {
        let operands = instruction.operands.as_slice();
        let tied_source = match definition.tied_to {
            None => None,
            Some(source_operand) => Some(
                operands
                    .iter()
                    .find(|operand| operand.operand == source_operand)
                    .ok_or(LiveRangeError::UnsupportedEarlyClobber {
                        function,
                        instruction: instruction.id.0,
                        operand: definition.operand,
                    })?,
            ),
        };
        let multiple_definitions = operands
            .iter()
            .filter(|operand| operand.access == RegisterOperandAccess::Def)
            .count()
            > 1;
        let is_unrelated = |operand: &selected_instructions::SelectedOperand| {
            operand.operand != definition.operand && definition.tied_to != Some(operand.operand)
        };
        let valid_definition = match tied_source {
            Some(source) => {
                source.access == RegisterOperandAccess::Use
                    && source.operand < definition.operand
                    && source.virtual_register != definition.virtual_register
                    && source.class == definition.class
                    && source.tied_to.is_none()
                    && ties.is_only_early_definition(
                        source.virtual_register,
                        definition.virtual_register,
                    )
            }
            None => !ties.contains(definition.virtual_register),
        };
        if definition.access != RegisterOperandAccess::Def
            || !multiple_definitions
                && operands
                    .iter()
                    .filter(|operand| operand.early_clobber)
                    .count()
                    != 1
            || operands.len() < 2
            || !operands
                .iter()
                .any(|operand| operand.access == RegisterOperandAccess::Use)
            || multiple_definitions && operands.iter().any(|operand| operand.tied_to.is_some())
            || tied_source.is_some() && !operands.iter().any(&is_unrelated)
            || !crate::dataflow::early_clobber_operands_compatible(
                operands,
                definition.tied_to,
                |operand| {
                    (
                        operand.operand,
                        operand.virtual_register,
                        operand.access,
                        operand.class,
                    )
                },
            )
            || operands.iter().any(|operand| {
                operand.operand != definition.operand
                    && ((operand.access != RegisterOperandAccess::Use
                        && !(multiple_definitions
                            && operand.access == RegisterOperandAccess::Def
                            && operand.early_clobber))
                        || operand.tied_to.is_some())
            })
            || !valid_definition
            || operands
                .iter()
                .filter(|operand| is_unrelated(operand))
                .any(|operand| ties.contains(operand.virtual_register))
        {
            return Err(LiveRangeError::UnsupportedEarlyClobber {
                function,
                instruction: instruction.id.0,
                operand: definition.operand,
            });
        }
        let uses = operands
            .iter()
            .filter(|operand| is_unrelated(operand) && operand.access == RegisterOperandAccess::Use)
            .map(|operand| EarlyClobberUse {
                operand: operand.operand,
                virtual_register: operand.virtual_register,
                class: operand.class,
            })
            .collect();
        early_clobbers.push(EarlyClobberConstraint {
            block: *block_id,
            position: *position,
            instruction: instruction.id,
            early_point: before_point(function, *position)?,
            def_operand: definition.operand,
            def_virtual_register: definition.virtual_register,
            def_class: definition.class,
            def_point: after_point(function, *position)?,
            uses,
        });
    }
    Ok(early_clobbers)
}

fn derive_edge_transfers_from_flow(
    function_index: usize,
    selected: &SelectedFunction,
    flow: &FunctionFlow,
    parameters_buf: &mut Vec<(selected_instructions::SelectedBlockId, usize)>,
) -> Result<Vec<EdgeRegisterTransfer>, LiveRangeError> {
    let any_edge_values = selected.blocks.iter().any(|block| {
        terminator_successors(&block.terminator)
            .iter()
            .any(|edge| !edge.bindings.is_empty() || edge.structural_case.is_some())
    });
    if !any_edge_values {
        return Ok(Vec::new());
    }
    let mut rows = Vec::new();
    let index = crate::liveness::edge_values::FunctionIndex::new_reusing(selected, parameters_buf);
    for block in &selected.blocks {
        for edge in terminator_successors(&block.terminator) {
            let target_idx =
                index
                    .block_index(edge.block)
                    .ok_or(LiveRangeError::FunctionMismatch {
                        function: function_index,
                    })?;
            for parameter in index
                .parameters_of(edge.block)
                .filter(|register| flow.virtual_entry_contains(target_idx, register.id))
            {
                let argument = crate::liveness::edge_values::incoming_argument(
                    function_index,
                    &index,
                    edge,
                    parameter.id,
                )
                .map_err(LiveRangeError::LivenessRevalidation)?;
                rows.push(EdgeRegisterTransfer {
                    source: block.id,
                    target: edge.block,
                    psi_edge: edge.psi_edge.ok_or(LiveRangeError::FunctionMismatch {
                        function: function_index,
                    })?,
                    argument,
                    parameter: parameter.id,
                    class: parameter.class,
                });
            }
        }
    }
    *parameters_buf = index.into_parameters_buf();
    rows.sort();
    Ok(rows)
}

type ArchitecturalUnitLiveRanges = (
    Vec<ArchitecturalUnitLiveRange>,
    Box<[ArchitecturalUnitAction]>,
    Box<[LiveRangeFragment]>,
    Box<[LiveRangeEdgeConnector]>,
);

impl FromFlowScratch {
    fn register_fragments(
        &mut self,
        selected: &SelectedFunction,
        flow: &FunctionFlow,
        block_domains: &[BlockPointDomain],
        register_count: usize,
        regs_identity: bool,
        allow_direct_interference: bool,
    ) -> bool {
        let block_first_pos = &self.block_first_pos;
        let register_index = &self.register_index;
        let frag_events = &mut self.frag_events;
        let open_end = &mut self.open_end;
        let frag_word_scratch = &mut self.frag_word_scratch;
        let mut direct_builder = if allow_direct_interference {
            self.interference.begin_direct(register_count)
        } else {
            None
        };
        let lookup_reg =
            |reg: VirtualRegisterId| lookup_reg(regs_identity, register_count, register_index, reg);
        frag_events.clear();
        open_end.clear();
        open_end.resize(register_count, u32::MAX);
        let word_count = flow.word_count();
        let needed_scratch = word_count * 2;
        if frag_word_scratch.len() < needed_scratch {
            frag_word_scratch.resize(needed_scratch, 0u64);
        }
        let (scratch_exit, scratch_parameter) =
            frag_word_scratch[..needed_scratch].split_at_mut(word_count);
        let mut overflow_defs = Vec::<(usize, bool)>::new();
        let mut overflow_uses = Vec::<usize>::new();
        for (block_index, block) in selected.blocks.iter().enumerate() {
            let block_start = block_domains[block_index].start.0;
            let block_end = block_domains[block_index].end.0;
            let first_pos = block_first_pos[block_index];
            let block_frag_start = frag_events.len();
            flow.for_each_virtual_exit(block_index, scratch_exit, scratch_parameter, |register| {
                if let Some(canonical_index) = lookup_reg(register) {
                    open_end[canonical_index] = block_end;
                    if let Some(builder) = direct_builder.as_mut() {
                        builder.set_live(canonical_index);
                    }
                }
            });
            let term = terminator_instruction(&block.terminator);
            let terminator_index = block.instructions.len();
            let mut visit_inst = |inst_idx: usize, instruction: &SelectedInstruction| {
                // `block_domains` already validated `after_point` and `end` (`after + 1`) for every block.
                let operands = instruction.operands.as_slice();
                if operands.is_empty() {
                    return;
                }
                let after = (first_pos + inst_idx as u32) * 2 + 1;
                let after_end = after + 1;
                if operands.len() <= 8 {
                    let mut defs = [(0usize, false); 8];
                    let mut def_count = 0usize;
                    let mut uses = [0usize; 8];
                    let mut use_count = 0usize;
                    for operand in operands {
                        let Some(canonical_index) = lookup_reg(operand.virtual_register) else {
                            continue;
                        };
                        match operand.access {
                            RegisterOperandAccess::Use => {
                                uses[use_count] = canonical_index;
                                use_count += 1;
                            }
                            RegisterOperandAccess::Def => {
                                if !defs[..def_count]
                                    .iter()
                                    .any(|&(slot, _)| slot == canonical_index)
                                {
                                    defs[def_count] = (canonical_index, false);
                                    def_count += 1;
                                }
                            }
                            RegisterOperandAccess::UseDef => {
                                uses[use_count] = canonical_index;
                                use_count += 1;
                                if let Some(entry) = defs[..def_count]
                                    .iter_mut()
                                    .find(|(slot, _)| *slot == canonical_index)
                                {
                                    entry.1 = true;
                                } else {
                                    defs[def_count] = (canonical_index, true);
                                    def_count += 1;
                                }
                            }
                        }
                    }
                    if def_count > 0 {
                        if use_count > 0 {
                            for (def_slot, also_used) in &mut defs[..def_count] {
                                if !*also_used && uses[..use_count].contains(def_slot) {
                                    *also_used = true;
                                }
                            }
                        }
                        for &(def_slot, _) in &defs[..def_count] {
                            if open_end[def_slot] == u32::MAX {
                                open_end[def_slot] = after_end;
                                if let Some(builder) = direct_builder.as_mut() {
                                    builder.set_live(def_slot);
                                }
                            }
                        }
                        for &(def_slot, also_used) in &defs[..def_count] {
                            if !also_used {
                                frag_events.push((
                                    def_slot as u32,
                                    LiveRangeFragment {
                                        block: block.id,
                                        start: LiveRangePoint(after),
                                        end: LiveRangePoint(open_end[def_slot]),
                                    },
                                ));
                                if let Some(builder) = direct_builder.as_mut() {
                                    builder.record_live_interference(def_slot);
                                }
                            }
                        }
                        for &(def_slot, also_used) in &defs[..def_count] {
                            if !also_used {
                                open_end[def_slot] = u32::MAX;
                                if let Some(builder) = direct_builder.as_mut() {
                                    builder.clear_live(def_slot);
                                }
                            }
                        }
                    }
                    for &use_slot in &uses[..use_count] {
                        if open_end[use_slot] == u32::MAX {
                            open_end[use_slot] = after;
                            if let Some(builder) = direct_builder.as_mut() {
                                builder.set_live(use_slot);
                            }
                        }
                    }
                } else {
                    overflow_defs.clear();
                    overflow_uses.clear();
                    for operand in operands {
                        let Some(canonical_index) = lookup_reg(operand.virtual_register) else {
                            continue;
                        };
                        match operand.access {
                            RegisterOperandAccess::Use => overflow_uses.push(canonical_index),
                            RegisterOperandAccess::Def => {
                                if !overflow_defs
                                    .iter()
                                    .any(|&(slot, _)| slot == canonical_index)
                                {
                                    overflow_defs.push((canonical_index, false));
                                }
                            }
                            RegisterOperandAccess::UseDef => {
                                overflow_uses.push(canonical_index);
                                if let Some(entry) = overflow_defs
                                    .iter_mut()
                                    .find(|(slot, _)| *slot == canonical_index)
                                {
                                    entry.1 = true;
                                } else {
                                    overflow_defs.push((canonical_index, true));
                                }
                            }
                        }
                    }
                    for (def_slot, also_used) in &mut overflow_defs {
                        if !*also_used && overflow_uses.contains(def_slot) {
                            *also_used = true;
                        }
                    }
                    for &(def_slot, _) in &overflow_defs {
                        if open_end[def_slot] == u32::MAX {
                            open_end[def_slot] = after_end;
                            if let Some(builder) = direct_builder.as_mut() {
                                builder.set_live(def_slot);
                            }
                        }
                    }
                    for &(def_slot, also_used) in &overflow_defs {
                        if !also_used {
                            frag_events.push((
                                def_slot as u32,
                                LiveRangeFragment {
                                    block: block.id,
                                    start: LiveRangePoint(after),
                                    end: LiveRangePoint(open_end[def_slot]),
                                },
                            ));
                            if let Some(builder) = direct_builder.as_mut() {
                                builder.record_live_interference(def_slot);
                            }
                        }
                    }
                    for &(def_slot, also_used) in &overflow_defs {
                        if !also_used {
                            open_end[def_slot] = u32::MAX;
                            if let Some(builder) = direct_builder.as_mut() {
                                builder.clear_live(def_slot);
                            }
                        }
                    }
                    for &use_slot in &overflow_uses {
                        if open_end[use_slot] == u32::MAX {
                            open_end[use_slot] = after;
                            if let Some(builder) = direct_builder.as_mut() {
                                builder.set_live(use_slot);
                            }
                        }
                    }
                }
            };
            visit_inst(terminator_index, term);
            for (inst_idx, instruction) in block.instructions.iter().enumerate().rev() {
                visit_inst(inst_idx, instruction);
            }
            flow.for_each_virtual_entry(block_index, |register| {
                if let Some(canonical_index) = lookup_reg(register)
                    && open_end[canonical_index] != u32::MAX
                {
                    frag_events.push((
                        canonical_index as u32,
                        LiveRangeFragment {
                            block: block.id,
                            start: LiveRangePoint(block_start),
                            end: LiveRangePoint(open_end[canonical_index]),
                        },
                    ));
                    open_end[canonical_index] = u32::MAX;
                    if let Some(builder) = direct_builder.as_mut() {
                        builder.mark_entry(canonical_index);
                    }
                }
            });
            if let Some(builder) = direct_builder.as_mut() {
                builder.flush_block_entry();
            }
            // Reversing this block's reverse-order events restores ascending `(start, end)`
            // order for every register touched in this block.
            frag_events[block_frag_start..].reverse();
        }
        let (used_direct, consistent) = match direct_builder {
            Some(builder) => (true, builder.is_consistent()),
            None => (false, false),
        };
        if used_direct && !consistent {
            self.interference.discard_direct(register_count);
            return false;
        }
        consistent
    }

    fn architectural_units(
        &mut self,
        selected: &SelectedFunction,
        flow: &FunctionFlow,
        block_domains: &[BlockPointDomain],
        unit_filter: Option<RegisterMask>,
    ) -> Result<ArchitecturalUnitLiveRanges, LiveRangeError> {
        if unit_filter == Some(RegisterMask::EMPTY) {
            return Ok((Vec::new(), Box::new([]), Box::new([]), Box::new([])));
        }
        let active_unit_mask = unit_filter.unwrap_or(RegisterMask::ALL);
        let filter_drops_high = unit_filter.is_some();
        let block_first_pos = &self.block_first_pos;
        let unit_indices = &mut self.arch_unit_indices;
        let open_unit_end = &mut self.open_end;
        let frag_events = &mut self.frag_events;
        let action_events = &mut self.arch_action_events;
        let edge_events = &mut self.edge_events;
        let heads = &mut self.csr_heads;
        if unit_indices.len() < RegisterMask::CAPACITY {
            unit_indices.resize(RegisterMask::CAPACITY, u32::MAX);
        }
        let mut rows = Vec::<ArchitecturalUnitLiveRange>::new();
        open_unit_end.clear();
        frag_events.clear();
        action_events.clear();
        edge_events.clear();

        let mut live_low_words = [0u64; 4];
        let mut live_high_count = 0usize;

        #[inline]
        fn ensure_row(
            unit: RegisterUnitId,
            unit_indices: &mut Vec<u32>,
            rows: &mut Vec<ArchitecturalUnitLiveRange>,
            open_unit_end: &mut Vec<u32>,
        ) -> usize {
            let index = usize::from(unit.0);
            if index >= unit_indices.len() {
                unit_indices.resize(index + 1, u32::MAX);
            }
            let existing = unit_indices[index];
            if existing != u32::MAX {
                return existing as usize;
            }
            let slot = rows.len();
            unit_indices[index] = slot as u32;
            rows.push(ArchitecturalUnitLiveRange {
                unit,
                actions: LiveRangeSlice::EMPTY,
                fragments: LiveRangeSlice::EMPTY,
                edge_connectors: LiveRangeSlice::EMPTY,
            });
            open_unit_end.push(u32::MAX);
            slot
        }

        for (block_index, block) in selected.blocks.iter().enumerate() {
            let state = &flow.blocks[block_index];
            let block_start = block_domains[block_index].start.0;
            let block_end = block_domains[block_index].end.0;
            let first_pos = block_first_pos[block_index];
            let block_frag_start = frag_events.len();
            let block_action_start = action_events.len();
            let block_unit_summary = if flow.can_use_unit_masks {
                selected.blocks.block_unit_masks(block_index)
            } else {
                None
            };
            if let Some((implicit_use_mask, _, unit_kills_mask, _, has_high_units, _)) =
                block_unit_summary
                && (!has_high_units || filter_drops_high)
                && ((implicit_use_mask | unit_kills_mask) & active_unit_mask) == RegisterMask::EMPTY
            {
                if state.unit_entry_mask != RegisterMask::EMPTY {
                    for unit_index in state.unit_entry_mask.iter_ones() {
                        ensure_row(
                            RegisterUnitId(unit_index),
                            unit_indices,
                            &mut rows,
                            open_unit_end,
                        );
                    }
                }
                if state.unit_exit_mask != RegisterMask::EMPTY {
                    let pass_through_mask = state.unit_exit_mask & state.unit_entry_mask;
                    for unit_index in pass_through_mask.iter_ones() {
                        let slot = ensure_row(
                            RegisterUnitId(unit_index),
                            unit_indices,
                            &mut rows,
                            open_unit_end,
                        );
                        frag_events.push((
                            slot as u32,
                            LiveRangeFragment {
                                block: block.id,
                                start: LiveRangePoint(block_start),
                                end: LiveRangePoint(block_end),
                            },
                        ));
                    }
                }
                let term = terminator_instruction(&block.terminator);
                for (ordinal, successor) in
                    terminator_successors(&block.terminator).iter().enumerate()
                {
                    let (target, _) = flow.edge_target_and_subs(block_index, ordinal);
                    let entry_mask = flow.blocks[target].unit_entry_mask;
                    if entry_mask == RegisterMask::EMPTY {
                        continue;
                    }
                    let conn = LiveRangeEdgeConnector {
                        source: block.id,
                        terminator: term.id,
                        polarity_ordinal: ordinal as u8,
                        psi_edge: successor.psi_edge,
                        target: successor.block,
                    };
                    for unit_index in entry_mask.iter_ones() {
                        let slot = ensure_row(
                            RegisterUnitId(unit_index),
                            unit_indices,
                            &mut rows,
                            open_unit_end,
                        );
                        edge_events.push((slot as u32, conn));
                    }
                }
                continue;
            }
            if flow.can_use_unit_masks {
                if state.unit_entry_mask != RegisterMask::EMPTY {
                    for unit_index in state.unit_entry_mask.iter_ones() {
                        ensure_row(
                            RegisterUnitId(unit_index),
                            unit_indices,
                            &mut rows,
                            open_unit_end,
                        );
                    }
                }
                if state.unit_exit_mask != RegisterMask::EMPTY {
                    for unit_index in state.unit_exit_mask.iter_ones() {
                        let index = usize::from(unit_index);
                        let slot = ensure_row(
                            RegisterUnitId(unit_index),
                            unit_indices,
                            &mut rows,
                            open_unit_end,
                        );
                        open_unit_end[slot] = block_end;
                        live_low_words[index >> 6] |= 1u64 << (index & 63);
                    }
                }
            } else {
                for &unit in flow.block_unit_entry(block_index) {
                    ensure_row(unit, unit_indices, &mut rows, open_unit_end);
                }
                for &unit in flow.block_unit_exit(block_index) {
                    let slot = ensure_row(unit, unit_indices, &mut rows, open_unit_end);
                    let was_closed = open_unit_end[slot] == u32::MAX;
                    open_unit_end[slot] = block_end;
                    let index = usize::from(unit.0);
                    if index < RegisterMask::CAPACITY {
                        live_low_words[index >> 6] |= 1u64 << (index & 63);
                    } else if was_closed {
                        live_high_count += 1;
                    }
                }
            }
            let term = terminator_instruction(&block.terminator);
            let term_idx = block.instructions.len();
            let mut visit_rev = |inst_idx: usize, sel_inst: &SelectedInstruction| {
                let unit_uses = sel_inst.implicit_uses.as_slice();
                let unit_defs = sel_inst.implicit_defs.as_slice();
                let unit_clobbers = sel_inst.clobbers.as_slice();
                if unit_defs.is_empty() && unit_clobbers.is_empty() && unit_uses.is_empty() {
                    return;
                }
                let position = LivenessPosition(first_pos + inst_idx as u32);
                let before = LiveRangePoint(position.0 * 2);
                let after = LiveRangePoint(position.0 * 2 + 1);
                let any_live_low =
                    (live_low_words[0] | live_low_words[1] | live_low_words[2] | live_low_words[3])
                        != 0;
                let has_uses = !unit_uses.is_empty();
                let mut use_low_words = [0u64; 4];
                let mut use_has_high = false;
                if has_uses && (any_live_low || live_high_count != 0) {
                    for &used in unit_uses {
                        let index = usize::from(used.0);
                        if index < RegisterMask::CAPACITY {
                            if active_unit_mask.contains(index) {
                                use_low_words[index >> 6] |= 1u64 << (index & 63);
                            }
                        } else if !filter_drops_high {
                            use_has_high = true;
                        }
                    }
                }
                // Single reverse pass over `(Clobber, Def)`: kill live units (unless also used here)
                // and emit deduplicated `action_events` together so wide call clobber lists are
                // scanned once instead of twice.
                let mut check_kill = any_live_low || live_high_count != 0;
                for (kind, values) in [
                    (ArchitecturalUnitActionKind::Clobber, unit_clobbers),
                    (ArchitecturalUnitActionKind::Def, unit_defs),
                ] {
                    match values {
                        [] => continue,
                        &[unit] => {
                            let unit_idx = usize::from(unit.0);
                            let slot = if unit_idx < RegisterMask::CAPACITY {
                                if !active_unit_mask.contains(unit_idx) {
                                    continue;
                                }
                                let existing = unit_indices[unit_idx];
                                if existing != u32::MAX {
                                    let slot = existing as usize;
                                    if check_kill {
                                        let word = unit_idx >> 6;
                                        let bit = 1u64 << (unit_idx & 63);
                                        if (live_low_words[word] & bit) != 0
                                            && (!has_uses || (use_low_words[word] & bit) == 0)
                                        {
                                            live_low_words[word] &= !bit;
                                            frag_events.push((
                                                slot as u32,
                                                LiveRangeFragment {
                                                    block: block.id,
                                                    start: after,
                                                    end: LiveRangePoint(open_unit_end[slot]),
                                                },
                                            ));
                                            open_unit_end[slot] = u32::MAX;
                                            check_kill = (live_low_words[0]
                                                | live_low_words[1]
                                                | live_low_words[2]
                                                | live_low_words[3])
                                                != 0
                                                || live_high_count != 0;
                                        }
                                    }
                                    slot
                                } else {
                                    ensure_row(unit, unit_indices, &mut rows, open_unit_end)
                                }
                            } else {
                                if filter_drops_high {
                                    continue;
                                }
                                let slot = ensure_row(unit, unit_indices, &mut rows, open_unit_end);
                                if live_high_count != 0
                                    && open_unit_end[slot] != u32::MAX
                                    && (!use_has_high || !unit_uses.contains(&unit))
                                {
                                    frag_events.push((
                                        slot as u32,
                                        LiveRangeFragment {
                                            block: block.id,
                                            start: after,
                                            end: LiveRangePoint(open_unit_end[slot]),
                                        },
                                    ));
                                    open_unit_end[slot] = u32::MAX;
                                    live_high_count -= 1;
                                    check_kill = (live_low_words[0]
                                        | live_low_words[1]
                                        | live_low_words[2]
                                        | live_low_words[3])
                                        != 0
                                        || live_high_count != 0;
                                }
                                slot
                            };
                            action_events.push((
                                slot as u32,
                                ArchitecturalUnitAction {
                                    block: block.id,
                                    position,
                                    point: after,
                                    instruction: sel_inst.id,
                                    kind,
                                },
                            ));
                        }
                        _ => {
                            let mut seen_low_words = [0u64; 4];
                            let len = values.len();
                            for rev_idx in (0..len).rev() {
                                let unit = values[rev_idx];
                                let unit_idx = usize::from(unit.0);
                                let slot = if unit_idx < RegisterMask::CAPACITY {
                                    if !active_unit_mask.contains(unit_idx) {
                                        continue;
                                    }
                                    let word = unit_idx >> 6;
                                    let bit = 1u64 << (unit_idx & 63);
                                    if (seen_low_words[word] & bit) != 0 {
                                        continue;
                                    }
                                    seen_low_words[word] |= bit;
                                    let existing = unit_indices[unit_idx];
                                    if existing != u32::MAX {
                                        let slot = existing as usize;
                                        if check_kill
                                            && (live_low_words[word] & bit) != 0
                                            && (!has_uses || (use_low_words[word] & bit) == 0)
                                        {
                                            live_low_words[word] &= !bit;
                                            frag_events.push((
                                                slot as u32,
                                                LiveRangeFragment {
                                                    block: block.id,
                                                    start: after,
                                                    end: LiveRangePoint(open_unit_end[slot]),
                                                },
                                            ));
                                            open_unit_end[slot] = u32::MAX;
                                            check_kill = (live_low_words[0]
                                                | live_low_words[1]
                                                | live_low_words[2]
                                                | live_low_words[3])
                                                != 0
                                                || live_high_count != 0;
                                        }
                                        slot
                                    } else {
                                        ensure_row(unit, unit_indices, &mut rows, open_unit_end)
                                    }
                                } else {
                                    if filter_drops_high || values[rev_idx + 1..].contains(&unit) {
                                        continue;
                                    }
                                    let slot =
                                        ensure_row(unit, unit_indices, &mut rows, open_unit_end);
                                    if live_high_count != 0
                                        && open_unit_end[slot] != u32::MAX
                                        && (!use_has_high || !unit_uses.contains(&unit))
                                    {
                                        frag_events.push((
                                            slot as u32,
                                            LiveRangeFragment {
                                                block: block.id,
                                                start: after,
                                                end: LiveRangePoint(open_unit_end[slot]),
                                            },
                                        ));
                                        open_unit_end[slot] = u32::MAX;
                                        live_high_count -= 1;
                                        check_kill = (live_low_words[0]
                                            | live_low_words[1]
                                            | live_low_words[2]
                                            | live_low_words[3])
                                            != 0
                                            || live_high_count != 0;
                                    }
                                    slot
                                };
                                action_events.push((
                                    slot as u32,
                                    ArchitecturalUnitAction {
                                        block: block.id,
                                        position,
                                        point: after,
                                        instruction: sel_inst.id,
                                        kind,
                                    },
                                ));
                            }
                        }
                    }
                }
                // Emit `Use` actions and open live ranges for units not already live after the instruction.
                match unit_uses {
                    [] => {}
                    &[used] => {
                        let index = usize::from(used.0);
                        let slot = if index < RegisterMask::CAPACITY {
                            if !active_unit_mask.contains(index) {
                                None
                            } else {
                                let word = index >> 6;
                                let bit = 1u64 << (index & 63);
                                let slot = ensure_row(used, unit_indices, &mut rows, open_unit_end);
                                if (live_low_words[word] & bit) == 0 {
                                    live_low_words[word] |= bit;
                                    open_unit_end[slot] = after.0;
                                }
                                Some(slot)
                            }
                        } else if filter_drops_high {
                            None
                        } else {
                            let slot = ensure_row(used, unit_indices, &mut rows, open_unit_end);
                            if open_unit_end[slot] == u32::MAX {
                                open_unit_end[slot] = after.0;
                                live_high_count += 1;
                            }
                            Some(slot)
                        };
                        if let Some(slot) = slot {
                            action_events.push((
                                slot as u32,
                                ArchitecturalUnitAction {
                                    block: block.id,
                                    position,
                                    point: before,
                                    instruction: sel_inst.id,
                                    kind: ArchitecturalUnitActionKind::Use,
                                },
                            ));
                        }
                    }
                    _ => {
                        let mut seen_low_words = [0u64; 4];
                        let len = unit_uses.len();
                        for rev_idx in (0..len).rev() {
                            let used = unit_uses[rev_idx];
                            let index = usize::from(used.0);
                            let slot = if index < RegisterMask::CAPACITY {
                                if !active_unit_mask.contains(index) {
                                    continue;
                                }
                                let word = index >> 6;
                                let bit = 1u64 << (index & 63);
                                if (seen_low_words[word] & bit) != 0 {
                                    continue;
                                }
                                seen_low_words[word] |= bit;
                                let slot = ensure_row(used, unit_indices, &mut rows, open_unit_end);
                                if (live_low_words[word] & bit) == 0 {
                                    live_low_words[word] |= bit;
                                    open_unit_end[slot] = after.0;
                                }
                                slot
                            } else {
                                if filter_drops_high || unit_uses[rev_idx + 1..].contains(&used) {
                                    continue;
                                }
                                let slot = ensure_row(used, unit_indices, &mut rows, open_unit_end);
                                if open_unit_end[slot] == u32::MAX {
                                    open_unit_end[slot] = after.0;
                                    live_high_count += 1;
                                }
                                slot
                            };
                            action_events.push((
                                slot as u32,
                                ArchitecturalUnitAction {
                                    block: block.id,
                                    position,
                                    point: before,
                                    instruction: sel_inst.id,
                                    kind: ArchitecturalUnitActionKind::Use,
                                },
                            ));
                        }
                    }
                }
            };
            visit_rev(term_idx, term);
            if let Some((implicit_use_mask, _, _, _, has_high_units, _)) = block_unit_summary
                && (!has_high_units || filter_drops_high)
                && (implicit_use_mask & active_unit_mask) == RegisterMask::EMPTY
                && let Some(writer_indices) = selected.blocks.block_unit_writer_indices(block_index)
            {
                for &inst_idx in writer_indices.iter().rev() {
                    visit_rev(inst_idx, &block.instructions[inst_idx]);
                }
            } else {
                for (inst_idx, sel_inst) in block.instructions.iter().enumerate().rev() {
                    visit_rev(inst_idx, sel_inst);
                }
            }
            if flow.can_use_unit_masks {
                if state.unit_entry_mask != RegisterMask::EMPTY {
                    for unit_index in state.unit_entry_mask.iter_ones() {
                        let index = usize::from(unit_index);
                        let word = index >> 6;
                        let bit = 1u64 << (index & 63);
                        if (live_low_words[word] & bit) == 0 {
                            continue;
                        }
                        live_low_words[word] &= !bit;
                        let slot = unit_indices[index] as usize;
                        frag_events.push((
                            slot as u32,
                            LiveRangeFragment {
                                block: block.id,
                                start: LiveRangePoint(block_start),
                                end: LiveRangePoint(open_unit_end[slot]),
                            },
                        ));
                        open_unit_end[slot] = u32::MAX;
                    }
                }
            } else {
                for &unit in flow.block_unit_entry(block_index) {
                    let index = usize::from(unit.0);
                    if index < RegisterMask::CAPACITY {
                        let word = index >> 6;
                        let bit = 1u64 << (index & 63);
                        if (live_low_words[word] & bit) == 0 {
                            continue;
                        }
                        live_low_words[word] &= !bit;
                        let slot = unit_indices[index] as usize;
                        frag_events.push((
                            slot as u32,
                            LiveRangeFragment {
                                block: block.id,
                                start: LiveRangePoint(block_start),
                                end: LiveRangePoint(open_unit_end[slot]),
                            },
                        ));
                        open_unit_end[slot] = u32::MAX;
                    } else {
                        let slot = ensure_row(unit, unit_indices, &mut rows, open_unit_end);
                        if open_unit_end[slot] != u32::MAX {
                            frag_events.push((
                                slot as u32,
                                LiveRangeFragment {
                                    block: block.id,
                                    start: LiveRangePoint(block_start),
                                    end: LiveRangePoint(open_unit_end[slot]),
                                },
                            ));
                            open_unit_end[slot] = u32::MAX;
                            live_high_count -= 1;
                        }
                    }
                }
            }
            frag_events[block_frag_start..].reverse();
            action_events[block_action_start..].reverse();
            for (ordinal, successor) in terminator_successors(&block.terminator).iter().enumerate()
            {
                let (target, _) = flow.edge_target_and_subs(block_index, ordinal);
                if flow.can_use_unit_masks {
                    let entry_mask = flow.blocks[target].unit_entry_mask;
                    if entry_mask == RegisterMask::EMPTY {
                        continue;
                    }
                    let conn = LiveRangeEdgeConnector {
                        source: block.id,
                        terminator: term.id,
                        polarity_ordinal: ordinal as u8,
                        psi_edge: successor.psi_edge,
                        target: successor.block,
                    };
                    for unit_index in entry_mask.iter_ones() {
                        let slot = ensure_row(
                            RegisterUnitId(unit_index),
                            unit_indices,
                            &mut rows,
                            open_unit_end,
                        );
                        edge_events.push((slot as u32, conn));
                    }
                } else {
                    let unit_live = flow.block_unit_entry(target);
                    if unit_live.is_empty() {
                        continue;
                    }
                    let conn = LiveRangeEdgeConnector {
                        source: block.id,
                        terminator: term.id,
                        polarity_ordinal: ordinal as u8,
                        psi_edge: successor.psi_edge,
                        target: successor.block,
                    };
                    for &unit in unit_live {
                        let slot = ensure_row(unit, unit_indices, &mut rows, open_unit_end);
                        edge_events.push((slot as u32, conn));
                    }
                }
            }
        }
        // Each unit has one row. Reuse the now-dead open ends for the
        // permutation from sorted rows to the original event row numbers.
        rows.sort_unstable_by_key(|row| row.unit);
        let source_rows = open_unit_end;
        for (source, row) in source_rows.iter_mut().zip(&rows) {
            *source = std::mem::replace(&mut unit_indices[usize::from(row.unit.0)], u32::MAX);
        }
        let source_rows = source_rows.iter().map(|&slot| slot as usize);
        let arch_actions = gather_csr(
            source_rows.clone(),
            action_events,
            heads,
            |sorted_index, slice| {
                rows[sorted_index].actions = slice;
            },
        );
        let arch_fragments = gather_csr(
            source_rows.clone(),
            frag_events,
            heads,
            |sorted_index, slice| {
                rows[sorted_index].fragments = slice;
            },
        );
        let arch_edge_connectors =
            gather_csr(source_rows, edge_events, heads, |sorted_index, slice| {
                rows[sorted_index].edge_connectors = slice;
            });
        Ok((rows, arch_actions, arch_fragments, arch_edge_connectors))
    }
}

#[test]
fn live_range_slabs_keep_program_order_across_row_permutations_and_worker_reuse() {
    let mut heads = Vec::new();
    for row_count in [257usize, 1, 0, 11, 257] {
        let mut order: Vec<_> = (0..row_count).collect();
        order.rotate_left(row_count / 3);
        let mut events: Vec<_> = (0..row_count * 3)
            .map(|ordinal| (((ordinal * 7) % row_count / 2 * 2) as u32, ordinal))
            .collect();
        let mut expected = Vec::new();
        let mut expected_slices = vec![LiveRangeSlice::EMPTY; row_count];
        for (destination, &source) in order.iter().enumerate() {
            let start = expected.len();
            expected.extend(
                events
                    .iter()
                    .filter(|&&(row, _)| row as usize == source)
                    .map(|&(_, ordinal)| ordinal),
            );
            if expected.len() != start {
                expected_slices[destination] =
                    LiveRangeSlice::from_parts(start, expected.len() - start);
            }
        }

        let mut slices = vec![LiveRangeSlice::EMPTY; row_count];
        let slab = gather_csr(order.into_iter(), &mut events, &mut heads, |row, slice| {
            slices[row] = slice;
        });
        assert_eq!(slab.as_ref(), expected.as_slice());
        assert_eq!(slices, expected_slices);
    }
}
