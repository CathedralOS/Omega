// Anchor for edge-transfer bridge construction and conditional-branch
// fallthrough orientation.
//
// `prepare` walks every block's terminator successors and inserts a bridge
// block whenever an edge has preparation/cleanup instructions, active scalar or
// structural bindings, case payloads, or a fallthrough target that cannot be
// fallen through directly (already claimed, entry block, or would close a
// fallthrough cycle). Inside each `EdgeTransfer` bridge, we preserve parallel
// edge semantics by ordering work as:
//   1. preparation + structural-case payload snapshots
//   2. scalar argument snapshots
//   3. descriptor & scalar-reference snapshots (skipped when `plan_direct_stores`
//      proves all descriptor sources and destinations are disjoint and cleanup is empty)
//   4. edge cleanup instructions
//   5. descriptor, scalar-reference, and address stores
//   6. final scalar edge-transfer definitions (after all stores, so no store
//      reads a target block parameter while its incoming transfer register is live)
//
// Before processing a conditional branch's successors, `maybe_invert_branch_for_fallthrough`
// uses `BlockHeatAnalysis` (exit detection, RPO, Cooper-Harvey-Kennedy immediate
// dominators, and natural loop depth) and `FallthroughChainIndex` to flip a
// branch to its inverse when doing so avoids a fallthrough trampoline bridge or
// makes the hotter continuation fall through.

// Scope boundary: conditional loop backedges (`dominates(taken, source)`) are
// intentionally never inverted so loop latches stay backward branches.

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
    SelectedBlock, SelectedBlockId, SelectedConstraintKeys, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedSuccessor, SelectedTerminator,
    VirtualRegister, VirtualRegisterOrigin, terminator_successors, terminator_successors_mut,
};
pub(crate) mod structural_case;

pub(crate) fn prepare(
    function_index: usize,
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    edge_work: Vec<super::EdgeWork>,
    allow_vector128_copy: bool,
    x86_deployment_features: target::X86FeatureSet,
) -> Result<(), SelectedInstructionError> {
    let catalog = environment.constraints();
    let allow_vector512_copy = constraints.packed_copy_512_reg.is_some()
        && allow_vector128_copy
        && function.blocks.iter().any(|block| {
            terminator_successors(&block.terminator)
                .iter()
                .any(|successor| !successor.structural_bindings.is_empty())
        })
        && function.blocks.iter().any(|block| {
            block.instructions.iter().any(|instruction| {
                matches!(
                    instruction.kind,
                    SelectedInstructionKind::PackedLoad512 { .. }
                )
            })
        });
    let source_count = function.blocks.len();
    let mut next_instruction = instruction_count(function)
        + edge_work
            .iter()
            .map(|work| work.preparation.len() + work.cleanup.len())
            .sum::<usize>();
    let mut bridges = Vec::new();
    let entry_block = function.entry_block;
    let has_conditional_branch = function
        .blocks
        .iter()
        .any(|block| is_conditional_branch_terminator(&block.terminator));
    let mut fallthrough_chains = if has_conditional_branch {
        let max_block_id = function
            .blocks
            .iter()
            .map(|block| block.id.0 as usize)
            .max()
            .unwrap_or(0);
        FallthroughChainIndex::with_capacity(max_block_id + 1)
    } else {
        FallthroughChainIndex::with_capacity(0)
    };
    let heat = if has_conditional_branch {
        BlockHeatAnalysis::compute(&function.blocks, entry_block)
    } else {
        BlockHeatAnalysis::empty()
    };
    let copy_float64 = constraints.copy_float64.and_then(|key| {
        let class = crate::instruction_selection::selection::constraints::row(catalog, key)
            .ok()?
            .operands
            .first()?
            .class;
        Some((key, class))
    });
    let copy_vec128 = constraints.packed_copy_128_reg.and_then(|key| {
        let class = crate::instruction_selection::selection::constraints::row(catalog, key)
            .ok()?
            .operands
            .first()?
            .class;
        Some((key, class))
    });
    let copy_vec256 = constraints.packed_copy_256_reg.and_then(|key| {
        let class = crate::instruction_selection::selection::constraints::row(catalog, key)
            .ok()?
            .operands
            .first()?
            .class;
        Some((key, class))
    });
    let copy_vec512 = constraints.packed_copy_512_reg.and_then(|key| {
        let class = crate::instruction_selection::selection::constraints::row(catalog, key)
            .ok()?
            .operands
            .first()?
            .class;
        Some((key, class))
    });
    let mut edge_work = EdgeWorkTable::new(edge_work);
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let initial_memory_len = contracts.memory_accesses.len();
    let mut seen_edge_snapshots = if contracts.local_storage_slots.iter().any(|slot| {
        matches!(
            slot.id,
            selected_instructions::LocalStorageSlotId::EdgeSnapshot { .. }
        )
    }) {
        super::descriptors::EdgeSnapshotSet::from_existing_slots(&contracts.local_storage_slots)
    } else {
        super::descriptors::EdgeSnapshotSet::default()
    };
    let mut address_local_index: Option<super::descriptors::AddressLocalIndex> = None;
    for block_index in 0..source_count {
        {
            let block_ref = &function.blocks[block_index];
            if !is_conditional_branch_terminator(&block_ref.terminator)
                && terminator_successors(&block_ref.terminator)
                    .iter()
                    .all(|successor| {
                        !(successor.role == SelectedSuccessorRole::Semantic
                            && edge_work.has_work_for(successor))
                            && successor.structural_case.is_none()
                            && successor.bindings.iter().all(|binding| {
                                !matches!(
                                    binding.transport,
                                    SelectedValueTransport::Registers { .. }
                                )
                            })
                            && successor.structural_bindings.iter().all(|binding| {
                                binding.transport
                                    == selected_instructions::SelectedStructuralTransport::Unused
                            })
                    })
            {
                continue;
            }
        }
        let source = &mut function.blocks[block_index];
        if has_conditional_branch {
            maybe_invert_branch_for_fallthrough(
                source,
                entry_block,
                &edge_work,
                &fallthrough_chains,
                &heat,
            );
        }
        let conditional = is_conditional_branch_terminator(&source.terminator);
        for (position, successor) in terminator_successors_mut(&mut source.terminator)
            .into_iter()
            .enumerate()
        {
            let work = (successor.role == SelectedSuccessorRole::Semantic)
                .then_some(successor.psi_edge)
                .flatten()
                .and_then(|edge| edge_work.take_for_edge(edge));
            let wide_case_payload = work.as_ref().is_some_and(|work| work.wide_case_payload);
            let (preparation, mut cleanup) = work.map_or_else(
                || (Vec::new(), Vec::new()),
                |work| (work.preparation, work.cleanup),
            );
            if successor.structural_case.is_some() && !successor.bindings.is_empty() {
                return Err(invalid(function_index));
            }
            let payload_work = wide_case_payload
                || successor.structural_case.as_ref().is_some_and(|case| {
                    case.payloads.iter().any(|payload| {
                        payload.transport
                            != selected_instructions::SelectedCasePayloadTransport::Unused
                    })
                });
            let has_active_bindings = successor.bindings.iter().any(|binding| {
                matches!(binding.transport, SelectedValueTransport::Registers { .. })
            });
            if preparation.is_empty()
                && cleanup.is_empty()
                && !has_active_bindings
                && !payload_work
                && successor.structural_bindings.iter().all(|binding| {
                    binding.transport == selected_instructions::SelectedStructuralTransport::Unused
                })
            {
                if !conditional || position != 1 {
                    continue;
                }
                if fallthrough_chains.can_fall_through_directly(
                    source.id,
                    successor.block,
                    entry_block,
                ) {
                    fallthrough_chains.record(source.id, successor.block);
                    continue;
                }
            }
            let active = if has_active_bindings {
                successor
                    .bindings
                    .iter()
                    .filter_map(|binding| match binding.transport {
                        SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } => Some((binding.semantic, argument, parameter)),
                        SelectedValueTransport::Unused => None,
                    })
                    .collect::<Vec<_>>()
            } else {
                Vec::new()
            };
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
                    constraints.jump,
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
            let mut snapshots = Vec::with_capacity(active.len());
            let mut transfers = Vec::with_capacity(active.len());
            let mut descriptors = Vec::new();
            let direct_descriptor_plan = if cleanup.is_empty() {
                let index = address_local_index.get_or_insert_with(|| {
                    super::descriptors::AddressLocalIndex::build(
                        &contracts.memory_accesses[..initial_memory_len],
                    )
                });
                super::descriptors::plan_direct_stores_indexed(
                    &contracts.virtual_registers,
                    index,
                    &successor.structural_bindings,
                )
            } else {
                None
            };
            let emit_scalar_copies =
                |inputs: &[VirtualRegisterId],
                 outputs: &mut Vec<VirtualRegisterId>,
                 instructions: &mut Vec<selected_instructions::SelectedInstruction>,
                 contracts: &mut selected_instructions::SelectedFunctionContracts,
                 next_instruction: &mut usize|
                 -> Result<(), SelectedInstructionError> {
                    for (position, (semantic, argument, _)) in active.iter().enumerate() {
                        let input = inputs[position];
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
                            u32::try_from(*next_instruction)
                                .map_err(|_| invalid(function_index))?,
                        );
                        *next_instruction += 1;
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
                        let (copy_kind, copy_key) = if let Some((key, vec512_class)) = copy_vec512
                            && source_register.class == vec512_class
                        {
                            (SelectedInstructionKind::PackedCopy512Reg, key)
                        } else if let Some((key, vec256_class)) = copy_vec256
                            && source_register.class == vec256_class
                        {
                            (SelectedInstructionKind::PackedCopy256Reg, key)
                        } else if let Some((key, vec128_class)) = copy_vec128
                            && source_register.class == vec128_class
                            && !matches!(
                                source_register.scalar_type,
                                semantic_vocabulary::ScalarType::IeeeFloat(_)
                            )
                        {
                            (SelectedInstructionKind::PackedCopy128Reg, key)
                        } else if let Some((key, float_class)) = copy_float64
                            && source_register.class == float_class
                        {
                            (SelectedInstructionKind::CopyFloat64, key)
                        } else {
                            (SelectedInstructionKind::CopyI64, constraints.copy_i64)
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
                        outputs.push(output);
                    }
                    Ok(())
                };
            if !active.is_empty() {
                let initial_inputs: Vec<VirtualRegisterId> =
                    active.iter().map(|(_, argument, _)| *argument).collect();
                emit_scalar_copies(
                    &initial_inputs,
                    &mut snapshots,
                    &mut instructions,
                    contracts,
                    &mut next_instruction,
                )?;
            }
            let scalar_references = {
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
                    allow_vector128_copy,
                    x86_deployment_features,
                    allow_vector512_copy,
                };
                if direct_descriptor_plan.is_none() {
                    descriptors = super::descriptors::snapshot(
                        &mut emission,
                        &mut contracts.local_storage_slots,
                        &successor.structural_bindings,
                        &mut seen_edge_snapshots,
                    )?;
                }
                let scalar_references = super::scalar_references::snapshot(
                    &mut emission,
                    &successor.structural_bindings,
                )?;
                instructions.append(&mut cleanup);
                scalar_references
            };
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
                    allow_vector128_copy,
                    x86_deployment_features,
                    allow_vector512_copy,
                };
                if let Some(plan) = &direct_descriptor_plan {
                    super::descriptors::store_direct_planned(
                        &mut emission,
                        &successor.structural_bindings,
                        plan,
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
            // Emit the final edge-transfer register definitions after all
            // descriptor, scalar-reference, and address stores so no store
            // instruction can read a target block parameter while its
            // incoming edge-transfer argument is already live.
            if !active.is_empty() {
                emit_scalar_copies(
                    &snapshots,
                    &mut transfers,
                    &mut instructions,
                    contracts,
                    &mut next_instruction,
                )?;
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
                constraints.jump,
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

// Indexed wrapper over `Vec<EdgeWork>`: stays linear with zero extra
// allocation for small edge sets (`<= 8`), and sorts once by `edge` with a
// parallel key slice for larger sets so lookups stay O(log E) instead of O(E^2).
struct EdgeWorkTable {
    entries: Vec<Option<super::EdgeWork>>,
    keys: Vec<semantic_vocabulary::EdgeId>,
    remaining: usize,
}

impl EdgeWorkTable {
    const LINEAR_LIMIT: usize = 8;

    fn new(mut edge_work: Vec<super::EdgeWork>) -> Self {
        let edge_work_count = edge_work.len();
        let keys = if edge_work_count > Self::LINEAR_LIMIT {
            if !edge_work.is_sorted_by_key(|work| work.edge) {
                edge_work.sort_by_key(|work| work.edge);
            }
            edge_work.iter().map(|work| work.edge).collect()
        } else {
            Vec::new()
        };
        let entries = edge_work.into_iter().map(Some).collect();
        Self {
            entries,
            keys,
            remaining: edge_work_count,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.remaining == 0
    }

    fn take_for_edge(&mut self, edge: semantic_vocabulary::EdgeId) -> Option<super::EdgeWork> {
        if self.remaining == 0 {
            return None;
        }
        if self.keys.is_empty() {
            for slot in &mut self.entries {
                if let Some(work) = slot.as_ref()
                    && work.edge == edge
                {
                    self.remaining -= 1;
                    return slot.take();
                }
            }
            return None;
        }
        let mut entry_index = self.keys.partition_point(|&key| key < edge);
        while entry_index < self.keys.len() && self.keys[entry_index] == edge {
            if self.entries[entry_index].is_some() {
                self.remaining -= 1;
                return self.entries[entry_index].take();
            }
            entry_index += 1;
        }
        None
    }

    fn has_work_for(&self, successor: &SelectedSuccessor) -> bool {
        if self.remaining == 0 || successor.role != SelectedSuccessorRole::Semantic {
            return false;
        }
        let Some(edge) = successor.psi_edge else {
            return false;
        };
        if self.keys.is_empty() {
            return self.entries.iter().any(|slot| {
                slot.as_ref().is_some_and(|work| {
                    work.edge == edge
                        && (work.wide_case_payload
                            || !work.preparation.is_empty()
                            || !work.cleanup.is_empty())
                })
            });
        }
        let mut entry_index = self.keys.partition_point(|&key| key < edge);
        while entry_index < self.keys.len() && self.keys[entry_index] == edge {
            if let Some(work) = self.entries[entry_index].as_ref()
                && (work.wide_case_payload
                    || !work.preparation.is_empty()
                    || !work.cleanup.is_empty())
            {
                return true;
            }
            entry_index += 1;
        }
        false
    }
}

fn successor_needs_no_work(successor: &SelectedSuccessor, edge_work: &EdgeWorkTable) -> bool {
    let has_work = edge_work.has_work_for(successor);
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

fn is_conditional_branch_terminator(terminator: &SelectedTerminator) -> bool {
    matches!(
        terminator,
        SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | selected_instructions::conditional_branch_less_pair_pattern!(..)
            | selected_instructions::conditional_branch_greater_or_equal_pair_pattern!(..)
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
    )
}

const NONE_BLOCK_SLOT: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct FallthroughSlot {
    next_target: u32, // `NONE_BLOCK_SLOT` if this block has no recorded fallthrough.
    claimed: bool,    // True once a predecessor falls through into this block.
}

impl FallthroughSlot {
    const EMPTY: Self = Self {
        next_target: NONE_BLOCK_SLOT,
        claimed: false,
    };
}

// Tracks claimed fallthrough targets and directed fallthrough edges so we never
// assign two predecessors to fall through into the same block or close a cycle.
struct FallthroughChainIndex {
    slots: Vec<FallthroughSlot>, // Indexed by `SelectedBlockId.0`.
}

impl FallthroughChainIndex {
    fn with_capacity(block_slot_count: usize) -> Self {
        Self {
            slots: vec![FallthroughSlot::EMPTY; block_slot_count],
        }
    }

    #[cfg(test)]
    fn from_edges(
        claimed_targets: &[SelectedBlockId],
        edges: &[(SelectedBlockId, SelectedBlockId)],
    ) -> Self {
        let max_id = claimed_targets
            .iter()
            .copied()
            .chain(
                edges
                    .iter()
                    .flat_map(|&(from_node, to_node)| [from_node, to_node]),
            )
            .map(|id| id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut table = Self::with_capacity(max_id);
        for &target in claimed_targets {
            table.slots[target.0 as usize].claimed = true;
        }
        for &(origin, target) in edges {
            table.slots[origin.0 as usize].next_target = target.0;
        }
        table
    }

    fn record(&mut self, source_id: SelectedBlockId, target: SelectedBlockId) {
        let target_index = target.0 as usize;
        let source_index = source_id.0 as usize;
        let needed = target_index.max(source_index) + 1;
        if needed > self.slots.len() {
            self.slots.resize(needed, FallthroughSlot::EMPTY);
        }
        self.slots[target_index].claimed = true;
        self.slots[source_index].next_target = target.0;
    }

    fn can_fall_through_directly(
        &self,
        source_id: SelectedBlockId,
        target: SelectedBlockId,
        entry_block: SelectedBlockId,
    ) -> bool {
        if target == entry_block
            || self
                .slots
                .get(target.0 as usize)
                .is_some_and(|slot| slot.claimed)
        {
            return false;
        }
        let mut current = target;
        let mut closes_cycle = current == source_id;
        while !closes_cycle {
            let next = self
                .slots
                .get(current.0 as usize)
                .map_or(NONE_BLOCK_SLOT, |slot| slot.next_target);
            if next == NONE_BLOCK_SLOT {
                break;
            }
            current = SelectedBlockId(next);
            closes_cycle = current == source_id;
        }
        !closes_cycle
    }
}

#[derive(Clone, Copy)]
struct BlockHeatSlot {
    heat: u32,    // 0 for exits, `1 + natural_loop_depth` otherwise.
    idom: u32,    // Immediate dominator, or `NONE_BLOCK_SLOT` when acyclic / unreachable.
    rpo_num: u32, // Reverse-postorder position, or `NONE_BLOCK_SLOT` if unreachable.
}

// Rank blocks by static execution heat:
// - `0` for unconditional function exits (`Return`/`TailCall`/`Trap`/`Crash`
//   and unconditional `Jump` chains leading directly to them),
// - `1 + natural_loop_depth` for continuing blocks.
// Also retains immediate dominators so conditional loop backedges
// (`dominates(taken, source)`) stay backward branches instead of inverting.
struct BlockHeatAnalysis {
    block_index: Vec<u32>, // Maps `SelectedBlockId.0` -> dense index in `blocks`, or `NONE_BLOCK_SLOT`.
    blocks: Vec<BlockHeatSlot>, // Indexed by dense block index.
    has_dominators: bool,  // False on acyclic CFGs and empty analyses.
}

impl BlockHeatAnalysis {
    fn empty() -> Self {
        Self {
            block_index: Vec::new(),
            blocks: Vec::new(),
            has_dominators: false,
        }
    }

    fn compute(
        blocks: &selected_instructions::SelectedBlocks,
        entry_block: SelectedBlockId,
    ) -> Self {
        let block_count = blocks.len();
        debug_assert!(u32::try_from(block_count).is_ok_and(|count| count < NONE_BLOCK_SLOT));
        let max_id = blocks
            .iter()
            .map(|block| block.id.0 as usize)
            .max()
            .map_or(0, |max_id| max_id + 1);
        let mut block_index = vec![NONE_BLOCK_SLOT; max_id];
        for (position, block) in blocks.iter().enumerate() {
            block_index[block.id.0 as usize] = position as u32;
        }

        // 1. Function-exit blocks (no intra-function successors, or Jump chains to them).
        let mut exits = vec![false; block_count];
        let mut any_exit = false;
        let mut succ_offsets: Vec<u32> = Vec::with_capacity(block_count + 1);
        let mut succ_targets: Vec<u32> = Vec::with_capacity(block_count.saturating_mul(2));
        succ_offsets.push(0);
        for (position, block) in blocks.iter().enumerate() {
            let successors = terminator_successors(&block.terminator);
            if successors.is_empty() {
                exits[position] = true;
                any_exit = true;
            } else {
                for successor in successors {
                    if let Some(&target_idx) = block_index.get(successor.block.0 as usize)
                        && target_idx != NONE_BLOCK_SLOT
                    {
                        succ_targets.push(target_idx);
                    }
                }
            }
            succ_offsets.push(succ_targets.len() as u32);
        }
        if any_exit {
            let mut jump_pred_offsets = vec![0u32; block_count + 1];
            for (position, block) in blocks.iter().enumerate() {
                if !exits[position]
                    && let SelectedTerminator::Jump { successor, .. } = &block.terminator
                    && let Some(&target_idx) = block_index.get(successor.block.0 as usize)
                    && target_idx != NONE_BLOCK_SLOT
                {
                    jump_pred_offsets[target_idx as usize + 1] += 1;
                }
            }
            for block_slot in 0..block_count {
                jump_pred_offsets[block_slot + 1] += jump_pred_offsets[block_slot];
            }
            let jump_edge_count = jump_pred_offsets[block_count] as usize;
            if jump_edge_count > 0 {
                let mut jump_pred_cursor = jump_pred_offsets[..block_count].to_vec();
                let mut jump_pred_blocks = vec![0u32; jump_edge_count];
                for (position, block) in blocks.iter().enumerate() {
                    if !exits[position]
                        && let SelectedTerminator::Jump { successor, .. } = &block.terminator
                        && let Some(&target_idx) = block_index.get(successor.block.0 as usize)
                        && target_idx != NONE_BLOCK_SLOT
                    {
                        let target_slot = target_idx as usize;
                        let write_slot = jump_pred_cursor[target_slot] as usize;
                        jump_pred_blocks[write_slot] = position as u32;
                        jump_pred_cursor[target_slot] = (write_slot + 1) as u32;
                    }
                }
                let mut exit_worklist: Vec<u32> = Vec::new();
                for (position, &is_exit) in exits.iter().enumerate() {
                    if is_exit && jump_pred_offsets[position] < jump_pred_offsets[position + 1] {
                        exit_worklist.push(position as u32);
                    }
                }
                while let Some(target_idx) = exit_worklist.pop() {
                    let target_slot = target_idx as usize;
                    let start = jump_pred_offsets[target_slot] as usize;
                    let end = jump_pred_offsets[target_slot + 1] as usize;
                    for &pred_idx in &jump_pred_blocks[start..end] {
                        let pred_slot = pred_idx as usize;
                        if !exits[pred_slot] {
                            exits[pred_slot] = true;
                            if jump_pred_offsets[pred_slot] < jump_pred_offsets[pred_slot + 1] {
                                exit_worklist.push(pred_idx);
                            }
                        }
                    }
                }
            }
        }

        // 2. Reachable RPO from `entry_block`.
        let mut rpo: Vec<u32> = Vec::with_capacity(block_count);
        let mut rpo_num = vec![NONE_BLOCK_SLOT; block_count];
        let entry_index = block_index
            .get(entry_block.0 as usize)
            .copied()
            .unwrap_or(NONE_BLOCK_SLOT);
        if entry_index != NONE_BLOCK_SLOT {
            let mut visited = vec![false; block_count];
            let mut stack: Vec<(u32, bool)> = vec![(entry_index, false)];
            while let Some((node, expanded)) = stack.pop() {
                if expanded {
                    rpo.push(node);
                    continue;
                }
                let node_slot = node as usize;
                if visited[node_slot] {
                    continue;
                }
                visited[node_slot] = true;
                stack.push((node, true));
                let start = succ_offsets[node_slot] as usize;
                let end = succ_offsets[node_slot + 1] as usize;
                for &target in succ_targets[start..end].iter().rev() {
                    if !visited[target as usize] {
                        stack.push((target, false));
                    }
                }
            }
            rpo.reverse();
            for (rpo_index, &node) in rpo.iter().enumerate() {
                rpo_num[node as usize] = rpo_index as u32;
            }
        }

        // Fast path for acyclic CFGs: if no reachable edge retreats in RPO
        // (`rpo_num[v] <= rpo_num[u]`), there are zero loops and zero backedges.
        let mut has_retreating_edge = false;
        'retreat: for &node in &rpo {
            let u_slot = node as usize;
            let u_rpo = rpo_num[u_slot];
            let start = succ_offsets[u_slot] as usize;
            let end = succ_offsets[u_slot + 1] as usize;
            for &successor in &succ_targets[start..end] {
                let v_rpo = rpo_num[successor as usize];
                if v_rpo != NONE_BLOCK_SLOT && v_rpo <= u_rpo {
                    has_retreating_edge = true;
                    break 'retreat;
                }
            }
        }
        if !has_retreating_edge {
            let blocks = exits
                .into_iter()
                .zip(rpo_num)
                .map(|(is_exit, rpo_pos)| BlockHeatSlot {
                    heat: if is_exit { 0 } else { 1 },
                    idom: NONE_BLOCK_SLOT,
                    rpo_num: rpo_pos,
                })
                .collect();
            return Self {
                block_index,
                blocks,
                has_dominators: false,
            };
        }

        let mut pred_counts = vec![0u32; block_count];
        let mut total_reachable_edges = 0usize;
        for &node in &rpo {
            let u_slot = node as usize;
            let start = succ_offsets[u_slot] as usize;
            let end = succ_offsets[u_slot + 1] as usize;
            for &successor in &succ_targets[start..end] {
                let v_slot = successor as usize;
                if rpo_num[v_slot] != NONE_BLOCK_SLOT {
                    pred_counts[v_slot] += 1;
                    total_reachable_edges += 1;
                }
            }
        }

        // Flat CSR predecessor lists for reachable blocks.
        let mut pred_offsets: Vec<u32> = Vec::with_capacity(block_count + 1);
        let mut pred_cursor: Vec<u32> = Vec::with_capacity(block_count);
        let mut running = 0u32;
        pred_offsets.push(0);
        for &count in &pred_counts {
            pred_cursor.push(running);
            running += count;
            pred_offsets.push(running);
        }
        let mut pred_targets = vec![0u32; total_reachable_edges];
        for &node in &rpo {
            let u_slot = node as usize;
            let start = succ_offsets[u_slot] as usize;
            let end = succ_offsets[u_slot + 1] as usize;
            for &successor in &succ_targets[start..end] {
                let v_slot = successor as usize;
                if rpo_num[v_slot] != NONE_BLOCK_SLOT {
                    let slot = pred_cursor[v_slot] as usize;
                    pred_targets[slot] = node;
                    pred_cursor[v_slot] = (slot + 1) as u32;
                }
            }
        }

        // 3. Cooper-Harvey-Kennedy immediate dominators over reachable blocks.
        let mut idom = vec![NONE_BLOCK_SLOT; block_count];
        if entry_index != NONE_BLOCK_SLOT {
            idom[entry_index as usize] = entry_index;
            let intersect = |mut first_node: u32, mut second_node: u32, idom: &[u32]| -> u32 {
                while first_node != second_node {
                    while rpo_num[first_node as usize] > rpo_num[second_node as usize] {
                        first_node = idom[first_node as usize];
                    }
                    while rpo_num[second_node as usize] > rpo_num[first_node as usize] {
                        second_node = idom[second_node as usize];
                    }
                }
                first_node
            };
            loop {
                let mut changed = false;
                for &block_node in rpo.iter().skip(1) {
                    let b_slot = block_node as usize;
                    let mut new_idom = NONE_BLOCK_SLOT;
                    let start = pred_offsets[b_slot] as usize;
                    let end = pred_offsets[b_slot + 1] as usize;
                    for &predecessor in &pred_targets[start..end] {
                        if idom[predecessor as usize] != NONE_BLOCK_SLOT {
                            new_idom = if new_idom == NONE_BLOCK_SLOT {
                                predecessor
                            } else {
                                intersect(predecessor, new_idom, &idom)
                            };
                        }
                    }
                    if new_idom != NONE_BLOCK_SLOT && idom[b_slot] != new_idom {
                        idom[b_slot] = new_idom;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }

        let dominates_idx = |first_node: u32, second_node: u32| -> bool {
            if first_node == NONE_BLOCK_SLOT
                || second_node == NONE_BLOCK_SLOT
                || idom[second_node as usize] == NONE_BLOCK_SLOT
                || rpo_num[first_node as usize] > rpo_num[second_node as usize]
            {
                return false;
            }
            let a_rpo = rpo_num[first_node as usize];
            let mut current = second_node;
            while current != first_node
                && current != idom[current as usize]
                && rpo_num[current as usize] > a_rpo
            {
                current = idom[current as usize];
            }
            current == first_node
        };

        // 4. Natural loop nesting depth: collect backedges `(header, latch)`
        // in a flat Vec and reverse-walk predecessors inside each loop body.
        let mut backedges: Vec<(u32, u32)> = Vec::new();
        for &node in &rpo {
            let u_slot = node as usize;
            let u_rpo = rpo_num[u_slot];
            let start = succ_offsets[u_slot] as usize;
            let end = succ_offsets[u_slot + 1] as usize;
            for &header in &succ_targets[start..end] {
                if rpo_num[header as usize] <= u_rpo && dominates_idx(header, node) {
                    backedges.push((header, node));
                }
            }
        }
        if backedges.is_empty() {
            let blocks = exits
                .into_iter()
                .zip(idom)
                .zip(rpo_num)
                .map(|((is_exit, idom_val), rpo_pos)| BlockHeatSlot {
                    heat: if is_exit { 0 } else { 1 },
                    idom: idom_val,
                    rpo_num: rpo_pos,
                })
                .collect();
            return Self {
                block_index,
                blocks,
                has_dominators: block_count > 0,
            };
        }
        if backedges.len() > 1 && !backedges.is_sorted_by_key(|&(header, _)| header) {
            backedges.sort_unstable_by_key(|&(header, _)| header);
        }
        let mut loop_depth = vec![0u32; block_count];
        let mut seen_stamp = vec![0u32; block_count];
        let mut stamp = 0u32;
        let mut worklist: Vec<u32> = Vec::new();
        let mut edge_index = 0usize;
        while edge_index < backedges.len() {
            let header = backedges[edge_index].0;
            let header_slot = header as usize;
            stamp += 1;
            seen_stamp[header_slot] = stamp;
            loop_depth[header_slot] = loop_depth[header_slot].saturating_add(1);
            while edge_index < backedges.len() && backedges[edge_index].0 == header {
                let latch = backedges[edge_index].1;
                let latch_slot = latch as usize;
                edge_index += 1;
                if seen_stamp[latch_slot] != stamp {
                    seen_stamp[latch_slot] = stamp;
                    loop_depth[latch_slot] = loop_depth[latch_slot].saturating_add(1);
                    worklist.push(latch);
                }
            }
            while let Some(node) = worklist.pop() {
                let node_slot = node as usize;
                let start = pred_offsets[node_slot] as usize;
                let end = pred_offsets[node_slot + 1] as usize;
                for &pred in &pred_targets[start..end] {
                    let pred_slot = pred as usize;
                    if seen_stamp[pred_slot] != stamp {
                        seen_stamp[pred_slot] = stamp;
                        loop_depth[pred_slot] = loop_depth[pred_slot].saturating_add(1);
                        worklist.push(pred);
                    }
                }
            }
        }

        let blocks = (0..block_count)
            .map(|position| BlockHeatSlot {
                heat: if exits[position] {
                    0
                } else {
                    1u32.saturating_add(loop_depth[position])
                },
                idom: idom[position],
                rpo_num: rpo_num[position],
            })
            .collect();

        Self {
            block_index,
            blocks,
            has_dominators: block_count > 0,
        }
    }

    fn block_heat(&self, id: SelectedBlockId) -> u32 {
        self.block_index
            .get(id.0 as usize)
            .copied()
            .filter(|&block_slot| block_slot != NONE_BLOCK_SLOT)
            .map_or(1, |block_slot| self.blocks[block_slot as usize].heat)
    }

    fn is_loop_backedge(&self, source: SelectedBlockId, target: SelectedBlockId) -> bool {
        if !self.has_dominators {
            return false;
        }
        self.dominates(target, source)
    }

    fn dominates(&self, dominator: SelectedBlockId, target: SelectedBlockId) -> bool {
        let Some(&a_idx) = self
            .block_index
            .get(dominator.0 as usize)
            .filter(|&&block_slot| block_slot != NONE_BLOCK_SLOT)
        else {
            return false;
        };
        let Some(&b_idx) = self
            .block_index
            .get(target.0 as usize)
            .filter(|&&block_slot| block_slot != NONE_BLOCK_SLOT)
        else {
            return false;
        };
        let a_slot = a_idx as usize;
        let b_slot = b_idx as usize;
        if self
            .blocks
            .get(b_slot)
            .map_or(NONE_BLOCK_SLOT, |slot| slot.idom)
            == NONE_BLOCK_SLOT
        {
            return false;
        }
        let a_rpo = self.blocks[a_slot].rpo_num;
        let b_rpo = self.blocks[b_slot].rpo_num;
        if a_rpo != NONE_BLOCK_SLOT && b_rpo != NONE_BLOCK_SLOT && a_rpo > b_rpo {
            return false;
        }
        let mut current = b_idx;
        while current != a_idx && current != self.blocks[current as usize].idom {
            let cur_rpo = self.blocks[current as usize].rpo_num;
            if a_rpo != NONE_BLOCK_SLOT && cur_rpo != NONE_BLOCK_SLOT && cur_rpo <= a_rpo {
                break;
            }
            current = self.blocks[current as usize].idom;
        }
        current == a_idx
    }
}

// When a conditional branch (`b.ne`/`b.eq`/`b.lo`/`b.hs`/`b.lt`/`b.ge` and
// x86-64 equivalents) would otherwise insert a trampoline bridge on its
// fallthrough edge, or would fall through into a colder target (a function exit
// or outer/loop-exit block) while its taken non-backedge target is hotter (a
// deeper loop or continuing block), flip it to its exact inverse whenever doing
// so does not add a bridge or close a fallthrough cycle.
fn maybe_invert_branch_for_fallthrough(
    source: &mut SelectedBlock,
    entry_block: SelectedBlockId,
    edge_work: &EdgeWorkTable,
    fallthrough_chains: &FallthroughChainIndex,
    heat: &BlockHeatAnalysis,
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
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            instruction,
            when_less_or_equal: taken,
            when_greater: fallthrough,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchU64LessOrEqual => {
            Some((taken, fallthrough))
        }
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            instruction,
            when_greater: taken,
            when_less_or_equal: fallthrough,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchU64GreaterThan => {
            Some((taken, fallthrough))
        }
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Jump { .. }
        | SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::ConditionalBranchU64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => None,
    };
    let Some((taken, fallthrough)) = pair else {
        return;
    };
    let fallthrough_no_work = successor_needs_no_work(fallthrough, edge_work);
    let fallthrough_ok = fallthrough_no_work
        && fallthrough_chains.can_fall_through_directly(source.id, fallthrough.block, entry_block);
    let taken_no_work = successor_needs_no_work(taken, edge_work);
    let taken_direct_ok = taken_no_work
        && fallthrough_chains.can_fall_through_directly(source.id, taken.block, entry_block);
    let avoid_fallthrough_bridge = !fallthrough_ok && taken_direct_ok;
    let fallthrough_heat = heat.block_heat(fallthrough.block);
    let taken_heat = heat.block_heat(taken.block);
    // When the taken target is hotter than the fallthrough (either continuing
    // vs exiting the function, or entering/staying in a deeper natural loop vs
    // exiting it) and is not a loop backedge (`!dominates(taken, source)`),
    // invert so the hotter continuation falls through — either directly or via
    // its already-required edge-transfer bridge — without adding any bridge.
    let prefer_hot_fallthrough = taken_heat > fallthrough_heat
        && !heat.is_loop_backedge(source.id, taken.block)
        && fallthrough_no_work
        && (taken_direct_ok || !taken_no_work);
    if !avoid_fallthrough_bridge && !prefer_hot_fallthrough {
        return;
    }

    let dummy_instruction = selected_instructions::SelectedInstruction {
        id: SelectedInstructionId(0),
        kind: SelectedInstructionKind::Jump,
        constraint: register_model::RegisterConstraintKey::instruction(0),
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let placeholder = SelectedTerminator::Jump {
        instruction: dummy_instruction,
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: SelectedBlockId(0),
            source_target: fallthrough.source_target,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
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
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            mut instruction,
            when_less_or_equal,
            when_greater,
        } => {
            instruction.kind = SelectedInstructionKind::ConditionalBranchU64GreaterThan;
            SelectedTerminator::ConditionalBranchU64GreaterThan {
                instruction,
                when_greater,
                when_less_or_equal,
            }
        }
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            mut instruction,
            when_greater,
            when_less_or_equal,
        } => {
            instruction.kind = SelectedInstructionKind::ConditionalBranchU64LessOrEqual;
            SelectedTerminator::ConditionalBranchU64LessOrEqual {
                instruction,
                when_less_or_equal,
                when_greater,
            }
        }
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Jump { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => unreachable!(),
    };
}

#[cfg(test)]
mod tests {
    use super::{
        BlockHeatAnalysis, EdgeWorkTable, FallthroughChainIndex,
        maybe_invert_branch_for_fallthrough,
    };
    use register_model::RegisterConstraintKey;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedInstruction,
        SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId};

    fn branch_instruction(id: u32, kind: SelectedInstructionKind) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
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

    fn heat_from_exits(exits: &[bool]) -> BlockHeatAnalysis {
        BlockHeatAnalysis {
            block_index: (0..exits.len() as u32).collect(),
            blocks: exits
                .iter()
                .map(|&is_exit| super::BlockHeatSlot {
                    heat: if is_exit { 0 } else { 1 },
                    idom: super::NONE_BLOCK_SLOT,
                    rpo_num: 0,
                })
                .collect(),
            has_dominators: false,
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
        let chains = FallthroughChainIndex::from_edges(&claimed, &next);
        let heat = BlockHeatAnalysis::empty();

        maybe_invert_branch_for_fallthrough(
            &mut block,
            entry,
            &EdgeWorkTable::new(Vec::new()),
            &chains,
            &heat,
        );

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
            other @ SelectedTerminator::EliminateEmpty { .. }
            | other @ SelectedTerminator::InvokeNoNormal { .. }
            | other @ SelectedTerminator::OperationInvokeNoNormal { .. }
            | other @ SelectedTerminator::OperationTrap { .. }
            | other @ SelectedTerminator::Crash { .. }
            | other @ SelectedTerminator::PrivilegeExit { .. }
            | other @ SelectedTerminator::HostedExitProcess { .. }
            | other @ SelectedTerminator::Jump { .. }
            | other @ SelectedTerminator::ConditionalBranch { .. }
            | other @ SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | other @ SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | other @ SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | other @ SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | other @ SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | other @ SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | other @ SelectedTerminator::Return { .. }
            | other @ SelectedTerminator::TailCall { .. } => {
                panic!("expected flipped ConditionalBranchZero, got {other:?}")
            }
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
        let chains = FallthroughChainIndex::from_edges(&[], &[]);
        let heat = BlockHeatAnalysis::empty();

        maybe_invert_branch_for_fallthrough(
            &mut block,
            entry,
            &EdgeWorkTable::new(Vec::new()),
            &chains,
            &heat,
        );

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
        let chains = FallthroughChainIndex::from_edges(&claimed, &next);
        let heat = BlockHeatAnalysis::empty();

        maybe_invert_branch_for_fallthrough(
            &mut block,
            entry,
            &EdgeWorkTable::new(Vec::new()),
            &chains,
            &heat,
        );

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
            other @ SelectedTerminator::EliminateEmpty { .. }
            | other @ SelectedTerminator::InvokeNoNormal { .. }
            | other @ SelectedTerminator::OperationInvokeNoNormal { .. }
            | other @ SelectedTerminator::OperationTrap { .. }
            | other @ SelectedTerminator::Crash { .. }
            | other @ SelectedTerminator::PrivilegeExit { .. }
            | other @ SelectedTerminator::HostedExitProcess { .. }
            | other @ SelectedTerminator::Jump { .. }
            | other @ SelectedTerminator::ConditionalBranch { .. }
            | other @ SelectedTerminator::ConditionalBranchZero { .. }
            | other @ SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | other @ SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | other @ SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | other @ SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | other @ SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | other @ SelectedTerminator::Return { .. }
            | other @ SelectedTerminator::TailCall { .. } => {
                panic!("expected flipped ConditionalBranchU64GreaterOrEqual, got {other:?}")
            }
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
        let chains = FallthroughChainIndex::from_edges(&[], &[]);
        let heat = heat_from_exits(&[false, false, false, true]);

        maybe_invert_branch_for_fallthrough(
            &mut block,
            entry,
            &EdgeWorkTable::new(Vec::new()),
            &chains,
            &heat,
        );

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
            other @ SelectedTerminator::EliminateEmpty { .. }
            | other @ SelectedTerminator::InvokeNoNormal { .. }
            | other @ SelectedTerminator::OperationInvokeNoNormal { .. }
            | other @ SelectedTerminator::OperationTrap { .. }
            | other @ SelectedTerminator::Crash { .. }
            | other @ SelectedTerminator::PrivilegeExit { .. }
            | other @ SelectedTerminator::HostedExitProcess { .. }
            | other @ SelectedTerminator::Jump { .. }
            | other @ SelectedTerminator::ConditionalBranch { .. }
            | other @ SelectedTerminator::ConditionalBranchZero { .. }
            | other @ SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | other @ SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | other @ SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | other @ SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | other @ SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | other @ SelectedTerminator::Return { .. }
            | other @ SelectedTerminator::TailCall { .. } => {
                panic!("expected flipped ConditionalBranchU64GreaterOrEqual, got {other:?}")
            }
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
        let chains = FallthroughChainIndex::from_edges(&[], &[]);
        let both_exit_heat = heat_from_exits(&[false, false, true, true]);
        maybe_invert_branch_for_fallthrough(
            &mut both_exit,
            entry,
            &EdgeWorkTable::new(Vec::new()),
            &chains,
            &both_exit_heat,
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
        let backedge_heat = heat_from_exits(&[false, false, false, true]);
        maybe_invert_branch_for_fallthrough(
            &mut backedge,
            entry,
            &EdgeWorkTable::new(Vec::new()),
            &chains,
            &backedge_heat,
        );
        assert!(matches!(
            backedge.terminator,
            SelectedTerminator::ConditionalBranchU64LessThan { .. }
        ));
    }

    #[test]
    fn flips_loop_guard_to_fall_through_and_preserves_conditional_backedge() {
        // CFG:
        //   0 (entry) -> Jump 1
        //   1 (header): b.lo 2 (body) / fallthrough 4 (after-loop non-exit -> 5 return)
        //   2 (body):   b.lo 1 (conditional backedge to header!) / fallthrough 3 (inner exit -> 4)
        //   3 (bridge): Jump 4
        //   4 (join):   Jump 5
        //   5 (return): ReturnUnit
        // Wait: 4 -> 5 is a jump chain to exit (heat 0), so make 4 loop in an outer loop
        // (4 -> b.lo 1 / fallthrough 5) to test inner depth 2 vs outer depth 1 directly.
        let blocks = SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: branch_instruction(0, SelectedInstructionKind::Jump),
                    successor: plain_successor(1),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_instruction(
                        1,
                        SelectedInstructionKind::ConditionalBranchU64LessThan,
                    ),
                    when_less: plain_successor(2),
                    when_not_less: plain_successor(3),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_instruction(
                        2,
                        SelectedInstructionKind::ConditionalBranchU64LessThan,
                    ),
                    when_less: plain_successor(1),
                    when_not_less: plain_successor(3),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: branch_instruction(
                        3,
                        SelectedInstructionKind::ConditionalBranchU64LessThan,
                    ),
                    when_less: plain_successor(0),
                    when_not_less: plain_successor(4),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: branch_instruction(4, SelectedInstructionKind::ReturnUnit),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            },
        ]);
        let heat = BlockHeatAnalysis::compute(&blocks, SelectedBlockId(0));
        // Outer loop {0,1,2,3} has depth >= 1; inner loop {1,2} has depth 2.
        assert_eq!(heat.block_heat(SelectedBlockId(4)), 0);
        assert_eq!(heat.block_heat(SelectedBlockId(3)), 2);
        assert_eq!(heat.block_heat(SelectedBlockId(1)), 3);
        assert_eq!(heat.block_heat(SelectedBlockId(2)), 3);
        assert!(heat.dominates(SelectedBlockId(1), SelectedBlockId(2)));
        assert!(!heat.dominates(SelectedBlockId(2), SelectedBlockId(1)));

        // Block 1 (header): taken=2 (heat 3, not dominating 1) vs fallthrough=3 (heat 2) -> INVERTS!
        let chains = FallthroughChainIndex::from_edges(&[], &[]);
        let mut header = blocks[1].clone();
        maybe_invert_branch_for_fallthrough(
            &mut header,
            SelectedBlockId(0),
            &EdgeWorkTable::new(Vec::new()),
            &chains,
            &heat,
        );
        assert!(matches!(
            header.terminator,
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                ref when_not_less,
                ref when_less,
                ..
            } if when_not_less.block == SelectedBlockId(3) && when_less.block == SelectedBlockId(2)
        ));

        // Block 2 (latch): taken=1 (heat 3, DOMINATES 2 -> backedge!) vs fallthrough=3 (heat 2) -> KEEPS!
        let mut latch = blocks[2].clone();
        maybe_invert_branch_for_fallthrough(
            &mut latch,
            SelectedBlockId(0),
            &EdgeWorkTable::new(Vec::new()),
            &chains,
            &heat,
        );
        assert!(matches!(
            latch.terminator,
            SelectedTerminator::ConditionalBranchU64LessThan {
                ref when_less,
                ref when_not_less,
                ..
            } if when_less.block == SelectedBlockId(1) && when_not_less.block == SelectedBlockId(3)
        ));
    }

    #[test]
    fn scalar_edge_transfers_follow_structural_stores_without_parameter_overlap() {
        use operation_operands::values::{AbstractStructuralBinding, ValueBinding};
        use selected_instructions::{
            LocalStorageSlotId, SelectedAddressBase, SelectedFunction, SelectedFunctionContracts,
            SelectedLocalStorageSlot, SelectedStructuralBinding, SelectedStructuralTransport,
            SelectedValueBinding, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
            VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            IntegerSign, IntegerType, MachineId, PlaceId, ScalarType, ValueId,
        };
        use target::NativeTarget;
        use target_operations::TerminalPsiProvenance;
        use terminal_psi::{StructuralAccess, StructuralArgument};

        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let environment =
                register_environment::baseline_target_register_environment(target).unwrap();
            let constraints = environment.selected_keys();
            let catalog = environment.constraints();
            let gpr = crate::instruction_selection::selection::constraints::row(
                catalog,
                constraints.copy_i64,
            )
            .unwrap()
            .operands[0]
                .class;

            let parameter_register = VirtualRegisterId(0);
            let argument_register = VirtualRegisterId(1);
            let target_block = BlockId::new(2).unwrap();
            let edge_id = EdgeId::new(1).unwrap();
            let address_parameter_place = PlaceId::new(10).unwrap();
            let address_argument_place = PlaceId::new(11).unwrap();
            let dest_slot = LocalStorageSlotId::StructuralBlockParameter {
                block: target_block,
                place: address_parameter_place,
            };

            let jump_instruction =
                crate::instruction_selection::selection::constraints::instruction(
                    SelectedInstructionId(0),
                    SelectedInstructionKind::Jump,
                    constraints.jump,
                    &[],
                    SelectedInstructionProvenance::default(),
                    catalog,
                )
                .unwrap();
            let return_instruction =
                crate::instruction_selection::selection::constraints::instruction(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::ReturnUnit,
                    constraints.return_unit,
                    &[],
                    SelectedInstructionProvenance::default(),
                    catalog,
                )
                .unwrap();

            let mut function = SelectedFunction {
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Jump {
                            instruction: jump_instruction,
                            successor: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(edge_id),
                                block: SelectedBlockId(1),
                                source_target: target_block,
                                bindings: vec![SelectedValueBinding {
                                    semantic: ValueBinding {
                                        parameter: ValueId::new(1).unwrap(),
                                        argument: ValueId::new(2).unwrap(),
                                        scalar_type: u64_ty,
                                    },
                                    transport: SelectedValueTransport::Registers {
                                        argument: argument_register,
                                        parameter: parameter_register,
                                    },
                                }],
                                structural_bindings: vec![SelectedStructuralBinding {
                                    semantic: AbstractStructuralBinding {
                                        parameter: address_parameter_place,
                                        argument: StructuralArgument::whole(
                                            address_argument_place,
                                            StructuralAccess::Owned,
                                        ),
                                    },
                                    transport: SelectedStructuralTransport::Address {
                                        base: SelectedAddressBase::Register(parameter_register),
                                        byte_offset: 0,
                                        byte_count: 8,
                                        destination: dest_slot,
                                    },
                                    source_indices: Vec::new(),
                                }],
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(target_block),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: return_instruction,
                            psi_return_edge: EdgeId::new(2).unwrap(),
                        },
                    },
                ]),
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    structural_block_parameters: Vec::new(),
                    local_storage_slots: vec![SelectedLocalStorageSlot {
                        id: dest_slot,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(dest_slot),
                    }],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: parameter_register,
                            scalar_type: u64_ty,
                            class: gpr,
                            origin: VirtualRegisterOrigin::BlockParameter {
                                source_value: ValueId::new(1).unwrap(),
                                block: SelectedBlockId(1),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: argument_register,
                            scalar_type: u64_ty,
                            class: gpr,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
            };

            super::prepare(
                0,
                &mut function,
                &constraints,
                &environment,
                Vec::new(),
                true,
                target::X86FeatureSet::EMPTY,
            )
            .expect("edge transfer preparation succeeds");

            let bridge = function
                .blocks
                .iter()
                .find(|block| matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. }))
                .expect("bridge block created");
            let SelectedTerminator::Jump { successor, .. } = &bridge.terminator else {
                panic!("bridge block ends with Jump");
            };
            let SelectedValueTransport::Registers {
                argument: transfer_reg,
                parameter,
            } = successor.bindings[0].transport
            else {
                panic!("scalar binding retains register transport");
            };
            assert_eq!(parameter, parameter_register);

            let last_param_use = bridge
                .instructions
                .iter()
                .rposition(|inst| {
                    inst.operands
                        .iter()
                        .any(|operand| operand.virtual_register == parameter_register)
                })
                .expect("structural address store reads target parameter");
            let transfer_def = bridge
                .instructions
                .iter()
                .position(|inst| {
                    inst.operands
                        .iter()
                        .any(|operand| operand.virtual_register == transfer_reg)
                })
                .expect("bridge defines transfer register");
            assert!(
                transfer_def > last_param_use,
                "target {target:?}: transfer_reg def at {transfer_def} must follow last param_reg use at {last_param_use} so they do not interfere"
            );
        }
    }

    #[test]
    fn edge_work_table_handles_large_unsorted_and_duplicate_edges() {
        let make_work = |edge_raw: u64, wide_case_payload: bool| super::super::EdgeWork {
            edge: EdgeId::new(edge_raw).expect("nonzero edge"),
            wide_case_payload,
            preparation: Vec::new(),
            cleanup: Vec::new(),
        };
        let mut entries = Vec::new();
        for edge_raw in (1u64..=10).rev() {
            entries.push(make_work(edge_raw, edge_raw == 5));
        }
        entries.push(make_work(5, false));
        let mut table = EdgeWorkTable::new(entries);
        assert!(!table.is_empty());

        let mut succ_five = plain_successor(0);
        succ_five.psi_edge = Some(EdgeId::new(5).expect("nonzero edge"));
        let mut succ_two = plain_successor(0);
        succ_two.psi_edge = Some(EdgeId::new(2).expect("nonzero edge"));
        let mut succ_missing = plain_successor(0);
        succ_missing.psi_edge = Some(EdgeId::new(99).expect("nonzero edge"));

        assert!(table.has_work_for(&succ_five));
        assert!(!table.has_work_for(&succ_two));
        assert!(!table.has_work_for(&succ_missing));

        let first_five = table.take_for_edge(EdgeId::new(5).expect("nonzero edge"));
        assert!(first_five.is_some_and(|work| work.wide_case_payload));
        assert!(!table.has_work_for(&succ_five));
        let second_five = table.take_for_edge(EdgeId::new(5).expect("nonzero edge"));
        assert!(second_five.is_some_and(|work| !work.wide_case_payload));
        assert!(
            table
                .take_for_edge(EdgeId::new(5).expect("nonzero edge"))
                .is_none()
        );

        for edge_raw in 1u64..=10 {
            if edge_raw == 5 {
                continue;
            }
            assert!(
                table
                    .take_for_edge(EdgeId::new(edge_raw).expect("nonzero edge"))
                    .is_some()
            );
        }
        assert!(table.is_empty());
    }
}
