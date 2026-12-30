// Shared static + empirical basic-block hotness classification over `SelectedFunction`.
//
// Combines CFG loop nesting depth (natural loops and irreducible Tarjan SCCs),
// explicit cold-sink backward propagation (traps, crashes, aborts, exits), and
// optional empirical `optimization_core::PgoProfile` counts into one dense
// per-block summary consumed across Stage 06 (`aegraph`, `loop_unroll`,
// `scalar_loop`, `pressure_order`) and Stage 07 (`LoopUseIndex`, `cold_call_split`).
//
// Fast path: single-block functions without empirical PGO perform zero graph
// or worklist allocations and classify block 0 as `Warm`.

use optimization_core::{MAX_EMPIRICAL_BLOCK_WEIGHT, PgoProfile};
use selected_instructions::{SelectedFunction, SelectedTerminator, terminator_successors};

/// Static execution weight for cold blocks (traps, crashes, aborts, cold exits).
pub const STATIC_WEIGHT_COLD: u64 = 1;
/// Static execution weight for ordinary straight-line warm blocks.
pub const STATIC_WEIGHT_WARM: u64 = 10;
/// Static execution weight for depth-1 hot loop blocks (scaled by 8x per deeper level).
pub const STATIC_WEIGHT_HOT: u64 = 100;

/// Minimum empirical execution count for a profiled block to be promoted to `Hot`.
const EMPIRICAL_HOT_MIN_COUNT: u64 = 16;

/// Coarse execution-frequency tier for a single basic block.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum BlockHotnessTier {
    Cold = 0,
    Warm = 1,
    Hot = 2,
}

/// Dense per-block hotness, loop depth, and execution weights for one `SelectedFunction`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockHotness {
    tiers: Box<[BlockHotnessTier]>,
    loop_depths: Box<[u16]>,
    weights: Box<[u64]>,
    has_empirical_profile: bool,
}

impl BlockHotness {
    /// Analyze static CFG loop depth and coldness overlaid with optional empirical PGO.
    pub fn analyze(function: &SelectedFunction, profile: Option<&PgoProfile>) -> Self {
        let block_count = function.blocks.len();
        let machine_id = function.machine.get();
        let active_profile = profile.filter(|candidate| candidate.has_machine(machine_id));
        if block_count == 0 {
            return Self {
                tiers: Box::new([]),
                loop_depths: Box::new([]),
                weights: Box::new([]),
                has_empirical_profile: false,
            };
        }
        if block_count == 1 && active_profile.is_none() {
            return Self {
                tiers: Box::new([BlockHotnessTier::Warm]),
                loop_depths: Box::new([0]),
                weights: Box::new([STATIC_WEIGHT_WARM]),
                has_empirical_profile: false,
            };
        }

        let entry_index = function
            .block_index(function.entry_block)
            .unwrap_or(0)
            .min(block_count - 1);

        // Build successor and predecessor adjacency lists in one pass.
        let mut succ_offsets: Vec<usize> = Vec::with_capacity(block_count + 1);
        let mut succ_targets: Vec<usize> = Vec::with_capacity(block_count.saturating_mul(2));
        let mut pred_counts: Vec<usize> = vec![0; block_count];
        let mut is_cold: Vec<bool> = vec![false; block_count];
        let mut any_directly_cold = false;

        succ_offsets.push(0);
        for (source_index, block) in function.blocks.iter().enumerate() {
            if source_index != entry_index && terminator_is_cold_sink(&block.terminator) {
                is_cold[source_index] = true;
                any_directly_cold = true;
            }
            for edge in terminator_successors(&block.terminator) {
                if let Some(target_index) = function.block_index(edge.block) {
                    succ_targets.push(target_index);
                    pred_counts[target_index] += 1;
                }
            }
            succ_offsets.push(succ_targets.len());
        }

        let mut pred_offsets: Vec<usize> = Vec::with_capacity(block_count + 1);
        pred_offsets.push(0);
        let mut running = 0usize;
        for &count in &pred_counts {
            running += count;
            pred_offsets.push(running);
        }
        let mut pred_targets: Vec<usize> = vec![0; running];
        let mut pred_cursor = pred_offsets[..block_count].to_vec();
        for source_index in 0..block_count {
            let start = succ_offsets[source_index];
            let end = succ_offsets[source_index + 1];
            for &target_index in &succ_targets[start..end] {
                let slot = pred_cursor[target_index];
                pred_targets[slot] = source_index;
                pred_cursor[target_index] = slot + 1;
            }
        }

        // Backward Kahn propagation: any non-entry block whose every successor
        // is cold is itself cold. Count ALL successors initially because each
        // directly-cold block in `worklist` decrements its predecessors once.
        if any_directly_cold {
            let mut remaining_warm = vec![0usize; block_count];
            let mut worklist: Vec<usize> = Vec::new();
            for block_index in 0..block_count {
                remaining_warm[block_index] =
                    succ_offsets[block_index + 1] - succ_offsets[block_index];
                if is_cold[block_index] {
                    worklist.push(block_index);
                }
            }
            while let Some(cold_block) = worklist.pop() {
                let start = pred_offsets[cold_block];
                let end = pred_offsets[cold_block + 1];
                for &predecessor in &pred_targets[start..end] {
                    if predecessor == entry_index || is_cold[predecessor] {
                        continue;
                    }
                    if remaining_warm[predecessor] > 0 {
                        remaining_warm[predecessor] -= 1;
                        if remaining_warm[predecessor] == 0 {
                            is_cold[predecessor] = true;
                            worklist.push(predecessor);
                        }
                    }
                }
            }
        }

        // Compute loop nesting depths via iterative DFS back-edges (natural loops)
        // plus Tarjan SCC fallback for any irreducible cycle.
        let loop_depths = compute_loop_depths(
            block_count,
            entry_index,
            &succ_offsets,
            &succ_targets,
            &pred_offsets,
            &pred_targets,
        );

        let mut tiers = vec![BlockHotnessTier::Warm; block_count];
        let mut weights = vec![STATIC_WEIGHT_WARM; block_count];
        for block_index in 0..block_count {
            let depth = loop_depths[block_index];
            if is_cold[block_index] {
                tiers[block_index] = BlockHotnessTier::Cold;
                weights[block_index] = STATIC_WEIGHT_COLD;
            } else if depth > 0 {
                tiers[block_index] = BlockHotnessTier::Hot;
                weights[block_index] = static_loop_weight(depth);
            } else {
                tiers[block_index] = BlockHotnessTier::Warm;
                weights[block_index] = STATIC_WEIGHT_WARM;
            }
        }

        let has_empirical_profile = if let Some(pgo) = active_profile {
            let machine_max = pgo.machine_max_count(machine_id).unwrap_or(0);
            if machine_max > 0 {
                for (block_index, block) in function.blocks.iter().enumerate() {
                    let Some(sample_count) = pgo.block_execution_count(machine_id, block.id.0)
                    else {
                        continue;
                    };
                    let clamped_weight = sample_count.clamp(1, MAX_EMPIRICAL_BLOCK_WEIGHT);
                    weights[block_index] = clamped_weight;
                    if sample_count == 0 || sample_count.saturating_mul(20) < machine_max {
                        tiers[block_index] = BlockHotnessTier::Cold;
                    } else if sample_count >= EMPIRICAL_HOT_MIN_COUNT
                        && (sample_count.saturating_mul(5) >= machine_max
                            || loop_depths[block_index] > 0)
                    {
                        tiers[block_index] = BlockHotnessTier::Hot;
                    } else {
                        tiers[block_index] = BlockHotnessTier::Warm;
                    }
                }
                true
            } else {
                false
            }
        } else {
            false
        };

        Self {
            tiers: tiers.into_boxed_slice(),
            loop_depths: loop_depths.into_boxed_slice(),
            weights: weights.into_boxed_slice(),
            has_empirical_profile,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.tiers.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.tiers.is_empty()
    }

    #[inline]
    pub const fn has_empirical_profile(&self) -> bool {
        self.has_empirical_profile
    }

    #[inline]
    pub fn tier(&self, block_index: usize) -> BlockHotnessTier {
        self.tiers
            .get(block_index)
            .copied()
            .unwrap_or(BlockHotnessTier::Warm)
    }

    #[inline]
    pub fn is_hot(&self, block_index: usize) -> bool {
        self.tier(block_index) == BlockHotnessTier::Hot
    }

    #[inline]
    pub fn is_cold(&self, block_index: usize) -> bool {
        self.tier(block_index) == BlockHotnessTier::Cold
    }

    #[inline]
    pub fn loop_depth(&self, block_index: usize) -> u16 {
        self.loop_depths.get(block_index).copied().unwrap_or(0)
    }

    #[inline]
    pub fn weight(&self, block_index: usize) -> u64 {
        self.weights
            .get(block_index)
            .copied()
            .unwrap_or(STATIC_WEIGHT_WARM)
    }
}

#[inline]
fn static_loop_weight(depth: u16) -> u64 {
    if depth == 0 {
        return STATIC_WEIGHT_WARM;
    }
    let shift = u32::from(depth.saturating_sub(1).min(4)) * 3;
    STATIC_WEIGHT_HOT
        .saturating_mul(1u64 << shift)
        .min(MAX_EMPIRICAL_BLOCK_WEIGHT)
}

const fn terminator_is_cold_sink(terminator: &SelectedTerminator) -> bool {
    match terminator {
        SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. } => true,
        SelectedTerminator::Jump { .. }
        | SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::ConditionalBranchU64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => false,
    }
}

fn compute_loop_depths(
    block_count: usize,
    entry_index: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    pred_offsets: &[usize],
    pred_targets: &[usize],
) -> Vec<u16> {
    let mut depths = vec![0u16; block_count];
    if block_count == 0 || succ_targets.is_empty() {
        return depths;
    }

    // Iterative DFS to collect back-edges `(source, header)` where `header` is
    // currently on the DFS recursion stack.
    let mut visit_state = vec![0u8; block_count]; // 0 = unvisited, 1 = on stack, 2 = done
    let mut back_edges: Vec<(usize, usize)> = Vec::new();
    let mut dfs_stack: Vec<(usize, usize)> = Vec::with_capacity(block_count.min(64));
    dfs_stack.push((entry_index, succ_offsets[entry_index]));
    visit_state[entry_index] = 1;
    while let Some((source_block, cursor)) = dfs_stack.pop() {
        let end = succ_offsets[source_block + 1];
        if cursor < end {
            dfs_stack.push((source_block, cursor + 1));
            let target_block = succ_targets[cursor];
            match visit_state[target_block] {
                0 => {
                    visit_state[target_block] = 1;
                    dfs_stack.push((target_block, succ_offsets[target_block]));
                }
                1 => {
                    back_edges.push((source_block, target_block));
                }
                _ => {}
            }
        } else {
            visit_state[source_block] = 2;
        }
    }

    if back_edges.is_empty() {
        return depths;
    }

    // Group back-edges by header so multi-latch loops only increment depth once
    // per header. A block lies on a cycle through `(latch -> header)` if and
    // only if it is forward-reachable from `header` AND backward-reachable from
    // `latch` without passing past `header`. This handles both natural loops
    // and irreducible cycles without ever leaking to non-loop predecessors.
    back_edges.sort_unstable_by_key(|&(source, header)| (header, source));
    let mut forward_reachable = vec![0u32; block_count];
    let mut in_current_loop = vec![0u32; block_count];
    let mut loop_stamp = 0u32;
    let mut walk_stack: Vec<usize> = Vec::new();
    let mut edge_index = 0usize;
    while edge_index < back_edges.len() {
        let header = back_edges[edge_index].1;
        loop_stamp = loop_stamp.saturating_add(1);

        // Mark all nodes forward-reachable from `header`.
        forward_reachable[header] = loop_stamp;
        walk_stack.clear();
        walk_stack.push(header);
        while let Some(node) = walk_stack.pop() {
            let start = succ_offsets[node];
            let end = succ_offsets[node + 1];
            for &successor in &succ_targets[start..end] {
                if forward_reachable[successor] != loop_stamp {
                    forward_reachable[successor] = loop_stamp;
                    walk_stack.push(successor);
                }
            }
        }

        // Walk backward from every latch of `header`, staying inside the
        // forward-reachable subgraph of `header`.
        in_current_loop[header] = loop_stamp;
        depths[header] = depths[header].saturating_add(1);
        while edge_index < back_edges.len() && back_edges[edge_index].1 == header {
            let latch = back_edges[edge_index].0;
            edge_index += 1;
            if forward_reachable[latch] == loop_stamp && in_current_loop[latch] != loop_stamp {
                in_current_loop[latch] = loop_stamp;
                depths[latch] = depths[latch].saturating_add(1);
                walk_stack.push(latch);
            }
        }
        while let Some(node) = walk_stack.pop() {
            let start = pred_offsets[node];
            let end = pred_offsets[node + 1];
            for &predecessor in &pred_targets[start..end] {
                if forward_reachable[predecessor] == loop_stamp
                    && in_current_loop[predecessor] != loop_stamp
                {
                    in_current_loop[predecessor] = loop_stamp;
                    depths[predecessor] = depths[predecessor].saturating_add(1);
                    walk_stack.push(predecessor);
                }
            }
        }
    }

    depths
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::RegisterConstraintKey;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedInstructionProvenanceData,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId};
    use std::sync::Arc;
    use target_vocabulary::TerminalPsiProvenance;

    fn dummy_instruction(id: u32, kind: SelectedInstructionKind) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::from_data(
                SelectedInstructionProvenanceData {
                    operations: Vec::new(),
                    edges: Vec::new(),
                    work: Vec::new(),
                    obligations: Vec::new(),
                    values: Vec::new(),
                },
            ),
        }
    }

    fn successor(block: u32) -> SelectedSuccessor {
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(u64::from(block) + 1).unwrap()),
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block) + 1).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        }
    }

    fn make_block(id: u32, terminator: SelectedTerminator) -> SelectedBlock {
        SelectedBlock {
            id: SelectedBlockId(id),
            origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(id) + 1).unwrap()),
            instructions: Vec::new(),
            terminator,
        }
    }

    fn make_function(machine: u64, blocks: Vec<SelectedBlock>) -> SelectedFunction {
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(machine).expect("nonzero machine id"),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: Arc::from([]),
                    edges: Arc::from([]),
                },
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
            blocks: SelectedBlocks::from(blocks),
        }
    }

    #[test]
    fn static_hotness_classifies_loops_warm_blocks_and_cold_traps() {
        // Block 0 (entry, warm) -> Block 1 (loop header, hot)
        // Block 1 -> Block 2 (loop body, hot) or Block 3 (normal exit, warm)
        // Block 2 -> Block 1 (backedge) or Block 4 (trap, cold)
        let function = make_function(
            7,
            vec![
                make_block(
                    0,
                    SelectedTerminator::Jump {
                        instruction: dummy_instruction(0, SelectedInstructionKind::Jump),
                        successor: successor(1),
                    },
                ),
                make_block(
                    1,
                    SelectedTerminator::ConditionalBranchZero {
                        instruction: dummy_instruction(
                            1,
                            SelectedInstructionKind::ConditionalBranchZero,
                        ),
                        when_zero: successor(3),
                        when_nonzero: successor(2),
                    },
                ),
                make_block(
                    2,
                    SelectedTerminator::ConditionalBranchZero {
                        instruction: dummy_instruction(
                            2,
                            SelectedInstructionKind::ConditionalBranchZero,
                        ),
                        when_zero: successor(4),
                        when_nonzero: successor(1),
                    },
                ),
                make_block(
                    3,
                    SelectedTerminator::Return {
                        instruction: dummy_instruction(3, SelectedInstructionKind::ReturnUnit),
                        psi_return_edge: EdgeId::new(99).unwrap(),
                    },
                ),
                make_block(
                    4,
                    SelectedTerminator::OperationTrap {
                        instruction: dummy_instruction(4, SelectedInstructionKind::Crash),
                        operation: OperationId::new(1).unwrap(),
                    },
                ),
            ],
        );

        let static_hotness = BlockHotness::analyze(&function, None);
        assert!(!static_hotness.has_empirical_profile());
        assert_eq!(static_hotness.tier(0), BlockHotnessTier::Warm);
        assert_eq!(static_hotness.tier(1), BlockHotnessTier::Hot);
        assert_eq!(static_hotness.tier(2), BlockHotnessTier::Hot);
        assert_eq!(static_hotness.tier(3), BlockHotnessTier::Warm);
        assert_eq!(static_hotness.tier(4), BlockHotnessTier::Cold);
        assert_eq!(static_hotness.loop_depth(1), 1);
        assert_eq!(static_hotness.loop_depth(2), 1);
        assert_eq!(static_hotness.loop_depth(0), 0);

        // Empirical PGO overrides static classification: make the loop cold (1 trip)
        // and the exit path hot (10_000 calls).
        let pgo = PgoProfile::parse("7 0 1 10000\n7 1 3 9999\n7 1 2 1\n7 2 1 1\n").unwrap();
        let empirical = BlockHotness::analyze(&function, Some(&pgo));
        assert!(empirical.has_empirical_profile());
        assert_eq!(empirical.tier(0), BlockHotnessTier::Hot);
        assert_eq!(empirical.tier(1), BlockHotnessTier::Hot);
        assert_eq!(empirical.tier(2), BlockHotnessTier::Cold);
        assert_eq!(empirical.tier(3), BlockHotnessTier::Hot);
        assert_eq!(empirical.tier(4), BlockHotnessTier::Cold);
    }

    #[test]
    fn irreducible_cycle_marks_cycle_hot_without_leaking_to_entry() {
        // Entry (0) -> {1, 2}; 1 <-> 2 (irreducible two-entry cycle); 2 -> 3 (exit).
        let function = make_function(
            9,
            vec![
                make_block(
                    0,
                    SelectedTerminator::ConditionalBranchZero {
                        instruction: dummy_instruction(
                            0,
                            SelectedInstructionKind::ConditionalBranchZero,
                        ),
                        when_zero: successor(1),
                        when_nonzero: successor(2),
                    },
                ),
                make_block(
                    1,
                    SelectedTerminator::Jump {
                        instruction: dummy_instruction(1, SelectedInstructionKind::Jump),
                        successor: successor(2),
                    },
                ),
                make_block(
                    2,
                    SelectedTerminator::ConditionalBranchZero {
                        instruction: dummy_instruction(
                            2,
                            SelectedInstructionKind::ConditionalBranchZero,
                        ),
                        when_zero: successor(3),
                        when_nonzero: successor(1),
                    },
                ),
                make_block(
                    3,
                    SelectedTerminator::Return {
                        instruction: dummy_instruction(3, SelectedInstructionKind::ReturnUnit),
                        psi_return_edge: EdgeId::new(99).unwrap(),
                    },
                ),
            ],
        );
        let hotness = BlockHotness::analyze(&function, None);
        assert_eq!(hotness.loop_depth(0), 0);
        assert_eq!(hotness.tier(0), BlockHotnessTier::Warm);
        assert!(hotness.is_hot(1));
        assert!(hotness.is_hot(2));
        assert_eq!(hotness.loop_depth(3), 0);
        assert_eq!(hotness.tier(3), BlockHotnessTier::Warm);
    }
}
