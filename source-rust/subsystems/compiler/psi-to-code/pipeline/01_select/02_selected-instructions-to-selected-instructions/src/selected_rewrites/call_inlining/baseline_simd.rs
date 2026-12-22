// Support module for `call_inlining`: drives bottom-up Tarjan-SCC inlining
// (`inline_with_policy`), builds the validated `InlineEnv` constraint bundle,
// and normalizes baseline SIMD leaf wrappers (`normalize_baseline_simd`).

use super::{
    CallSitePosition, EdgeCopyRows, InlineEnv, InlineOutcome, call_target_at,
    cancel_float_bit_roundtrips, fold_branchless_float_minmax_diamonds, fold_edge_transfer_chains,
    merge_single_predecessor_blocks, try_inline_call_site_with_record, validate_copy_row,
    validate_frame_address_row, validate_from_bits_row, validate_jump_row, validate_load64_row,
    validate_store_row, validate_to_bits_row,
};
use crate::selected_rewrites::structural_rewrites::StructuralRewriteError;
use crate::selected_rewrites::vector_promotion::{
    fold_constant_branches_in_function, function_has_packed_op, promote_packed_functions,
    supports_target,
};
use optimization_core::{Optimization, OptimizationSelections};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::compaction::renumber_function;
use selected_instructions::{
    SelectedCallTarget, SelectedFunction, SelectedInstructionKind, SelectedProgram,
    SelectedTerminator, terminator_instruction,
};
use semantic_vocabulary::MachineId;
use std::sync::Arc;

const TINY_SIMD_HELPER_INSTRUCTIONS: usize = 24;
const TINY_SIMD_HELPER_BLOCKS: usize = 2;

/// Looks up a function's index by `MachineId` via binary search (returning the first match).
pub(super) struct MachineIndex(Vec<(MachineId, usize)>);

impl MachineIndex {
    pub(super) fn new(functions: &[SelectedFunction]) -> Self {
        let mut positions: Vec<(MachineId, usize)> = functions
            .iter()
            .enumerate()
            .map(|(idx, function)| (function.machine, idx))
            .collect();
        if positions.len() > 1 && !positions.is_sorted() {
            positions.sort_unstable();
        }
        Self(positions)
    }

    pub(super) fn function(&self, machine: MachineId) -> Option<usize> {
        let first = self.0.partition_point(|&(entry, _)| entry < machine);
        self.0
            .get(first)
            .filter(|&&(entry, _)| entry == machine)
            .map(|&(_, idx)| idx)
    }
}

pub(super) struct InlineSchedule {
    pub(super) order: Vec<usize>,
    pub(super) in_cycle: Vec<bool>,
    pub(super) costs: Vec<super::CalleeCost>,
    pub(super) batches: Vec<Vec<usize>>,
}

/// Orders functions bottom-up (callees before callers) via Tarjan SCCs, marks cyclic ones,
/// and counts direct internal call sites targeting each function.
pub(super) fn compute_bottom_up_order(
    functions: &[SelectedFunction],
    machines: &MachineIndex,
) -> InlineSchedule {
    const UNVISITED: usize = usize::MAX;
    let lookup_machine = |machine: MachineId| machines.function(machine);
    let n = functions.len();
    let mut edge_offsets = Vec::with_capacity(n + 1);
    edge_offsets.push(0);
    let mut edge_targets = Vec::new();
    let mut has_self_loop = vec![false; n];
    let mut costs = vec![super::CalleeCost::new(0); n];
    let mut seen_stamp = vec![usize::MAX; n];
    for (idx, function) in functions.iter().enumerate() {
        for inst in function.instructions() {
            if let Some(SelectedCallTarget::Machine(target)) = inst.kind.call_target()
                && let Some(target_idx) = lookup_machine(target)
            {
                costs[target_idx].sites = costs[target_idx].sites.saturating_add(1);
                if target_idx == idx {
                    has_self_loop[idx] = true;
                } else if seen_stamp[target_idx] != idx {
                    seen_stamp[target_idx] = idx;
                    edge_targets.push(target_idx);
                }
            }
        }
        for block in &function.blocks {
            if let Some(SelectedCallTarget::Machine(target)) =
                terminator_instruction(&block.terminator).kind.call_target()
                && let Some(target_idx) = lookup_machine(target)
            {
                costs[target_idx].sites = costs[target_idx].sites.saturating_add(1);
                if target_idx == idx {
                    has_self_loop[idx] = true;
                } else if seen_stamp[target_idx] != idx {
                    seen_stamp[target_idx] = idx;
                    edge_targets.push(target_idx);
                }
            }
        }
        edge_offsets.push(edge_targets.len());
    }

    struct TarjanState<'a> {
        edge_offsets: &'a [usize],
        edge_targets: &'a [usize],
        has_self_loop: &'a [bool],
        next_discovery: usize,
        discovery_index: Vec<usize>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        order: Vec<usize>,
        in_cycle: Vec<bool>,
    }

    fn strongconnect(v: usize, state: &mut TarjanState<'_>) {
        let v_idx = state.next_discovery;
        state.discovery_index[v] = v_idx;
        state.lowlink[v] = v_idx;
        state.next_discovery += 1;
        state.stack.push(v);
        state.on_stack[v] = true;

        let edge_range = state.edge_offsets[v]..state.edge_offsets[v + 1];
        for edge_pos in edge_range {
            let w = state.edge_targets[edge_pos];
            let w_discovery = state.discovery_index[w];
            if w_discovery == UNVISITED {
                strongconnect(w, state);
                state.lowlink[v] = state.lowlink[v].min(state.lowlink[w]);
            } else if state.on_stack[w] {
                state.lowlink[v] = state.lowlink[v].min(w_discovery);
            }
        }

        if state.lowlink[v] == v_idx {
            let scc_start = state.order.len();
            while let Some(w) = state.stack.pop() {
                state.on_stack[w] = false;
                state.order.push(w);
                if w == v {
                    break;
                }
            }
            let scc_slice = &state.order[scc_start..];
            if scc_slice.len() > 1 || (scc_slice.len() == 1 && state.has_self_loop[scc_slice[0]]) {
                for &member in scc_slice {
                    state.in_cycle[member] = true;
                }
            }
        }
    }

    // Tarjan emits SCCs directly into `order` in reverse topological order: callees come first.
    let mut state = TarjanState {
        edge_offsets: &edge_offsets,
        edge_targets: &edge_targets,
        has_self_loop: &has_self_loop,
        next_discovery: 0,
        discovery_index: vec![UNVISITED; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::with_capacity(n.min(64)),
        order: Vec::with_capacity(n),
        in_cycle: vec![false; n],
    };
    for v in 0..n {
        if state.discovery_index[v] == UNVISITED {
            strongconnect(v, &mut state);
        }
    }
    // Edges into recursive components cannot be expanded. Ignoring just
    // those edges leaves a DAG in which each caller follows its callees.
    let mut depth = vec![0usize; n];
    let mut batches = Vec::<Vec<usize>>::new();
    for &caller in &state.order {
        let level = edge_targets[edge_offsets[caller]..edge_offsets[caller + 1]]
            .iter()
            .filter(|&&callee| !state.in_cycle[callee])
            .map(|&callee| depth[callee] + 1)
            .max()
            .unwrap_or_default();
        depth[caller] = level;
        if level == batches.len() {
            batches.push(Vec::new());
        }
        batches[level].push(caller);
    }
    InlineSchedule {
        order: state.order,
        in_cycle: state.in_cycle,
        costs,
        batches,
    }
}

pub(super) fn total_instructions(function: &SelectedFunction) -> usize {
    function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum()
}

pub(super) fn build_inline_env<'a>(
    environment: &'a ValidatedTargetRegisterEnvironment,
) -> Result<InlineEnv<'a>, StructuralRewriteError> {
    let keys = environment.selected_keys();
    let copy_row = environment
        .constraint(keys.copy_i64)
        .ok_or(StructuralRewriteError::MissingConstraint(keys.copy_i64))?;
    let jump_row = environment
        .constraint(keys.jump)
        .ok_or(StructuralRewriteError::MissingConstraint(keys.jump))?;
    let copy_class = validate_copy_row(copy_row, keys.copy_i64)?;
    validate_jump_row(jump_row, keys.jump)?;
    let copy_128 = keys.packed_copy_128_reg.and_then(|key| {
        let row = environment.constraint(key)?;
        let class = validate_copy_row(row, key).ok()?;
        Some((key, row, class))
    });
    let copy_256 = keys.packed_copy_256_reg.and_then(|key| {
        let row = environment.constraint(key)?;
        let class = validate_copy_row(row, key).ok()?;
        Some((key, row, class))
    });
    let copy_512 = keys.packed_copy_512_reg.and_then(|key| {
        let row = environment.constraint(key)?;
        let class = validate_copy_row(row, key).ok()?;
        Some((key, row, class))
    });
    Ok(InlineEnv {
        environment,
        copy_row,
        jump_row,
        copy_class,
        copy_128,
        copy_256,
        copy_512,
        load64_row: keys
            .load64
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_load64_row(row, copy_class)),
        store_row: keys
            .store
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_store_row(row, copy_class)),
        frame_address_row: keys
            .frame_address
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_frame_address_row(row, copy_class)),
        float32_to_bits_row: keys
            .float32_to_bits
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_to_bits_row(row, copy_class)),
        bits_to_float32_row: keys
            .bits_to_float32
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_from_bits_row(row, copy_class)),
        float64_to_bits_row: keys
            .float64_to_bits
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_to_bits_row(row, copy_class)),
        bits_to_float64_row: keys
            .bits_to_float64
            .and_then(|key| environment.constraint(key))
            .filter(|row| validate_from_bits_row(row, copy_class)),
    })
}

#[cfg(test)]
pub(super) fn inline_with_policy(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
    has_assembly_return: impl Fn(MachineId) -> bool + Sync,
    explicit_inlining: bool,
) -> Result<InlineOutcome, StructuralRewriteError> {
    let mut owned = functions.to_vec();
    let outcome = inline_with_policy_vec(
        &mut owned,
        environment,
        has_assembly_return,
        explicit_inlining,
    )?;
    functions.clone_from_slice(&owned);
    Ok(outcome)
}

pub(super) fn inline_with_policy_vec(
    functions: &mut Vec<SelectedFunction>,
    environment: &ValidatedTargetRegisterEnvironment,
    has_assembly_return: impl Fn(MachineId) -> bool + Sync,
    explicit_inlining: bool,
) -> Result<InlineOutcome, StructuralRewriteError> {
    if functions.is_empty() {
        return Ok(InlineOutcome {
            pruned_candidates: Vec::new(),
            inlined_callees: Vec::new(),
        });
    }
    let env = build_inline_env(environment)?;
    let edge_copy_rows = EdgeCopyRows {
        copy_i64_row: env.copy_row,
        copy_i64_class: env.copy_class,
        copy_128: env.copy_128,
        copy_256: env.copy_256,
        copy_512: env.copy_512,
    };
    // Inlining never changes any function's `machine`, so one index serves all lookups.
    let machines = MachineIndex::new(functions);
    let InlineSchedule {
        order,
        in_cycle,
        costs,
        batches,
    } = compute_bottom_up_order(functions, &machines);
    let callee_eligible = |caller: &SelectedFunction, callee: &SelectedFunction, index: usize| {
        explicit_inlining || is_baseline_simd_candidate(caller, callee, &costs[index], environment)
    };

    // Move functions into `Option` slots so each batch can take ownership of its
    // own callers for in-place mutation (`Arc::strong_count == 1`, zero deep
    // block/contract clones and zero serial drops) while borrowing completed
    // callees from earlier batches immutably.
    let function_count = functions.len();
    let mut slots: Vec<Option<SelectedFunction>> = functions.drain(..).map(Some).collect();
    let mut records = vec![Vec::new(); function_count];
    for batch in batches {
        let mut batch_work: Vec<(usize, SelectedFunction)> = Vec::with_capacity(batch.len());
        for &caller_idx in &batch {
            let body = slots[caller_idx]
                .take()
                .expect("each function belongs to exactly one batch");
            batch_work.push((caller_idx, body));
        }
        let slots_ref: &[Option<SelectedFunction>] = &slots;
        let rewrite = |(caller_idx, body): &mut (usize, SelectedFunction)| {
            let caller_idx = *caller_idx;
            let caller = body;
            let mut inlined_callees = Vec::new();
            // Preserve Stage 09 return-transport spans.
            if !caller.normalized_foreign_calls.is_empty() {
                return Ok((caller_idx, inlined_callees));
            }
            let next_call_site: u32 = caller
                .local_storage_slots
                .iter()
                .filter_map(|slot| match slot.id {
                    selected_instructions::LocalStorageSlotId::Inlined { call_site, .. } => {
                        call_site.checked_add(1)
                    }
                    selected_instructions::LocalStorageSlotId::Spill { .. }
                    | selected_instructions::LocalStorageSlotId::Boundary { .. }
                    | selected_instructions::LocalStorageSlotId::Structural { .. }
                    | selected_instructions::LocalStorageSlotId::StructuralParameter { .. }
                    | selected_instructions::LocalStorageSlotId::StructuralBlockParameter {
                        ..
                    }
                    | selected_instructions::LocalStorageSlotId::EdgeSnapshot { .. }
                    | selected_instructions::LocalStorageSlotId::StructuralCallArgument {
                        ..
                    }
                    | selected_instructions::LocalStorageSlotId::InvocationArgument { .. }
                    | selected_instructions::LocalStorageSlotId::InvocationResult { .. }
                    | selected_instructions::LocalStorageSlotId::BoundaryResult { .. }
                    | selected_instructions::LocalStorageSlotId::WideScalar { .. }
                    | selected_instructions::LocalStorageSlotId::WideScratch { .. } => None,
                })
                .max()
                .unwrap_or(0);
            let mut growth = super::CallerGrowth {
                next_call_site,
                ..Default::default()
            };
            let mut block_idx = 0;
            while block_idx < caller.blocks.len() {
                let mut inlined_any = false;
                let inst_count = caller.blocks[block_idx].instructions.len();
                for inst_pos in 0..inst_count {
                    let Some(SelectedCallTarget::Machine(callee_machine)) =
                        call_target_at(&caller.blocks[block_idx].instructions[inst_pos])
                    else {
                        continue;
                    };
                    let Some(callee_idx) = machines.function(callee_machine) else {
                        continue;
                    };
                    // Keep callees with assembly returns un-inlined; they observe the real exit ABI.
                    if callee_idx == caller_idx
                        || in_cycle[callee_idx]
                        || has_assembly_return(callee_machine)
                    {
                        continue;
                    }
                    let callee = slots_ref[callee_idx]
                        .as_ref()
                        .expect("non-cyclic callee completed in an earlier batch");
                    if !callee_eligible(caller, callee, callee_idx) {
                        continue;
                    }
                    if let Some(record) = try_inline_call_site_with_record(
                        caller,
                        callee,
                        block_idx,
                        CallSitePosition::Body(inst_pos),
                        &costs[callee_idx],
                        &mut growth,
                        &env,
                    )? {
                        inlined_any = true;
                        inlined_callees.push(record);
                        break;
                    }
                }
                if !inlined_any
                    && let SelectedTerminator::TailCall { instruction, .. } =
                        &caller.blocks[block_idx].terminator
                    && let SelectedInstructionKind::TailCall {
                        target: SelectedCallTarget::Machine(callee_machine),
                    } = instruction.kind
                    && let Some(callee_idx) = machines.function(callee_machine)
                    && callee_idx != caller_idx
                    && !in_cycle[callee_idx]
                    && !has_assembly_return(callee_machine)
                {
                    let callee = slots_ref[callee_idx]
                        .as_ref()
                        .expect("non-cyclic callee completed in an earlier batch");
                    if callee_eligible(caller, callee, callee_idx)
                        && let Some(record) = try_inline_call_site_with_record(
                            caller,
                            callee,
                            block_idx,
                            CallSitePosition::TailCall,
                            &costs[callee_idx],
                            &mut growth,
                            &env,
                        )?
                    {
                        inlined_callees.push(record);
                    }
                }
                // `apply_inline` splits `block_idx` at `inst_pos` (moving remaining
                // instructions into a newly appended continuation block) and appends
                // only argument copies plus a `Jump` to `block_idx`. Either way,
                // `block_idx` has no remaining eligible calls to revisit.
                block_idx += 1;
            }
            if explicit_inlining || !inlined_callees.is_empty() {
                fold_edge_transfer_chains(caller, &edge_copy_rows)?;
                merge_single_predecessor_blocks(caller);
                if explicit_inlining
                    && fold_constant_branches_in_function(caller, environment, false)
                {
                    super::thread_trivial_jump_blocks(caller);
                    fold_edge_transfer_chains(caller, &edge_copy_rows)?;
                    merge_single_predecessor_blocks(caller);
                    super::thread_trivial_jump_blocks(caller);
                }
                if fold_branchless_float_minmax_diamonds(caller, environment) {
                    merge_single_predecessor_blocks(caller);
                }
                cancel_float_bit_roundtrips(caller);
                selected_instructions::compaction::prune_dead_metadata(caller);
                renumber_function(caller);
            }
            Ok::<_, StructuralRewriteError>((caller_idx, inlined_callees))
        };
        let batch_records = if batch_work.len() > 1 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            batch_work
                .par_iter_mut()
                .map(rewrite)
                .collect::<Result<Vec<_>, _>>()?
        } else {
            batch_work
                .iter_mut()
                .map(rewrite)
                .collect::<Result<Vec<_>, _>>()?
        };
        for (index, body) in batch_work {
            slots[index] = Some(body);
        }
        for (index, sites) in batch_records {
            records[index] = sites;
        }
    }
    functions.extend(
        slots
            .into_iter()
            .map(|slot| slot.expect("every function restored")),
    );

    // Publish in the original Tarjan order, independently of batch boundaries.
    let inlined_callees: Vec<_> = order
        .into_iter()
        .flat_map(|index| std::mem::take(&mut records[index]))
        .collect();
    let mut inlined = Vec::new();
    if explicit_inlining {
        inlined.resize(functions.len(), false);
        for record in &inlined_callees {
            let index = machines
                .function(record.callee)
                .expect("inlined internal callee");
            inlined[index] = true;
        }
    }
    if explicit_inlining && inlined.contains(&true) {
        // A copied call may still need the original body, even when all of its
        // original sites vanished. Count terminators as well as ordinary calls.
        if functions.len() > 1 && worker_budget::current_workers() > 1 {
            use std::sync::atomic::{AtomicBool, Ordering};
            use worker_budget::prelude::*;
            let still_called: Vec<AtomicBool> = (0..functions.len())
                .map(|_| AtomicBool::new(false))
                .collect();
            functions.par_iter().for_each(|function| {
                for instruction in function.instructions_and_terminators() {
                    if let Some(target) = instruction.kind.machine_callee()
                        && let Some(position) = machines.function(target)
                    {
                        still_called[position].store(true, Ordering::Relaxed);
                    }
                }
            });
            for (flag, called) in inlined.iter_mut().zip(still_called.iter()) {
                if called.load(Ordering::Relaxed) {
                    *flag = false;
                }
            }
        } else {
            for function in functions.iter() {
                for instruction in function.instructions_and_terminators() {
                    if let Some(target) = instruction.kind.machine_callee()
                        && let Some(position) = machines.function(target)
                    {
                        inlined[position] = false;
                    }
                }
            }
        }
    }
    Ok(InlineOutcome {
        pruned_candidates: inlined,
        inlined_callees,
    })
}

fn function_has_asm(function: &SelectedFunction) -> bool {
    function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::RegisterAccess { .. }))
    })
}

fn function_has_vector_carrier(function: &SelectedFunction) -> bool {
    function
        .local_storage_slots
        .iter()
        .any(|slot| matches!(slot.byte_size, 16 | 32 | 64))
        || function.contracts.structural.as_ref().is_some_and(|s| {
            s.parameters
                .iter()
                .any(|p| matches!(p.target.shape.byte_size, 16 | 32 | 64))
        })
}

fn is_baseline_simd_candidate(
    caller: &SelectedFunction,
    callee: &SelectedFunction,
    cost: &super::CalleeCost,
    environment: &ValidatedTargetRegisterEnvironment,
) -> bool {
    if !callee.calls.is_empty()
        || !callee.normalized_foreign_calls.is_empty()
        || !callee.boundary_settlements.is_empty()
    {
        return false;
    }
    let Some(footprint) = cost.footprint(callee, environment) else {
        return false;
    };
    if footprint.packed || function_has_asm(callee) || function_has_vector_carrier(callee) {
        return footprint.fits_simd_budget;
    }
    footprint.instructions <= TINY_SIMD_HELPER_INSTRUCTIONS
        && callee.blocks.len() <= TINY_SIMD_HELPER_BLOCKS
        && (function_has_packed_op(caller)
            || function_has_asm(caller)
            || function_has_vector_carrier(caller))
}

/// Normalizes packed SIMD wrappers and 128-bit vector carriers when either
/// `SelectedAcyclicCallInlining` or `SelectedPackedVectorPromotion` is
/// explicitly selected (without the other), so leaf SIMD helpers are inlined
/// and promoted cleanly before structural rewrites run. When neither rule is
/// selected (including empty selection), this is a literal no-op.
pub(crate) fn normalize_baseline_simd(
    program: &mut SelectedProgram,
    environment: &ValidatedTargetRegisterEnvironment,
    selections: &OptimizationSelections,
) -> Result<(), StructuralRewriteError> {
    let has_inline = selections.contains(Optimization::SelectedAcyclicCallInlining);
    let has_promote = selections.contains(Optimization::SelectedPackedVectorPromotion);
    if !has_inline && !has_promote {
        return Ok(());
    }
    // Vector promotion (`run_promote`) requires leaf SIMD wrappers to be
    // inlined into callers first; otherwise `SelectedAcyclicCallInlining`
    // would inline unpromoted/isolated-promoted wrappers after promotion has
    // already finished, leaving 128-bit values on the stack.
    let run_promote = !has_promote;
    let run_inline = !has_inline || run_promote;
    if (!run_inline && !run_promote)
        || !program
            .plan
            .contracts
            .allows_opportunistic_vector_registers()
        || !supports_target(environment)
        || !program.plan.functions.iter().any(function_has_packed_op)
    {
        return Ok(());
    }
    let mut functions: Vec<SelectedFunction> = program.plan.functions.iter().cloned().collect();
    let contracts = Arc::clone(&program.plan.contracts);
    let mut inlined_callees = Vec::new();
    if run_inline {
        let outcome = inline_with_policy_vec(
            &mut functions,
            environment,
            |machine| {
                contracts.function_abi(machine).is_some_and(|abi| {
                    abi.assembly_return.is_some() || abi.assembly_hardware_entry.is_some()
                })
            },
            false,
        )?;
        inlined_callees = outcome.inlined_callees;
    }
    if run_promote {
        promote_packed_functions(&mut functions, Some(&contracts), environment)?;
    }
    if functions.len() > 1 && !functions.is_sorted_by_key(|function| function.machine) {
        functions.sort_by_key(|function| function.machine);
    }
    program.plan = Arc::new(crate::rewritten_plan_with_inlined_callees(
        &program.plan,
        functions,
        inlined_callees,
    ));
    Ok(())
}
