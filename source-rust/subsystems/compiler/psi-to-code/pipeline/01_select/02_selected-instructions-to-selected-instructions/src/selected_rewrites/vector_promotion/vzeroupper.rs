// Module-wide and per-function late `VZeroUpper` insertion at x86-64
// foreign ABI boundaries. Mirrors Omega `vzeroupper.omg` and `ymm_module.omg`.

use super::*;

pub(crate) struct VZeroUpperFunctionSummary {
    pub(crate) machine: semantic_vocabulary::MachineId,
    pub(crate) directly_dirty: bool,
    pub(crate) direct_callees: Vec<usize>,
    pub(crate) tail_callees: Vec<usize>,
    pub(crate) has_indirect_call: bool,
    pub(crate) external_win64: bool,
    pub(crate) touches_non_gpr: bool,
    pub(crate) saves_xmm_for_call: bool,
    pub(crate) has_vzeroupper_barrier_inst: bool,
}

impl VZeroUpperFunctionSummary {
    /// The promotion contract preserves direct and indirect calls. A scalar
    /// leaf stays clean and an indirect call always needs a barrier. A Win64
    /// XMM save fixes the clean-entry rule independently of local register
    /// promotion. Foreign and hosted barriers alone can disappear on a fold.
    pub(crate) fn scalar_effects_are_stable(&self) -> bool {
        !self.directly_dirty
            && (self.has_indirect_call
                || (!self.has_vzeroupper_barrier_inst
                    && (self.direct_callees.is_empty() || self.saves_xmm_for_call)))
    }
}

pub(crate) fn summarize_vzeroupper_function(
    function: &SelectedFunction,
    ordered_machines: &[semantic_vocabulary::MachineId],
    external_win64: bool,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> Option<VZeroUpperFunctionSummary> {
    if environment.physical().model().architecture != target::Architecture::X86_64 {
        return None;
    }
    let _vzeroupper_key = keys.vzeroupper?;
    let _vzeroupper_row = environment.constraint(_vzeroupper_key)?;
    let vec256_class = keys
        .packed_copy_256_reg
        .and_then(|key| environment.constraint(key))
        .and_then(|row| row.operands.first())
        .map(|operand| operand.class)?;
    let gpr_class = environment
        .constraint(keys.copy_i64)
        .and_then(|row| row.operands.first())
        .map(|operand| operand.class);

    // AVX byte loops can be introduced after ISel without a vector register.
    // Fold those into the mandatory call-graph visit even on a narrow body.
    let wide = function
        .opt_flags()
        .contains(selected_instructions::FunctionOptFlags::HAS_X86_WIDE);
    let mut directly_dirty = function
        .virtual_registers
        .iter()
        .any(|register| register.class == vec256_class);
    let mut direct_callees = Vec::new();
    let mut tail_callees = Vec::new();
    let mut has_indirect_call = false;
    let mut has_vzeroupper_barrier_inst = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            if !directly_dirty {
                directly_dirty = if wide {
                    wide_vector_operation(inst.kind)
                } else {
                    matches!(
                        inst.kind,
                        SelectedInstructionKind::VectorZeroBytes
                            | SelectedInstructionKind::VectorCopyBytes
                            | SelectedInstructionKind::StreamingCopy
                    )
                };
            }
            if needs_vzeroupper_before_inst(&inst.kind) {
                has_vzeroupper_barrier_inst = true;
            }
            if let Some(machine_id) = direct_call_target(&inst.kind)
                && let Ok(callee_idx) = ordered_machines.binary_search(&machine_id)
            {
                direct_callees.push(callee_idx);
            } else if is_indirect_callable_call(&inst.kind) {
                has_indirect_call = true;
            }
        }
        let term = terminator_instruction(&block.terminator);
        if needs_vzeroupper_before_inst(&term.kind) {
            has_vzeroupper_barrier_inst = true;
        }
        if let Some(machine_id) = direct_call_target(&term.kind)
            && let Ok(callee_idx) = ordered_machines.binary_search(&machine_id)
        {
            direct_callees.push(callee_idx);
            if matches!(term.kind, SelectedInstructionKind::TailCall { .. }) {
                tail_callees.push(callee_idx);
            }
        } else if is_indirect_callable_call(&term.kind) {
            has_indirect_call = true;
        }
    }
    let touches_non_gpr = function
        .virtual_registers
        .iter()
        .any(|vr| gpr_class.is_none_or(|gpr| vr.class != gpr));
    let saves_xmm_for_call = external_win64
        && function.calls.iter().any(|site| {
            site.call.call_plan.policy == calling_conventions::CallingPolicy::SystemVAMD64
        });
    Some(VZeroUpperFunctionSummary {
        machine: function.machine,
        directly_dirty,
        direct_callees,
        tail_callees,
        has_indirect_call,
        external_win64,
        touches_non_gpr,
        saves_xmm_for_call,
        has_vzeroupper_barrier_inst,
    })
}

pub(crate) struct VZeroUpperPlan {
    ordered_machines: Vec<semantic_vocabulary::MachineId>,
    may_dirty_ymm: Vec<bool>,
    may_enter_dirty: Vec<bool>,
    emit_before_return: Vec<bool>,
    callee_requires_clean_entry: Vec<bool>,
}

struct VZeroUpperGraphFacts {
    direct_callee_offsets: Vec<usize>,
    direct_callee_targets: Vec<usize>,
    may_dirty_ymm: Vec<bool>,
    emit_before_return: Vec<bool>,
}

fn analyze_vzeroupper_graph(
    summaries: &[VZeroUpperFunctionSummary],
    entry_avx_proven: &[bool],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
) -> Option<VZeroUpperGraphFacts> {
    let function_count = summaries.len();
    if function_count == 0 {
        return None;
    }
    let mut may_dirty_ymm: Vec<bool> = summaries
        .iter()
        .map(|summary| summary.directly_dirty)
        .collect();
    if !may_dirty_ymm.contains(&true) {
        return None;
    }

    let total_direct: usize = summaries
        .iter()
        .map(|summary| summary.direct_callees.len())
        .sum();
    let total_tail: usize = summaries
        .iter()
        .map(|summary| summary.tail_callees.len())
        .sum();
    let mut direct_callee_offsets = Vec::with_capacity(function_count + 1);
    let mut direct_callee_targets: Vec<usize> = Vec::with_capacity(total_direct);
    let mut tail_callee_offsets = Vec::with_capacity(function_count + 1);
    let mut tail_callee_targets: Vec<usize> = Vec::with_capacity(total_tail);
    for (func_index, summary) in summaries.iter().enumerate() {
        direct_callee_offsets.push(direct_callee_targets.len());
        tail_callee_offsets.push(tail_callee_targets.len());
        direct_callee_targets.extend_from_slice(&summary.direct_callees);
        tail_callee_targets.extend_from_slice(&summary.tail_callees);
        if summary.has_indirect_call {
            may_dirty_ymm[func_index] = true;
        }
    }
    direct_callee_offsets.push(direct_callee_targets.len());
    tail_callee_offsets.push(tail_callee_targets.len());

    if !direct_callee_targets.is_empty() {
        propagate_dirty_ymm_backward_bfs(
            function_count,
            &direct_callee_offsets,
            &direct_callee_targets,
            &mut may_dirty_ymm,
        );
    }

    let mut returns_to_foreign = vec![false; function_count];
    if let Some(contracts) = contracts
        && let Some(execution) = contracts.execution()
    {
        let mut has_internal_caller = vec![false; function_count];
        for &callee_idx in &direct_callee_targets {
            has_internal_caller[callee_idx] = true;
        }
        let roots = &execution.callable_invocations().roots;
        for (func_index, summary) in summaries.iter().enumerate() {
            let is_root = roots.binary_search(&summary.machine).is_ok()
                || summary.machine == execution.roots().entry
                || !has_internal_caller[func_index];
            let is_asm_entry = contracts.function_abi(summary.machine).is_some_and(|abi| {
                abi.assembly_verbatim
                    || abi.assembly_hardware_entry.is_some()
                    || abi.assembly_return.is_some()
            });
            if is_root || is_asm_entry || summary.external_win64 {
                returns_to_foreign[func_index] = true;
            }
        }
        if !tail_callee_targets.is_empty() {
            propagate_foreign_returns_forward_bfs(
                function_count,
                &tail_callee_offsets,
                &tail_callee_targets,
                &mut returns_to_foreign,
            );
        }
    } else {
        returns_to_foreign.fill(true);
    }

    let mut all_callers_avx_proven = vec![true; function_count];
    for caller_idx in 0..function_count {
        if !entry_avx_proven[caller_idx] {
            let start = direct_callee_offsets[caller_idx];
            let end = direct_callee_offsets[caller_idx + 1];
            for &callee_idx in &direct_callee_targets[start..end] {
                all_callers_avx_proven[callee_idx] = false;
            }
        }
    }
    let emit_before_return: Vec<bool> = (0..function_count)
        .map(|func_index| {
            returns_to_foreign[func_index]
                || !entry_avx_proven[func_index]
                || !all_callers_avx_proven[func_index]
        })
        .collect();

    Some(VZeroUpperGraphFacts {
        direct_callee_offsets,
        direct_callee_targets,
        may_dirty_ymm,
        emit_before_return,
    })
}

/// Returns the exact subset of unpromoted non-AVX functions whose local
/// `touches_non_gpr` or `has_vzeroupper_barrier_inst` flags could still affect
/// `VZeroUpperPlan::solve`. Every skipped function is mathematically proved to
/// produce an identical `callee_requires_clean_entry` verdict with or without
/// Pass-0 Stage-05 promotion.
/// Returns the exact set of not-yet-observed functions whose local
/// `VZeroUpperFunctionSummary` fields (`touches_non_gpr`, `saves_xmm_for_call`,
/// `has_vzeroupper_barrier_inst`, `tail_callees`, `external_win64`) can affect
/// `VZeroUpperPlan::solve`. Every excluded function has `!may_dirty_ymm` and
/// `!entry_avx_proven` and cannot feed `returns_to_foreign` into any
/// `entry_avx_proven` function, so `emit_before_return == true`,
/// `callee_requires_clean_entry == true`, `may_enter_dirty == false`, and
/// `apply_to_function` is a guaranteed no-op.
pub(crate) fn vzeroupper_sparse_observation_indices(
    summaries: &[VZeroUpperFunctionSummary],
    observed: &[bool],
    entry_avx_proven: &[bool],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
) -> Vec<usize> {
    let Some(graph) = analyze_vzeroupper_graph(summaries, entry_avx_proven, contracts) else {
        return Vec::new();
    };
    let function_count = summaries.len();
    // Any function that reaches an `entry_avx_proven` target through an
    // observed tail-call chain needs its direct callers observed too so
    // `returns_to_foreign` propagation across arbitrary tail-call chains is exact.
    let mut tail_reaches_avx = entry_avx_proven.to_vec();
    let mut changed = true;
    while changed {
        changed = false;
        for index in 0..function_count {
            if !tail_reaches_avx[index]
                && observed[index]
                && summaries[index]
                    .tail_callees
                    .iter()
                    .any(|&callee| tail_reaches_avx[callee])
            {
                tail_reaches_avx[index] = true;
                changed = true;
            }
        }
    }
    let mut needed = Vec::new();
    for index in 0..function_count {
        if observed[index] {
            continue;
        }
        let summary = &summaries[index];
        let calls_tail_avx_target = summary
            .direct_callees
            .iter()
            .any(|&callee| tail_reaches_avx[callee]);
        if graph.may_dirty_ymm[index]
            || entry_avx_proven[index]
            || summary.has_indirect_call
            || calls_tail_avx_target
        {
            needed.push(index);
        }
    }
    needed
}

pub(crate) fn vzeroupper_followup_promotion_indices(
    summaries: &[VZeroUpperFunctionSummary],
    promoted: &[bool],
    entry_avx_proven: &[bool],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
) -> Vec<usize> {
    let Some(graph) = analyze_vzeroupper_graph(summaries, entry_avx_proven, contracts) else {
        return Vec::new();
    };
    let function_count = summaries.len();
    let mut guaranteed_clean_entry: Vec<bool> = (0..function_count)
        .map(|func_index| {
            let summary = &summaries[func_index];
            if !graph.may_dirty_ymm[func_index]
                && (graph.emit_before_return[func_index]
                    || (promoted[func_index] && summary.has_vzeroupper_barrier_inst))
            {
                return true;
            }
            if entry_avx_proven[func_index] {
                return false;
            }
            summary.saves_xmm_for_call
                || (promoted[func_index]
                    && (summary.touches_non_gpr || summary.has_vzeroupper_barrier_inst))
        })
        .collect();
    if !graph.direct_callee_targets.is_empty() {
        let mut caller_counts = vec![0usize; function_count];
        for &callee_index in &graph.direct_callee_targets {
            caller_counts[callee_index] += 1;
        }
        let mut caller_offsets = Vec::with_capacity(function_count + 1);
        let mut running = 0usize;
        for &count in &caller_counts {
            caller_offsets.push(running);
            running += count;
        }
        caller_offsets.push(running);
        let mut caller_edges = vec![0usize; running];
        let mut write_cursors = caller_offsets[..function_count].to_vec();
        for caller_index in 0..function_count {
            let start = graph.direct_callee_offsets[caller_index];
            let end = graph.direct_callee_offsets[caller_index + 1];
            for &callee_index in &graph.direct_callee_targets[start..end] {
                let slot = write_cursors[callee_index];
                caller_edges[slot] = caller_index;
                write_cursors[callee_index] = slot + 1;
            }
        }
        let mut worklist: Vec<usize> = (0..function_count)
            .filter(|&index| guaranteed_clean_entry[index])
            .collect();
        while let Some(callee_index) = worklist.pop() {
            let start = caller_offsets[callee_index];
            let end = caller_offsets[callee_index + 1];
            for &caller_index in &caller_edges[start..end] {
                if !entry_avx_proven[caller_index] && !guaranteed_clean_entry[caller_index] {
                    guaranteed_clean_entry[caller_index] = true;
                    worklist.push(caller_index);
                }
            }
        }
    }
    (0..function_count)
        .filter(|&func_index| {
            if promoted[func_index] || summaries[func_index].scalar_effects_are_stable() {
                return false;
            }
            if entry_avx_proven[func_index] {
                !graph.may_dirty_ymm[func_index]
                    && !graph.emit_before_return[func_index]
                    && summaries[func_index].has_vzeroupper_barrier_inst
            } else {
                graph.may_dirty_ymm[func_index] && !guaranteed_clean_entry[func_index]
            }
        })
        .collect()
}

impl VZeroUpperPlan {
    pub(crate) fn solve(
        summaries: &[VZeroUpperFunctionSummary],
        entry_avx_proven: &[bool],
        contracts: Option<&selected_instructions::SelectedProgramContracts>,
        ordered_machines: Vec<semantic_vocabulary::MachineId>,
    ) -> Option<Self> {
        let VZeroUpperGraphFacts {
            direct_callee_offsets,
            direct_callee_targets,
            may_dirty_ymm,
            emit_before_return,
        } = analyze_vzeroupper_graph(summaries, entry_avx_proven, contracts)?;
        let function_count = summaries.len();

        let mut callee_requires_clean_entry: Vec<bool> = (0..function_count)
            .map(|func_index| {
                let summary = &summaries[func_index];
                if !may_dirty_ymm[func_index]
                    && (emit_before_return[func_index] || summary.has_vzeroupper_barrier_inst)
                {
                    return true;
                }
                if entry_avx_proven[func_index] {
                    return false;
                }
                summary.touches_non_gpr
                    || summary.saves_xmm_for_call
                    || summary.has_vzeroupper_barrier_inst
            })
            .collect();
        if !direct_callee_targets.is_empty() {
            let mut changed = true;
            while changed {
                changed = false;
                for caller_idx in 0..function_count {
                    if entry_avx_proven[caller_idx] || callee_requires_clean_entry[caller_idx] {
                        continue;
                    }
                    let start = direct_callee_offsets[caller_idx];
                    let end = direct_callee_offsets[caller_idx + 1];
                    if direct_callee_targets[start..end]
                        .iter()
                        .any(|&callee_idx| callee_requires_clean_entry[callee_idx])
                    {
                        callee_requires_clean_entry[caller_idx] = true;
                        changed = true;
                    }
                }
            }
        }

        let mut may_enter_dirty = vec![false; function_count];
        if !direct_callee_targets.is_empty() {
            let mut changed = true;
            while changed {
                changed = false;
                for caller_idx in 0..function_count {
                    if !may_dirty_ymm[caller_idx] && !may_enter_dirty[caller_idx] {
                        continue;
                    }
                    let start = direct_callee_offsets[caller_idx];
                    let end = direct_callee_offsets[caller_idx + 1];
                    for &callee_idx in &direct_callee_targets[start..end] {
                        if entry_avx_proven[callee_idx]
                            && !callee_requires_clean_entry[callee_idx]
                            && !may_enter_dirty[callee_idx]
                        {
                            may_enter_dirty[callee_idx] = true;
                            changed = true;
                        }
                    }
                }
            }
        }

        Some(Self {
            ordered_machines,
            may_dirty_ymm,
            may_enter_dirty,
            emit_before_return,
            callee_requires_clean_entry,
        })
    }

    pub(crate) fn apply_to_function(
        &self,
        func_index: usize,
        function: &mut SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
        keys: &SelectedConstraintKeys,
    ) -> bool {
        if !self.may_dirty_ymm[func_index] && !self.may_enter_dirty[func_index] {
            return false;
        }
        let Some(vzeroupper_key) = keys.vzeroupper else {
            return false;
        };
        let Some(vzeroupper_row) = environment.constraint(vzeroupper_key) else {
            return false;
        };
        let Some(vec256_class) = keys
            .packed_copy_256_reg
            .and_then(|key| environment.constraint(key))
            .and_then(|row| row.operands.first())
            .map(|operand| operand.class)
        else {
            return false;
        };
        let entry_state = if self.may_enter_dirty[func_index] {
            UpperYmmState::Dirty
        } else {
            UpperYmmState::Clean
        };
        let direct_callee_dirty = |machine: semantic_vocabulary::MachineId| -> bool {
            self.ordered_machines
                .binary_search(&machine)
                .ok()
                .is_some_and(|callee_idx| {
                    self.may_dirty_ymm[callee_idx] && !self.emit_before_return[callee_idx]
                })
        };
        let call_needs_vzeroupper = |kind: &SelectedInstructionKind| -> bool {
            if needs_vzeroupper_before_inst(kind) {
                return true;
            }
            if let Some(machine) = direct_call_target(kind)
                && let Ok(callee_idx) = self.ordered_machines.binary_search(&machine)
            {
                return self.callee_requires_clean_entry[callee_idx];
            }
            false
        };
        let target = VZeroUpperTarget {
            vec256_class,
            vzeroupper_key,
            vzeroupper_row,
            jump_key: keys.jump,
        };
        let inserted = insert_late_vzeroupper(
            function,
            entry_state,
            target,
            self.emit_before_return[func_index],
            &direct_callee_dirty,
            &call_needs_vzeroupper,
        );
        if inserted {
            renumber_function(function);
        }
        debug_assert_eq!(
            verify_path_sensitive_vzeroupper(
                function,
                entry_state,
                vec256_class,
                self.emit_before_return[func_index],
                &direct_callee_dirty,
                &call_needs_vzeroupper,
            ),
            Ok(()),
            "path-sensitive VZeroUpper invariant violated in function {:?}",
            function.machine
        );
        inserted
    }
}

#[cfg(test)]
pub(super) fn insert_module_late_vzeroupper(
    functions: &mut [SelectedFunction],
    facts: &[PromotionFacts],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    if environment.physical().model().architecture != target::Architecture::X86_64 {
        return;
    }
    let Some(vzeroupper_key) = keys.vzeroupper else {
        return;
    };
    let Some(vzeroupper_row) = environment.constraint(vzeroupper_key) else {
        return;
    };
    let Some(vec256_class) = keys
        .packed_copy_256_reg
        .and_then(|key| environment.constraint(key))
        .and_then(|row| row.operands.first())
        .map(|operand| operand.class)
    else {
        return;
    };

    let function_count_local = functions.len();
    if function_count_local == 0 {
        return;
    }

    // 1. Check first whether any function directly dirties upper YMM halves
    //    (via a VECTOR256 vreg or bulk vector byte op) before building any
    //    call graph or machine lookup index.
    let directly_dirty = |function: &SelectedFunction| {
        function
            .virtual_registers
            .iter()
            .any(|register| register.class == vec256_class)
            || function
                .instructions()
                .any(|instruction| wide_vector_operation(instruction.kind))
    };
    use worker_budget::prelude::*;
    let mut may_dirty_ymm: Vec<bool> = functions.par_iter().map(directly_dirty).collect();
    if !may_dirty_ymm.contains(&true) {
        return;
    }

    // Zero-alloc lookup when `functions` is already sorted by `MachineId`.
    let sorted_machines = (!functions.is_sorted_by_key(|func| func.machine)).then(|| {
        let mut index: Vec<(semantic_vocabulary::MachineId, usize)> = functions
            .iter()
            .enumerate()
            .map(|(func_index, func)| (func.machine, func_index))
            .collect();
        index.sort_unstable_by_key(|&(machine, _)| machine);
        index
    });
    let machine_ids: Vec<semantic_vocabulary::MachineId> =
        functions.iter().map(|func| func.machine).collect();
    let lookup_machine = |machine: semantic_vocabulary::MachineId| -> Option<usize> {
        if let Some(index) = sorted_machines.as_deref() {
            index
                .binary_search_by_key(&machine, |&(id, _)| id)
                .ok()
                .map(|position| index[position].1)
        } else {
            machine_ids.binary_search(&machine).ok()
        }
    };

    // Flat CSR call graphs (4 Vecs instead of 2*n heap Vecs), extracted in parallel.
    let extract_edges = |func: &SelectedFunction| {
        let mut direct = Vec::new();
        let mut tail = Vec::new();
        let mut indirect = false;
        for block in &func.blocks {
            for inst in &block.instructions {
                if let Some(machine_id) = direct_call_target(&inst.kind)
                    && let Some(callee_idx) = lookup_machine(machine_id)
                {
                    direct.push(callee_idx);
                } else if is_indirect_callable_call(&inst.kind) {
                    indirect = true;
                }
            }
            let term = terminator_instruction(&block.terminator);
            if let Some(machine_id) = direct_call_target(&term.kind)
                && let Some(callee_idx) = lookup_machine(machine_id)
            {
                direct.push(callee_idx);
                if matches!(term.kind, SelectedInstructionKind::TailCall { .. }) {
                    tail.push(callee_idx);
                }
            } else if is_indirect_callable_call(&term.kind) {
                indirect = true;
            }
        }
        (direct, tail, indirect)
    };
    let per_func_edges: Vec<(Vec<usize>, Vec<usize>, bool)> =
        functions.par_iter().map(extract_edges).collect();
    let total_direct: usize = per_func_edges
        .iter()
        .map(|(direct_edges, _, _)| direct_edges.len())
        .sum();
    let total_tail: usize = per_func_edges
        .iter()
        .map(|(_, tail_edges, _)| tail_edges.len())
        .sum();
    let mut direct_callee_offsets = Vec::with_capacity(function_count_local + 1);
    let mut direct_callee_targets: Vec<usize> = Vec::with_capacity(total_direct);
    let mut tail_callee_offsets = Vec::with_capacity(function_count_local + 1);
    let mut tail_callee_targets: Vec<usize> = Vec::with_capacity(total_tail);
    for (func_index, (direct, tail, indirect)) in per_func_edges.into_iter().enumerate() {
        direct_callee_offsets.push(direct_callee_targets.len());
        tail_callee_offsets.push(tail_callee_targets.len());
        direct_callee_targets.extend(direct);
        tail_callee_targets.extend(tail);
        if indirect {
            may_dirty_ymm[func_index] = true;
        }
    }
    direct_callee_offsets.push(direct_callee_targets.len());
    tail_callee_offsets.push(tail_callee_targets.len());

    if !direct_callee_targets.is_empty() {
        propagate_dirty_ymm_backward_bfs(
            function_count_local,
            &direct_callee_offsets,
            &direct_callee_targets,
            &mut may_dirty_ymm,
        );
    }

    // 2. Compute which functions can return directly to foreign / non-Omega code
    //    (program entry, exported shared-library roots, C callbacks, hardware/asm
    //    entries, and any function tail-called from them). When `contracts` or its
    //    execution roots are absent (standalone unit tests), assume all functions
    //    may return to foreign code.
    debug_assert_eq!(functions.len(), facts.len());
    let mut returns_to_foreign = vec![false; function_count_local];
    if let Some(contracts) = contracts
        && let Some(execution) = contracts.execution()
    {
        let mut has_internal_caller = vec![false; function_count_local];
        for &callee_idx in &direct_callee_targets {
            has_internal_caller[callee_idx] = true;
        }
        let roots = &execution.callable_invocations().roots;
        for (func_index, func) in functions.iter().enumerate() {
            let is_root = roots.binary_search(&func.machine).is_ok()
                || func.machine == execution.roots().entry
                || !has_internal_caller[func_index];
            let is_asm_entry = contracts.function_abi(func.machine).is_some_and(|abi| {
                abi.assembly_verbatim
                    || abi.assembly_hardware_entry.is_some()
                    || abi.assembly_return.is_some()
            });
            let win64_entry = facts[func_index].external_win64;
            if is_root || is_asm_entry || win64_entry {
                returns_to_foreign[func_index] = true;
            }
        }
        if !tail_callee_targets.is_empty() {
            propagate_foreign_returns_forward_bfs(
                function_count_local,
                &tail_callee_offsets,
                &tail_callee_targets,
                &mut returns_to_foreign,
            );
        }
    } else {
        returns_to_foreign.fill(true);
    }

    // 3. Emit VZeroUpper path-sensitively only on AVX-dirty paths at actual
    //    foreign ABI boundaries, at internal calls to callees that may execute
    //    legacy non-VEX SSE (or transitively enter foreign/legacy code without
    //    an AVX-proven entry), and on dirty predecessor edges entering mixed
    //    merge blocks so non-AVX paths never execute VZeroUpper.
    //
    //    Functions whose entry is AVX-proven emit VEX `vmovups` for Win64
    //    `xmm6..xmm15` prologues/epilogues and have all blocks promoted to
    //    VEX-128 by `x86_vex_promote`, so internal calls between AVX-proven
    //    functions require zero `vzeroupper`s on call or return.
    let entry_avx_proven = selected_instruction_analyses::compute_x86_entry_avx_proven(
        functions,
        contracts,
        Some(vec256_class),
    );
    let mut all_callers_avx_proven = vec![true; function_count_local];
    for caller_index in 0..function_count_local {
        if !entry_avx_proven[caller_index] {
            let start = direct_callee_offsets[caller_index];
            let end = direct_callee_offsets[caller_index + 1];
            for &callee_idx in &direct_callee_targets[start..end] {
                all_callers_avx_proven[callee_idx] = false;
            }
        }
    }
    let emit_before_return: Vec<bool> = (0..function_count_local)
        .map(|func_index| {
            returns_to_foreign[func_index]
                || !entry_avx_proven[func_index]
                || !all_callers_avx_proven[func_index]
        })
        .collect();

    let gpr_class = environment
        .constraint(keys.copy_i64)
        .and_then(|row| row.operands.first())
        .map(|operand| operand.class);
    // A non-AVX-proven callee requires Clean upper YMM on entry if it touches
    // non-GPR registers (legacy SSE body or Win64 `movups` prologue/epilogue)
    // or if it (transitively) calls foreign/indirect/legacy-SSE code, because a
    // non-AVX-proven function cannot safely emit `vzeroupper` on its own entry.
    // An AVX-proven callee never requires Clean entry from its caller: its own
    // prologue/body/epilogue is 100% VEX, and if it may enter Dirty it will
    // clean before any foreign/indirect/legacy-SSE call it makes.
    let mut callee_requires_clean_entry: Vec<bool> = (0..function_count_local)
        .map(|func_index| {
            // A pure-GPR function never dirties upper YMM itself or via any
            // callee it calls. If entering it Dirty would force it to emit
            // `vzeroupper` (before a return or foreign/indirect call), require
            // Clean entry instead so Clean callers pay zero `vzeroupper`s and
            // pure-GPR helpers stay completely free of `vzeroupper`.
            if !may_dirty_ymm[func_index]
                && (emit_before_return[func_index]
                    || functions[func_index]
                        .instructions()
                        .any(|inst| needs_vzeroupper_before_inst(&inst.kind)))
            {
                return true;
            }
            if entry_avx_proven[func_index] {
                return false;
            }
            let touches_non_gpr = functions[func_index]
                .virtual_registers
                .iter()
                .any(|vr| gpr_class.is_none_or(|gpr| vr.class != gpr));
            // A Win64 caller of a private machine saves XMM6..15 even
            // when its own body has no vector values. Without an AVX entry
            // proof those prologue stores are legacy SSE instructions.
            let saves_xmm_for_call = facts[func_index].external_win64
                && functions[func_index].calls.iter().any(|site| {
                    site.call.call_plan.policy == calling_conventions::CallingPolicy::SystemVAMD64
                });
            if touches_non_gpr || saves_xmm_for_call {
                return true;
            }
            functions[func_index]
                .instructions()
                .any(|inst| needs_vzeroupper_before_inst(&inst.kind))
        })
        .collect();
    if !direct_callee_targets.is_empty() {
        let mut changed = true;
        while changed {
            changed = false;
            for caller_index in 0..function_count_local {
                if entry_avx_proven[caller_index] || callee_requires_clean_entry[caller_index] {
                    continue;
                }
                let start = direct_callee_offsets[caller_index];
                let end = direct_callee_offsets[caller_index + 1];
                if direct_callee_targets[start..end]
                    .iter()
                    .any(|&callee_idx| callee_requires_clean_entry[callee_idx])
                {
                    callee_requires_clean_entry[caller_index] = true;
                    changed = true;
                }
            }
        }
    }

    // Track AVX-proven callees that may be entered with Dirty upper YMM because
    // a Dirty caller skipped VZeroUpper before calling them. Such callees run
    // with `UpperYmmState::Dirty` at entry so any foreign/indirect/legacy-SSE
    // call inside them is cleaned before crossing the boundary.
    let mut may_enter_dirty = vec![false; function_count_local];
    if !direct_callee_targets.is_empty() {
        let mut changed = true;
        while changed {
            changed = false;
            for caller_index in 0..function_count_local {
                if !may_dirty_ymm[caller_index] && !may_enter_dirty[caller_index] {
                    continue;
                }
                let start = direct_callee_offsets[caller_index];
                let end = direct_callee_offsets[caller_index + 1];
                for &callee_idx in &direct_callee_targets[start..end] {
                    if entry_avx_proven[callee_idx]
                        && !callee_requires_clean_entry[callee_idx]
                        && !may_enter_dirty[callee_idx]
                    {
                        may_enter_dirty[callee_idx] = true;
                        changed = true;
                    }
                }
            }
        }
    }

    let direct_callee_dirty = |machine: semantic_vocabulary::MachineId| -> bool {
        lookup_machine(machine)
            .is_some_and(|callee_idx| may_dirty_ymm[callee_idx] && !emit_before_return[callee_idx])
    };
    let call_needs_vzeroupper = |kind: &SelectedInstructionKind| -> bool {
        if needs_vzeroupper_before_inst(kind) {
            return true;
        }
        if let Some(machine) = direct_call_target(kind)
            && let Some(callee_idx) = lookup_machine(machine)
        {
            return callee_requires_clean_entry[callee_idx];
        }
        false
    };
    // All interprocedural facts are frozen. Each worker mutates only
    // its own function, including any edge splits and renumbering.
    let emit = |(index, function): (usize, &mut SelectedFunction)| {
        if !may_dirty_ymm[index] && !may_enter_dirty[index] {
            return;
        }
        let entry_state = if may_enter_dirty[index] {
            UpperYmmState::Dirty
        } else {
            UpperYmmState::Clean
        };
        let target = VZeroUpperTarget {
            vec256_class,
            vzeroupper_key,
            vzeroupper_row,
            jump_key: keys.jump,
        };
        if insert_late_vzeroupper(
            function,
            entry_state,
            target,
            emit_before_return[index],
            &direct_callee_dirty,
            &call_needs_vzeroupper,
        ) {
            renumber_function(function);
        }
        debug_assert_eq!(
            verify_path_sensitive_vzeroupper(
                function,
                entry_state,
                vec256_class,
                emit_before_return[index],
                &direct_callee_dirty,
                &call_needs_vzeroupper,
            ),
            Ok(()),
            "path-sensitive VZeroUpper invariant violated in function {:?}",
            function.machine
        );
    };
    functions.par_iter_mut().enumerate().for_each(emit);
}

#[derive(Clone, Copy)]
pub(super) struct VZeroUpperTarget<'a> {
    pub(super) vec256_class: RegisterClassId,
    pub(super) vzeroupper_key: RegisterConstraintKey,
    pub(super) vzeroupper_row: &'a RegisterInstructionConstraint,
    pub(super) jump_key: RegisterConstraintKey,
}

pub(super) fn insert_late_vzeroupper(
    function: &mut SelectedFunction,
    entry_state: UpperYmmState,
    target: VZeroUpperTarget<'_>,
    emit_before_return: bool,
    direct_callee_dirty: &impl Fn(semantic_vocabulary::MachineId) -> bool,
    call_needs_vzeroupper: &impl Fn(&SelectedInstructionKind) -> bool,
) -> bool {
    let VZeroUpperTarget {
        vec256_class,
        vzeroupper_key,
        vzeroupper_row,
        jump_key,
    } = target;
    let vec256_vregs = build_vec256_vreg_table(function, vec256_class);
    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instructions
                .iter()
                .map(|inst| inst.id.0)
                .chain(std::iter::once(
                    terminator_instruction(&block.terminator).id.0,
                ))
        })
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut next_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let make_vzeroupper = |id: &mut u32| {
        let inst = SelectedInstruction {
            id: SelectedInstructionId(*id),
            kind: SelectedInstructionKind::VZeroUpper,
            constraint: vzeroupper_key,
            operands: Default::default(),
            implicit_uses: (vzeroupper_row.implicit_uses.as_slice()).into(),
            implicit_defs: (vzeroupper_row.implicit_defs.as_slice()).into(),
            clobbers: (vzeroupper_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        *id = id.saturating_add(1);
        inst
    };
    let make_jump = |id: &mut u32| {
        let inst = SelectedInstruction {
            id: SelectedInstructionId(*id),
            kind: SelectedInstructionKind::Jump,
            constraint: jump_key,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        *id = id.saturating_add(1);
        inst
    };

    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut inserted = false;

    // Phase 1: Resolve mixed merges that can reach a foreign call or Return
    // without first re-dirtying or cleaning upper YMM, by emitting VZeroUpper
    // on every Dirty predecessor edge entering such a Mixed merge block so
    // Clean paths never execute VZeroUpper and hot AVX loops never clean on
    // their backedges.
    let max_rounds = function.blocks.len().saturating_add(1);
    for _ in 0..max_rounds {
        let (in_state, out_state) =
            compute_upper_ymm_states(function, entry_state, &vec256_vregs, direct_callee_dirty);
        let block_index_by_id = build_block_index_map(function);
        let block_count = function.blocks.len();
        let mut transparent = vec![false; block_count];
        let mut needs_clean_entry = vec![false; block_count];
        for (block_index, block) in function.blocks.iter().enumerate() {
            let mut opaque = false;
            for inst in &block.instructions {
                if inst.kind == SelectedInstructionKind::VZeroUpper
                    || instruction_dirties_upper_ymm(inst, &vec256_vregs, direct_callee_dirty)
                {
                    opaque = true;
                    break;
                }
                if call_needs_vzeroupper(&inst.kind) {
                    needs_clean_entry[block_index] = true;
                    opaque = true;
                    break;
                }
            }
            if !opaque {
                if emit_before_return
                    && matches!(block.terminator, SelectedTerminator::Return { .. })
                {
                    needs_clean_entry[block_index] = true;
                } else {
                    transparent[block_index] = true;
                }
            }
        }
        let mut backward_changed = true;
        while backward_changed {
            backward_changed = false;
            for (block_index, block) in function.blocks.iter().enumerate() {
                if !transparent[block_index] || needs_clean_entry[block_index] {
                    continue;
                }
                let reaches_boundary = terminator_successor_blocks(&block.terminator)
                    .into_iter()
                    .flatten()
                    .any(|succ_id| {
                        block_index_by_id
                            .get(succ_id.0 as usize)
                            .copied()
                            .flatten()
                            .is_some_and(|succ_index| needs_clean_entry[succ_index])
                    });
                if reaches_boundary {
                    needs_clean_entry[block_index] = true;
                    backward_changed = true;
                }
            }
        }
        let mut dirty_edges_to_mixed: Vec<(usize, SelectedBlockId)> = Vec::new();
        for (pred_index, pred_block) in function.blocks.iter().enumerate() {
            if out_state[pred_index] != Some(UpperYmmState::Dirty) {
                continue;
            }
            for succ_id in terminator_successor_blocks(&pred_block.terminator)
                .into_iter()
                .flatten()
            {
                let Some(succ_index) = block_index_by_id.get(succ_id.0 as usize).copied().flatten()
                else {
                    continue;
                };
                if in_state[succ_index] == Some(UpperYmmState::Mixed)
                    && needs_clean_entry[succ_index]
                {
                    dirty_edges_to_mixed.push((pred_index, succ_id));
                }
            }
        }
        if dirty_edges_to_mixed.is_empty() {
            break;
        }
        let mut new_blocks: Vec<SelectedBlock> = Vec::new();
        for (pred_index, succ_id) in dirty_edges_to_mixed {
            let succ_is_source = block_index_by_id
                .get(succ_id.0 as usize)
                .copied()
                .flatten()
                .is_some_and(|succ_index| {
                    matches!(
                        function.blocks[succ_index].origin,
                        SelectedBlockOrigin::Source(_)
                    )
                });
            let pred_block = &mut function.blocks[pred_index];
            let mut needs_pred_exit_clean =
                matches!(pred_block.terminator, SelectedTerminator::Jump { .. });
            if !needs_pred_exit_clean {
                for successor in terminator_successors_mut(&mut pred_block.terminator) {
                    if successor.block != succ_id {
                        continue;
                    }
                    let can_split_edge_transfer = succ_is_source
                        && successor.role == SelectedSuccessorRole::Semantic
                        && successor.psi_edge.is_some()
                        && successor.bindings.is_empty()
                        && successor.structural_bindings.is_empty()
                        && successor.structural_case.is_none()
                        && successor.work.is_empty();
                    if !can_split_edge_transfer {
                        needs_pred_exit_clean = true;
                        break;
                    }
                    let psi_edge = successor.psi_edge.expect("checked above");
                    let tramp_id = SelectedBlockId(next_block_id);
                    next_block_id = next_block_id.saturating_add(1);
                    let mut continuation = successor.clone();
                    continuation.role = SelectedSuccessorRole::EdgeTransferContinuation;
                    successor.block = tramp_id;
                    new_blocks.push(SelectedBlock {
                        id: tramp_id,
                        origin: SelectedBlockOrigin::EdgeTransfer {
                            edge: psi_edge,
                            target: successor.source_target,
                        },
                        instructions: vec![make_vzeroupper(&mut next_inst_id)],
                        terminator: SelectedTerminator::Jump {
                            instruction: make_jump(&mut next_inst_id),
                            successor: continuation,
                        },
                    });
                    inserted = true;
                }
            }
            if needs_pred_exit_clean
                && pred_block.instructions.last().map(|prev| prev.kind)
                    != Some(SelectedInstructionKind::VZeroUpper)
            {
                let old_len = pred_block.instructions.len();
                pred_block
                    .instructions
                    .push(make_vzeroupper(&mut next_inst_id));
                if has_settlements && settled_blocks.contains(pred_block.id.0) {
                    let mut pos_map: Vec<u32> = (0..old_len).map(|index| index as u32).collect();
                    pos_map.push((old_len + 1) as u32);
                    settlement_remaps.push((pred_block.id, pos_map));
                }
                inserted = true;
            }
        }
        if !new_blocks.is_empty() {
            function.blocks.extend(new_blocks);
        }
    }

    // Phase 2: Emit VZeroUpper before foreign/indirect/hosted calls and
    // foreign-returning Returns strictly when upper YMM is Dirty at that site.
    let (in_state, _) =
        compute_upper_ymm_states(function, entry_state, &vec256_vregs, direct_callee_dirty);
    for (block_index, block) in function.blocks.iter_mut().enumerate() {
        let Some(mut state) = in_state[block_index] else {
            continue;
        };
        let track_settlement = has_settlements && settled_blocks.contains(block.id.0);
        let old_len = block.instructions.len();
        let mut pos_map = if track_settlement {
            vec![0u32; old_len + 1]
        } else {
            Vec::new()
        };
        let mut out = Vec::with_capacity(old_len + 2);
        let mut block_inserted = false;
        for (old_index, inst) in block.instructions.drain(..).enumerate() {
            if inst.kind == SelectedInstructionKind::VZeroUpper {
                state = UpperYmmState::Clean;
            } else if call_needs_vzeroupper(&inst.kind) {
                if state == UpperYmmState::Dirty {
                    if matches!(
                        inst.kind,
                        SelectedInstructionKind::NormalizedForeignCall { .. }
                    ) && let Some(save_index) =
                        out.iter().rposition(|prev: &SelectedInstruction| {
                            matches!(
                                prev.kind,
                                SelectedInstructionKind::SaveFloatingControl {
                                    slot,
                                } if matches!(slot.expand(), LocalStorageSlotId::Boundary { operation } if inst.provenance.operations_slice().contains(&operation))
                            )
                        })
                    {
                        let already_zeroed = save_index > 0
                            && out[save_index - 1].kind == SelectedInstructionKind::VZeroUpper;
                        if !already_zeroed {
                            out.insert(save_index, make_vzeroupper(&mut next_inst_id));
                            if track_settlement {
                                let threshold = save_index as u32;
                                for position in &mut pos_map[..old_index] {
                                    if *position >= threshold {
                                        *position += 1;
                                    }
                                }
                            }
                            inserted = true;
                            block_inserted = true;
                        }
                    } else if out.last().map(|prev: &SelectedInstruction| prev.kind)
                        != Some(SelectedInstructionKind::VZeroUpper)
                    {
                        out.push(make_vzeroupper(&mut next_inst_id));
                        inserted = true;
                        block_inserted = true;
                    }
                    // For foreign/indirect calls entered from a Dirty (AVX-proven)
                    // path, conservatively keep `state = Dirty`; for internal direct
                    // calls that clean before returning, upper YMM is now Clean.
                    if !needs_vzeroupper_before_inst(&inst.kind) {
                        state = UpperYmmState::Clean;
                    }
                }
            } else if instruction_dirties_upper_ymm(&inst, &vec256_vregs, direct_callee_dirty) {
                state = UpperYmmState::Dirty;
            }
            if track_settlement {
                pos_map[old_index] = out.len() as u32;
            }
            out.push(inst);
        }
        if emit_before_return
            && matches!(block.terminator, SelectedTerminator::Return { .. })
            && state == UpperYmmState::Dirty
            && out.last().map(|prev| prev.kind) != Some(SelectedInstructionKind::VZeroUpper)
        {
            out.push(make_vzeroupper(&mut next_inst_id));
            inserted = true;
            block_inserted = true;
        }
        if track_settlement && block_inserted {
            pos_map[old_len] = out.len() as u32;
            settlement_remaps.push((block.id, pos_map));
        }
        block.instructions = out;
    }
    if !settlement_remaps.is_empty() {
        for settlement in &mut function.boundary_settlements {
            if let Some((_, pos_map)) = settlement_remaps
                .iter()
                .find(|(block_id, _)| *block_id == settlement.block)
                && let Some(&new_idx) = pos_map.get(settlement.instruction_index as usize)
            {
                settlement.instruction_index = new_idx;
            }
        }
    }
    inserted
}

#[test]
fn scalar_summary_reuse_preserves_clean_entry_with_and_without_legacy_registers() {
    use semantic_vocabulary::MachineId;
    let scalar = MachineId::new(1).unwrap();
    let wide = MachineId::new(2).unwrap();
    let mut functions = [
        VZeroUpperFunctionSummary {
            machine: scalar,
            directly_dirty: false,
            direct_callees: Vec::new(),
            tail_callees: Vec::new(),
            has_indirect_call: false,
            external_win64: false,
            touches_non_gpr: false,
            saves_xmm_for_call: false,
            has_vzeroupper_barrier_inst: false,
        },
        VZeroUpperFunctionSummary {
            machine: wide,
            directly_dirty: true,
            direct_callees: Vec::new(),
            tail_callees: Vec::new(),
            has_indirect_call: false,
            external_win64: false,
            touches_non_gpr: true,
            saves_xmm_for_call: false,
            has_vzeroupper_barrier_inst: false,
        },
    ];
    let clean_entry = |functions: &mut [VZeroUpperFunctionSummary; 2], touches_non_gpr| {
        functions[0].touches_non_gpr = touches_non_gpr;
        VZeroUpperPlan::solve(functions, &[false, true], None, vec![scalar, wide])
            .unwrap()
            .callee_requires_clean_entry[0]
    };
    let assert_stable = |functions: &mut [VZeroUpperFunctionSummary; 2]| {
        assert!(functions[0].scalar_effects_are_stable());
        assert_eq!(clean_entry(functions, false), clean_entry(functions, true));
    };

    assert_stable(&mut functions);
    functions[0].direct_callees.push(1);
    assert!(!functions[0].scalar_effects_are_stable());
    assert!(!clean_entry(&mut functions, false));
    assert!(clean_entry(&mut functions, true));

    functions[0].has_vzeroupper_barrier_inst = true;
    assert!(!functions[0].scalar_effects_are_stable());
    assert!(clean_entry(&mut functions, false));
    functions[0].has_indirect_call = true;
    assert_stable(&mut functions);

    functions[0].has_indirect_call = false;
    functions[0].has_vzeroupper_barrier_inst = false;
    functions[0].external_win64 = true;
    functions[0].saves_xmm_for_call = true;
    assert_stable(&mut functions);
    functions[0].directly_dirty = true;
    assert!(!functions[0].scalar_effects_are_stable());
}
