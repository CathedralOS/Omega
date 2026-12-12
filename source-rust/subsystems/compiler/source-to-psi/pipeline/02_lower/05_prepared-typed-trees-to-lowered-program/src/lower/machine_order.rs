//! Plan the machines of a module on the invocation's workers while keeping
//! exactly what planning and applying them one at a time, in order, yields.
//!
//! Storage and claim publication plan machine `k` against the module that
//! already holds the plans applied to the machines before it, so the loop
//! looks sequential. But applying a plan changes only the machine it was made
//! for, and most applications leave that machine as it was. A plan made in
//! advance against the starting module is the plan the loop would make as long
//! as no machine it read has changed by the time its turn comes.
//!
//! Both plans are affine ownership walks, and each walk replays the summaries
//! of the callees its machine reaches. Walks over one unchanged module share
//! one `ModuleWalks` round: the module's `ModuleAnalyses` bundle, whose
//! borrowed-storage rows, call fences, type permissions and callee summaries
//! every walk reads. The first application that changes a machine ends that
//! round, and later walks start another.

use semantic_vocabulary::MachineId;
use terminal_check_tables::program::{MachineSources, SourceOrigin};
use terminal_check_tables::{Construct, RefusalReason};
use terminal_psi::{TerminalMachine, TerminalModule};
use terminal_semantics::plain_affine::{self, MachineAffine, Site};
use terminal_semantics::{ModuleAnalyses, ReusableModuleAnalyses};

/// What every affine walk over one unchanged module shares. A round borrows
/// the module, so nothing can edit the module while the round exists. A pass
/// that edits the module drops its round first and builds a new one for the
/// module it leaves.
pub(crate) struct ModuleWalks<'m> {
    module: &'m TerminalModule,
    nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
    /// `None` when the module repeats a machine identity, which the bundle
    /// refuses. Each walk then builds its own closure, which refuses that
    /// module with the same error whenever the walk needs the closure, so
    /// there are no summaries to share.
    analyses: Option<ModuleAnalyses<'m>>,
}

impl<'m> ModuleWalks<'m> {
    #[cfg(test)]
    pub(crate) fn new(
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
    ) -> Self {
        Self::from_reusable(module, nominal_calls, None, &[])
    }

    pub(crate) fn into_reusable(self) -> Option<ReusableModuleAnalyses> {
        self.analyses.map(ModuleAnalyses::into_reusable)
    }

    pub(crate) fn from_reusable(
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
        carried: Option<ReusableModuleAnalyses>,
        mutated_slots: &[usize],
    ) -> Self {
        let analyses = match carried {
            Some(carried) => ModuleAnalyses::from_reusable(module, carried, mutated_slots),
            None => ModuleAnalyses::new(module),
        }
        .map(|analyses| analyses.with_nominal_calls(nominal_calls))
        .ok();
        Self {
            module,
            nominal_calls,
            analyses,
        }
    }

    pub(crate) fn module(&self) -> &'m TerminalModule {
        self.module
    }

    #[cfg(test)]
    pub(crate) fn analyses(&self) -> Option<&ModuleAnalyses<'m>> {
        self.analyses.as_ref()
    }

    /// The affine walks of `machine`. They read the machine's
    /// borrowed-storage closure and callee summaries from the round's bundle.
    pub(crate) fn affine(
        &self,
        machine: MachineId,
    ) -> Result<MachineAffine<'_>, plain_affine::Error> {
        match &self.analyses {
            Some(analyses) => analyses.affine(machine),
            None => MachineAffine::new(self.module, machine)
                .map(|walks| walks.with_nominal_calls(self.nominal_calls)),
        }
    }

    /// The reference-end candidates of every machine. Finding them replays
    /// callees into the round's summaries, which the walks then reuse.
    #[cfg(test)]
    pub(crate) fn reference_end_candidates(
        &self,
    ) -> Result<
        arena::IdTable<MachineId, terminal_semantics::reference_ends::Candidates>,
        terminal_semantics::reference_ends::Error,
    > {
        self.reference_end_candidates_for(None)
    }

    /// The reference-end candidates of every machine, or only those listed in
    /// `only_machines` when `Some`.
    pub(crate) fn reference_end_candidates_for(
        &self,
        only_machines: Option<&[MachineId]>,
    ) -> Result<
        arena::IdTable<MachineId, terminal_semantics::reference_ends::Candidates>,
        terminal_semantics::reference_ends::Error,
    > {
        use terminal_semantics::reference_ends::{
            candidates_for_machines, candidates_for_machines_in,
        };
        match &self.analyses {
            Some(analyses) => candidates_for_machines_in(analyses, only_machines),
            None => candidates_for_machines(self.module, only_machines),
        }
    }

    pub(crate) fn reference_end_affected_machines(
        &self,
        local_only: &[MachineId],
        summary_changed: &[MachineId],
    ) -> Option<Vec<MachineId>> {
        self.analyses
            .as_ref()?
            .reference_end_affected_machines(local_only, summary_changed)
    }
}

/// Plan every machine of `module` and apply each plan to its machine in
/// machine order, with the result of the loop that plans machine `k` only
/// after applying the plans of the machines before it.
///
/// The machines are planned in advance on the invocation's workers against
/// the module as it stands, then applied in order. `reads` names the other
/// machines whose state, as `apply` can change it, a plan read; `None` when
/// that is unknown, which counts as every machine. When one of them has
/// changed before the plan's turn, the machine is planned again against the
/// module as it is then. `apply` may change only the machine it is given. The
/// first error `apply` returns ends the loop, as it would in order.
///
/// `plan` receives the `ModuleWalks` round of the module it plans against,
/// which every plan against that same unchanged module shares.
#[cfg(test)]
pub(crate) fn plan_then_apply<Plan: Send, Error>(
    module: &mut TerminalModule,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    apply: impl FnMut(&mut TerminalMachine, Plan) -> Result<bool, Error>,
) -> Result<(), Error> {
    plan_then_apply_with(
        module,
        &[],
        worker_budget::current_workers() > 1,
        plan,
        reads,
        apply,
    )
}

#[cfg(test)]
pub(crate) fn plan_then_apply_with<Plan: Send, Error>(
    module: &mut TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    parallel: bool,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    apply: impl FnMut(&mut TerminalMachine, Plan) -> Result<bool, Error>,
) -> Result<(), Error> {
    plan_then_apply_with_reusable(
        module,
        nominal_calls,
        parallel,
        None,
        &[],
        plan,
        reads,
        apply,
    )?;
    Ok(())
}

#[cfg(test)]
pub(crate) fn plan_then_apply_with_reusable<Plan: Send, Error>(
    module: &mut TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    parallel: bool,
    carried: Option<ReusableModuleAnalyses>,
    dirty: &[usize],
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(&mut TerminalMachine, Plan) -> Result<bool, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    plan_then_apply_with_reusable_and_types(
        MachineOrderPass {
            module,
            nominal_calls,
            parallel,
            carried,
            dirty,
        },
        plan,
        reads,
        |machine, _, planned| apply(machine, planned),
    )
}

/// Effect of applying one machine's plan on the module and on downstream callers.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ApplyOutcome {
    /// The machine was not modified.
    Unchanged,
    /// The machine was modified in a way that `ModuleAnalyses` never reads
    /// (e.g. `StoreStructuralField::disposition`), so the edited machine must
    /// be committed while leaving cached analyses warm and avoiding caller
    /// re-plans.
    AnalysisInvariant,
    /// The machine was modified locally in a way that cannot affect any caller's
    /// descriptor summary or call fence (e.g. non-invoking `DiscardRoot` /
    /// `RetireHome` cleanup actions), invalidating only its own cached analysis.
    LocalOnly,
    /// The machine was modified in a way that may affect callers (e.g. adding or
    /// removing an `InvokeOwned` cleanup call), so downstream readers must re-plan.
    AffectsCallers,
}

/// Shared module, call metadata, and carried analysis state for a machine-order pass.
pub(crate) struct MachineOrderPass<'a> {
    pub(crate) module: &'a mut TerminalModule,
    pub(crate) nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub(crate) parallel: bool,
    pub(crate) carried: Option<ReusableModuleAnalyses>,
    pub(crate) dirty: &'a [usize],
}

/// Speculatively plan every machine in one parallel pass against the starting
/// module, then apply in topological order and re-plan only machines whose
/// read set actually mutated with `ApplyOutcome::AffectsCallers`.
pub(crate) fn plan_then_apply_speculative_outcomes<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(&mut TerminalMachine, Plan) -> Result<ApplyOutcome, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    let MachineOrderPass {
        module,
        nominal_calls,
        parallel,
        mut carried,
        dirty,
    } = pass;
    let count = module.machines.len();
    let (advance, remaining_dirty): (Vec<Option<Plan>>, &[usize]) =
        if parallel && count >= 2 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            let (planned, next_carried): (Vec<(usize, Plan)>, Option<ReusableModuleAnalyses>) = {
                let module = &*module;
                let walks =
                    ModuleWalks::from_reusable(module, nominal_calls, carried.take(), dirty);
                let mut jobs: Vec<usize> = (0..count).collect();
                jobs.sort_unstable_by(|&a, &b| {
                    (module.machines[b].blocks.len(), a).cmp(&(module.machines[a].blocks.len(), b))
                });
                let planned: Vec<(usize, Plan)> = jobs
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|index| (index, plan(&walks, &module.machines[index])))
                    .collect();
                (planned, walks.into_reusable())
            };
            carried = next_carried;
            let mut advance: Vec<Option<Plan>> = (0..count).map(|_| None).collect();
            for (index, item) in planned {
                advance[index] = Some(item);
            }
            (advance, &[])
        } else {
            ((0..count).map(|_| None).collect(), dirty)
        };
    plan_then_apply_from_advance_outcomes(
        MachineOrderPass {
            module,
            nominal_calls,
            parallel,
            carried,
            dirty: remaining_dirty,
        },
        advance,
        plan,
        reads,
        |machine, _, planned| apply(machine, planned),
    )
}

/// Speculatively plan every machine in one parallel pass against the starting
/// module, then apply in topological order and re-plan only machines whose
/// read set actually mutated. Best for passes where mutations are rare (e.g.
/// claim publication), avoiding dozens of wave barriers.
pub(crate) fn plan_then_apply_speculative<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(&mut TerminalMachine, Plan) -> Result<bool, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    plan_then_apply_speculative_outcomes(pass, plan, reads, |machine, planned| {
        Ok(if apply(machine, planned)? {
            ApplyOutcome::AffectsCallers
        } else {
            ApplyOutcome::Unchanged
        })
    })
}

#[cfg(test)]
pub(crate) fn plan_then_apply_with_reusable_and_types<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    apply: impl FnMut(
        &mut TerminalMachine,
        &[terminal_psi::StructuralTypeDeclaration],
        Plan,
    ) -> Result<bool, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    plan_then_apply_filtered_with_reusable_and_types(pass, |_| true, plan, reads, apply)
}

#[cfg(test)]
pub(crate) fn plan_then_apply_filtered_with_reusable_and_types<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    active: impl Fn(&TerminalMachine) -> bool,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    apply: impl FnMut(
        &mut TerminalMachine,
        &[terminal_psi::StructuralTypeDeclaration],
        Plan,
    ) -> Result<bool, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    let count = pass.module.machines.len();
    if pass.parallel && count >= 2 && worker_budget::current_workers() > 1 {
        return plan_then_apply_static_waves(pass, active, plan, reads, apply);
    }
    let advance: Vec<Option<Plan>> = (0..count).map(|_| None).collect();
    plan_then_apply_from_advance(pass, advance, plan, reads, apply)
}

/// Plan and apply machines in static callee-first topological waves so each
/// acyclic machine is planned once (after its direct callees are already
/// applied) rather than pre-planned and re-planned. Any machine whose actual
/// read set mentions an unapplied machine (e.g. indirect/cleanup callees or
/// call cycles) or returns `None` is deferred and finished after the static
/// waves with exact staleness checks.
#[cfg(test)]
fn plan_then_apply_static_waves<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    active: impl Fn(&TerminalMachine) -> bool,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(
        &mut TerminalMachine,
        &[terminal_psi::StructuralTypeDeclaration],
        Plan,
    ) -> Result<bool, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    let MachineOrderPass {
        module,
        nominal_calls,
        mut carried,
        dirty: initial_dirty,
        ..
    } = pass;
    let count = module.machines.len();
    let is_active: Vec<bool> = module.machines.iter().map(active).collect();
    if !is_active.iter().any(|&flag| flag) {
        return Ok((carried, initial_dirty.to_vec()));
    }
    let max_id = module
        .machines
        .iter()
        .map(|machine| machine.id.get() as usize)
        .max()
        .unwrap_or(0);
    let mut slot_by_id = vec![None; max_id + 1];
    for (slot, machine) in module.machines.iter().enumerate() {
        slot_by_id[machine.id.get() as usize] = Some(slot);
    }
    let mut callee_offsets = Vec::with_capacity(count + 1);
    let mut callee_values = Vec::new();
    callee_offsets.push(0);
    for (slot, machine) in module.machines.iter().enumerate() {
        let row_start = callee_values.len();
        for call in machine.module_invocations() {
            if let Some(callee_slot) = slot_by_id
                .get(call.inputs.callee.get() as usize)
                .copied()
                .flatten()
                && callee_slot != slot
            {
                callee_values.push(callee_slot);
            }
        }
        if callee_values.len() - row_start > 1 {
            let row = &mut callee_values[row_start..];
            if !row.windows(2).all(|pair| pair[0] < pair[1]) {
                if !row.is_sorted() {
                    row.sort_unstable();
                }
                let mut write_cursor = row_start + 1;
                for read_cursor in (row_start + 1)..callee_values.len() {
                    let candidate = callee_values[read_cursor];
                    if candidate != callee_values[write_cursor - 1] {
                        callee_values[write_cursor] = candidate;
                        write_cursor += 1;
                    }
                }
                callee_values.truncate(write_cursor);
            }
        }
        callee_offsets.push(callee_values.len());
    }

    // Condense the direct call graph into Tarjan SCCs so mutually-recursive
    // components and every caller above them still execute in parallel waves
    // instead of falling back to the sequential `deferred` loop.
    let mut index_of = vec![u32::MAX; count];
    let mut lowlink = vec![0u32; count];
    let mut on_stack = vec![false; count];
    let mut tarjan_stack = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut scc_of = vec![usize::MAX; count];
    let mut scc_offsets = Vec::with_capacity(count + 1);
    let mut scc_values = Vec::with_capacity(count);
    scc_offsets.push(0);
    let mut next_index = 0u32;
    for start in 0..count {
        if index_of[start] != u32::MAX {
            continue;
        }
        index_of[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));
        while let Some((v, edge_pos)) = call_stack.last_mut() {
            let v = *v;
            let row_callees = &callee_values[callee_offsets[v]..callee_offsets[v + 1]];
            if *edge_pos < row_callees.len() {
                let w = row_callees[*edge_pos];
                *edge_pos += 1;
                if index_of[w] == u32::MAX {
                    index_of[w] = next_index;
                    lowlink[w] = next_index;
                    next_index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(index_of[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v]);
                }
                if lowlink[v] == index_of[v] {
                    let scc_id = scc_offsets.len() - 1;
                    let member_start = scc_values.len();
                    while let Some(member) = tarjan_stack.pop() {
                        on_stack[member] = false;
                        scc_of[member] = scc_id;
                        scc_values.push(member);
                        if member == v {
                            break;
                        }
                    }
                    let members = &mut scc_values[member_start..];
                    if members.len() > 1 && !members.is_sorted() {
                        members.sort_unstable();
                    }
                    scc_offsets.push(scc_values.len());
                }
            }
        }
    }

    let scc_count = scc_offsets.len() - 1;
    let mut caller_counts = vec![0usize; scc_count];
    let mut scc_dep_edges: Vec<(usize, usize)> = Vec::new();
    let mut remaining_callees = vec![0usize; scc_count];
    let mut deps = Vec::new();
    for scc_id in 0..scc_count {
        deps.clear();
        for &slot in &scc_values[scc_offsets[scc_id]..scc_offsets[scc_id + 1]] {
            for &callee_slot in &callee_values[callee_offsets[slot]..callee_offsets[slot + 1]] {
                let dep_scc = scc_of[callee_slot];
                if dep_scc != scc_id {
                    deps.push(dep_scc);
                }
            }
        }
        if deps.len() > 1 {
            if !deps.is_sorted() {
                deps.sort_unstable();
            }
            deps.dedup();
        }
        remaining_callees[scc_id] = deps.len();
        for &dep_scc in &deps {
            caller_counts[dep_scc] += 1;
            scc_dep_edges.push((dep_scc, scc_id));
        }
    }
    let mut scc_caller_offsets = Vec::with_capacity(scc_count + 1);
    let mut total_scc_edges = 0usize;
    scc_caller_offsets.push(0);
    for &caller_count in &caller_counts {
        total_scc_edges += caller_count;
        scc_caller_offsets.push(total_scc_edges);
    }
    let mut scc_caller_values = vec![0usize; total_scc_edges];
    // Reuse `caller_counts` as per-SCC write cursors.
    caller_counts.copy_from_slice(&scc_caller_offsets[..scc_count]);
    for (dep_scc, caller_scc) in scc_dep_edges {
        let cursor = caller_counts[dep_scc];
        scc_caller_values[cursor] = caller_scc;
        caller_counts[dep_scc] = cursor + 1;
    }

    let mut frontier: Vec<usize> = (0..scc_count)
        .filter(|&scc_id| remaining_callees[scc_id] == 0)
        .collect();
    let mut next = Vec::new();
    let mut wave_offsets = Vec::new();
    let mut wave_values = Vec::with_capacity(count);
    wave_offsets.push(0);
    while !frontier.is_empty() {
        next.clear();
        let wave_start = wave_values.len();
        for &scc_id in &frontier {
            for &slot in &scc_values[scc_offsets[scc_id]..scc_offsets[scc_id + 1]] {
                if is_active[slot] {
                    wave_values.push(slot);
                }
            }
            for &caller_scc in
                &scc_caller_values[scc_caller_offsets[scc_id]..scc_caller_offsets[scc_id + 1]]
            {
                remaining_callees[caller_scc] -= 1;
                if remaining_callees[caller_scc] == 0 {
                    next.push(caller_scc);
                }
            }
        }
        if wave_values.len() > wave_start {
            let wave_slice = &mut wave_values[wave_start..];
            if wave_slice.len() > 1 && !wave_slice.is_sorted() {
                wave_slice.sort_unstable();
            }
            wave_offsets.push(wave_values.len());
        }
        std::mem::swap(&mut frontier, &mut next);
    }

    let mut unapplied = arena::IdSet::new();
    for (slot, machine) in module.machines.iter().enumerate() {
        if is_active[slot] {
            unapplied.insert(machine.id);
        }
    }
    let mut mutated = arena::IdSet::new();
    let mut any_mutated = false;
    let mut dirty_slots: Vec<usize> = initial_dirty.to_vec();
    let mut deferred: Vec<(usize, Option<Plan>)> = Vec::new();

    for wave_index in 0..wave_offsets.len().saturating_sub(1) {
        let wave = &wave_values[wave_offsets[wave_index]..wave_offsets[wave_index + 1]];
        let (planned_wave, next_carried): (Vec<(usize, Plan)>, Option<ReusableModuleAnalyses>) = {
            let module = &*module;
            let walks =
                ModuleWalks::from_reusable(module, nominal_calls, carried.take(), &dirty_slots);
            let planned = if wave.len() >= 2 {
                use worker_budget::prelude::*;
                let mut jobs: Vec<(usize, usize)> = wave.iter().copied().enumerate().collect();
                jobs.sort_unstable_by(|&(a_ord, a_idx), &(b_ord, b_idx)| {
                    (module.machines[b_idx].blocks.len(), a_ord)
                        .cmp(&(module.machines[a_idx].blocks.len(), b_ord))
                });
                let mut done: Vec<_> = jobs
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|(ord, index)| (ord, index, plan(&walks, &module.machines[index])))
                    .collect();
                if !done.is_sorted_by_key(|(ord, ..)| *ord) {
                    done.sort_unstable_by_key(|(ord, ..)| *ord);
                }
                done.into_iter()
                    .map(|(_, index, planned)| (index, planned))
                    .collect()
            } else {
                wave.iter()
                    .copied()
                    .map(|index| (index, plan(&walks, &module.machines[index])))
                    .collect()
            };
            (planned, walks.into_reusable())
        };
        carried = next_carried;
        dirty_slots.clear();
        let mut wave_mutated = arena::IdSet::new();
        let mut any_wave_mutated = false;
        for (index, planned) in planned_wave {
            let id = module.machines[index].id;
            let my_scc = scc_of[index];
            let deps = reads(&planned);
            let ready = deps.is_some_and(|deps| {
                deps.iter().all(|dep| {
                    *dep == id
                        || !unapplied.contains(*dep)
                        || (*dep > id
                            && slot_by_id
                                .get(dep.get() as usize)
                                .copied()
                                .flatten()
                                .is_some_and(|dep_slot| scc_of[dep_slot] == my_scc))
                })
            });
            if ready {
                let stale = any_wave_mutated
                    && deps.is_none_or(|deps| deps.iter().any(|dep| wave_mutated.contains(*dep)));
                if stale {
                    deferred.push((index, None));
                } else {
                    if apply(
                        &mut module.machines[index],
                        &module.types.structural_types,
                        planned,
                    )? {
                        mutated.insert(id);
                        wave_mutated.insert(id);
                        any_mutated = true;
                        any_wave_mutated = true;
                        dirty_slots.push(index);
                    }
                    unapplied.remove(id);
                }
            } else {
                deferred.push((index, Some(planned)));
            }
        }
    }

    while !deferred.is_empty() {
        let mut ready_batch = Vec::new();
        let mut still_deferred = Vec::new();
        for (index, planned) in deferred {
            let id = module.machines[index].id;
            let ready = planned.as_ref().and_then(&reads).is_some_and(|deps| {
                deps.iter()
                    .all(|dep| *dep == id || !unapplied.contains(*dep))
            });
            if ready {
                ready_batch.push((index, planned));
            } else {
                still_deferred.push((index, planned));
            }
        }
        if ready_batch.is_empty() {
            ready_batch.push(still_deferred.remove(0));
        }
        deferred = still_deferred;

        let need_plan: Vec<(usize, usize)> = ready_batch
            .iter()
            .enumerate()
            .filter_map(|(pos, &(index, ref planned))| {
                let stale = planned.is_none()
                    || (any_mutated
                        && planned
                            .as_ref()
                            .and_then(&reads)
                            .is_none_or(|deps| deps.iter().any(|dep| mutated.contains(*dep))));
                stale.then_some((pos, index))
            })
            .collect();
        if !need_plan.is_empty() {
            let (refreshed, next_carried): (Vec<(usize, Plan)>, Option<ReusableModuleAnalyses>) = {
                let module = &*module;
                let walks =
                    ModuleWalks::from_reusable(module, nominal_calls, carried.take(), &dirty_slots);
                let refreshed = if need_plan.len() >= 2 {
                    use worker_budget::prelude::*;
                    need_plan
                        .into_par_iter()
                        .with_max_len(1)
                        .map(|(pos, index)| (pos, plan(&walks, &module.machines[index])))
                        .collect()
                } else {
                    need_plan
                        .into_iter()
                        .map(|(pos, index)| (pos, plan(&walks, &module.machines[index])))
                        .collect()
                };
                (refreshed, walks.into_reusable())
            };
            carried = next_carried;
            dirty_slots.clear();
            for (pos, planned) in refreshed {
                ready_batch[pos].1 = Some(planned);
            }
        }
        for (index, planned) in ready_batch {
            let id = module.machines[index].id;
            let planned = planned.expect("ready batch entry was planned");
            if apply(
                &mut module.machines[index],
                &module.types.structural_types,
                planned,
            )? {
                mutated.insert(id);
                any_mutated = true;
                dirty_slots.push(index);
            }
            unapplied.remove(id);
        }
    }

    Ok((carried, dirty_slots))
}

#[cfg(test)]
pub(crate) fn plan_then_apply_from_advance<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    advance: Vec<Option<Plan>>,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(
        &mut TerminalMachine,
        &[terminal_psi::StructuralTypeDeclaration],
        Plan,
    ) -> Result<bool, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    plan_then_apply_from_advance_outcomes(pass, advance, plan, reads, |machine, types, planned| {
        Ok(if apply(machine, types, planned)? {
            ApplyOutcome::AffectsCallers
        } else {
            ApplyOutcome::Unchanged
        })
    })
}

fn plan_then_apply_from_advance_outcomes<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    mut advance: Vec<Option<Plan>>,
    plan: impl Fn(&ModuleWalks<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(
        &mut TerminalMachine,
        &[terminal_psi::StructuralTypeDeclaration],
        Plan,
    ) -> Result<ApplyOutcome, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, Vec<usize>), Error> {
    let MachineOrderPass {
        module,
        nominal_calls,
        mut carried,
        dirty: initial_dirty,
        ..
    } = pass;
    let count = module.machines.len();
    // When every machine has an advance plan with a known read set, apply in
    // callees-first topological waves: a machine waits until all of its callees
    // are finalized, then is re-planned at most once (in parallel with its
    // wave) against one shared `ModuleWalks` that reuses unchanged descriptor
    // rows from the previous wave.
    let can_wave = count >= 2
        && worker_budget::current_workers() > 1
        && advance
            .iter()
            .all(|item| item.as_ref().is_some_and(|plan| reads(plan).is_some()));
    if can_wave {
        let mut unapplied = arena::IdSet::new();
        for machine in &module.machines {
            unapplied.insert(machine.id);
        }
        let mut mutated = arena::IdSet::new();
        let mut any_mutated = false;
        let mut dirty_slots: Vec<usize> = Vec::new();
        let mut remaining: Vec<usize> = (0..count).collect();
        let mut wave: Vec<usize> = Vec::with_capacity(count);
        let mut next: Vec<usize> = Vec::with_capacity(count);
        while !remaining.is_empty() {
            wave.clear();
            next.clear();
            for &index in &remaining {
                let id = module.machines[index].id;
                let ready = advance[index]
                    .as_ref()
                    .and_then(&reads)
                    .is_some_and(|read| {
                        read.iter()
                            .all(|dep| *dep == id || !unapplied.contains(*dep))
                    });
                if ready {
                    wave.push(index);
                } else {
                    next.push(index);
                }
            }
            if wave.is_empty() {
                wave.push(next.remove(0));
            }
            let stale: Vec<usize> = if any_mutated {
                wave.iter()
                    .copied()
                    .filter(|&index| {
                        advance[index]
                            .as_ref()
                            .and_then(&reads)
                            .is_none_or(|read| read.iter().any(|dep| mutated.contains(*dep)))
                    })
                    .collect()
            } else {
                Vec::new()
            };
            if !stale.is_empty() {
                let (refreshed, next_carried): (
                    Vec<(usize, Plan)>,
                    Option<ReusableModuleAnalyses>,
                ) = {
                    let module = &*module;
                    let walks = ModuleWalks::from_reusable(
                        module,
                        nominal_calls,
                        carried.take(),
                        &dirty_slots,
                    );
                    let refreshed = if stale.len() >= 2 {
                        use worker_budget::prelude::*;
                        stale
                            .into_par_iter()
                            .with_max_len(1)
                            .map(|index| (index, plan(&walks, &module.machines[index])))
                            .collect()
                    } else {
                        stale
                            .into_iter()
                            .map(|index| (index, plan(&walks, &module.machines[index])))
                            .collect()
                    };
                    (refreshed, walks.into_reusable())
                };
                carried = next_carried;
                dirty_slots.clear();
                for (index, planned) in refreshed {
                    advance[index] = Some(planned);
                }
            }
            for &index in &wave {
                let id = module.machines[index].id;
                let planned = advance[index].take().expect("wave entry is present");
                match apply(
                    &mut module.machines[index],
                    &module.types.structural_types,
                    planned,
                )? {
                    ApplyOutcome::Unchanged | ApplyOutcome::AnalysisInvariant => {}
                    ApplyOutcome::LocalOnly => {
                        dirty_slots.push(index);
                    }
                    ApplyOutcome::AffectsCallers => {
                        mutated.insert(id);
                        any_mutated = true;
                        dirty_slots.push(index);
                    }
                }
                unapplied.remove(id);
            }
            std::mem::swap(&mut remaining, &mut next);
        }
        return Ok((carried, dirty_slots));
    }
    // The machines an application changed so far, sorted.
    let mut changed: Vec<MachineId> = Vec::new();
    let mut dirty_slots: Vec<usize> = initial_dirty.to_vec();
    let mut local_edits: Vec<(usize, TerminalMachine, bool)> = Vec::new();
    let mut ordinal = 0;
    while ordinal < count {
        // While no re-plan has needed a `ModuleWalks` round in this
        // epoch, `module` stays unborrowed so pre-planned `advance` hits apply
        // directly in place without cloning `TerminalMachine`.
        while ordinal < count {
            let machine = &module.machines[ordinal];
            let unchanged = |id: &MachineId| changed.binary_search(id).is_err();
            let usable = advance[ordinal].as_ref().is_some_and(|item| {
                changed.is_empty()
                    || unchanged(&machine.id)
                        && reads(item).is_some_and(|read| read.iter().all(unchanged))
            });
            if !usable {
                break;
            }
            let next = advance[ordinal]
                .take()
                .expect("usable advance entry is present");
            let id = machine.id;
            let slot = ordinal;
            ordinal += 1;
            match apply(
                &mut module.machines[slot],
                &module.types.structural_types,
                next,
            )? {
                ApplyOutcome::Unchanged | ApplyOutcome::AnalysisInvariant => {}
                ApplyOutcome::LocalOnly => {
                    dirty_slots.push(slot);
                }
                ApplyOutcome::AffectsCallers => {
                    insert_sorted_machine_id(&mut changed, id);
                    dirty_slots.push(slot);
                }
            }
        }
        if ordinal >= count {
            break;
        }
        // Until an application changes a machine in a way callers observe, the
        // module stays as it is here, so the walks planned again share one
        // `ModuleWalks` round reusing unchanged descriptor rows and summaries
        // from `carried`. Local-only and analysis-invariant edits are buffered
        // and committed once the borrow on `module` ends.
        local_edits.clear();
        let (edit, next_carried) = {
            let module = &*module;
            let walks =
                ModuleWalks::from_reusable(module, nominal_calls, carried.take(), &dirty_slots);
            let edit = loop {
                let Some(machine) = module.machines.get(ordinal) else {
                    break None;
                };
                // A plan finds its own machine by identity too, so that
                // identity counts among what it read.
                let unchanged = |id: &MachineId| changed.binary_search(id).is_err();
                let next = match advance[ordinal].take() {
                    Some(advance)
                        if changed.is_empty()
                            || unchanged(&machine.id)
                                && reads(&advance)
                                    .is_some_and(|read| read.iter().all(unchanged)) =>
                    {
                        advance
                    }
                    _ => plan(&walks, machine),
                };
                let mut applied = machine.clone();
                let outcome = apply(&mut applied, &module.types.structural_types, next)?;
                let slot = ordinal;
                ordinal += 1;
                match outcome {
                    ApplyOutcome::Unchanged => {}
                    ApplyOutcome::AnalysisInvariant => local_edits.push((slot, applied, false)),
                    ApplyOutcome::LocalOnly => local_edits.push((slot, applied, true)),
                    ApplyOutcome::AffectsCallers => break Some((slot, applied)),
                }
            };
            (edit, walks.into_reusable())
        };
        carried = next_carried;
        dirty_slots.clear();
        for (slot, edited, dirty) in local_edits.drain(..) {
            module.machines[slot] = edited;
            if dirty {
                dirty_slots.push(slot);
            }
        }
        if let Some((slot, applied)) = edit {
            let id = applied.id;
            module.machines[slot] = applied;
            insert_sorted_machine_id(&mut changed, id);
            dirty_slots.push(slot);
        }
    }
    Ok((carried, dirty_slots))
}

fn insert_sorted_machine_id(changed: &mut Vec<MachineId>, id: MachineId) {
    match changed.last() {
        None => changed.push(id),
        Some(&last) if id > last => changed.push(id),
        Some(&last) if id == last => {}
        Some(_) => {
            if let Err(position) = changed.binary_search(&id) {
                changed.insert(position, id);
            }
        }
    }
}

/// How every caller reports an ownership walk that refused: the construct the
/// error names, why the walk refused and the walk's own message. Storage
/// planning, claim transport and reference ends each add their own context to
/// `detail`, but the reason for each error kind is the same everywhere.
pub(crate) struct WalkRefusal {
    pub(crate) concerns: Construct,
    pub(crate) reason: RefusalReason,
    pub(crate) detail: &'static str,
}

impl WalkRefusal {
    pub(crate) fn new(error: &plain_affine::Error) -> Self {
        use plain_affine::Error;
        let concerns = match error.site() {
            Some(Site::Operation(at)) => Construct::Operation(at),
            Some(Site::Edge(at)) => Construct::Edge(at),
            None => Construct::Machine,
        };
        let (reason, detail) = match error {
            Error::Unavailable(unavailable) => {
                (RefusalReason::Unestablished, unavailable.message())
            }
            Error::LinearReplacement(_) => (
                RefusalReason::Violation,
                Error::linear_replacement_message(),
            ),
            Error::Unconsumed { at_join, .. } => (
                RefusalReason::Violation,
                Error::unconsumed_message(*at_join),
            ),
            Error::MissingActiveCase { .. } => (
                RefusalReason::Unsupported,
                Error::missing_active_case_message(),
            ),
            Error::Unsupported { detail, .. } => (RefusalReason::Unsupported, *detail),
            Error::Violation { detail, .. } => (RefusalReason::Violation, *detail),
            Error::Malformed { detail, .. } => (RefusalReason::ForeignIdentity, *detail),
        };
        Self {
            concerns,
            reason,
            detail,
        }
    }

    /// Where the source wrote the operation or edge the error names.
    pub(crate) fn origin(&self, sources: Option<&MachineSources>) -> Option<SourceOrigin> {
        let sources = sources?;
        match self.concerns {
            Construct::Operation(at) => sources.operations.get(at).copied(),
            Construct::Edge(at) => sources.edges.get(at).copied(),
            _ => None,
        }
    }
}

#[cfg(test)]
mod outcome_tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use terminal_psi::{MachineContract, TerminalMachine, TerminalModule};

    fn empty_machine(raw: u64) -> TerminalMachine {
        let id = MachineId::new(raw).unwrap();
        TerminalMachine {
            call_formations: Vec::new(),
            assembly_target_requirement: Default::default(),
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: semantic_vocabulary::BlockId::new(1).unwrap(),
            blocks: Vec::new(),
            contract: MachineContract::empty(semantic_vocabulary::ContractId::new(raw).unwrap()),
        }
    }

    #[test]
    fn local_only_edits_record_dirty_slots_without_replanning_callers() {
        let caller_id = MachineId::new(1).unwrap();
        let callee_id = MachineId::new(2).unwrap();
        for parallel in [false, true] {
            let mut module = TerminalModule::declarations();
            module.machines.push(empty_machine(1));
            module.machines.push(empty_machine(2));
            let caller_plans = AtomicUsize::new(0);
            let (_, dirty) = plan_then_apply_speculative_outcomes(
                MachineOrderPass {
                    module: &mut module,
                    nominal_calls: &[],
                    parallel,
                    carried: None,
                    dirty: &[],
                },
                |_walks, machine| {
                    if machine.id == caller_id {
                        caller_plans.fetch_add(1, Ordering::Relaxed);
                        vec![caller_id, callee_id]
                    } else {
                        vec![callee_id]
                    }
                },
                |reads| Some(reads.as_slice()),
                |machine, _| -> Result<ApplyOutcome, ()> {
                    if machine.id == callee_id {
                        Ok(ApplyOutcome::LocalOnly)
                    } else {
                        Ok(ApplyOutcome::Unchanged)
                    }
                },
            )
            .expect("planning succeeds");
            assert_eq!(
                caller_plans.load(Ordering::Relaxed),
                1,
                "LocalOnly edit must not force callers to re-plan (parallel={parallel})"
            );
            assert!(
                dirty.contains(&1),
                "LocalOnly edit must invalidate the edited machine slot in carried analyses (parallel={parallel}): {dirty:?}"
            );
        }
    }

    #[test]
    fn analysis_invariant_edits_commit_without_dirtying_analyses_or_replanning_callers() {
        let caller_id = MachineId::new(1).unwrap();
        let callee_id = MachineId::new(2).unwrap();
        let updated_entry = semantic_vocabulary::BlockId::new(9).unwrap();
        for parallel in [false, true] {
            let mut module = TerminalModule::declarations();
            module.machines.push(empty_machine(1));
            module.machines.push(empty_machine(2));
            let caller_plans = AtomicUsize::new(0);
            let (_, dirty) = plan_then_apply_speculative_outcomes(
                MachineOrderPass {
                    module: &mut module,
                    nominal_calls: &[],
                    parallel,
                    carried: None,
                    dirty: &[],
                },
                |_walks, machine| {
                    if machine.id == caller_id {
                        caller_plans.fetch_add(1, Ordering::Relaxed);
                        vec![caller_id, callee_id]
                    } else {
                        vec![callee_id]
                    }
                },
                |reads| Some(reads.as_slice()),
                |machine, _| -> Result<ApplyOutcome, ()> {
                    if machine.id == callee_id {
                        machine.entry = updated_entry;
                        Ok(ApplyOutcome::AnalysisInvariant)
                    } else {
                        Ok(ApplyOutcome::Unchanged)
                    }
                },
            )
            .expect("planning succeeds");
            assert_eq!(
                module.machines[1].entry, updated_entry,
                "AnalysisInvariant edit must commit back to module.machines (parallel={parallel})"
            );
            assert_eq!(
                caller_plans.load(Ordering::Relaxed),
                1,
                "AnalysisInvariant edit must not force callers to re-plan (parallel={parallel})"
            );
            assert!(
                dirty.is_empty(),
                "AnalysisInvariant edit must leave carried analyses warm (parallel={parallel}): {dirty:?}"
            );
        }
    }

    #[test]
    fn insert_sorted_machine_id_handles_monotonic_duplicates_and_out_of_order() {
        let mut changed = Vec::new();
        let m1 = MachineId::new(1).unwrap();
        let m2 = MachineId::new(2).unwrap();
        let m3 = MachineId::new(3).unwrap();
        let m5 = MachineId::new(5).unwrap();

        insert_sorted_machine_id(&mut changed, m2);
        insert_sorted_machine_id(&mut changed, m5);
        insert_sorted_machine_id(&mut changed, m5);
        insert_sorted_machine_id(&mut changed, m1);
        insert_sorted_machine_id(&mut changed, m3);
        insert_sorted_machine_id(&mut changed, m2);

        assert_eq!(changed, vec![m1, m2, m3, m5]);
    }
}
