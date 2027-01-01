// Runs speculative parallel planning over `TerminalModule` machines while
// committing results in deterministic machine/callees-first order and sharing
// one `ModuleWalks` analysis bundle across unchanged rounds.

use semantic_vocabulary::MachineId;
use terminal_check_tables::program::{MachineSources, SourceOrigin};
use terminal_check_tables::{Construct, RefusalReason};
use terminal_psi::{TerminalMachine, TerminalModule};
use terminal_semantics::plain_affine::{self, MachineAffine, Site};
use terminal_semantics::{ModuleAnalyses, ReusableModuleAnalyses};
use worker_budget::prelude::*;

// Run independent machine queries on the invocation's workers. Keep failures
// as ordinary rows so publication always sees the first refusal in input order.
pub(crate) fn map_ordered<Input: Send, Output: Send>(
    parallel: bool,
    jobs: impl IntoIterator<Item = Input>
    + IntoParallelIterator<Item = Input, Iter: IndexedParallelIterator>,
    solve: impl Fn(Input) -> Output + Sync,
) -> Vec<Output> {
    if parallel {
        jobs.into_par_iter().map(solve).collect()
    } else {
        jobs.into_iter().map(solve).collect()
    }
}

// What every affine walk over one unchanged module shares. A round borrows
// the module, so nothing can edit the module while the round exists. A pass
// that edits the module drops its round first and builds a new one for the
// module it leaves.

pub(crate) struct ModuleWalks<'m> {
    module: &'m TerminalModule,
    nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
    /// `None` when the module repeats a machine identity, which the bundle
    /// refuses. Each walk then builds its own closure, which refuses that
    /// module with the same error whenever the walk needs the closure, so
    /// there are no summaries to share.
    analyses: Option<ModuleAnalyses<'m>>,
}

pub(crate) struct PlanningWave<'a> {
    walks: &'a ModuleWalks<'a>,
    rows: Option<terminal_semantics::module_analyses::AffineWave<'a>>,
}

impl PlanningWave<'_> {
    pub(crate) fn module(&self) -> &TerminalModule {
        self.walks.module()
    }
    pub(crate) fn affine(
        &self,
        machine: MachineId,
    ) -> Result<MachineAffine<'_>, plain_affine::Error> {
        match &self.rows {
            Some(rows) => rows.affine(machine),
            None => self.walks.affine(machine),
        }
    }
}

impl<'m> ModuleWalks<'m> {
    // A write invalidates the snapshot. Rebind before planning a stale tail.
    pub(crate) fn planning_wave(&self, slots: impl IntoIterator<Item = usize>) -> PlanningWave<'_> {
        PlanningWave {
            walks: self,
            rows: self
                .analyses
                .as_ref()
                .map(|analyses| analyses.affine_wave(slots)),
        }
    }

    pub(crate) fn waves(&self, slots: &[usize], width: usize) -> Vec<Vec<usize>> {
        self.analyses.as_ref().map_or_else(
            || {
                terminal_semantics::borrowed_storage::bottom_up_slot_waves(
                    self.module,
                    slots,
                    width,
                )
            },
            |analyses| {
                analyses
                    .tiles()
                    .bottom_up_slot_waves_from_tiles(self.module, slots, width)
            },
        )
    }
    pub(crate) fn into_reusable(self) -> Option<ReusableModuleAnalyses> {
        self.analyses.map(ModuleAnalyses::into_reusable)
    }

    pub(crate) fn from_reusable_cleanup_only(
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
        carried: Option<ReusableModuleAnalyses>,
        cleanup_only_slots: &[usize],
    ) -> Self {
        let analyses = match carried {
            Some(carried) => {
                ModuleAnalyses::from_reusable_cleanup_only(module, carried, cleanup_only_slots)
            }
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

    pub(crate) fn from_reusable_split(
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
        carried: Option<ReusableModuleAnalyses>,
        local_only_slots: &[usize],
        summary_changed_slots: &[usize],
    ) -> Self {
        let analyses = match carried {
            Some(carried) => ModuleAnalyses::from_reusable_split(
                module,
                carried,
                local_only_slots,
                summary_changed_slots,
            ),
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

    pub(crate) fn finish_storage_wave(
        &mut self,
        evictor: &mut terminal_semantics::module_analyses::WaveSlotEvictor,
        wave_slots: &[usize],
    ) {
        if let Some(analyses) = &mut self.analyses {
            evictor.finish_wave(analyses, wave_slots);
        }
    }

    pub(crate) fn evict_storage_if_over_budget(&mut self) {
        if let Some(analyses) = &mut self.analyses {
            analyses.evict_storage_if_over_budget();
        }
    }

    pub(crate) fn module(&self) -> &'m TerminalModule {
        self.module
    }

    pub(crate) fn tiles(&self) -> Option<&terminal_semantics::module_analyses::ModuleSummaryTable> {
        self.analyses.as_ref().map(|analyses| analyses.tiles())
    }

    pub(crate) fn types(
        &self,
    ) -> Option<&terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'m>> {
        self.analyses.as_ref().map(ModuleAnalyses::types)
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

    pub(crate) fn plan_reference_wave<Output: Send>(
        &self,
        slots: &[usize],
        parallel: bool,
        plan: impl Fn(
            usize,
            Option<&terminal_semantics::reference_ends::Candidates>,
            Option<&terminal_semantics::reference_ends::ReferenceHistory<'_>>,
        ) -> Output
        + Sync,
    ) -> Result<Vec<Output>, terminal_semantics::reference_ends::Error> {
        let ids: Vec<_> = slots
            .iter()
            .map(|&slot| self.module.machines[slot].id)
            .collect();
        if let Some(analyses) = &self.analyses {
            let wave = terminal_semantics::reference_ends::CandidateWave::new(analyses, ids)?;
            return wave.map_nonempty(parallel, |slot, candidates, history| {
                plan(slot, Some(candidates), history)
            });
        }
        // Without a unique module index preserve the ordinary identity refusal.
        let candidates = self.reference_end_candidates_for(Some(&ids))?;
        Ok(slots
            .iter()
            .map(|&slot| plan(slot, candidates.get(self.module.machines[slot].id), None))
            .collect())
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

/// Dirty machine slots split by whether their edits can alter caller-visible summaries.
#[derive(Debug, Default)]
pub(crate) struct DirtySlots {
    pub(crate) local_only: std::sync::Arc<[usize]>,
    pub(crate) summary_changed: std::sync::Arc<[usize]>,
}

impl DirtySlots {
    #[cfg(test)]
    pub(crate) fn is_empty(&self) -> bool {
        self.local_only.is_empty() && self.summary_changed.is_empty()
    }

    pub(crate) fn clear(&mut self) {
        self.local_only = std::sync::Arc::from([]);
        self.summary_changed = std::sync::Arc::from([]);
    }

    #[cfg(test)]
    pub(crate) fn contains(&self, slot: usize) -> bool {
        self.local_only.contains(&slot) || self.summary_changed.contains(&slot)
    }
}

/// Shared module, call metadata, and carried analysis state for a machine-order pass.
pub(crate) struct MachineOrderPass<'a> {
    pub(crate) module: &'a mut TerminalModule,
    pub(crate) nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub(crate) parallel: bool,
    pub(crate) carried: Option<ReusableModuleAnalyses>,
    pub(crate) local_only_dirty: &'a [usize],
    pub(crate) summary_changed_dirty: &'a [usize],
    /// True when every `ApplyOutcome::LocalOnly` emitted by this pass's `apply`
    /// callback only edits non-`InvokeOwned` cleanup rosters, so subsequent
    /// waves can patch `edge.definitions` in place via
    /// `from_reusable_cleanup_only` instead of re-adapting descriptor rows.
    pub(crate) apply_local_is_cleanup_only: bool,
}

/// Stream planning and application in bounded bottom-up call-graph waves so
/// each stale-tail scan covers at most `crate::PLAN_WAVE` plans while preserving
/// callees-first ordering and stale-dependency re-planning.
pub(crate) fn plan_then_apply_speculative_outcomes<Plan: Send, Error>(
    pass: MachineOrderPass<'_>,
    mut settled: impl FnMut(
        &TerminalMachine,
        &[terminal_psi::StructuralTypeDeclaration],
    ) -> Option<Plan>,
    plan: impl Fn(&PlanningWave<'_>, &TerminalMachine) -> Plan + Sync,
    reads: impl Fn(&Plan) -> Option<&[MachineId]>,
    mut apply: impl FnMut(&mut TerminalMachine, Plan) -> Result<ApplyOutcome, Error>,
) -> Result<(Option<ReusableModuleAnalyses>, DirtySlots), Error> {
    let MachineOrderPass {
        module,
        nominal_calls,
        parallel,
        mut carried,
        local_only_dirty,
        summary_changed_dirty,
        apply_local_is_cleanup_only,
    } = pass;
    let count = module.machines.len();
    if count == 0 {
        return Ok((
            carried,
            DirtySlots {
                local_only: local_only_dirty.into(),
                summary_changed: summary_changed_dirty.into(),
            },
        ));
    }
    // Probe pre-settled plans first so sparse follow-up rounds (e.g. Round 2
    // after a small number of reference-end edits) schedule bottom-up waves
    // only over the unsettled subset instead of all `count` machines.
    let mut pre_settled: Vec<Option<Plan>> = (0..count)
        .map(|slot| settled(&module.machines[slot], &module.types.structural_types))
        .collect();
    let unsettled_slots: Vec<usize> = (0..count)
        .filter(|&slot| pre_settled[slot].is_none())
        .collect();
    if unsettled_slots.len() * 4 < count {
        let mut mutated: arena::IdSet<MachineId> = arena::IdSet::new();
        let mut any_mutated = false;
        let mut local_dirty = local_only_dirty.to_vec();
        let mut local_is_cleanup_only = false;
        let mut summary_dirty = summary_changed_dirty.to_vec();
        let mut pending = unsettled_slots;
        let mut applied = vec![false; count];
        let mut wave_plans: Vec<Option<Plan>> = Vec::new();
        let mut stale_positions: Vec<usize> = Vec::new();
        let mut slot_to_wave_pos: Vec<u32> = vec![u32::MAX; count];
        let mut apply_order: Vec<usize> = Vec::new();
        let mut dep_edges: Vec<(u32, u32)> = Vec::new();
        let mut edge_counts: Vec<u32> = Vec::new();
        let mut edge_offsets: Vec<u32> = Vec::new();
        let mut csr_edges: Vec<u32> = Vec::new();
        let mut in_degree: Vec<u32> = Vec::new();
        let mut seen_epoch: Vec<u32> = Vec::new();
        let mut epoch: u32 = 0;
        let mut ready: std::collections::BinaryHeap<std::cmp::Reverse<usize>> =
            std::collections::BinaryHeap::new();
        let mut emitted: Vec<bool> = Vec::new();
        while !pending.is_empty() {
            let default_tiles = Default::default();
            let waves = if pending.len() > crate::MACHINE_WAVE || (parallel && carried.is_some()) {
                carried
                    .as_ref()
                    .map(|bundle| bundle.tiles())
                    .unwrap_or(&default_tiles)
                    .bottom_up_slot_waves_from_tiles(module, &pending, crate::PLAN_WAVE)
            } else {
                vec![pending.clone()]
            };
            let mut evictor = terminal_semantics::module_analyses::WaveSlotEvictor::from_waves(
                module,
                carried
                    .as_ref()
                    .map(|bundle| bundle.tiles())
                    .unwrap_or(&default_tiles),
                &waves,
            );
            for wave in waves {
                wave_plans.clear();
                wave_plans.resize_with(wave.len(), || None);
                let next_carried = {
                    let module = &*module;
                    let mut walks = if local_is_cleanup_only && summary_dirty.is_empty() {
                        ModuleWalks::from_reusable_cleanup_only(
                            module,
                            nominal_calls,
                            carried.take(),
                            &local_dirty,
                        )
                    } else {
                        ModuleWalks::from_reusable_split(
                            module,
                            nominal_calls,
                            carried.take(),
                            &local_dirty,
                            &summary_dirty,
                        )
                    };
                    let planning = walks.planning_wave(wave.iter().copied());
                    let fill = |(pos, planned): (usize, &mut Option<Plan>)| {
                        *planned = Some(plan(&planning, &module.machines[wave[pos]]));
                    };
                    if parallel && wave.len() > 1 {
                        wave_plans.par_iter_mut().enumerate().for_each(fill);
                    } else {
                        wave_plans.iter_mut().enumerate().for_each(fill);
                    }
                    walks.finish_storage_wave(&mut evictor, &wave);
                    walks.into_reusable()
                };
                carried = next_carried;
                local_dirty.clear();
                local_is_cleanup_only = apply_local_is_cleanup_only;
                summary_dirty.clear();
                let mut unknown_reader_end = compute_wave_apply_order(
                    module,
                    &wave,
                    &wave_plans,
                    &reads,
                    &mut slot_to_wave_pos,
                    &mut dep_edges,
                    &mut edge_counts,
                    &mut edge_offsets,
                    &mut csr_edges,
                    &mut in_degree,
                    &mut seen_epoch,
                    &mut epoch,
                    &mut ready,
                    &mut emitted,
                    &mut apply_order,
                );
                let mut wave_mutated: arena::IdSet<MachineId> = arena::IdSet::new();
                let mut any_wave_mutated = false;
                for order_index in 0..apply_order.len() {
                    let pos = apply_order[order_index];
                    let slot = wave[pos];
                    let id = module.machines[slot].id;
                    let usable = !any_wave_mutated
                        || wave_plans[pos]
                            .as_ref()
                            .and_then(&reads)
                            .is_some_and(|deps| {
                                deps.iter().all(|dep| !wave_mutated.contains(*dep))
                            });
                    if !usable {
                        stale_positions.clear();
                        for &tail in &apply_order[order_index..] {
                            let tail_usable =
                                !any_wave_mutated
                                    || wave_plans[tail].as_ref().and_then(&reads).is_some_and(
                                        |deps| deps.iter().all(|dep| !wave_mutated.contains(*dep)),
                                    );
                            if !tail_usable {
                                let _ = wave_plans[tail].take();
                                stale_positions.push(tail);
                            }
                        }
                        let (refreshed, next_carried) = {
                            let module = &*module;
                            let mut walks = ModuleWalks::from_reusable_split(
                                module,
                                nominal_calls,
                                carried.take(),
                                &local_dirty,
                                &summary_dirty,
                            );
                            let planning =
                                walks.planning_wave(stale_positions.iter().map(|&pos| wave[pos]));
                            let refreshed = map_ordered(parallel, &stale_positions, |&tail| {
                                (tail, plan(&planning, &module.machines[wave[tail]]))
                            });
                            walks.evict_storage_if_over_budget();
                            (refreshed, walks.into_reusable())
                        };
                        carried = next_carried;
                        local_dirty.clear();
                        summary_dirty.clear();
                        for (tail, fresh_plan) in refreshed {
                            wave_plans[tail] = Some(fresh_plan);
                        }
                        unknown_reader_end = refresh_reader_ends(
                            module,
                            &wave,
                            &wave_plans,
                            &reads,
                            &apply_order[order_index..],
                            &mut slot_to_wave_pos,
                            &mut edge_counts,
                        );
                        wave_mutated.clear();
                        any_wave_mutated = false;
                    }
                    let planned = wave_plans[pos].take().expect("wave entry is present");
                    applied[slot] = true;
                    match apply(&mut module.machines[slot], planned)? {
                        ApplyOutcome::Unchanged | ApplyOutcome::AnalysisInvariant => {}
                        ApplyOutcome::LocalOnly => {
                            local_dirty.push(slot);
                        }
                        ApplyOutcome::AffectsCallers => {
                            mutated.insert(id);
                            any_mutated = true;
                            if has_pending_reader(
                                &edge_counts,
                                pos,
                                order_index,
                                unknown_reader_end,
                            ) {
                                wave_mutated.insert(id);
                                any_wave_mutated = true;
                            }
                            summary_dirty.push(slot);
                        }
                    }
                }
                wave_plans.clear();
            }
            pending.clear();
            if any_mutated {
                for slot in 0..count {
                    if applied[slot] {
                        continue;
                    }
                    let valid = pre_settled[slot]
                        .as_ref()
                        .and_then(&reads)
                        .is_some_and(|deps| deps.iter().all(|dep| !mutated.contains(*dep)));
                    if !valid {
                        pre_settled[slot] = None;
                        pending.push(slot);
                    }
                }
            }
        }
        for slot in 0..count {
            if !applied[slot]
                && let Some(planned) = pre_settled[slot].take()
            {
                match apply(&mut module.machines[slot], planned)? {
                    ApplyOutcome::Unchanged | ApplyOutcome::AnalysisInvariant => {}
                    ApplyOutcome::LocalOnly => {
                        local_dirty.push(slot);
                    }
                    ApplyOutcome::AffectsCallers => {
                        summary_dirty.push(slot);
                    }
                }
            }
        }
        return Ok((
            carried,
            DirtySlots {
                local_only: local_dirty.into(),
                summary_changed: summary_dirty.into(),
            },
        ));
    }

    let all_slots: Vec<usize> = (0..count).collect();
    let default_tiles = Default::default();
    let waves = if count > crate::MACHINE_WAVE || (parallel && carried.is_some()) {
        carried
            .as_ref()
            .map(|bundle| bundle.tiles())
            .unwrap_or(&default_tiles)
            .bottom_up_slot_waves_from_tiles(module, &all_slots, crate::PLAN_WAVE)
    } else {
        vec![all_slots]
    };
    let mut evictor = terminal_semantics::module_analyses::WaveSlotEvictor::from_waves(
        module,
        carried
            .as_ref()
            .map(|bundle| bundle.tiles())
            .unwrap_or(&default_tiles),
        &waves,
    );
    let initial_wave_capacity = count.min(crate::PLAN_WAVE);
    let mut mutated: arena::IdSet<MachineId> = arena::IdSet::new();
    let mut any_mutated = false;
    let mut local_dirty = local_only_dirty.to_vec();
    let mut local_is_cleanup_only = false;
    let mut summary_dirty = summary_changed_dirty.to_vec();
    let mut wave_plans: Vec<Option<Plan>> = Vec::with_capacity(initial_wave_capacity);
    let mut from_settled: Vec<bool> = Vec::with_capacity(initial_wave_capacity);
    let mut stale_positions: Vec<usize> = Vec::new();
    let mut slot_to_wave_pos: Vec<u32> = vec![u32::MAX; count];
    let mut apply_order: Vec<usize> = Vec::with_capacity(initial_wave_capacity);
    let mut dep_edges: Vec<(u32, u32)> = Vec::new();
    let mut edge_counts: Vec<u32> = Vec::new();
    let mut edge_offsets: Vec<u32> = Vec::new();
    let mut csr_edges: Vec<u32> = Vec::new();
    let mut in_degree: Vec<u32> = Vec::new();
    let mut seen_epoch: Vec<u32> = Vec::new();
    let mut epoch: u32 = 0;
    let mut ready: std::collections::BinaryHeap<std::cmp::Reverse<usize>> =
        std::collections::BinaryHeap::new();
    let mut emitted: Vec<bool> = Vec::new();
    for wave in waves {
        wave_plans.clear();
        from_settled.clear();
        for &slot in &wave {
            let pre = pre_settled[slot].take();
            from_settled.push(pre.is_some());
            wave_plans.push(pre);
        }
        if wave_plans.iter().any(Option::is_none) {
            let next_carried = {
                let module = &*module;
                let mut walks = if local_is_cleanup_only && summary_dirty.is_empty() {
                    ModuleWalks::from_reusable_cleanup_only(
                        module,
                        nominal_calls,
                        carried.take(),
                        &local_dirty,
                    )
                } else {
                    ModuleWalks::from_reusable_split(
                        module,
                        nominal_calls,
                        carried.take(),
                        &local_dirty,
                        &summary_dirty,
                    )
                };
                let planning = walks.planning_wave(wave.iter().copied());
                if parallel && wave.len() > 1 {
                    // Schedule heavier machines first (LPT) with fine-grained
                    // work stealing so large claim/storage machines start at t=0
                    // instead of tail-stalling the wave barrier.
                    let mut order: Vec<(usize, usize)> = wave_plans
                        .iter()
                        .enumerate()
                        .filter(|(_, planned)| planned.is_none())
                        .map(|(pos, _)| {
                            let machine = &module.machines[wave[pos]];
                            let weight = machine
                                .contract
                                .entry_claims
                                .len()
                                .saturating_mul(4)
                                .saturating_add(machine.structural_places.len().saturating_mul(2))
                                .saturating_add(
                                    crate::elaboration::wave_bodies::machine_block_count(
                                        module, wave[pos],
                                    ),
                                );
                            (weight, pos)
                        })
                        .collect();
                    order.sort_unstable_by(|left, right| {
                        right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1))
                    });
                    let computed: Vec<(usize, Plan)> = order
                        .par_iter()
                        .with_min_len(1)
                        .map(|&(_, pos)| (pos, plan(&planning, &module.machines[wave[pos]])))
                        .collect();
                    for (pos, planned) in computed {
                        wave_plans[pos] = Some(planned);
                    }
                } else {
                    for (pos, planned) in wave_plans.iter_mut().enumerate() {
                        if planned.is_none() {
                            *planned = Some(plan(&planning, &module.machines[wave[pos]]));
                        }
                    }
                }
                walks.finish_storage_wave(&mut evictor, &wave);
                walks.into_reusable()
            };
            carried = next_carried;
            local_dirty.clear();
            local_is_cleanup_only = apply_local_is_cleanup_only;
            summary_dirty.clear();
        } else {
            evictor.record_completed_wave(
                module,
                carried
                    .as_ref()
                    .map(|bundle| bundle.tiles())
                    .unwrap_or(&default_tiles),
                &wave,
            );
        }
        // Order wave entries callees-first against intra-wave `reads` edges
        // (including settled synthetic dependencies not visible in syntax) with
        // deterministic min-position tie-breaking.
        let mut unknown_reader_end = compute_wave_apply_order(
            module,
            &wave,
            &wave_plans,
            &reads,
            &mut slot_to_wave_pos,
            &mut dep_edges,
            &mut edge_counts,
            &mut edge_offsets,
            &mut csr_edges,
            &mut in_degree,
            &mut seen_epoch,
            &mut epoch,
            &mut ready,
            &mut emitted,
            &mut apply_order,
        );
        // Apply wave entries in order; pre-settled plans check both prior-wave
        // and within-wave caller-affecting mutations, while plans computed fresh
        // in this wave check only within-wave mutations.
        let mut wave_mutated: arena::IdSet<MachineId> = arena::IdSet::new();
        let mut any_wave_mutated = false;
        let prior_wave_mutated = any_mutated;
        let is_entry_usable = |item: Option<&Plan>,
                               was_settled: bool,
                               any_mutated: bool,
                               any_wave_mutated: bool,
                               mutated: &arena::IdSet<MachineId>,
                               wave_mutated: &arena::IdSet<MachineId>|
         -> bool {
            let Some(item) = item else {
                return false;
            };
            if was_settled {
                (!any_mutated && !any_wave_mutated)
                    || reads(item).is_some_and(|deps| {
                        deps.iter()
                            .all(|dep| !wave_mutated.contains(*dep) && !mutated.contains(*dep))
                    })
            } else {
                !any_wave_mutated
                    || reads(item)
                        .is_some_and(|deps| deps.iter().all(|dep| !wave_mutated.contains(*dep)))
            }
        };
        for order_index in 0..apply_order.len() {
            let pos = apply_order[order_index];
            let slot = wave[pos];
            let id = module.machines[slot].id;
            let usable = is_entry_usable(
                wave_plans[pos].as_ref(),
                from_settled[pos],
                prior_wave_mutated,
                any_wave_mutated,
                &mutated,
                &wave_mutated,
            );
            if !usable {
                stale_positions.clear();
                for &tail in &apply_order[order_index..] {
                    let tail_usable = is_entry_usable(
                        wave_plans[tail].as_ref(),
                        from_settled[tail],
                        prior_wave_mutated,
                        any_wave_mutated,
                        &mutated,
                        &wave_mutated,
                    );
                    if !tail_usable {
                        let _ = wave_plans[tail].take();
                        stale_positions.push(tail);
                    }
                }
                let (refreshed, next_carried) = {
                    let module = &*module;
                    let mut walks = ModuleWalks::from_reusable_split(
                        module,
                        nominal_calls,
                        carried.take(),
                        &local_dirty,
                        &summary_dirty,
                    );
                    let planning =
                        walks.planning_wave(stale_positions.iter().map(|&pos| wave[pos]));
                    let refreshed = map_ordered(parallel, &stale_positions, |&tail| {
                        (tail, plan(&planning, &module.machines[wave[tail]]))
                    });
                    walks.evict_storage_if_over_budget();
                    (refreshed, walks.into_reusable())
                };
                carried = next_carried;
                local_dirty.clear();
                summary_dirty.clear();
                for (tail, fresh_plan) in refreshed {
                    wave_plans[tail] = Some(fresh_plan);
                    from_settled[tail] = false;
                }
                unknown_reader_end = refresh_reader_ends(
                    module,
                    &wave,
                    &wave_plans,
                    &reads,
                    &apply_order[order_index..],
                    &mut slot_to_wave_pos,
                    &mut edge_counts,
                );
                wave_mutated.clear();
                any_wave_mutated = false;
            }
            let planned = wave_plans[pos].take().expect("wave entry is present");
            match apply(&mut module.machines[slot], planned)? {
                ApplyOutcome::Unchanged | ApplyOutcome::AnalysisInvariant => {}
                ApplyOutcome::LocalOnly => {
                    local_dirty.push(slot);
                }
                ApplyOutcome::AffectsCallers => {
                    mutated.insert(id);
                    any_mutated = true;
                    if has_pending_reader(&edge_counts, pos, order_index, unknown_reader_end) {
                        wave_mutated.insert(id);
                        any_wave_mutated = true;
                    }
                    summary_dirty.push(slot);
                }
            }
        }
        wave_plans.clear();
    }
    Ok((
        carried,
        DirtySlots {
            local_only: local_dirty.into(),
            summary_changed: summary_dirty.into(),
        },
    ))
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
            Construct::Operation(at) => sources.operations.get(at),
            Construct::Edge(at) => sources.edges.get(at),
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
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: semantic_vocabulary::BlockId::new(1).unwrap(),
            blocks: Default::default(),
            contract: MachineContract::empty(semantic_vocabulary::ContractId::new(raw).unwrap()),
        }
    }

    #[test]
    fn only_pending_readers_refresh_after_a_summary_edit() {
        for parallel in [false, true] {
            for dependent in [false, true] {
                let mut module = TerminalModule::declarations();
                module
                    .machines
                    .extend([empty_machine(1), empty_machine(2), empty_machine(3)]);
                let changed = module.machines[0].id;
                let mut applied = Vec::new();
                let read_checks = std::cell::Cell::new(0);
                plan_then_apply_speculative_outcomes(
                    MachineOrderPass {
                        module: &mut module,
                        nominal_calls: &[],
                        parallel,
                        carried: None,
                        local_only_dirty: &[],
                        summary_changed_dirty: &[],
                        apply_local_is_cleanup_only: false,
                    },
                    |_, _| None,
                    |walks, machine| {
                        let dependencies = if dependent && machine.id.get() == 2 {
                            vec![changed]
                        } else {
                            Vec::new()
                        };
                        (dependencies, walks.module().machines[0].assembly_verbatim)
                    },
                    |plan| {
                        read_checks.set(read_checks.get() + 1);
                        Some(&plan.0)
                    },
                    |machine, plan| -> Result<_, ()> {
                        applied.push((machine.id.get(), plan.1));
                        Ok(if machine.id == changed {
                            machine.assembly_verbatim = true;
                            ApplyOutcome::AffectsCallers
                        } else {
                            ApplyOutcome::Unchanged
                        })
                    },
                )
                .unwrap();
                if !dependent {
                    assert_eq!(read_checks.get(), 3);
                }
                assert_eq!(applied, [(1, false), (2, dependent), (3, false)]);
            }
        }
    }

    #[test]
    fn refreshed_tail_tracks_new_dependencies_in_apply_order() {
        let mut module = TerminalModule::declarations();
        module.machines.extend((1..=5).map(empty_machine));
        let reader = module.machines[4].id;
        let dependency = module.machines[2].id;
        let plans = [
            None,
            Some(vec![reader]),
            Some(vec![]),
            Some(vec![dependency]),
            Some(vec![]),
        ];
        let mut positions = [u32::MAX; 5];
        let mut ends = vec![5; 5];
        let unknown = refresh_reader_ends(
            &module,
            &[0, 1, 2, 3, 4],
            &plans,
            &|plan| Some(plan),
            &[2, 4, 1, 3],
            &mut positions,
            &mut ends,
        );
        assert_eq!(positions, [u32::MAX; 5]);
        assert!(has_pending_reader(&ends, 2, 1, unknown));
        assert!(has_pending_reader(&ends, 4, 2, unknown));
        assert!(!has_pending_reader(&ends, 1, 3, unknown));
        assert_eq!(ends, [0, 0, 5, 0, 4]);
    }

    #[test]
    fn settled_callers_only_replan_after_observable_callee_edits() {
        let caller = MachineId::new(1).unwrap();
        let callee = MachineId::new(2).unwrap();
        for outcome in [ApplyOutcome::LocalOnly, ApplyOutcome::AffectsCallers] {
            let mut module = TerminalModule::declarations();
            module.machines.extend([empty_machine(1), empty_machine(2)]);
            let replans = AtomicUsize::new(0);
            let mut applied = Vec::new();
            plan_then_apply_speculative_outcomes(
                MachineOrderPass {
                    module: &mut module,
                    nominal_calls: &[],
                    parallel: true,
                    carried: None,
                    local_only_dirty: &[],
                    summary_changed_dirty: &[],
                    apply_local_is_cleanup_only: false,
                },
                |machine, _| (machine.id == caller).then(|| vec![callee]),
                |_, machine| {
                    if machine.id == caller {
                        replans.fetch_add(1, Ordering::Relaxed);
                    }
                    Vec::new()
                },
                |dependencies| Some(dependencies.as_slice()),
                |machine, _| -> Result<_, ()> {
                    applied.push(machine.id);
                    Ok(if machine.id == callee {
                        outcome
                    } else {
                        ApplyOutcome::Unchanged
                    })
                },
            )
            .unwrap();
            assert_eq!(applied, [callee, caller]);
            assert_eq!(
                replans.load(Ordering::Relaxed),
                usize::from(outcome == ApplyOutcome::AffectsCallers)
            );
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
                    local_only_dirty: &[],
                    summary_changed_dirty: &[],
                    apply_local_is_cleanup_only: false,
                },
                |_, _| None,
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
                dirty.contains(1),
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
                    local_only_dirty: &[],
                    summary_changed_dirty: &[],
                    apply_local_is_cleanup_only: false,
                },
                |_, _| None,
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
    fn sparse_unsettled_fast_path_replans_dependent_settled_callers_only_on_affects_callers() {
        let dependent_caller = MachineId::new(1).unwrap();
        let independent_caller = MachineId::new(2).unwrap();
        let unsettled_callee = MachineId::new(16).unwrap();
        for outcome in [ApplyOutcome::LocalOnly, ApplyOutcome::AffectsCallers] {
            let mut module = TerminalModule::declarations();
            for raw in 1..=16 {
                module.machines.push(empty_machine(raw));
            }
            let dependent_replans = AtomicUsize::new(0);
            let independent_replans = AtomicUsize::new(0);
            let (_, dirty) = plan_then_apply_speculative_outcomes(
                MachineOrderPass {
                    module: &mut module,
                    nominal_calls: &[],
                    parallel: true,
                    carried: None,
                    local_only_dirty: &[],
                    summary_changed_dirty: &[],
                    apply_local_is_cleanup_only: true,
                },
                |machine, _| {
                    if machine.id == unsettled_callee {
                        None
                    } else if machine.id == dependent_caller {
                        Some(vec![unsettled_callee])
                    } else {
                        Some(Vec::new())
                    }
                },
                |_, machine| {
                    if machine.id == dependent_caller {
                        dependent_replans.fetch_add(1, Ordering::Relaxed);
                    } else if machine.id == independent_caller {
                        independent_replans.fetch_add(1, Ordering::Relaxed);
                    }
                    Vec::new()
                },
                |reads| Some(reads.as_slice()),
                |machine, _| -> Result<ApplyOutcome, ()> {
                    if machine.id == unsettled_callee {
                        Ok(outcome)
                    } else {
                        Ok(ApplyOutcome::Unchanged)
                    }
                },
            )
            .expect("sparse planning succeeds");
            assert_eq!(
                dependent_replans.load(Ordering::Relaxed),
                usize::from(outcome == ApplyOutcome::AffectsCallers)
            );
            assert_eq!(independent_replans.load(Ordering::Relaxed), 0);
            if outcome == ApplyOutcome::LocalOnly {
                assert!(dirty.contains(15));
            } else {
                // Re-planning the dependent caller already consumed slot 15 into `carried`.
                assert!(dirty.is_empty());
            }
        }
    }

    #[test]
    fn changed_machine_id_set_tracks_monotonic_duplicates_and_out_of_order() {
        let mut changed: arena::IdSet<MachineId> = arena::IdSet::new();
        let machine_1 = MachineId::new(1).unwrap();
        let machine_2 = MachineId::new(2).unwrap();
        let machine_3 = MachineId::new(3).unwrap();
        let machine_5 = MachineId::new(5).unwrap();
        let machine_65 = MachineId::new(65).unwrap();
        let machine_130 = MachineId::new(130).unwrap();

        changed.insert(machine_2);
        changed.insert(machine_5);
        changed.insert(machine_5);
        changed.insert(machine_1);
        changed.insert(machine_130);
        changed.insert(machine_3);
        changed.insert(machine_65);
        changed.insert(machine_2);

        for id in [
            machine_1,
            machine_2,
            machine_3,
            machine_5,
            machine_65,
            machine_130,
        ] {
            assert!(changed.contains(id));
        }
        assert!(!changed.contains(MachineId::new(4).unwrap()));
        assert!(!changed.contains(MachineId::new(64).unwrap()));
        assert!(!changed.contains(MachineId::new(129).unwrap()));
    }
}

/// A refreshed plan may gain or lose dependencies. Re-index the unapplied
/// suffix in its fixed apply order without rebuilding the ordering graph.
/// Return the exclusive end of the last plan with unknown dependencies.
fn refresh_reader_ends<Plan>(
    module: &TerminalModule,
    wave: &[usize],
    plans: &[Option<Plan>],
    reads: &impl Fn(&Plan) -> Option<&[MachineId]>,
    remaining: &[usize],
    slot_to_position: &mut [u32],
    reader_ends: &mut Vec<u32>,
) -> usize {
    reader_ends.clear();
    if remaining.len() <= 1 {
        return 0;
    }
    for &position in remaining {
        slot_to_position[wave[position]] = position as u32;
    }
    let mut unknown_end = 0;
    for (index, &position) in remaining.iter().enumerate().skip(1) {
        let end = wave.len() - remaining.len() + index + 1;
        let Some(dependencies) = plans[position].as_ref().and_then(reads) else {
            unknown_end = end;
            continue;
        };
        for &dependency in dependencies {
            if let Some(slot) = module.machine_position(dependency) {
                let source = slot_to_position[slot];
                if source != u32::MAX && source as usize != position {
                    if reader_ends.is_empty() {
                        reader_ends.resize(wave.len(), 0);
                    }
                    reader_ends[source as usize] = end as u32;
                }
            }
        }
    }
    for &position in remaining {
        slot_to_position[wave[position]] = u32::MAX;
    }
    unknown_end
}

fn has_pending_reader(
    reader_ends: &[u32],
    position: usize,
    index: usize,
    unknown_end: usize,
) -> bool {
    unknown_end > index + 1
        || reader_ends
            .get(position)
            .is_some_and(|&end| end as usize > index + 1)
}

#[allow(clippy::too_many_arguments)]
fn compute_wave_apply_order<Plan>(
    module: &TerminalModule,
    wave: &[usize],
    wave_plans: &[Option<Plan>],
    reads: &impl Fn(&Plan) -> Option<&[MachineId]>,
    slot_to_wave_pos: &mut [u32],
    dep_edges: &mut Vec<(u32, u32)>,
    edge_counts: &mut Vec<u32>,
    edge_offsets: &mut Vec<u32>,
    csr_edges: &mut Vec<u32>,
    in_degree: &mut Vec<u32>,
    seen_epoch: &mut Vec<u32>,
    epoch: &mut u32,
    ready: &mut std::collections::BinaryHeap<std::cmp::Reverse<usize>>,
    emitted: &mut Vec<bool>,
    apply_order: &mut Vec<usize>,
) -> usize {
    compute_wave_apply_order_with(
        wave,
        wave_plans,
        reads,
        &|dependency_id| module.machine_position(dependency_id),
        slot_to_wave_pos,
        dep_edges,
        edge_counts,
        edge_offsets,
        csr_edges,
        in_degree,
        seen_epoch,
        epoch,
        ready,
        emitted,
        apply_order,
    )
}

#[allow(clippy::too_many_arguments)]
fn compute_wave_apply_order_with<Plan>(
    wave: &[usize],
    wave_plans: &[Option<Plan>],
    reads: &impl Fn(&Plan) -> Option<&[MachineId]>,
    machine_slot: &impl Fn(MachineId) -> Option<usize>,
    slot_to_wave_pos: &mut [u32],
    dep_edges: &mut Vec<(u32, u32)>,
    edge_counts: &mut Vec<u32>,
    edge_offsets: &mut Vec<u32>,
    csr_edges: &mut Vec<u32>,
    in_degree: &mut Vec<u32>,
    seen_epoch: &mut Vec<u32>,
    epoch: &mut u32,
    ready: &mut std::collections::BinaryHeap<std::cmp::Reverse<usize>>,
    emitted: &mut Vec<bool>,
    apply_order: &mut Vec<usize>,
) -> usize {
    apply_order.clear();
    let wave_len = wave.len();
    edge_counts.clear();
    if wave_len <= 1 {
        if wave_len == 1 {
            apply_order.push(0);
        }
        return 0;
    }
    for (wave_position, &slot) in wave.iter().enumerate() {
        slot_to_wave_pos[slot] = wave_position as u32;
    }
    dep_edges.clear();
    let mut unknown_reader_end = 0;
    for (wave_position, planned) in wave_plans.iter().enumerate() {
        let Some(dependencies) = planned.as_ref().and_then(reads) else {
            unknown_reader_end = wave_position + 1;
            continue;
        };
        if dependencies.is_empty() {
            continue;
        }
        *epoch = epoch.wrapping_add(1);
        if *epoch == 0 {
            seen_epoch.fill(0);
            *epoch = 1;
        }
        let current_epoch = *epoch;
        for &dependency_id in dependencies {
            let Some(dependency_slot) = machine_slot(dependency_id) else {
                continue;
            };
            let dependency_position = slot_to_wave_pos[dependency_slot];
            if dependency_position != u32::MAX && dependency_position as usize != wave_position {
                // Defer graph scratch until the first real edge. Independent
                // waves scan reads once and only write the identity order.
                if dep_edges.is_empty() {
                    in_degree.clear();
                    in_degree.resize(wave_len, 0);
                    if seen_epoch.len() < wave_len {
                        seen_epoch.resize(wave_len, 0);
                    }
                }
                let dependency_index = dependency_position as usize;
                if seen_epoch[dependency_index] != current_epoch {
                    seen_epoch[dependency_index] = current_epoch;
                    dep_edges.push((dependency_position, wave_position as u32));
                    in_degree[wave_position] += 1;
                }
            }
        }
    }
    for &slot in wave {
        slot_to_wave_pos[slot] = u32::MAX;
    }
    if dep_edges.is_empty() {
        apply_order.extend(0..wave_len);
        return unknown_reader_end;
    }
    edge_counts.resize(wave_len, 0);
    for &(dependency_position, _) in dep_edges.iter() {
        edge_counts[dependency_position as usize] += 1;
    }
    edge_offsets.clear();
    edge_offsets.reserve(wave_len + 1);
    let mut running: u32 = 0;
    for &count in edge_counts.iter() {
        edge_offsets.push(running);
        running += count;
    }
    edge_offsets.push(running);
    edge_counts.copy_from_slice(&edge_offsets[..wave_len]);
    csr_edges.clear();
    csr_edges.resize(dep_edges.len(), 0);
    for &(dependency_position, caller_position) in dep_edges.iter() {
        let cursor = &mut edge_counts[dependency_position as usize];
        csr_edges[*cursor as usize] = caller_position;
        *cursor += 1;
    }
    ready.clear();
    for (wave_position, &degree) in in_degree.iter().enumerate() {
        if degree == 0 {
            ready.push(std::cmp::Reverse(wave_position));
        }
    }
    emitted.clear();
    emitted.resize(wave_len, false);
    while let Some(std::cmp::Reverse(wave_position)) = ready.pop() {
        emitted[wave_position] = true;
        apply_order.push(wave_position);
        let start = edge_offsets[wave_position] as usize;
        let end = edge_offsets[wave_position + 1] as usize;
        for &caller_position in &csr_edges[start..end] {
            let caller_index = caller_position as usize;
            in_degree[caller_index] -= 1;
            if in_degree[caller_index] == 0 {
                ready.push(std::cmp::Reverse(caller_index));
            }
        }
    }
    if apply_order.len() < wave_len {
        for (wave_position, &done) in emitted.iter().enumerate() {
            if !done {
                apply_order.push(wave_position);
            }
        }
    }
    // Reuse the CSR cursors for exclusive last-reader indices in apply
    // order. This also handles readers already emitted in a cycle.
    edge_counts.fill(0);
    for (index, &position) in apply_order.iter().enumerate() {
        in_degree[position] = index as u32 + 1;
    }
    for &(dependency, reader) in dep_edges.iter() {
        let end = &mut edge_counts[dependency as usize];
        *end = (*end).max(in_degree[reader as usize]);
    }
    if unknown_reader_end != 0 {
        return apply_order
            .iter()
            .rposition(|&position| wave_plans[position].as_ref().and_then(reads).is_none())
            .map_or(0, |index| index + 1);
    }
    0
}

#[cfg(test)]
mod wave_apply_order_tests {
    use super::compute_wave_apply_order_with;
    use semantic_vocabulary::MachineId;

    fn run_order(
        machine_count: usize,
        wave: &[usize],
        plans: &[Option<Vec<MachineId>>],
    ) -> Vec<usize> {
        let mut slot_to_wave_pos = vec![u32::MAX; machine_count];
        let mut dep_edges = Vec::new();
        let mut edge_counts = Vec::new();
        let mut edge_offsets = Vec::new();
        let mut csr_edges = Vec::new();
        let mut in_degree = Vec::new();
        let mut seen_epoch = Vec::new();
        let mut epoch = 0u32;
        let mut ready = std::collections::BinaryHeap::new();
        let mut emitted = Vec::new();
        let mut apply_order = Vec::new();
        compute_wave_apply_order_with(
            wave,
            plans,
            &|deps: &Vec<MachineId>| Some(deps.as_slice()),
            &|id: MachineId| Some((id.get() - 1) as usize),
            &mut slot_to_wave_pos,
            &mut dep_edges,
            &mut edge_counts,
            &mut edge_offsets,
            &mut csr_edges,
            &mut in_degree,
            &mut seen_epoch,
            &mut epoch,
            &mut ready,
            &mut emitted,
            &mut apply_order,
        );
        if dep_edges.is_empty() {
            assert!(
                in_degree.is_empty()
                    && seen_epoch.is_empty()
                    && edge_offsets.is_empty()
                    && ready.capacity() == 0
            );
        }
        assert!(slot_to_wave_pos.iter().all(|&entry| entry == u32::MAX));
        apply_order
    }

    #[test]
    fn independent_wave_matches_heap_order_with_self_and_external_reads() {
        let wave = [2, 0, 1];
        let independent = [
            Some(vec![MachineId::new(3).unwrap()]),
            Some(vec![MachineId::new(4).unwrap()]),
            Some(vec![]),
        ];
        let ordered = [
            Some(vec![]),
            Some(vec![MachineId::new(3).unwrap()]),
            Some(vec![MachineId::new(1).unwrap()]),
        ];
        assert_eq!(
            run_order(4, &wave, &independent),
            run_order(4, &wave, &ordered)
        );
    }

    #[test]
    fn fast_path_dedup_min_tiebreak_and_cycle_fallback() {
        let id = |n: u64| MachineId::new(n).unwrap();
        let wave = [0, 1, 2, 3];

        let indep = vec![Some(vec![]), Some(vec![]), Some(vec![]), Some(vec![])];
        assert_eq!(run_order(4, &wave, &indep), vec![0, 1, 2, 3]);

        // pos 0 depends on pos 2 (duplicated + self-edge), pos 1 depends on pos 3:
        // ready={2,3} -> emit 2 -> unlocks 0 -> ready={0,3} -> emit 0 -> emit 3 -> emit 1.
        let dag = vec![
            Some(vec![id(3), id(3), id(1)]),
            Some(vec![id(4)]),
            Some(vec![]),
            Some(vec![]),
        ];
        assert_eq!(run_order(4, &wave, &dag), vec![2, 0, 3, 1]);

        // Cycle between pos 0 and pos 1 with independent pos 2 and pos 3:
        let cycle = vec![
            Some(vec![id(2)]),
            Some(vec![id(1)]),
            Some(vec![]),
            Some(vec![]),
        ];
        assert_eq!(run_order(4, &wave, &cycle), vec![2, 3, 0, 1]);
    }
}
