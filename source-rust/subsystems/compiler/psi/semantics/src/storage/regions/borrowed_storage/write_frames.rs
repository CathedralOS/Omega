// Infers, validates, and converts per-machine published write frames and
// generic write-frame dependencies across a module's call graph.

use crate::descriptor_results::{
    DescriptorAnalysis, DescriptorGraphError, DescriptorInvocationTarget, DescriptorMachine,
    GenericCallInputs, terminal_flow,
};
use arena::IdTable;
use semantic_vocabulary::MachineId;
use terminal_psi::machines::body_slab::{MachineBodySpan, OpTag, TermTag, WaveBodySlab};

#[derive(Clone, Copy)]
enum ModuleBodies<'a> {
    Blocks,
    Slab {
        slab: &'a WaveBodySlab,
        spans: &'a [MachineBodySpan],
    },
}

/// A bodyless contract belongs to the program. Every error in a body names its machine.
#[derive(Debug)]
pub struct WriteFrameError {
    pub machine: Option<MachineId>,
    pub detail: &'static str,
}

impl WriteFrameError {
    fn at(machine: MachineId, detail: &'static str) -> Self {
        Self {
            machine: Some(machine),
            detail,
        }
    }
}

impl std::fmt::Display for WriteFrameError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.detail)?;
        if let Some(machine) = self.machine {
            write!(formatter, " in {machine:?}")?;
        }
        Ok(())
    }
}

const WRITE_FRAME_WAVE_MACHINES: usize = 1024;
use crate::module_analyses::WaveSlotEvictor;

fn frame_analyses(
    module: &terminal_psi::TerminalModule,
) -> Result<crate::ModuleAnalyses<'_>, WriteFrameError> {
    crate::ModuleAnalyses::for_write_frames(module)
        .map_err(|error| WriteFrameError::at(error.machine(), "write frame has no unique machine"))
}

/// An unreadable body cannot publish a precise write frame. Independent bodies
/// can still publish the paths they write through their parameters.
pub fn inferred_write_frames(
    module: &terminal_psi::TerminalModule,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames(&mut frame_analyses(module)?, &|_| true, &|_| Ok(()))
}

/// Slab-backed twin of [`inferred_write_frames`] reading directly from `(slab, spans)`.
pub fn inferred_write_frames_slab(
    module: &terminal_psi::TerminalModule,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames_slab_standalone(module, slab, spans, &|_, _| true, &|_| Ok(()))
}

/// Every checked body infers and publishes its write frame. Bodyless headers
/// retain `None` (the conservative ceiling); a checked body that writes only
/// locals publishes `Some([])` (an empty frame).
pub fn inferred_published_write_frames(
    module: &terminal_psi::TerminalModule,
    _selected_operations: impl Iterator<Item = MachineId>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames(
        &mut frame_analyses(module)?,
        &|machine| !machine.blocks.is_empty(),
        &|_| Ok(()),
    )
}

/// Slab-backed twin of [`inferred_published_write_frames`] reading directly from `(slab, spans)`.
pub fn inferred_published_write_frames_slab(
    module: &terminal_psi::TerminalModule,
    _selected_operations: impl Iterator<Item = MachineId>,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames_slab_standalone(
        module,
        slab,
        spans,
        &|slot, _| spans.get(slot).is_some_and(|span| span.blocks_len != 0),
        &|_| Ok(()),
    )
}

/// Like [`inferred_published_write_frames`], reusing prebuilt module indices
/// (`MachineSlots`, `ZeroedCases`, `StructuralTypeIndex`) from `analyses`.
pub fn inferred_published_write_frames_in(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    _selected_operations: impl Iterator<Item = MachineId>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    inferred_published_write_frames_for_in(analyses, _selected_operations, &|machine| {
        !machine.blocks.is_empty()
    })
}

/// Slab-backed twin of [`inferred_published_write_frames_in`] reusing prebuilt
/// module indices from `analyses` while reading bodies directly from `(slab, spans)`.
pub fn inferred_published_write_frames_in_slab(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    _selected_operations: impl Iterator<Item = MachineId>,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    let module = analyses.module();
    derive_write_frames_slab_with_analyses(
        analyses,
        slab,
        spans,
        &|slot, _| {
            slot < module.machines.len() && spans.get(slot).is_some_and(|span| span.blocks_len != 0)
        },
        &|_| Ok(()),
    )
}

/// Orders `slots` (indices into `module.machines`) into bottom-up static
/// call-graph waves of at most `max_wave` machines so callees run before their
/// callers and `ModuleAnalyses::evict_descriptor_rows` can release
/// `DescriptorMachine` rows after each wave while keeping `ModuleSummaries` warm.
pub fn bottom_up_slot_waves(
    module: &terminal_psi::TerminalModule,
    slots: &[usize],
    max_wave: usize,
) -> Vec<Vec<usize>> {
    slot_waves(module, slots, max_wave, None, 1, ModuleBodies::Blocks)
}

/// Slab-backed twin of [`bottom_up_slot_waves`] scanning direct and cleanup
/// callees directly from `(slab, spans)` with zero operation decoding.
pub fn bottom_up_slot_waves_slab(
    module: &terminal_psi::TerminalModule,
    slots: &[usize],
    max_wave: usize,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Vec<Vec<usize>> {
    slot_waves(
        module,
        slots,
        max_wave,
        None,
        1,
        ModuleBodies::Slab { slab, spans },
    )
}

impl crate::module_analyses::ModuleSummaryTable {
    // Propagate all root memberships together, in caller-first component order.
    // Recursive peers reach the same set of descendants.
    pub(crate) fn propagate_roots(offsets: &[u32], edges: &[u32], masks: &mut [u64]) {
        let count = offsets.len() - 1;
        recursive_call_order(&vec![false; count], offsets, edges, |component| {
            for word in masks.chunks_exact_mut(count) {
                let mut roots = 0;
                for &slot in component {
                    roots |= word[slot];
                    for &caller in &edges[offsets[slot] as usize..offsets[slot + 1] as usize] {
                        roots |= word[caller as usize];
                    }
                }
                for &slot in component {
                    word[slot] = roots;
                }
            }
        });
    }
    pub(crate) fn recursive_slots(offsets: &[u32], edges: &[u32]) -> Vec<bool> {
        let mut recursive = vec![false; offsets.len() - 1];
        recursive_call_order(&vec![false; recursive.len()], offsets, edges, |component| {
            if component.len() > 1 {
                for &member in component {
                    recursive[member] = true;
                }
            }
        });
        recursive
    }
    pub fn bottom_up_slot_waves_from_tiles(
        &self,
        module: &terminal_psi::TerminalModule,
        slots: &[usize],
        max_wave: usize,
    ) -> Vec<Vec<usize>> {
        self.descriptor_waves(module, slots, max_wave)
    }

    // Descriptor workers can resolve a missing callee on demand within a
    // wave. Keep strict publication boundaries for small selections.
    pub(crate) fn descriptor_waves(
        &self,
        module: &terminal_psi::TerminalModule,
        slots: &[usize],
        max_wave: usize,
    ) -> Vec<Vec<usize>> {
        let min_wave = if slots.len() <= 256 {
            1
        } else {
            (worker_budget::current_workers() * 4).max(64).min(max_wave)
        };
        slot_waves(
            module,
            slots,
            max_wave,
            self.get(0).map(|_| self),
            min_wave,
            ModuleBodies::Blocks,
        )
    }
}

fn slot_waves(
    module: &terminal_psi::TerminalModule,
    slots: &[usize],
    max_wave: usize,
    tiles: Option<&crate::module_analyses::ModuleSummaryTable>,
    min_wave: usize,
    bodies: ModuleBodies<'_>,
) -> Vec<Vec<usize>> {
    let max_wave = max_wave.max(1);
    if tiles.is_none() && slots.len() <= max_wave {
        return if slots.is_empty() {
            Vec::new()
        } else {
            vec![slots.to_vec()]
        };
    }
    let machine_count = module.machines.len();
    let dense_ids = tiles.is_none()
        && module
            .machines
            .iter()
            .enumerate()
            .all(|(slot, machine)| machine.id.get() as usize == slot + 1);
    if let Some(tiles) = tiles
        && slots.len() < machine_count
    {
        // A partial subset (such as machines with published write frames) can
        // connect callers to transitive callees through excluded bridge
        // machines. Compute SCC levels over the full module call graph and
        // project `slots` onto those levels so callers never land in wave 0
        // ahead of indirect callees.
        let mut rev_counts = vec![0u32; machine_count];
        let mut total_edges = 0usize;
        for caller_slot in 0..machine_count {
            for &callee in tiles.callees(caller_slot) {
                let callee_slot = callee as usize;
                if callee_slot < machine_count && callee_slot != caller_slot {
                    rev_counts[callee_slot] += 1;
                    total_edges += 1;
                }
            }
        }
        let mut rev_offsets = vec![0u32; machine_count + 1];
        let mut running = 0usize;
        for slot_index in 0..machine_count {
            rev_offsets[slot_index] = running as u32;
            running += rev_counts[slot_index] as usize;
        }
        rev_offsets[machine_count] = running as u32;
        let mut rev_edges = vec![0u32; total_edges];
        let mut cursors = rev_offsets[..machine_count].to_vec();
        for caller_slot in 0..machine_count {
            for &callee in tiles.callees(caller_slot) {
                let callee_slot = callee as usize;
                if callee_slot < machine_count && callee_slot != caller_slot {
                    let cursor = cursors[callee_slot] as usize;
                    rev_edges[cursor] = caller_slot as u32;
                    cursors[callee_slot] += 1;
                }
            }
        }
        let scheduled = vec![false; machine_count];
        let mut levels = vec![0usize; machine_count];
        recursive_call_order(&scheduled, &rev_offsets, &rev_edges, |component| {
            let mut level = 1;
            for &member in component {
                for &caller in
                    &rev_edges[rev_offsets[member] as usize..rev_offsets[member + 1] as usize]
                {
                    level = level.max(levels[caller as usize] + 1);
                }
            }
            for &member in component {
                levels[member] = level;
            }
        });
        let max_level = levels.iter().copied().max().unwrap_or(0);
        let mut groups = vec![Vec::new(); max_level];
        for &slot in slots {
            if slot < machine_count && levels[slot] > 0 {
                groups[levels[slot] - 1].push(slot);
            }
        }
        let mut waves = Vec::<Vec<usize>>::new();
        let mut non_empty_levels = groups
            .into_iter()
            .rev()
            .filter(|group| !group.is_empty())
            .peekable();
        while let Some(mut group) = non_empty_levels.next() {
            while !waves.is_empty()
                && group.len() < min_wave
                && let Some(next) = non_empty_levels
                    .next_if(|next| next.len() < min_wave && group.len() + next.len() <= max_wave)
            {
                group.extend(next);
            }
            if group.len() <= max_wave {
                waves.push(group);
                continue;
            }
            let width = group.len().div_ceil(group.len().div_ceil(max_wave));
            waves.extend(group.chunks(width).map(<[usize]>::to_vec));
        }
        return waves;
    }
    let mut in_subset = vec![u32::MAX; machine_count];
    for (local_idx, &slot) in slots.iter().enumerate() {
        if slot < machine_count {
            in_subset[slot] = local_idx as u32;
        }
    }
    let local_count = slots.len();
    let mut in_degree = vec![0u32; local_count];
    let mut rev_counts = vec![0u32; local_count];
    let mut edge_pairs: Vec<(u32, u32)> = Vec::new();
    let mut seen_callees: Vec<u32> = Vec::new();
    for (local_caller, &slot) in slots.iter().enumerate() {
        let Some(machine) = module.machines.get(slot) else {
            continue;
        };
        seen_callees.clear();
        let mut record = |callee_slot: usize| {
            let local_callee = in_subset[callee_slot];
            if local_callee != u32::MAX && local_callee as usize != local_caller {
                seen_callees.push(local_callee);
            }
        };
        if let Some(tiles) = tiles {
            for &callee in tiles.callees(slot) {
                record(callee as usize);
            }
        } else {
            let mut record_id = |id: MachineId| {
                let target = if dense_ids {
                    usize::try_from(id.get() - 1).ok()
                } else {
                    module.machine_position(id)
                };
                if let Some(target) = target.filter(|&target| target < machine_count) {
                    record(target);
                }
            };
            match bodies {
                ModuleBodies::Blocks => {
                    for call in machine.module_invocations() {
                        record_id(call.inputs.callee);
                    }
                }
                ModuleBodies::Slab { slab, spans } => {
                    if let Some(&span) = spans.get(slot) {
                        for op_row in slab.ops(span) {
                            if let Some(callee) = op_row.direct_callee(slab) {
                                record_id(callee);
                            }
                        }
                        for block_row in slab.blocks(span) {
                            let term_row = slab.terminator(block_row);
                            if term_row.term_tag().is_some() {
                                if let Some(callee) = term_row.direct_callee(slab) {
                                    record_id(callee);
                                }
                                term_row.visit_cleanup_callees(slab, &mut record_id);
                            }
                        }
                    }
                }
            }
        }
        if seen_callees.len() > 1 {
            seen_callees.sort_unstable();
            seen_callees.dedup();
        }
        in_degree[local_caller] = seen_callees.len() as u32;
        for &local_callee in &seen_callees {
            rev_counts[local_callee as usize] += 1;
            edge_pairs.push((local_callee, local_caller as u32));
        }
    }
    let mut rev_offsets = vec![0u32; local_count + 1];
    let mut total_edges = 0usize;
    for index in 0..local_count {
        rev_offsets[index] = total_edges as u32;
        total_edges += rev_counts[index] as usize;
    }
    rev_offsets[local_count] = total_edges as u32;
    let mut rev_edges = vec![0u32; total_edges];
    let mut cursors = rev_offsets[..local_count].to_vec();
    for (callee, caller) in edge_pairs {
        let cursor = cursors[callee as usize] as usize;
        rev_edges[cursor] = caller;
        cursors[callee as usize] += 1;
    }
    let mut scheduled = vec![false; local_count];
    if tiles.is_some() {
        // The SCC walk completes callers first. Assign the entire component
        // one level beyond its deepest external caller, then reverse levels.
        // Members of a cycle cannot be ordered relative to each other.
        let mut levels = vec![0usize; local_count];
        recursive_call_order(&scheduled, &rev_offsets, &rev_edges, |component| {
            let mut level = 1;
            for &member in component {
                for &caller in
                    &rev_edges[rev_offsets[member] as usize..rev_offsets[member + 1] as usize]
                {
                    level = level.max(levels[caller as usize] + 1);
                }
            }
            for &member in component {
                levels[member] = level;
            }
        });
        let mut groups = vec![Vec::new(); levels.iter().copied().max().unwrap_or(0)];
        for (&slot, level) in slots.iter().zip(levels) {
            groups[level - 1].push(slot);
        }
        let mut waves = Vec::<Vec<usize>>::new();
        let mut levels = groups.into_iter().rev().peekable();
        while let Some(mut group) = levels.next() {
            // Never pull a wide level into a sparse tail, even when there
            // is room left in the current eviction batch.
            // Publish the deepest callees (including recursive leaves) before
            // planning their first callers against the resulting contracts.
            while !waves.is_empty()
                && group.len() < min_wave
                && let Some(next) = levels
                    .next_if(|next| next.len() < min_wave && group.len() + next.len() <= max_wave)
            {
                group.extend(next);
            }
            if group.len() <= max_wave {
                waves.push(group);
                continue;
            }
            // Balance the last batch too, so 513 siblings don't leave one alone.
            let width = group.len().div_ceil(group.len().div_ceil(max_wave));
            waves.extend(group.chunks(width).map(<[usize]>::to_vec));
        }
        return waves;
    }
    let mut ready: Vec<usize> = (0..local_count)
        .filter(|&index| in_degree[index] == 0)
        .collect();
    let mut next_ready: Vec<usize> = Vec::new();
    let mut waves: Vec<Vec<usize>> = Vec::new();
    let mut scheduled_count = 0usize;
    while scheduled_count < local_count {
        let blocked = ready.is_empty();
        if blocked {
            // Every remaining caller reaches a cycle. A low slot number alone
            // does not make it safe to start there: it could force the entire
            // remaining call chain into the first wave.
            ready = recursive_call_order(&scheduled, &rev_offsets, &rev_edges, |_| {});
        }
        next_ready.clear();

        for &local_index in &ready {
            if scheduled[local_index] {
                continue;
            }
            scheduled[local_index] = true;
            scheduled_count += 1;
            if waves.is_empty() || waves[waves.len() - 1].len() >= max_wave {
                waves.push(Vec::with_capacity(
                    max_wave.min(local_count - scheduled_count + 1),
                ));
            }
            waves
                .last_mut()
                .expect("wave created above")
                .push(slots[local_index]);
            if blocked {
                continue;
            }
            let start = rev_offsets[local_index] as usize;
            let end = rev_offsets[local_index + 1] as usize;
            for &caller in &rev_edges[start..end] {
                let caller_index = caller as usize;
                if !scheduled[caller_index] && in_degree[caller_index] > 0 {
                    in_degree[caller_index] -= 1;
                    if in_degree[caller_index] == 0 {
                        next_ready.push(caller_index);
                    }
                }
            }
        }
        if next_ready.len() > 1 && !next_ready.is_sorted() {
            next_ready.sort_unstable();
        }
        std::mem::swap(&mut ready, &mut next_ready);
    }
    waves
}

/// Path-based SCC traversal of the remaining callee-to-caller edges. Roots
/// are positions in the active stack. A back edge joins all intervening
/// components. Reversing the completed components puts callees first.
fn recursive_call_order(
    scheduled: &[bool],
    offsets: &[u32],
    callers: &[u32],
    mut on_component: impl FnMut(&[usize]),
) -> Vec<usize> {
    let mut complete = scheduled.to_vec();
    let mut positions = vec![usize::MAX; scheduled.len()];
    let mut active = Vec::new();
    let mut roots = Vec::new();
    let mut visits = Vec::new();
    let mut order = Vec::new();
    for start in (0..scheduled.len()).rev() {
        if complete[start] {
            continue;
        }
        visits.push((start, offsets[start] as usize));
        while let Some((member, edge)) = visits.last_mut() {
            let slot = *member;
            if positions[slot] == usize::MAX {
                positions[slot] = active.len();
                roots.push(active.len());
                active.push(slot);
            }
            if *edge < offsets[slot + 1] as usize {
                let caller = callers[*edge] as usize;
                *edge += 1;
                if complete[caller] {
                    continue;
                }
                if positions[caller] == usize::MAX {
                    visits.push((caller, offsets[caller] as usize));
                } else {
                    while roots.last().is_some_and(|&root| root > positions[caller]) {
                        roots.pop();
                    }
                }
                continue;
            }
            visits.pop();
            let root = positions[slot];
            if roots.last() == Some(&root) {
                roots.pop();
                // Keep input order within a cycle, including when it spans waves.
                on_component(&active[root..]);
                active[root..].sort_unstable();
                for member in active.drain(root..).rev() {
                    complete[member] = true;
                    order.push(member);
                }
            }
        }
    }
    order.reverse();
    order
}

/// Compute selected frames in bounded call-graph waves. Shared storage
/// remains available to subsequent passes on warm modules.
pub fn inferred_published_write_frames_for_in(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    _selected_operations: impl Iterator<Item = MachineId>,
    include: &(impl Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames(analyses, include, &|_| Ok(()))
}

/// Slab-backed twin of [`inferred_published_write_frames_for_in`] reusing
/// prebuilt indices from `analyses` while reading bodies directly from `(slab, spans)`.
pub fn inferred_published_write_frames_for_in_slab(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    _selected_operations: impl Iterator<Item = MachineId>,
    include: &(impl Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames_slab_with_analyses(
        analyses,
        slab,
        spans,
        &|_, machine| include(machine),
        &|_| Ok(()),
    )
}

fn derive_write_frames(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    include: &(impl Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
    unreadable: &impl Fn(DescriptorGraphError) -> Result<(), WriteFrameError>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    let module = analyses.module();
    let mut frames = IdTable::default();
    let mut included_slots = Vec::new();
    for (slot, machine) in module.machines.iter().enumerate() {
        if frames.push(None) != machine.id {
            return Err(WriteFrameError::at(
                machine.id,
                "write-frame machines are not at their declared positions",
            ));
        }
        if include(machine) {
            included_slots.push(slot);
        }
    }
    if included_slots.is_empty() {
        return Ok(frames);
    }
    if analyses.write_frames_only() && included_slots.len() < module.machines.len() {
        analyses.validate_write_frame_targets(WRITE_FRAME_WAVE_MACHINES, unreadable)?;
    }
    let mut checked_provider_slots: Vec<bool> = Vec::new();
    let mut checked_provider_count = 0usize;
    if !analyses.write_frames_only() && !module.interfaces.provider_selections.is_empty() {
        let checked_ids = analyses.boundary_providers().checked_provider_ids();
        if !checked_ids.is_empty() {
            checked_provider_slots = vec![false; module.machines.len()];
            for (slot, machine) in module.machines.iter().enumerate() {
                if analyses
                    .tile_summary(slot)
                    .is_some_and(|summary| !summary.has_boundary())
                {
                    continue;
                }
                if machine.operations().any(|operation| {
                    matches!(
                        &operation.kind,
                        terminal_psi::OperationKind::BoundaryCall { boundary, .. }
                            if checked_ids.binary_search(boundary).is_ok()
                    ) && matches!(
                        crate::descriptor_results::boundary_calls::boundary_call_write_effect_for_row_indexed_with_providers(
                            module,
                            analyses.types(),
                            analyses.unsafe_write_services(),
                            Some(analyses.boundary_providers()),
                            machine,
                            operation,
                            true,
                            |place| machine.structural_place_type(place),
                        ),
                        crate::descriptor_results::ProviderWriteEffect::CheckedProvider(_)
                    )
                }) {
                    checked_provider_slots[slot] = true;
                    checked_provider_count += 1;
                }
            }
        }
    }
    let stale_count = analyses.mark_stale_write_frame_slots(&mut checked_provider_slots);
    checked_provider_count += stale_count;
    if !analyses.write_frames_only()
        && analyses.has_no_dynamic_calls()
        && analyses.tiles().get(0).is_some()
    {
        analyses.seed_pure_scalar_tile_summaries();
        let mut remaining_slots = Vec::with_capacity(included_slots.len());
        for slot in included_slots {
            if !checked_provider_slots.get(slot).copied().unwrap_or(false)
                && analyses
                    .tile_summary(slot)
                    .is_some_and(crate::module_analyses::MachineSummary::is_pure_scalar_tile)
            {
                let identity = module.machines[slot].id;
                *frames.get_mut(identity).ok_or_else(|| {
                    WriteFrameError::at(identity, "write-frame owner disappeared")
                })? = Some(Vec::new());
            } else {
                remaining_slots.push(slot);
            }
        }
        included_slots = remaining_slots;
        if included_slots.is_empty() {
            return Ok(frames);
        }
    }
    let waves = if analyses.tiles().get(0).is_some() {
        analyses
            .tiles()
            .descriptor_waves(module, &included_slots, WRITE_FRAME_WAVE_MACHINES)
    } else {
        bottom_up_slot_waves(module, &included_slots, WRITE_FRAME_WAVE_MACHINES)
    };
    let mut affected_summaries = (checked_provider_count > 0)
        .then(|| crate::descriptors::dataflow::ModuleSummaries::for_replaced_rows(module));
    let mut override_cache = (checked_provider_count > 0)
        .then(|| crate::module_analyses::WriteFrameOverrideCache::new(module.machines.len()));
    let standalone_partial = checked_provider_count == 0
        && included_slots.len() < module.machines.len()
        && analyses.tiles().get(0).is_none();
    if standalone_partial {
        // Standalone partial queries borrow their input cache. Keep all rows
        // through the last wave, then return only the temporary workspace.
        let input = analyses.warm_borrowed_storage_slots();
        let rows = analyses.borrowed_storage_write_frame_rows_for(&included_slots, unreadable)?;
        infer_shared_frames(analyses, &rows, waves, &mut frames)?;
        let crate::DescriptorRows::Shared { mut members, .. } = rows else {
            unreachable!("write-frame closures use the shared row family")
        };
        members.retain(|&slot| !input[slot]);
        if !members.is_empty() {
            analyses.evict_borrowed_storage_slots(&members);
        }
        return Ok(frames);
    }
    let mut evictor = WaveSlotEvictor::from_waves(module, analyses.tiles(), &waves);
    let large_module = module.machines.len() > 16_384;
    for (wave_index, wave_slots) in waves.into_iter().enumerate() {
        if checked_provider_count == 0 {
            let shared_rows =
                analyses.borrowed_storage_write_frame_rows_for(&wave_slots, unreadable)?;
            infer_shared_frames(
                analyses,
                &shared_rows,
                std::iter::once(wave_slots.clone()),
                &mut frames,
            )?;
        } else {
            let affected_summaries_ref = affected_summaries
                .as_ref()
                .expect("affected summaries prepared for hybrid write frames");
            let cache_ref = override_cache
                .as_ref()
                .expect("override cache prepared for hybrid write frames");
            let hybrid = analyses.hybrid_write_frame_rows(
                &wave_slots,
                &checked_provider_slots,
                cache_ref,
                unreadable,
            )?;
            let shared_for_unaffected = hybrid.shared_rows();
            let new_analyses = || {
                let shared_analysis = analyses.analysis(
                    crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                    &shared_for_unaffected,
                );
                let mut hybrid_analysis = DescriptorAnalysis::with_type_index(
                    analyses,
                    hybrid.view(),
                    crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                );
                if let Some(summaries) = analyses.borrowed_storage_summaries() {
                    hybrid_analysis.share_with_replaced_rows(
                        affected_summaries_ref,
                        crate::descriptors::dataflow::engine::ReplacedRows {
                            slots: analyses.machine_slots(),
                            affected: hybrid.affected_slice(),
                            original: summaries,
                        },
                    );
                }
                (shared_analysis, hybrid_analysis)
            };
            let frame_of = |machine: &terminal_psi::TerminalMachine,
                            analysis: &mut DescriptorAnalysis<'_>| {
                let frame = machine_write_frame(machine, analysis)
                    .map_err(|detail| WriteFrameError::at(machine.id, detail));
                analysis.release_storage_snapshots();
                frame.map(|frame| (machine.id, frame))
            };
            let infer = |worker: &mut Option<_>, slot: usize| {
                let machine = &module.machines[slot];
                let affected = hybrid.is_affected(slot);
                let summaries = if affected {
                    Some(affected_summaries_ref)
                } else {
                    analyses.borrowed_storage_summaries()
                };
                if publish_scalar_leaf(machine, hybrid.view(), summaries) {
                    return Ok((machine.id, Some(Vec::new())));
                }
                let (shared_analysis, hybrid_analysis) = worker.get_or_insert_with(new_analyses);
                if affected {
                    frame_of(machine, hybrid_analysis)
                } else {
                    frame_of(machine, shared_analysis)
                }
            };
            for result in crate::ordered_work::map_in_order(wave_slots.clone(), || None, infer) {
                let (identity, frame) = result?;
                *frames.get_mut(identity).ok_or_else(|| {
                    WriteFrameError::at(identity, "write-frame owner disappeared")
                })? = frame;
            }
        }
        let evicted = evictor.finish_wave_with_overrides(
            analyses,
            &wave_slots,
            override_cache.as_mut(),
            affected_summaries.as_mut(),
        );
        if large_module && (evicted >= 2048 || (evicted > 0 && wave_index % 8 == 0)) {
            crate::ordered_work::purge_phase_memory();
        }
    }
    drop(override_cache);
    drop(affected_summaries);
    if large_module {
        analyses.evict_descriptor_rows();
        crate::ordered_work::purge_phase_memory();
    }
    Ok(frames)
}

fn infer_shared_frames(
    analyses: &crate::ModuleAnalyses<'_>,
    shared_rows: &crate::DescriptorRows<'_>,
    waves: impl IntoIterator<Item = Vec<usize>>,
    frames: &mut IdTable<MachineId, terminal_psi::PublishedWriteFrame>,
) -> Result<(), WriteFrameError> {
    let module = analyses.module();
    let mut serial_worker = None;
    let new_analysis = || {
        analyses.analysis(
            crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
            shared_rows,
        )
    };
    let infer = |worker: &mut Option<_>, slot: usize| {
        let machine = &module.machines[slot];
        if publish_scalar_leaf(
            machine,
            shared_rows.view(),
            analyses.borrowed_storage_summaries(),
        ) {
            return Ok((machine.id, Some(Vec::new())));
        }
        let analysis = worker.get_or_insert_with(new_analysis);
        let result = machine_write_frame(machine, analysis)
            .map_err(|detail| WriteFrameError::at(machine.id, detail));
        analysis.release_storage_snapshots();
        result.map(|frame| (machine.id, frame))
    };
    for wave_slots in waves {
        let results = if crate::ordered_work::workers_for(wave_slots.len()) == 1 {
            wave_slots
                .into_iter()
                .map(|slot| infer(&mut serial_worker, slot))
                .collect()
        } else {
            crate::ordered_work::map_in_order(wave_slots, || None, infer)
        };
        for result in results {
            let (identity, frame) = result?;
            *frames
                .get_mut(identity)
                .ok_or_else(|| WriteFrameError::at(identity, "write-frame owner disappeared"))? =
                frame;
        }
    }
    Ok(())
}

// Frame inference checked every machine ID against its table position before reading bodies.
fn frame_owner(
    module: &terminal_psi::TerminalModule,
    id: MachineId,
) -> Result<&terminal_psi::TerminalMachine, WriteFrameError> {
    usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| module.machines.get(position))
        .filter(|machine| machine.id == id)
        .ok_or_else(|| WriteFrameError::at(id, "write frame has no source machine"))
}

fn publish_scalar_leaf(
    machine: &terminal_psi::TerminalMachine,
    rows: crate::DescriptorRowView<'_>,
    summaries: Option<&crate::descriptors::dataflow::ModuleSummaries<'_>>,
) -> bool {
    publish_scalar_leaf_with_check(machine, rows, summaries, scalar_leaf(machine))
}

fn publish_scalar_leaf_slab(
    machine: &terminal_psi::TerminalMachine,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
    rows: crate::DescriptorRowView<'_>,
    summaries: Option<&crate::descriptors::dataflow::ModuleSummaries<'_>>,
) -> bool {
    publish_scalar_leaf_with_check(
        machine,
        rows,
        summaries,
        scalar_leaf_slab(machine, slab, span),
    )
}

fn publish_scalar_leaf_with_check(
    machine: &terminal_psi::TerminalMachine,
    rows: crate::DescriptorRowView<'_>,
    summaries: Option<&crate::descriptors::dataflow::ModuleSummaries<'_>>,
    is_leaf: bool,
) -> bool {
    use crate::descriptors::dataflow::module_summaries::CalleeWriteFrameMeta;
    if !is_leaf {
        return false;
    }
    let Some(row) = rows.find(machine.id) else {
        return false;
    };
    if let Some(summaries) = summaries {
        summaries.publish_precise_write_frame(
            machine.id,
            std::sync::Arc::new(Some(Vec::new())),
            CalleeWriteFrameMeta::from_machine(row),
        );
    }
    true
}

fn scalar_leaf_slab(
    machine: &terminal_psi::TerminalMachine,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
) -> bool {
    use semantic_vocabulary::ScalarType;
    let [block_row] = slab.blocks(span) else {
        return false;
    };
    let fields = slab.block_fields(span, 0);
    let ops = slab.block_ops(block_row);
    if machine.entry != fields.id
        || machine.assembly_verbatim
        || fields.assembly_exit.is_some()
        || !machine.structural_parameters.is_empty()
        || !machine.structural_places.is_empty()
        || !fields.structural_parameters.is_empty()
        || !fields.parameters.is_empty()
        || !machine.erased_scalar_formals.is_empty()
        || !fields.erased_scalar_formals.is_empty()
        || machine.parameters.len() > 16
        || ops.len() > 64
        || !machine
            .parameters
            .iter()
            .all(|parameter| match parameter.scalar_type {
                ScalarType::Integer(_)
                | ScalarType::UnsizedBoolean
                | ScalarType::BooleanBits(_)
                | ScalarType::IeeeFloat(_) => true,
                ScalarType::Callable(_) => false,
            })
    {
        return false;
    }
    let term_row = slab.terminator(block_row);
    let returns_directly = match term_row.term_tag() {
        Some(TermTag::Return | TermTag::ReturnUnit) => term_row.aux_b == 0,
        Some(
            TermTag::EliminateEmpty
            | TermTag::InvokeNoNormal
            | TermTag::ExternalCompletion
            | TermTag::Jump
            | TermTag::Conditional
            | TermTag::StructuralCase
            | TermTag::ReturnStructural
            | TermTag::Crash
            | TermTag::PrivilegeExit,
        )
        | None => false,
    };
    returns_directly
        && ops
            .iter()
            .all(|row| row.result_kind == 1 && row.op_tag().is_some_and(scalar_op_tag))
}

fn scalar_op_tag(tag: OpTag) -> bool {
    match tag {
        OpTag::IntegerConstant
        | OpTag::BooleanConstant
        | OpTag::IeeeFloatConstant
        | OpTag::FloatResultPolicy
        | OpTag::IeeeFloatCompare
        | OpTag::NearestIeeeFloatFusedMultiplyAdd
        | OpTag::BooleanNot
        | OpTag::BooleanEqual
        | OpTag::IntegerEqual
        | OpTag::IntegerLessThan
        | OpTag::IntegerLessOrEqual
        | OpTag::IntegerBitwiseNot
        | OpTag::IntegerBitOp
        | OpTag::IntegerWiden
        | OpTag::IntegerExactCast
        | OpTag::IntegerBitwiseAnd
        | OpTag::IntegerBitwiseOr
        | OpTag::IntegerBitwiseXor
        | OpTag::WrappingIntegerShiftLeft
        | OpTag::WrappingIntegerShiftRight
        | OpTag::ExactIntegerShiftLeft
        | OpTag::ExactIntegerShiftRight
        | OpTag::ExactIntegerAdd
        | OpTag::ExactIntegerSubtract
        | OpTag::ExactIntegerMultiply
        | OpTag::ExactIntegerDivide
        | OpTag::ExactIntegerRemainder
        | OpTag::WrappingIntegerDivide
        | OpTag::WrappingIntegerRemainder
        | OpTag::SaturatingIntegerDivide
        | OpTag::SaturatingIntegerRemainder
        | OpTag::WrappingIntegerAdd
        | OpTag::SaturatingIntegerAdd
        | OpTag::WrappingIntegerSubtract
        | OpTag::SaturatingIntegerSubtract
        | OpTag::WrappingIntegerMultiply
        | OpTag::SaturatingIntegerMultiply
        | OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary => true,
        OpTag::CpuSupports
        | OpTag::ActivateTaskRegister
        | OpTag::ReadTaskRegister
        | OpTag::ReloadSegmentDescriptors
        | OpTag::ReadSegmentSelector
        | OpTag::ReadScalarApplication
        | OpTag::EstablishNativeCodeLayout
        | OpTag::MachineAddress
        | OpTag::BorrowAt
        | OpTag::UpgradeMutability
        | OpTag::StorageAddress
        | OpTag::StorageAlignment
        | OpTag::FixedArrayLength
        | OpTag::GlobalDescriptorTable
        | OpTag::FxState
        | OpTag::EstablishAccessReference
        | OpTag::EstablishReference
        | OpTag::ReleaseReference
        | OpTag::EstablishScalarArray
        | OpTag::EstablishActivationClaim
        | OpTag::ReleaseActivationClaim
        | OpTag::SplitActivationClaim
        | OpTag::MergeActivationClaim
        | OpTag::EstablishStructuralArray
        | OpTag::EstablishZeroedStructural
        | OpTag::EstablishStructuralLocal
        | OpTag::EstablishPrimitiveLocal
        | OpTag::PrimitiveScalarRead
        | OpTag::StructuralByteSequenceFieldLength
        | OpTag::StructuralByteSequenceFieldByteStore
        | OpTag::WriteOnlyPrimitiveStore
        | OpTag::ByteSequenceStore
        | OpTag::StructuralByteSequenceFieldStore
        | OpTag::StructuralByteViewFieldStore
        | OpTag::StructuralByteSequenceFieldRead
        | OpTag::StructuralScalarFieldStore
        | OpTag::MoveStructuralField
        | OpTag::StoreStructuralField
        | OpTag::EstablishScalarCase
        | OpTag::EstablishStructuralCase
        | OpTag::StructuralCaseMembership
        | OpTag::MoveStructuralValue
        | OpTag::DecomposeStructuralValue
        | OpTag::TransformContent
        | OpTag::StructuralLeafCopy
        | OpTag::StructuralCaseLeafCopy
        | OpTag::EstablishByteSequenceConcatenation
        | OpTag::EstablishByteSequenceLiteral
        | OpTag::ByteSequenceLength
        | OpTag::ByteSequenceRead
        | OpTag::ByteSequenceWrite
        | OpTag::ByteSequenceSubslice
        | OpTag::ByteSequencePredicate
        | OpTag::ByteSequenceEqual
        | OpTag::EstablishElementView
        | OpTag::EstablishMutableElementView
        | OpTag::ElementViewLength
        | OpTag::ElementViewRead
        | OpTag::ElementViewSubslice
        | OpTag::ElementViewFixedArray
        | OpTag::ElementViewWrite
        | OpTag::EstablishTrivialAffineLocal
        | OpTag::EstablishRecord
        | OpTag::SelectMachine
        | OpTag::CallMachine
        | OpTag::Call
        | OpTag::CallUnit
        | OpTag::CallStructuralScalar
        | OpTag::CallStructural
        | OpTag::CallStructuralWithScalarArguments
        | OpTag::BoundaryCall
        | OpTag::PortWrite
        | OpTag::RegisterAccess
        | OpTag::ScalarRepresentationView
        | OpTag::ScalarStructuralField
        | OpTag::TrappingInteger
        | OpTag::AtomicAccess
        | OpTag::AtomicFence
        | OpTag::ScalarSelect
        | OpTag::ScalarClassify
        | OpTag::ScalarDeclassify
        | OpTag::ReclassifyStorage => false,
    }
}

fn slab_tracks_native_addresses(slab: &WaveBodySlab, spans: &[MachineBodySpan]) -> bool {
    spans.iter().any(|&span| {
        slab.ops(span)
            .iter()
            .any(|row| row.op_tag() == Some(OpTag::BorrowAt))
    })
}

fn validate_slab_declared_callees(
    module: &terminal_psi::TerminalModule,
    machine_slots: &crate::module_analyses::MachineSlots,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<(), WriteFrameError> {
    let mut missing: Option<MachineId> = None;
    let mut check_id = |target: MachineId| {
        if machine_slots.slot(target).is_none() {
            missing = Some(missing.map_or(target, |prior| prior.min(target)));
        }
    };
    for (slot, machine) in module.machines.iter().enumerate() {
        let Some(&span) = spans.get(slot) else {
            return Err(WriteFrameError::at(
                machine.id,
                "write-frame machine is outside the wave body slab",
            ));
        };
        for op_row in slab.ops(span) {
            if let Some(callee) = op_row.direct_callee(slab) {
                check_id(callee);
            }
        }
        for block_row in slab.blocks(span) {
            let term_row = slab.terminator(block_row);
            if term_row.term_tag().is_some() {
                if let Some(callee) = term_row.direct_callee(slab) {
                    check_id(callee);
                }
                term_row.visit_cleanup_callees(slab, &mut check_id);
            }
        }
    }
    if let Some(missing) = missing {
        return Err(WriteFrameError::at(
            missing,
            "write frame has no unique machine",
        ));
    }
    Ok(())
}

fn slab_sorted_roster(
    module: &terminal_psi::TerminalModule,
) -> Vec<&terminal_psi::TerminalMachine> {
    let mut roster: Vec<&terminal_psi::TerminalMachine> = module.machines.iter().collect();
    if roster.len() > 1 && !roster.is_sorted_by_key(|machine| machine.id) {
        roster.sort_unstable_by_key(|machine| machine.id);
    }
    roster
}

#[allow(clippy::too_many_arguments)]
fn adapt_write_frame_closure_slab(
    module: &terminal_psi::TerminalModule,
    roster: &[&terminal_psi::TerminalMachine],
    roots: &[usize],
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
    machine_slots: &crate::module_analyses::MachineSlots,
    zeroed_cases: &crate::module_analyses::ZeroedCases<'_>,
    unsafe_write_services: Option<[Option<semantic_vocabulary::ServiceId>; 2]>,
    boundary_providers: Option<&crate::module_analyses::BoundaryProviderIndex>,
    tracks_native: bool,
    unreadable: &impl Fn(DescriptorGraphError) -> Result<(), WriteFrameError>,
) -> Result<Vec<DescriptorMachine>, WriteFrameError> {
    let machine_count = module.machines.len();
    let mut visited = vec![false; machine_count];
    let mut worklist: Vec<usize> = Vec::with_capacity(roots.len());
    for &slot in roots {
        if slot < machine_count && !visited[slot] {
            visited[slot] = true;
            worklist.push(slot);
        }
    }
    let mut adapted: Vec<(usize, DescriptorMachine)> = Vec::with_capacity(worklist.len());
    let mut missing: Option<MachineId> = None;
    let mut cursor = 0usize;
    while cursor < worklist.len() {
        let slot = worklist[cursor];
        cursor += 1;
        let machine = &module.machines[slot];
        let Some(&span) = spans.get(slot) else {
            return Err(WriteFrameError::at(
                machine.id,
                "write-frame machine is outside the wave body slab",
            ));
        };
        match terminal_flow::adapt_slab_with_callee_spans(
            tracks_native,
            module,
            roster,
            machine,
            slab,
            span,
            spans,
            terminal_flow::RowPurpose::WriteFrame,
            &[],
            None,
            GenericCallInputs::default(),
            zeroed_cases,
            Some(machine_slots),
            unsafe_write_services,
            boundary_providers,
        ) {
            Ok(row) => {
                let mut push_callee = |id: MachineId| {
                    if let Some(callee_slot) = machine_slots.slot(id) {
                        if !visited[callee_slot] {
                            visited[callee_slot] = true;
                            worklist.push(callee_slot);
                        }
                    } else {
                        missing = Some(missing.map_or(id, |prior| prior.min(id)));
                    }
                };
                for (_, call) in row.known_invocations() {
                    match &call.target {
                        DescriptorInvocationTarget::Machine(callee)
                        | DescriptorInvocationTarget::PrepareWorker { worker: callee, .. } => {
                            push_callee(*callee);
                        }
                        DescriptorInvocationTarget::Public {
                            effects_machine,
                            realizations,
                            ..
                        } => {
                            if let Some(callee) = effects_machine {
                                push_callee(*callee);
                            }
                            for &callee in realizations.iter() {
                                push_callee(callee);
                            }
                        }
                        DescriptorInvocationTarget::Provider {
                            write_effect:
                                crate::descriptor_results::ProviderWriteEffect::CheckedProvider(callee),
                            ..
                        } => push_callee(*callee),
                        DescriptorInvocationTarget::Provider { .. } => {}
                    }
                }
                adapted.push((slot, row));
            }
            Err(DescriptorGraphError::MissingOrAmbiguousMachine(identity)) => {
                return Err(WriteFrameError::at(
                    identity,
                    "write frame has no unique machine",
                ));
            }
            Err(
                error @ (DescriptorGraphError::IncompleteMachine { .. }
                | DescriptorGraphError::InexactReferenceBacking { .. }),
            ) => unreadable(error)?,
        }
    }
    if let Some(identity) = missing {
        return Err(WriteFrameError::at(
            identity,
            "write frame has no unique machine",
        ));
    }
    if adapted.len() > 1 && !adapted.is_sorted_by_key(|(slot, _)| *slot) {
        adapted.sort_unstable_by_key(|(slot, _)| *slot);
    }
    Ok(adapted.into_iter().map(|(_, row)| row).collect())
}

#[allow(clippy::too_many_arguments)]
fn validate_slab_write_frame_targets(
    module: &terminal_psi::TerminalModule,
    roster: &[&terminal_psi::TerminalMachine],
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
    machine_slots: &crate::module_analyses::MachineSlots,
    zeroed_cases: &crate::module_analyses::ZeroedCases<'_>,
    unsafe_write_services: Option<[Option<semantic_vocabulary::ServiceId>; 2]>,
    boundary_providers: Option<&crate::module_analyses::BoundaryProviderIndex>,
    tracks_native: bool,
    unreadable: &impl Fn(DescriptorGraphError) -> Result<(), WriteFrameError>,
) -> Result<(), WriteFrameError> {
    let count = module.machines.len();
    let mut missing: Option<MachineId> = None;
    for slot in 0..count {
        let machine = &module.machines[slot];
        if machine.id.get() != slot as u64 + 1 {
            return Err(WriteFrameError::at(
                machine.id,
                "write-frame machines are not at their declared positions",
            ));
        }
        let Some(&span) = spans.get(slot) else {
            return Err(WriteFrameError::at(
                machine.id,
                "write-frame machine is outside the wave body slab",
            ));
        };
        match terminal_flow::adapt_slab_with_callee_spans(
            tracks_native,
            module,
            roster,
            machine,
            slab,
            span,
            spans,
            terminal_flow::RowPurpose::WriteFrame,
            &[],
            None,
            GenericCallInputs::default(),
            zeroed_cases,
            Some(machine_slots),
            unsafe_write_services,
            boundary_providers,
        ) {
            Ok(row) => {
                let mut check_callee = |callee: MachineId| {
                    if callee.get() > count as u64 {
                        missing = Some(missing.map_or(callee, |prior| prior.min(callee)));
                    }
                };
                for (_, call) in row.known_invocations() {
                    match &call.target {
                        DescriptorInvocationTarget::Machine(callee)
                        | DescriptorInvocationTarget::PrepareWorker { worker: callee, .. } => {
                            check_callee(*callee);
                        }
                        DescriptorInvocationTarget::Public {
                            effects_machine,
                            realizations,
                            ..
                        } => {
                            if let Some(callee) = effects_machine {
                                check_callee(*callee);
                            }
                            for &callee in realizations.iter() {
                                check_callee(callee);
                            }
                        }
                        DescriptorInvocationTarget::Provider {
                            write_effect:
                                crate::descriptor_results::ProviderWriteEffect::CheckedProvider(callee),
                            ..
                        } => check_callee(*callee),
                        DescriptorInvocationTarget::Provider { .. } => {}
                    }
                }
            }
            Err(DescriptorGraphError::MissingOrAmbiguousMachine(identity)) => {
                return Err(WriteFrameError::at(
                    identity,
                    "write frame has no unique machine",
                ));
            }
            Err(
                error @ (DescriptorGraphError::IncompleteMachine { .. }
                | DescriptorGraphError::InexactReferenceBacking { .. }),
            ) => unreadable(error)?,
        }
    }
    if let Some(identity) = missing {
        return Err(WriteFrameError::at(
            identity,
            "write frame has no unique machine",
        ));
    }
    Ok(())
}

fn derive_write_frames_slab_standalone(
    module: &terminal_psi::TerminalModule,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
    include: &(impl Fn(usize, &terminal_psi::TerminalMachine) -> bool + Sync),
    unreadable: &impl Fn(DescriptorGraphError) -> Result<(), WriteFrameError>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    let machine_slots = crate::module_analyses::MachineSlots::new(module).map_err(|error| {
        WriteFrameError::at(error.machine(), "write frame has no unique machine")
    })?;
    validate_slab_declared_callees(module, &machine_slots, slab, spans)?;
    let types =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
    let zeroed_cases = crate::module_analyses::ZeroedCases::new(&module.types.structural_types);
    let boundary_providers =
        crate::module_analyses::BoundaryProviderIndex::new(module, &machine_slots);
    derive_write_frames_slab_core(
        module,
        &types,
        &machine_slots,
        &zeroed_cases,
        None,
        Some(&boundary_providers),
        true,
        slab,
        spans,
        include,
        unreadable,
    )
}

fn derive_write_frames_slab_with_analyses(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
    include: &(impl Fn(usize, &terminal_psi::TerminalMachine) -> bool + Sync),
    unreadable: &impl Fn(DescriptorGraphError) -> Result<(), WriteFrameError>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    let module = analyses.module();
    let machine_slots = analyses.machine_slots();
    validate_slab_declared_callees(module, machine_slots, slab, spans)?;
    let zeroed_cases = crate::module_analyses::ZeroedCases::new(&module.types.structural_types);
    derive_write_frames_slab_core(
        module,
        analyses.types(),
        machine_slots,
        &zeroed_cases,
        Some(analyses.unsafe_write_services()),
        Some(analyses.boundary_providers()),
        analyses.write_frames_only(),
        slab,
        spans,
        include,
        unreadable,
    )
}

#[allow(clippy::too_many_arguments)]
fn derive_write_frames_slab_core(
    module: &terminal_psi::TerminalModule,
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine_slots: &crate::module_analyses::MachineSlots,
    zeroed_cases: &crate::module_analyses::ZeroedCases<'_>,
    unsafe_write_services: Option<[Option<semantic_vocabulary::ServiceId>; 2]>,
    boundary_providers: Option<&crate::module_analyses::BoundaryProviderIndex>,
    validate_all_targets: bool,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
    include: &(impl Fn(usize, &terminal_psi::TerminalMachine) -> bool + Sync),
    unreadable: &impl Fn(DescriptorGraphError) -> Result<(), WriteFrameError>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    let mut frames = IdTable::default();
    let mut included_slots = Vec::new();
    for (slot, machine) in module.machines.iter().enumerate() {
        if frames.push(None) != machine.id {
            return Err(WriteFrameError::at(
                machine.id,
                "write-frame machines are not at their declared positions",
            ));
        }
        if include(slot, machine) {
            included_slots.push(slot);
        }
    }
    if included_slots.is_empty() {
        return Ok(frames);
    }
    let roster = slab_sorted_roster(module);
    let tracks_native = slab_tracks_native_addresses(slab, spans);
    if validate_all_targets && included_slots.len() < module.machines.len() {
        validate_slab_write_frame_targets(
            module,
            &roster,
            slab,
            spans,
            machine_slots,
            zeroed_cases,
            unsafe_write_services,
            boundary_providers,
            tracks_native,
            unreadable,
        )?;
    }
    let waves = bottom_up_slot_waves_slab(
        module,
        &included_slots,
        WRITE_FRAME_WAVE_MACHINES,
        slab,
        spans,
    );
    let summaries = crate::descriptors::dataflow::ModuleSummaries::for_replaced_rows(module);
    for wave_slots in waves {
        let rows = adapt_write_frame_closure_slab(
            module,
            &roster,
            &wave_slots,
            slab,
            spans,
            machine_slots,
            zeroed_cases,
            unsafe_write_services,
            boundary_providers,
            tracks_native,
            unreadable,
        )?;
        let row_view = crate::DescriptorRowView::from(rows.as_slice());
        let new_analysis = || {
            let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots_indexed(
                &module.types.structural_types,
                type_index,
                row_view,
            );
            analysis.share_summaries(&summaries, &[]);
            analysis
        };
        let mut serial_worker = None;
        let infer = |worker: &mut Option<_>, slot: usize| {
            let machine = &module.machines[slot];
            let span = spans[slot];
            if publish_scalar_leaf_slab(machine, slab, span, row_view, Some(&summaries)) {
                return Ok((machine.id, Some(Vec::new())));
            }
            let analysis = worker.get_or_insert_with(new_analysis);
            let result = machine_write_frame(machine, analysis)
                .map_err(|detail| WriteFrameError::at(machine.id, detail));
            analysis.release_storage_snapshots();
            result.map(|frame| (machine.id, frame))
        };
        let results = if crate::ordered_work::workers_for(wave_slots.len()) == 1 {
            wave_slots
                .into_iter()
                .map(|slot| infer(&mut serial_worker, slot))
                .collect()
        } else {
            crate::ordered_work::map_in_order(wave_slots, || None, infer)
        };
        for result in results {
            let (identity, frame) = result?;
            *frames
                .get_mut(identity)
                .ok_or_else(|| WriteFrameError::at(identity, "write-frame owner disappeared"))? =
                frame;
        }
    }
    Ok(frames)
}

// Tile masks do not cover every external effect. Bound both scans so the
// proof has constant cost even for large bodies. Row admission still checks
// scalar declarations and rejects unreadable bodies before publication.
fn scalar_leaf(machine: &terminal_psi::TerminalMachine) -> bool {
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{OperationResult, Terminator};
    let [block] = &machine.blocks[..] else {
        return false;
    };
    if machine.entry != block.id
        || machine.assembly_verbatim
        || block.assembly_exit.is_some()
        || !machine.structural_parameters.is_empty()
        || !machine.structural_places.is_empty()
        || !block.structural_parameters.is_empty()
        || !block.parameters.is_empty()
        || !machine.erased_scalar_formals.is_empty()
        || !block.erased_scalar_formals.is_empty()
        || machine.parameters.len() > 16
        || block.operations.len() > 64
        || !machine
            .parameters
            .iter()
            .all(|parameter| match parameter.scalar_type {
                ScalarType::Integer(_)
                | ScalarType::UnsizedBoolean
                | ScalarType::BooleanBits(_)
                | ScalarType::IeeeFloat(_) => true,
                ScalarType::Callable(_) => false,
            })
    {
        return false;
    }
    let returns_directly = match &block.terminator {
        Terminator::Return {
            cleanup_actions, ..
        }
        | Terminator::ReturnUnit {
            cleanup_actions, ..
        } => cleanup_actions.is_empty(),
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Jump { .. }
        | Terminator::Conditional { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => false,
    };
    returns_directly
        && block.operations.iter().all(|operation| {
            matches!(operation.result, OperationResult::Scalar(_))
                && scalar_operation(&operation.kind)
        })
}

fn scalar_operation(kind: &terminal_psi::OperationKind) -> bool {
    use terminal_psi::OperationKind;
    match kind {
        OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. }
        | OperationKind::ExactIntegerAdd { .. }
        | OperationKind::ExactIntegerSubtract { .. }
        | OperationKind::ExactIntegerMultiply { .. }
        | OperationKind::ExactIntegerDivide { .. }
        | OperationKind::ExactIntegerRemainder { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerTernary { .. }
        | OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. } => true,
        OperationKind::CpuSupports { .. }
        | OperationKind::ActivateTaskRegister { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::BorrowAt { .. }
        | OperationKind::UpgradeMutability { .. }
        | OperationKind::StorageAddress { .. }
        | OperationKind::StorageAlignment { .. }
        | OperationKind::FixedArrayLength { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::EstablishAccessReference { .. }
        | OperationKind::EstablishReference { .. }
        | OperationKind::ReleaseReference { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::WriteOnlyPrimitiveStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::StoreStructuralField { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::MoveStructuralValue { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::TransformContent { .. }
        | OperationKind::StructuralLeafCopy { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::ByteSequenceLength { .. }
        | OperationKind::ByteSequenceRead { .. }
        | OperationKind::ByteSequenceWrite { .. }
        | OperationKind::ByteSequenceSubslice { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::EstablishElementView { .. }
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::ElementViewRead { .. }
        | OperationKind::ElementViewSubslice { .. }
        | OperationKind::ElementViewFixedArray { .. }
        | OperationKind::ElementViewWrite { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::EstablishRecord { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::Call { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicAccess { .. }
        | OperationKind::AtomicFence { .. }
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. } => false,
    }
}

fn machine_write_frame(
    machine: &terminal_psi::TerminalMachine,
    analysis: &mut DescriptorAnalysis<'_>,
) -> Result<terminal_psi::PublishedWriteFrame, &'static str> {
    use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;

    // Row admission has already refused every unreadable owner that
    // claims a frame. During inference an unreadable body must retain
    // the conservative ceiling, never a claim of zero writes.
    if !analysis.has_machine(machine.id) {
        return Ok(None);
    }
    let Some(written) = analysis.write_frame(machine.id)? else {
        return Ok(None);
    };
    let mut paths = Vec::with_capacity(written.len());
    for target in written {
        use crate::descriptors::dataflow::StorageWriteTarget;
        let StorageWriteTarget::Storage(region) = target else {
            let StorageWriteTarget::NativeAddress(formal) = target else {
                return Ok(None);
            };
            let ordinal = translate_native_formal(machine, formal)?;
            paths.push((ordinal, Vec::new()));
            continue;
        };
        let mut parameters = machine
            .structural_parameters
            .iter()
            .enumerate()
            .filter(|(_, parameter)| parameter.place == region.root);
        let (position, _) = parameters
            .next()
            .ok_or("write frame names storage outside its structural formals")?;
        if parameters.next().is_some() {
            return Err("write frame has an ambiguous structural formal");
        }
        let position = u32::try_from(position)
            .map_err(|_| "write-frame formal ordinal cannot be represented")?;
        let mut fields = Vec::with_capacity(region.path.len());
        for segment in &region.path {
            let DescriptorPathSegment::Field(field) = segment else {
                return Err("published write frame contains a non-field step");
            };
            fields.push(*field);
        }
        paths.push((position, fields));
    }
    if paths.len() > 1 && !paths.is_sorted_by(|left, right| left < right) {
        paths.sort_unstable();
        paths.dedup();
    }
    Ok(Some(paths))
}

/// Convert one module-local `(formal_ordinal, field_ids)` write path to a
/// portable identity independent of module-local numbering.
pub fn portable_write_path(
    module: &terminal_psi::TerminalModule,
    header: &terminal_psi::MachineContract,
    ordinal: u32,
    fields: &[semantic_vocabulary::StructuralFieldId],
) -> Result<terminal_psi::PortableWriteEntry, &'static str> {
    header.validate_parameter_order()?;
    let (kind, position) = header
        .write_formal(ordinal)
        .ok_or("a write frame's formal ordinal is out of range")?;
    let authored_parameter = header
        .parameter_order
        .iter()
        .enumerate()
        .filter(|(_, candidate)| **candidate == kind)
        .nth(position)
        .and_then(|(position, _)| u32::try_from(position).ok())
        .ok_or("a write frame's authored parameter position is unavailable")?;
    if kind == terminal_psi::BoundaryParameterKind::Scalar {
        if !fields.is_empty() {
            return Err("a native write frame cannot carry structural fields");
        }
        return Ok(terminal_psi::PortableWriteEntry::NativeAddress { authored_parameter });
    }
    let formal = &header.structural_parameters[position];
    let mut tip = Some(formal.structural_type);
    let mut portable_fields = Vec::with_capacity(fields.len());
    for (step, field) in fields.iter().enumerate() {
        let owner = terminal_psi::unique_structural_declaration(
            &module.types.structural_types,
            tip.ok_or("a write frame traverses a scalar leaf")?,
            &[],
        )
        .ok_or("a write frame's field owner is not unique")?;
        let candidates = owner
            .shape
            .direct_fields()
            .ok_or("a write frame names a field on a non-record type")?;
        let mut matching = candidates
            .iter()
            .filter(|candidate| candidate.id == *field && !candidate.relevance.is_erased());
        let member = matching
            .next()
            .ok_or("a write frame names a missing or erased field")?;
        if matching.next().is_some() {
            return Err("a write frame names an ambiguous field");
        }
        let owner_identity = module
            .identities
            .text(owner.identity)
            .filter(|text| !text.is_empty())
            .ok_or("a write frame's owner identity is missing")?;
        let field_identity = module
            .identities
            .text(member.identity)
            .filter(|text| !text.is_empty())
            .ok_or("a write frame's field identity is missing")?;
        portable_fields.push((
            std::sync::Arc::from(owner_identity),
            std::sync::Arc::from(field_identity),
        ));
        if step + 1 < fields.len() {
            tip = member.field_type.as_structural().or(member.inline_carrier);
        }
    }
    Ok(terminal_psi::PortableWriteEntry::Structural {
        authored_parameter,
        fields: portable_fields,
    })
}

/// Convert a machine contract's complete published write frame to a sorted,
/// deduplicated list of portable paths (`None` for the opaque ceiling).
pub fn portable_write_frame(
    module: &terminal_psi::TerminalModule,
    header: &terminal_psi::MachineContract,
) -> Result<Option<Vec<terminal_psi::PortableWriteEntry>>, &'static str> {
    let Some(written) = &header.published_writes else {
        return Ok(None);
    };
    if written.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let mut paths = Vec::with_capacity(written.len());
    for (ordinal, fields) in written {
        paths.push(portable_write_path(module, header, *ordinal, fields)?);
    }
    if paths.len() > 1 && !paths.is_sorted_by(|left, right| left < right) {
        paths.sort_unstable();
        paths.dedup();
    }
    Ok(Some(paths))
}

/// An internal helper publishes its original header. Its selected body must
/// commit that header and the complete portable write frame, including the
/// distinction between an opaque ceiling and a proven empty frame.
pub fn matches_helper_contract(
    module: &terminal_psi::TerminalModule,
    helper: &terminal_psi::TerminalCallbackApplication,
    body: &terminal_psi::TerminalMachine,
) -> bool {
    !helper.entry_admitted
        && helper.boundary.is_none()
        && body.declaration.as_ref() == Some(&helper.body)
        && portable_write_frame(module, &body.contract).is_ok_and(|frame| {
            terminal_psi::commit_published_write_frame(helper.published_contract, frame.as_deref())
                == helper.body.contract
        })
}

/// Convert a module-local write-frame dependency term to its portable form
/// for template commitment.
pub fn portable_write_frame_dependency(
    module: &terminal_psi::TerminalModule,
    header: &terminal_psi::MachineContract,
    dependency: &terminal_psi::ClosedWriteFrameDependency,
) -> Result<terminal_psi::PortableWriteFrameDependency, &'static str> {
    let Some(term) = dependency else {
        return Ok(None);
    };
    let mut concrete = term
        .concrete
        .iter()
        .map(|(formal, fields)| portable_write_path(module, header, *formal, fields))
        .collect::<Result<Vec<_>, _>>()?;
    if concrete.len() > 1 && !concrete.is_sorted_by(|left, right| left < right) {
        concrete.sort_unstable();
        concrete.dedup();
    }
    let mut parameters = term
        .parameters
        .iter()
        .map(|projection| match projection {
            terminal_psi::WriteFrameBinderMapping::Invoked { binder } => {
                Ok(terminal_psi::PortableWriteFrameMapping::Invoked { binder: *binder })
            }
            terminal_psi::WriteFrameBinderMapping::Formal {
                binder,
                callee_formal,
                target,
            } => {
                let target = match target {
                    terminal_psi::WriteFrameTarget::Opaque => {
                        terminal_psi::PortableWriteFrameTarget::Opaque
                    }
                    terminal_psi::WriteFrameTarget::Exact { formal, fields } => {
                        terminal_psi::PortableWriteFrameTarget::Exact(portable_write_path(
                            module, header, *formal, fields,
                        )?)
                    }
                    terminal_psi::WriteFrameTarget::Whole { formal, fields } => {
                        terminal_psi::PortableWriteFrameTarget::Whole(portable_write_path(
                            module, header, *formal, fields,
                        )?)
                    }
                };
                Ok(terminal_psi::PortableWriteFrameMapping::Formal {
                    binder: *binder,
                    callee_formal: *callee_formal,
                    target,
                })
            }
        })
        .collect::<Result<Vec<_>, &'static str>>()?;
    if parameters.len() > 1 && !parameters.is_sorted_by(|left, right| left < right) {
        parameters.sort_unstable();
        parameters.dedup();
    }
    Ok(Some(terminal_psi::ContractDependency {
        concrete,
        parameters,
    }))
}

/// Flat CSR argument target mapping per callee formal at a forwarded generic call site.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ForwardedWriteFrameArgTargets {
    offsets: Vec<u32>, // CSR offsets of length `slot_count + 1`; slot `i` spans `offsets[i]..offsets[i + 1]`.
    targets: Vec<terminal_psi::WriteFrameTarget<semantic_vocabulary::StructuralFieldId>>, // Sorted unique targets per slot.
}

impl ForwardedWriteFrameArgTargets {
    pub(crate) fn with_capacity(slot_count: usize, target_count: usize) -> Self {
        let mut offsets = Vec::with_capacity(slot_count.saturating_add(1));
        offsets.push(0);
        Self {
            offsets,
            targets: Vec::with_capacity(target_count),
        }
    }

    pub(crate) fn push_target(
        &mut self,
        target: terminal_psi::WriteFrameTarget<semantic_vocabulary::StructuralFieldId>,
    ) {
        self.targets.push(target);
    }

    pub(crate) fn finish_slot(&mut self) -> Result<(), &'static str> {
        let slot_start = *self.offsets.last().unwrap_or(&0) as usize;
        let slot = &mut self.targets[slot_start..];
        if slot.len() > 1 && !slot.is_sorted_by(|left, right| left < right) {
            slot.sort_unstable();
            let mut unique_len = 1usize;
            for read in 1..slot.len() {
                if slot[read] != slot[unique_len - 1] {
                    if unique_len != read {
                        slot.swap(unique_len, read);
                    }
                    unique_len += 1;
                }
            }
            self.targets.truncate(slot_start + unique_len);
        }
        let end = u32::try_from(self.targets.len())
            .map_err(|_| "forwarded write-frame argument targets overflowed u32 offsets")?;
        self.offsets.push(end);
        Ok(())
    }

    pub fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn slot(
        &self,
        callee_formal: u32,
    ) -> &[terminal_psi::WriteFrameTarget<semantic_vocabulary::StructuralFieldId>] {
        let index = callee_formal as usize;
        let Some(&start) = self.offsets.get(index) else {
            return &[];
        };
        let Some(&end) = self.offsets.get(index + 1) else {
            return &[];
        };
        &self.targets[start as usize..end as usize]
    }
}

/// One forwarded generic call site's argument mapping for write-frame propagation.
#[derive(Debug, Clone)]
pub struct ForwardedWriteFrameSite {
    pub site: terminal_psi::CallSite,
    pub callee: MachineId,
    pub bindings: Vec<(u32, u32)>,
    pub arg_targets: ForwardedWriteFrameArgTargets,
}

/// Direct fixed writes, direct static callback projections, and forwarded generic
/// call sites derived from one machine body.
#[derive(Debug, Clone)]
pub struct DirectWriteFrameDependency {
    pub term: terminal_psi::ClosedWriteFrameDependency,
    pub forwarded: Vec<ForwardedWriteFrameSite>,
}

/// A single request to derive direct write-frame dependencies for `owner`.
pub struct DirectWriteFrameRequest<'a> {
    pub owner: MachineId,
    /// `(site, binder, callee_machine)` for each direct static callback call.
    pub static_callbacks: &'a [(semantic_vocabulary::InvocationSite, u32, MachineId)],
    pub forwarded_calls: &'a [terminal_psi::ClosedForwardedCall],
}

fn translate_storage_location(
    machine: &terminal_psi::TerminalMachine,
    region: &crate::descriptors::descriptor_lifetimes::DescriptorLocation,
) -> Result<(u32, Vec<semantic_vocabulary::StructuralFieldId>), &'static str> {
    use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;

    let mut parameters = machine
        .structural_parameters
        .iter()
        .enumerate()
        .filter(|(_, parameter)| parameter.place == region.root);
    let (position, _) = parameters
        .next()
        .ok_or("write frame names storage outside its structural formals")?;
    if parameters.next().is_some() {
        return Err("write frame has an ambiguous structural formal");
    }
    let position =
        u32::try_from(position).map_err(|_| "write-frame formal ordinal cannot be represented")?;
    let mut fields = Vec::with_capacity(region.path.len());
    for segment in &region.path {
        let DescriptorPathSegment::Field(field) = segment else {
            return Err("published write frame contains a non-field step");
        };
        fields.push(*field);
    }
    Ok((position, fields))
}

fn translate_native_formal(
    machine: &terminal_psi::TerminalMachine,
    formal: semantic_vocabulary::ValueId,
) -> Result<u32, &'static str> {
    let mut matching = machine
        .parameters
        .iter()
        .enumerate()
        .filter(|(_, parameter)| parameter.id == formal);
    let (scalar, _) = matching
        .next()
        .ok_or("native write frame has no corresponding scalar formal")?;
    if matching.next().is_some() {
        return Err("native write frame has an ambiguous scalar formal");
    }
    machine
        .structural_parameters
        .len()
        .checked_add(scalar)
        .and_then(|index| u32::try_from(index).ok())
        .ok_or("native write formal exceeds ordinal range")
}

fn translate_raw_target(
    machine: &terminal_psi::TerminalMachine,
    target: &crate::descriptors::dataflow::engine::RawWriteFrameTarget,
) -> Result<terminal_psi::WriteFrameTarget<semantic_vocabulary::StructuralFieldId>, &'static str> {
    use crate::descriptors::dataflow::engine::RawWriteFrameTarget;
    use terminal_psi::WriteFrameTarget;

    match target {
        RawWriteFrameTarget::Opaque => Ok(WriteFrameTarget::Opaque),
        RawWriteFrameTarget::NativeAddress(formal) => Ok(WriteFrameTarget::Whole {
            formal: translate_native_formal(machine, *formal)?,
            fields: Vec::new(),
        }),
        RawWriteFrameTarget::Storage(region) => {
            let (formal, fields) = translate_storage_location(machine, region)?;
            Ok(WriteFrameTarget::Exact { formal, fields })
        }
        RawWriteFrameTarget::WholeStorage(region) => {
            let (formal, fields) = translate_storage_location(machine, region)?;
            Ok(WriteFrameTarget::Whole { formal, fields })
        }
    }
}

/// Derive direct write-frame dependencies (fixed writes, direct callback
/// projections, and forwarded generic call argument mappings) for a batch of
/// machines sharing one `TerminalModule` using the existing descriptor flow graph.
/// Slab-backed twin of [`direct_write_frame_dependencies`] reading directly from `(slab, spans)`.
pub fn direct_write_frame_dependencies_slab(
    module: &terminal_psi::TerminalModule,
    requests: &[DirectWriteFrameRequest<'_>],
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<Vec<DirectWriteFrameDependency>, WriteFrameError> {
    if requests.is_empty() {
        return Ok(Vec::new());
    }
    let machine_slots = crate::module_analyses::MachineSlots::new(module).map_err(|error| {
        WriteFrameError::at(error.machine(), "write frame has no unique machine")
    })?;
    validate_slab_declared_callees(module, &machine_slots, slab, spans)?;
    let types =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
    let zeroed_cases = crate::module_analyses::ZeroedCases::new(&module.types.structural_types);
    let boundary_providers =
        crate::module_analyses::BoundaryProviderIndex::new(module, &machine_slots);
    let roster = slab_sorted_roster(module);
    let tracks_native_addresses = slab_tracks_native_addresses(slab, spans);
    validate_slab_write_frame_targets(
        module,
        &roster,
        slab,
        spans,
        &machine_slots,
        &zeroed_cases,
        None,
        Some(&boundary_providers),
        tracks_native_addresses,
        &|_| Ok(()),
    )?;
    let summaries = crate::descriptors::dataflow::ModuleSummaries::for_replaced_rows(module);
    let mut results = Vec::with_capacity(requests.len());
    for batch in requests.chunks(WRITE_FRAME_WAVE_MACHINES) {
        let slots: Vec<_> = batch
            .iter()
            .filter_map(|request| machine_slots.slot(request.owner))
            .collect();
        let rows = adapt_write_frame_closure_slab(
            module,
            &roster,
            &slots,
            slab,
            spans,
            &machine_slots,
            &zeroed_cases,
            None,
            Some(&boundary_providers),
            tracks_native_addresses,
            &|_| Ok(()),
        )?;
        let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots_indexed(
            &module.types.structural_types,
            &types,
            crate::DescriptorRowView::from(rows.as_slice()),
        );
        analysis.share_summaries(&summaries, &[]);
        append_direct_write_frame_batch(
            module,
            batch,
            &mut analysis,
            tracks_native_addresses,
            &mut results,
        )?;
    }
    Ok(results)
}

fn append_direct_write_frame_batch(
    module: &terminal_psi::TerminalModule,
    batch: &[DirectWriteFrameRequest<'_>],
    analysis: &mut DescriptorAnalysis<'_>,
    tracks_native_addresses: bool,
    results: &mut Vec<DirectWriteFrameDependency>,
) -> Result<(), WriteFrameError> {
    use crate::descriptors::dataflow::StorageWriteTarget;
    use crate::descriptors::dataflow::engine::{
        ForwardedWriteSite, RawWriteFrameMapping, StaticCallbackWriteSite,
    };
    let mut scalar_storage_ids: Vec<semantic_vocabulary::ValueId> = Vec::new();
    let mut site_scalar_spans: Vec<(usize, usize, usize)> = Vec::new();
    for request in batch {
        let machine = frame_owner(module, request.owner)?;
        if !analysis.has_machine(request.owner) {
            results.push(DirectWriteFrameDependency {
                term: None,
                forwarded: Vec::new(),
            });
            continue;
        }
        scalar_storage_ids.clear();
        site_scalar_spans.clear();
        for &(_, _, callee_id) in request.static_callbacks {
            let callee = frame_owner(module, callee_id)?;
            let start_index = scalar_storage_ids.len();
            scalar_storage_ids.extend(callee.parameters.iter().map(|parameter| parameter.id));
            site_scalar_spans.push((
                start_index,
                scalar_storage_ids.len(),
                callee.structural_parameters.len(),
            ));
        }
        let forwarded_offset = site_scalar_spans.len();
        for call in request.forwarded_calls {
            let callee = frame_owner(module, call.callee)?;
            let start_index = scalar_storage_ids.len();
            scalar_storage_ids.extend(callee.parameters.iter().map(|parameter| parameter.id));
            site_scalar_spans.push((
                start_index,
                scalar_storage_ids.len(),
                callee.structural_parameters.len(),
            ));
        }
        let mut static_sites = Vec::with_capacity(request.static_callbacks.len());
        for (site_index, &(site, binder, _)) in request.static_callbacks.iter().enumerate() {
            let (start_index, end_index, callee_structural_count) = site_scalar_spans[site_index];
            static_sites.push(StaticCallbackWriteSite {
                site,
                binder,
                callee_structural_count,
                callee_scalar_ids: &scalar_storage_ids[start_index..end_index],
            });
        }
        let mut forwarded_sites = Vec::with_capacity(request.forwarded_calls.len());
        for (site_index, call) in request.forwarded_calls.iter().enumerate() {
            let (start_index, end_index, callee_structural_count) =
                site_scalar_spans[forwarded_offset + site_index];
            forwarded_sites.push(ForwardedWriteSite {
                call,
                callee_structural_count,
                callee_scalar_ids: &scalar_storage_ids[start_index..end_index],
            });
        }
        let raw = analysis
            .direct_write_frame_dependency(
                request.owner,
                &static_sites,
                &forwarded_sites,
                tracks_native_addresses,
            )
            .map_err(|detail| WriteFrameError::at(request.owner, detail))?;
        analysis.release_storage_snapshots();
        let Some((fixed, projections)) = raw.fixed else {
            results.push(DirectWriteFrameDependency {
                term: None,
                forwarded: Vec::new(),
            });
            continue;
        };
        let mut concrete = Vec::with_capacity(fixed.len());
        let mut opaque = false;
        for target in fixed {
            match target {
                StorageWriteTarget::Storage(region) => {
                    concrete.push(
                        translate_storage_location(machine, &region)
                            .map_err(|detail| WriteFrameError::at(request.owner, detail))?,
                    );
                }
                StorageWriteTarget::NativeAddress(formal) => {
                    let ordinal = translate_native_formal(machine, formal)
                        .map_err(|detail| WriteFrameError::at(request.owner, detail))?;
                    concrete.push((ordinal, Vec::new()));
                }
                StorageWriteTarget::Unlocated => {
                    opaque = true;
                    break;
                }
            }
        }
        if opaque {
            results.push(DirectWriteFrameDependency {
                term: None,
                forwarded: Vec::new(),
            });
            continue;
        }
        let mut translated_projections = Vec::with_capacity(projections.len());
        for projection in projections {
            match projection {
                RawWriteFrameMapping::Invoked { binder } => {
                    translated_projections
                        .push(terminal_psi::WriteFrameBinderMapping::Invoked { binder });
                }
                RawWriteFrameMapping::Formal {
                    binder,
                    callee_formal,
                    target,
                } => {
                    let target = translate_raw_target(machine, &target)
                        .map_err(|detail| WriteFrameError::at(request.owner, detail))?;
                    translated_projections.push(terminal_psi::WriteFrameBinderMapping::Formal {
                        binder,
                        callee_formal,
                        target,
                    });
                }
            }
        }
        let mut term = Some(terminal_psi::ContractDependency {
            concrete,
            parameters: translated_projections,
        });
        terminal_psi::normalize_write_frame_dependency(&mut term);
        let mut forwarded = Vec::with_capacity(raw.forwarded.len());
        for site in raw.forwarded {
            let slot_count = site.arg_targets.slot_count();
            let mut arg_targets = ForwardedWriteFrameArgTargets::with_capacity(
                slot_count,
                site.arg_targets.targets.len(),
            );
            for formal in 0..slot_count {
                for target in site.arg_targets.slot(formal) {
                    arg_targets.push_target(
                        translate_raw_target(machine, target)
                            .map_err(|detail| WriteFrameError::at(request.owner, detail))?,
                    );
                }
                arg_targets
                    .finish_slot()
                    .map_err(|detail| WriteFrameError::at(request.owner, detail))?;
            }
            forwarded.push(ForwardedWriteFrameSite {
                site: site.site,
                callee: site.callee,
                bindings: site.bindings,
                arg_targets,
            });
        }
        results.push(DirectWriteFrameDependency { term, forwarded });
    }
    Ok(())
}

pub fn direct_write_frame_dependencies(
    module: &terminal_psi::TerminalModule,
    requests: &[DirectWriteFrameRequest<'_>],
) -> Result<Vec<DirectWriteFrameDependency>, WriteFrameError> {
    if requests.is_empty() {
        return Ok(Vec::new());
    }
    let mut analyses = frame_analyses(module)?;
    analyses.validate_write_frame_targets(WRITE_FRAME_WAVE_MACHINES, &|_| Ok(()))?;
    let tracks_native_addresses = analyses.tracks_native_addresses();
    let mut results = Vec::with_capacity(requests.len());
    for batch in requests.chunks(WRITE_FRAME_WAVE_MACHINES) {
        // Validate request identities below, in request order, so an invalid
        // later owner cannot mask an earlier invalid callback.
        let slots: Vec<_> = batch
            .iter()
            .filter_map(|request| analyses.machine_slots().slot(request.owner))
            .collect();
        let rows = analyses.borrowed_storage_write_frame_rows_for(&slots, &|_| Ok(()))?;
        let mut analysis = analyses.analysis(
            crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
            &rows,
        );
        append_direct_write_frame_batch(
            module,
            batch,
            &mut analysis,
            tracks_native_addresses,
            &mut results,
        )?;
        analyses.evict_storage_if_over_budget();
    }
    Ok(results)
}

/// A supplied frame is usable only when the canonical body derives it.
/// Omitting a summary keeps the ceiling and grants no precision. A
/// bodyless header cannot invent an empty or narrowed write promise.
pub fn validate_write_frames(module: &terminal_psi::TerminalModule) -> Result<(), WriteFrameError> {
    validate_write_frames_with_analyses(&mut frame_analyses(module)?)
}

/// Slab-backed twin of [`validate_write_frames`] reading directly from `(slab, spans)`.
pub fn validate_write_frames_slab(
    module: &terminal_psi::TerminalModule,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<(), WriteFrameError> {
    if !validate_write_frames_needs_check(module, None)? {
        return Ok(());
    }
    let inferred = derive_write_frames_slab_standalone(
        module,
        slab,
        spans,
        &|_, machine| machine.contract.published_writes.is_some(),
        &|error| validate_write_frames_unreadable(module, error),
    )?;
    validate_write_frames_compare(module, None, &inferred)
}

/// Like [`validate_write_frames`], reusing prebuilt module indices and shared
/// borrowed-storage rows from `analyses` instead of re-adapting the module.
pub fn validate_write_frames_with_analyses(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
) -> Result<(), WriteFrameError> {
    validate_write_frames_for_machines_with_analyses(analyses, None)
}

/// Slab-backed twin of [`validate_write_frames_with_analyses`] reading directly from `(slab, spans)`.
pub fn validate_write_frames_with_analyses_slab(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<(), WriteFrameError> {
    validate_write_frames_for_machines_with_analyses_slab(analyses, None, slab, spans)
}

/// Revalidate every changed body. Only a complete scalar-only edit mask
/// permits skipping an already validated body.
pub fn validate_write_frames_for_machines_with_analyses(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    changed_non_scalar: Option<&[bool]>,
) -> Result<(), WriteFrameError> {
    let module = analyses.module();
    if !validate_write_frames_needs_check(module, changed_non_scalar)? {
        return Ok(());
    }
    let inferred = derive_write_frames(
        analyses,
        &|machine| {
            machine.contract.published_writes.is_some()
                && write_frame_matches_mask(module, changed_non_scalar, machine)
        },
        &|error| validate_write_frames_unreadable(module, error),
    )?;
    validate_write_frames_compare(module, changed_non_scalar, &inferred)
}

/// Slab-backed twin of [`validate_write_frames_for_machines_with_analyses`]
/// reading directly from `(slab, spans)`.
pub fn validate_write_frames_for_machines_with_analyses_slab(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    changed_non_scalar: Option<&[bool]>,
    slab: &WaveBodySlab,
    spans: &[MachineBodySpan],
) -> Result<(), WriteFrameError> {
    let module = analyses.module();
    if !validate_write_frames_needs_check(module, changed_non_scalar)? {
        return Ok(());
    }
    let inferred = derive_write_frames_slab_with_analyses(
        analyses,
        slab,
        spans,
        &|_, machine| {
            machine.contract.published_writes.is_some()
                && write_frame_matches_mask(module, changed_non_scalar, machine)
        },
        &|error| validate_write_frames_unreadable(module, error),
    )?;
    validate_write_frames_compare(module, changed_non_scalar, &inferred)
}

#[inline]
fn write_frame_matches_mask(
    module: &terminal_psi::TerminalModule,
    changed_non_scalar: Option<&[bool]>,
    machine: &terminal_psi::TerminalMachine,
) -> bool {
    let Some(mask) = changed_non_scalar else {
        return true;
    };
    if mask.len() != module.machines.len() {
        return true;
    }
    !matches!(usize::try_from(machine.id.get() - 1), Ok(slot) if mask.get(slot) == Some(&false))
}

fn validate_write_frames_needs_check(
    module: &terminal_psi::TerminalModule,
    changed_non_scalar: Option<&[bool]>,
) -> Result<bool, WriteFrameError> {
    if module
        .execution
        .declaration_contracts
        .iter()
        .any(|contract| contract.published_writes.is_some())
    {
        return Err(WriteFrameError {
            machine: None,
            detail: "a bodyless contract claims an inferred write frame",
        });
    }
    Ok(!module.machines.iter().all(|machine| {
        machine.contract.published_writes.is_none()
            || !write_frame_matches_mask(module, changed_non_scalar, machine)
    }))
}

fn validate_write_frames_unreadable(
    module: &terminal_psi::TerminalModule,
    error: DescriptorGraphError,
) -> Result<(), WriteFrameError> {
    let machine = error.machine();
    if frame_owner(module, machine)?
        .contract
        .published_writes
        .is_some()
    {
        return Err(WriteFrameError::at(
            machine,
            error
                .detail()
                .unwrap_or("cannot read the storage used by a body with a published write frame"),
        ));
    }
    Ok(())
}

fn validate_write_frames_compare(
    module: &terminal_psi::TerminalModule,
    changed_non_scalar: Option<&[bool]>,
    inferred: &IdTable<MachineId, terminal_psi::PublishedWriteFrame>,
) -> Result<(), WriteFrameError> {
    for machine in &module.machines {
        if !write_frame_matches_mask(module, changed_non_scalar, machine) {
            continue;
        }
        let Some(published) = &machine.contract.published_writes else {
            continue;
        };
        let Some(writes) = inferred.get(machine.id).and_then(Option::as_ref) else {
            return Err(WriteFrameError::at(
                machine.id,
                "cannot infer the writes of a body with a published write frame",
            ));
        };
        if writes != published {
            return Err(WriteFrameError::at(
                machine.id,
                "published write frame differs from its body",
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor_results::DescriptorInvocationTarget;
    use semantic_vocabulary::{
        IeeeFloatFormat, Proposition, ScalarQualificationSetId, ScalarType, ValueId,
    };
    use terminal_psi::{TerminalModule, ValueDeclaration};

    #[test]
    fn tiled_callers_wait_for_shared_callees_and_publish_identical_frames() {
        use crate::module_analyses::tests::machine;
        use terminal_psi::{Operation, OperationKind, OperationResult};
        let mut module = TerminalModule::declarations();
        for ordinal in 1..=42 {
            let operations = if ordinal == 42 {
                Vec::new()
            } else {
                vec![Operation::unsuspended(
                    semantic_vocabulary::OperationId::new(1).unwrap(),
                    OperationResult::Unit,
                    OperationKind::CallUnit {
                        callee: MachineId::new(if ordinal == 41 { 42 } else { 41 }).unwrap(),
                        arguments: Default::default(),
                        erased_arguments: Default::default(),
                        erased_proof_arguments: Default::default(),
                        structural_arguments: Default::default(),
                        claim_transfers: Default::default(),
                        requirement_obligations: Default::default(),
                        crash_continuations: Default::default(),
                    },
                )]
            };
            module.machines.push(machine(ordinal, operations));
        }
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let mut analyses = crate::ModuleAnalyses::new(&module).unwrap();
                    analyses.prepare_tiles(workers > 1);
                    let waves = analyses.tiles().bottom_up_slot_waves_from_tiles(
                        &module,
                        &(0..42).collect::<Vec<_>>(),
                        WRITE_FRAME_WAVE_MACHINES,
                    );
                    assert_eq!(waves, [vec![41], vec![40], (0..40).collect()]);
                    derive_write_frames(&mut analyses, &|_| true, &|_| Ok(())).unwrap()
                })
        };
        let serial = run(1);
        assert_eq!(serial, run(4));
        assert_eq!(serial, run(16));
        for machine in &module.machines {
            assert_eq!(serial.get(machine.id), Some(&Some(Vec::new())));
        }
    }

    #[test]
    fn partial_subset_descriptor_waves_preserve_call_order_across_excluded_bridge() {
        use crate::module_analyses::tests::machine;
        use semantic_vocabulary::OperationId;
        use terminal_psi::{Operation, OperationKind, OperationResult};

        let call_unit = |callee_raw: u64| {
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: MachineId::new(callee_raw).unwrap(),
                    arguments: Default::default(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: Default::default(),
                    claim_transfers: Default::default(),
                    requirement_obligations: Default::default(),
                    crash_continuations: Default::default(),
                },
            )
        };
        // Machine 1 (slot 0, included) -> Machine 2 (slot 1, excluded) -> Machine 3 (slot 2, included).
        let mut module = TerminalModule::declarations();
        module.machines.push(machine(1, vec![call_unit(2)]));
        module.machines.push(machine(2, vec![call_unit(3)]));
        module.machines.push(machine(3, Vec::new()));
        module.machines[0].contract.published_writes = Some(Vec::new());
        module.machines[1].contract.published_writes = None;
        module.machines[2].contract.published_writes = Some(Vec::new());

        let mut analyses = crate::ModuleAnalyses::new(&module).unwrap();
        analyses.prepare_tiles(false);
        let waves = analyses
            .tiles()
            .bottom_up_slot_waves_from_tiles(&module, &[0, 2], 1);
        assert_eq!(
            waves,
            vec![vec![2], vec![0]],
            "partial tiled waves must schedule transitive callee slot 2 before caller slot 0 across excluded bridge slot 1"
        );
        validate_write_frames_with_analyses(&mut analyses)
            .expect("partial write-frame validation across excluded bridge succeeds");
    }

    #[test]
    fn sparse_call_chain_keeps_wide_leaves_first_and_preserves_descriptor_results() {
        use crate::module_analyses::tests::machine;
        use semantic_vocabulary::{
            BooleanWidth, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId,
        };
        use terminal_psi::{
            BoundaryParameterKind, Operation, OperationKind, OperationResult, StructuralAccess,
            StructuralArgument, StructuralMultiplicity, StructuralParameterDeclaration,
            StructuralPlaceDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
            TerminalIdentityIndex,
        };

        let mut module = TerminalModule::declarations();
        let scalar = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                BooleanWidth::BYTE,
            )),
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let reference = StructuralTypeDeclaration {
            id: StructuralTypeId::new(2).unwrap(),
            identity: TerminalIdentityIndex(2),
            shape: StructuralTypeShape::Reference {
                referent: scalar.id,
                access: StructuralAccess::SharedBorrow,
            },
            ..scalar.clone()
        };
        let structural_type = reference.id;
        module.types.structural_types = vec![scalar, reference];
        let place = PlaceId::new(1).unwrap();
        let call = |ordinal, callee| {
            Operation::unsuspended(
                OperationId::new(ordinal).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: MachineId::new(callee).unwrap(),
                    arguments: Default::default(),
                    structural_arguments: vec![StructuralArgument {
                        place,
                        path: Default::default(),
                        access: StructuralAccess::Owned,
                    }]
                    .into(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    claim_transfers: Default::default(),
                    requirement_obligations: Default::default(),
                    crash_continuations: Default::default(),
                },
            )
        };
        for identity in 1..=330 {
            let operations = if identity == 30 {
                (31..=330).map(|callee| call(callee - 30, callee)).collect()
            } else if identity < 30 {
                vec![call(1, identity + 1), call(2, 31)]
            } else {
                Vec::new()
            };
            let mut body = machine(identity, operations);
            body.structural_places = vec![StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into();
            body.structural_parameters
                .push(StructuralParameterDeclaration {
                    place,
                    position: 0,
                    structural_type,
                    access: StructuralAccess::Owned,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Default::default(),
                    projected_qualifications: Default::default(),
                    additional_input_qualifications: Default::default(),
                });
            body.parameter_order.push(BoundaryParameterKind::Structural);
            module.machines.push(body);
        }
        let run = |workers| {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let parallel = workers > 1;
                    let mut analyses =
                        crate::ModuleAnalyses::new_for_storage(&module, parallel).unwrap();
                    let slots = (0..330).collect::<Vec<_>>();
                    let wave = analyses.affine_wave(slots.iter().copied());
                    for slot in [0, 1, 29, 30, 63, 64, 329] {
                        let root = module.machines[slot].id;
                        let individual = analyses
                            .descriptor_closure(
                                crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                                [root],
                            )
                            .unwrap();
                        assert!(
                            wave.view(root)
                                .unwrap()
                                .machine_ids()
                                .eq(individual.view().machine_ids())
                        );
                    }
                    drop(wave);
                    for width in [WRITE_FRAME_WAVE_MACHINES, slots.len()] {
                        let waves = analyses
                            .tiles()
                            .bottom_up_slot_waves_from_tiles(&module, &slots, width);
                        assert!(waves.len() <= 8);
                        assert_eq!(waves[0], (30..330).collect::<Vec<_>>());
                        assert_eq!(
                            waves[1..].iter().flatten().copied().collect::<Vec<_>>(),
                            (0..30).rev().collect::<Vec<_>>()
                        );
                    }
                    let frames =
                        derive_write_frames(&mut analyses, &|_| true, &|_| Ok(())).unwrap();
                    let cold = crate::ModuleAnalyses::new_for_storage(&module, parallel).unwrap();
                    let candidates = crate::reference_ends::CandidateWave::new(
                        &cold,
                        module.machines.iter().map(|machine| machine.id).collect(),
                    )
                    .unwrap_or_else(|error| panic!("{}", error.detail));
                    let ends = candidates
                        .map_nonempty(parallel, |slot, ends, _| {
                            if parallel && slot < 30 {
                                assert!(cold.holds_summary(module.machines[30].id));
                            }
                            let groups = ends
                                .iter()
                                .map(|(&position, releases)| {
                                    (
                                        position,
                                        releases
                                            .iter()
                                            .map(|release| release.argument.clone())
                                            .collect::<Vec<_>>(),
                                    )
                                })
                                .collect::<Vec<_>>();
                            (slot, groups)
                        })
                        .unwrap_or_else(|error| panic!("{}", error.detail));
                    assert!(!ends.is_empty());
                    (frames, ends)
                })
        };
        let serial = run(1);
        assert_eq!(serial, run(4));
        assert_eq!(serial, run(16));
    }

    #[test]
    fn scalar_leaf_matches_admitted_frames_and_declines_effects() {
        use crate::module_analyses::tests::machine;
        use semantic_vocabulary::{
            CallableContractId, OperationId, PlaceId, ServiceId, StructuralPlaceKind,
            StructuralTypeId,
        };
        use terminal_psi::{
            ByteSequenceCarrier, Operation, OperationKind, OperationResult, StructuralAccess,
            StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
            StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
        };
        let mut module = TerminalModule::declarations();
        let scalar = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        };
        let operation = |kind| {
            Operation::unsuspended(OperationId::new(1).unwrap(), OperationResult::Unit, kind)
        };
        let mut pure = machine(
            1,
            vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: ValueId::new(2).unwrap(),
                    ..scalar
                }),
                OperationKind::BooleanNot { operand: scalar.id },
            )],
        );
        pure.parameters.push(scalar);
        module.machines.push(pure);
        let structural_type = StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: structural_type,
                identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        for (ordinal, access) in [
            (2, StructuralAccess::MutableBorrow),
            (3, StructuralAccess::Owned),
        ] {
            let mut body = machine(ordinal, vec![]);
            let place = PlaceId::new(1).unwrap();
            body.structural_places = vec![StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into();
            body.structural_parameters
                .push(StructuralParameterDeclaration {
                    place,
                    position: 0,
                    structural_type,
                    access,
                    multiplicity: StructuralMultiplicity::Affine,
                    qualifications: Default::default(),
                    projected_qualifications: Default::default(),
                    additional_input_qualifications: Default::default(),
                });
            module.machines.push(body);
        }
        module.machines.push(machine(
            4,
            vec![operation(OperationKind::PortWrite {
                service: ServiceId::new(1).unwrap(),
                port: 1,
                value: 1,
            })],
        ));
        module.machines.push(machine(
            5,
            vec![operation(OperationKind::CallMachine {
                callee: scalar.id,
                contract: CallableContractId::new(1).unwrap(),
                arguments: Default::default(),
                erased_arguments: Default::default(),
                erased_proof_arguments: Default::default(),
                structural_arguments: Default::default(),
                claim_transfers: Default::default(),
                requirement_obligations: Default::default(),
                crash_continuations: Default::default(),
            })],
        ));
        let analyses = frame_analyses(&module).unwrap();
        let rows = analyses
            .borrowed_storage_write_frame_rows_for(&[0, 1, 2, 3, 4], &|_| Ok(()))
            .unwrap();
        let mut analysis = analyses.analysis(
            crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
            &rows,
        );
        let frames = inferred_write_frames(&module).unwrap();
        for (slot, body) in module.machines.iter().enumerate() {
            assert_eq!(scalar_leaf(body), slot == 0);
            let full = machine_write_frame(body, &mut analysis).unwrap();
            if slot == 0 {
                assert_eq!(full, Some(Vec::new()));
            }
            assert_eq!(frames.get(body.id), Some(&full));
        }
    }

    #[test]
    fn omitting_scalar_premises_still_refuses_conflicting_formal_types() {
        let mut body = crate::module_analyses::tests::machine(1, Vec::new());
        let id = body.id;
        let formal = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        };
        body.parameters.push(formal);
        body.erased_scalar_formals.push(formal);
        body.requires.push(Proposition::Truth);
        body.published_writes = Some(Vec::new());
        let mut module = TerminalModule::for_entry(id);
        module.machines.push(body);
        assert!(validate_write_frames(&module).is_ok());
        let analyses = frame_analyses(&module).unwrap();
        let rows = analyses
            .borrowed_storage_write_frame_rows_for(&[0], &|_| Ok(()))
            .unwrap();
        let row = rows.machine(id).unwrap();
        assert!(row.payload_entry_predicates.is_none());

        module.machines[0].erased_scalar_formals[0].scalar_type =
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
        assert_eq!(inferred_write_frames(&module).unwrap().get(id), Some(&None));
        let error = validate_write_frames(&module).unwrap_err();
        assert_eq!(error.machine, Some(id));
        assert_eq!(
            error.detail,
            "cannot read the storage used by a body with a published write frame"
        );
    }

    #[test]
    fn forwarded_arg_targets_csr_sorts_dedups_per_slot_and_isolates_boundaries() {
        use terminal_psi::WriteFrameTarget;

        let empty = ForwardedWriteFrameArgTargets::default();
        assert!(empty.is_empty());
        assert_eq!(empty.len(), 0);
        assert!(empty.slot(0).is_empty());

        let t1 = WriteFrameTarget::Exact {
            formal: 0,
            fields: Vec::new(),
        };
        let t2 = WriteFrameTarget::Whole {
            formal: 1,
            fields: Vec::new(),
        };
        let t3 = WriteFrameTarget::Opaque;

        let mut csr = ForwardedWriteFrameArgTargets::with_capacity(4, 6);
        // Slot 0: unsorted with duplicates
        csr.push_target(t3.clone());
        csr.push_target(t1.clone());
        csr.push_target(t3.clone());
        csr.push_target(t2.clone());
        csr.push_target(t1.clone());
        csr.finish_slot().unwrap();

        // Slot 1: empty
        csr.finish_slot().unwrap();

        // Slot 2: repeats targets from slot 0 (must not merge across slot boundary)
        csr.push_target(t2.clone());
        csr.push_target(t1.clone());
        csr.finish_slot().unwrap();

        // Slot 3: already strictly sorted single target
        csr.push_target(t3.clone());
        csr.finish_slot().unwrap();

        assert!(!csr.is_empty());
        assert_eq!(csr.len(), 4);
        assert_eq!(csr.slot(0), &[t1.clone(), t2.clone(), t3.clone()]);
        assert_eq!(csr.slot(1), &[]);
        assert_eq!(csr.slot(2), &[t1, t2]);
        assert_eq!(csr.slot(3), &[t3]);
        assert_eq!(csr.slot(4), &[]);
        assert_eq!(csr.slot(u32::MAX), &[]);
    }

    #[test]
    fn translate_native_formal_rejects_duplicate_scalar_parameter_ids() {
        use semantic_vocabulary::{
            BlockId, ContractId, EdgeId, MachineId, ScalarQualificationSetId, ScalarType, ValueId,
        };
        use terminal_psi::{
            Block, MachineContract, RegisterTargetApplicability, TerminalMachine, Terminator,
            ValueDeclaration,
        };

        let formal = ValueId::new(1).unwrap();
        let parameter = ValueDeclaration {
            id: formal,
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        };
        let mut machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![Block::plain(
                BlockId::new(1).unwrap(),
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        };
        machine.contract.parameters.push(parameter);
        assert_eq!(translate_native_formal(&machine, formal), Ok(0));

        machine.contract.parameters.push(parameter);
        assert_eq!(
            translate_native_formal(&machine, formal),
            Err("native write frame has an ambiguous scalar formal")
        );
    }

    #[test]
    fn shared_and_precomputed_parallel_write_frames_agree_and_reject_tampering() {
        use semantic_vocabulary::{BlockId, ContractId, EdgeId, MachineId};
        use terminal_psi::{
            Block, MachineContract, RegisterTargetApplicability, TerminalMachine, TerminalModule,
            Terminator,
        };

        // 40 machines exceeds the 32-machine parallel SCC threshold, covering both
        // WorkerAnalysisSource::Shared (inferred_published_write_frames_in) and
        // WorkerAnalysisSource::Precomputed (inferred_published_write_frames & validate_write_frames).
        let mut module = TerminalModule::declarations();
        for ordinal in 1u64..=40 {
            let machine_id = MachineId::new(ordinal).unwrap();
            let contract_id = ContractId::new(ordinal).unwrap();
            module.machines.push(TerminalMachine {
                assembly_target_requirement: RegisterTargetApplicability::Any,
                assembly_verbatim: false,
                id: machine_id,
                attachment: None,
                ranked_scc: None,
                structural_places: Default::default(),
                block_entry_claims: Default::default(),
                call_formations: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
                entry: BlockId::new(1).unwrap(),
                blocks: vec![Block::plain(
                    BlockId::new(1).unwrap(),
                    Vec::new(),
                    Terminator::ReturnUnit {
                        edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new().into(),
                    },
                )]
                .into(),
                contract: MachineContract::empty(contract_id),
            });
        }

        let mut analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
        let shared = inferred_published_write_frames_in(&mut analyses, std::iter::empty()).unwrap();
        let standalone = inferred_published_write_frames(&module, std::iter::empty()).unwrap();
        assert_eq!(shared, standalone);

        for machine in &mut module.machines {
            machine.contract.published_writes = shared.get(machine.id).cloned().flatten();
        }
        assert!(validate_write_frames(&module).is_ok());

        // Negative twin: tampering with a published frame must be refused.
        module.machines[0].contract.published_writes = Some(vec![(0, Vec::new())]);
        let error = validate_write_frames(&module).unwrap_err();
        assert_eq!(error.machine, Some(MachineId::new(1).unwrap()));
        assert_eq!(error.detail, "published write frame differs from its body");
    }

    #[test]
    fn stale_warm_checked_provider_row_after_completion_receipts_is_overridden() {
        check_provider_receipts(false, true);
    }

    #[test]
    fn evicted_provider_rows_remember_effects_until_invalidated() {
        check_provider_receipts(true, true);
        check_provider_receipts(true, false);
    }

    fn check_provider_receipts(evict: bool, checked: bool) {
        use crate::descriptor_results::ProviderWriteEffect;
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        use semantic_vocabulary::source_selections::CompositionMode;
        use semantic_vocabulary::{
            BlockId, BoundaryMachineId, ClaimId, ContractId, EdgeId, MachineId, OperationId,
            PlaceId, ServiceId, StructuralPlaceKind, StructuralTypeId,
        };
        use service_surface::{ServiceReceiverApplication, ServiceSurface};
        use terminal_psi::{
            Block, BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
            BoundaryMachineResult, BoundaryParameterKind, BoundaryRequirementKind,
            CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
            CompletionReceipt, MachineContract, NominalDeclarationIdentity, Operation,
            OperationKind, OperationResult, ProviderCandidateConformance, ProviderRefinement,
            ProviderSignature, RegisterTargetApplicability, ServiceDeclaration, StructuralAccess,
            StructuralArgument, StructuralMultiplicity, StructuralParameterDeclaration,
            StructuralPlaceDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
            StructuralTypeShape, TerminalIdentityIndex, TerminalMachine, TerminalModule,
            TerminalProviderSelection, TerminalServiceSchema, Terminator,
        };

        let service_id = ServiceId::new(1).unwrap();
        let boundary_id = BoundaryMachineId::new(1).unwrap();
        let provider_machine_id = MachineId::new(1).unwrap();
        let caller_machine_id = MachineId::new(2).unwrap();
        let struct_type_id = StructuralTypeId::new(1).unwrap();
        let place_id = PlaceId::new(1).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let edge_id = EdgeId::new(1).unwrap();
        let op_id = OperationId::new(1).unwrap();
        let claim_id = ClaimId::new(1).unwrap();

        let service_name = TerminalIdentityIndex(1);
        let boundary_name = TerminalIdentityIndex(2);
        let provider_name = TerminalIdentityIndex(3);
        let provider_decl_name = TerminalIdentityIndex(4);
        let provider_callable_name = TerminalIdentityIndex(5);
        let type_name = TerminalIdentityIndex(6);

        let mut module = TerminalModule::declarations();
        module.identities = vec![
            String::new(),
            "Host".into(),
            "Host::release".into(),
            "Impl".into(),
            "Impl::release".into(),
            "Impl::release_fn".into(),
            "Token".into(),
        ]
        .into();

        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: type_name,
                quotient_carrier: None,
                id: struct_type_id,
                identity: type_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module.interfaces.services.push(ServiceDeclaration {
            id: service_id,
            identity: service_name,
            parents: Vec::new(),
        });
        let mut surface = ServiceSurface::default();
        let host_id = surface.identities.intern("Host");
        let release_id = surface.identities.intern("Host::release");
        let token_id = surface.identities.intern("Token");
        let empty_id = surface.identities.intern("");
        surface.trait_name = host_id;
        surface.receiver_applications = vec![ServiceReceiverApplication {
            application: host_id,
            trait_name: host_id,
            trait_package_identity: None,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities: vec![release_id],
        }];
        surface.methods = vec![service_surface::ServiceMethod {
            completion: BoundaryCompletion::NormalReturn,
            name: "release".into(),
            requirement_owner: "Host".into(),
            requirement_owner_package_identity: None,
            requirement_identity: release_id,
            parameter_count: 1,
            parameter_type_identities: vec![token_id],
            declared_type_signature: [0; 32],
            entry_claims: Vec::new(),
            has_result: false,
            result_type_identity: empty_id,
            result_claims: Vec::new(),
            domain_memberships: Vec::new(),
            service_reach: Vec::new(),
            synchronous_invocations: Vec::new(),
            may_suspend: false,
            may_block: false,
            admitted_same_stack_bytes: 0,
            terminates_guarantee: false,
            termination_premises: Vec::new(),
        }];
        module
            .interfaces
            .service_schemas
            .push(TerminalServiceSchema {
                declaration: service_name,
                application: service_name,
                surface: surface.into(),
            });

        let structural_parameter = StructuralParameterDeclaration {
            place: place_id,
            position: 0,
            structural_type: struct_type_id,
            multiplicity: StructuralMultiplicity::Affine,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };
        let checked_source = CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(provider_decl_name),
            state: NominalDeclarationIdentity::new(provider_decl_name),
            semantic_declaration: provider_decl_name,
            parameter_types: vec![type_name],
            callable: provider_callable_name,
            result_type: TerminalIdentityIndex::ABSENT,
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        module
            .interfaces
            .boundary_machines
            .push(BoundaryMachineDeclaration {
                id: boundary_id,
                declaration: Some(CheckedBoundaryCallable {
                    service_declaration: [2; 32],
                    source: checked_source.clone(),
                    execution: CheckedBoundaryExecution::Provider,
                    method_arguments: Vec::new(),
                    operational_dependencies: None,
                }),
                numeric_intrinsic: None,
                role: BoundaryDeclarationRole::Callable,
                kind: BoundaryRequirementKind::Trait,
                completion: BoundaryCompletion::NormalReturn,
                unconditional_termination: false,
                identity: boundary_name,
                owner: NominalDeclarationIdentity::new(service_name),
                attachment: None,
                parameter_order: vec![BoundaryParameterKind::Structural],
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: vec![structural_parameter.clone()],
                result: BoundaryMachineResult::Unit,
                result_lifetimes: None,
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: Some(service_id),
                published_service_ceiling: vec![service_id],
                published_synchronous_entries: Vec::new(),
            });

        let mut provider_contract = MachineContract::empty(ContractId::new(1).unwrap());
        provider_contract.structural_parameters = vec![structural_parameter.clone()];
        provider_contract.parameter_order = vec![BoundaryParameterKind::Structural];
        provider_contract.declaration = Some(checked_source);
        module.machines.push(TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: provider_machine_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: place_id,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_id,
            blocks: vec![Block::plain(
                block_id,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: edge_id,
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract: provider_contract,
        });

        let mut caller_contract = MachineContract::empty(ContractId::new(2).unwrap());
        caller_contract.structural_parameters = vec![structural_parameter];
        caller_contract.parameter_order = vec![BoundaryParameterKind::Structural];
        let mut caller_block = Block::plain(
            block_id,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: Vec::new().into(),
            },
        );
        caller_block.operations.push(Operation::unsuspended(
            op_id,
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: boundary_id,
                arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument {
                    place: place_id,
                    path: Vec::new().into(),
                    access: StructuralAccess::Owned,
                }]
                .into(),
                completion_receipts: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
            },
        ));
        module.machines.push(TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: caller_machine_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: place_id,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_id,
            blocks: vec![caller_block].into(),
            contract: caller_contract,
        });

        module
            .interfaces
            .provider_selections
            .push(TerminalProviderSelection {
                target: "linux_x86_64".into(),
                composition_mode: CompositionMode::Fused,
                schema_declaration: service_name,
                schema_application: service_name,
                provider_declaration: provider_decl_name,
                provider_identity: provider_name,
                provider_application: None,
                provider_package: None,
                provider_custody: DeclarationCustody::Toolchain,
            });
        module
            .interfaces
            .provider_candidates
            .push(ProviderCandidateConformance {
                boundary: boundary_id,
                requirement_identity: boundary_name,
                source_requirement_identity: boundary_name,
                declaration_application: TerminalIdentityIndex::ABSENT,
                receiving_application: TerminalIdentityIndex::ABSENT,
                receiving_region_arguments: Vec::new(),
                provider_identity: provider_name,
                provider_declaration: NominalDeclarationIdentity::new(provider_decl_name),
                candidate_identity: provider_callable_name,
                source_candidate_identity: provider_callable_name,
                source_candidate_package_identity: None,
                candidate: provider_machine_id,
                signature: ProviderSignature::empty(),
                refinement: ProviderRefinement::empty(),
            });

        // Exercise parallel hybrid rows with several callers of the same provider.
        for ordinal in 3..=24 {
            let mut caller = module.machines[1].clone();
            caller.id = MachineId::new(ordinal).unwrap();
            module.machines.push(caller);
        }

        // A closed, read-only boundary becomes opaque when the receipt
        // accounts for consumed custody. A checked body always needs override.
        let expected_effect = if checked {
            ProviderWriteEffect::CheckedProvider(provider_machine_id)
        } else {
            module.interfaces.provider_selections.clear();
            module.interfaces.provider_candidates.clear();
            module.interfaces.boundary_machines[0]
                .published_service_ceiling
                .clear();
            ProviderWriteEffect::None
        };
        let mut analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
        let rows = analyses
            .descriptor_closure(
                crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                [caller_machine_id],
            )
            .unwrap();
        let warm_row = rows.machine(caller_machine_id).unwrap();
        assert!(warm_row.known_invocations().any(|(_, call)| matches!(
            call.target,
            DescriptorInvocationTarget::Provider { write_effect, .. } if write_effect == expected_effect
        )));
        drop(rows);
        if evict {
            analyses.evict_storage_wave();
            analyses.evict_storage_wave();
        }
        assert_eq!(
            analyses.mark_stale_write_frame_slots(&mut Vec::new()),
            usize::from(checked)
        );
        let mut reusable = analyses.into_reusable();
        if evict {
            assert!(
                reusable
                    .take_borrowed_storage_semantics(1, caller_machine_id)
                    .is_none()
            );
        }

        // Simulate `claims::publish` attaching a completion receipt without
        // marking `caller_machine_id` dirty in `from_reusable`.
        if let OperationKind::BoundaryCall {
            completion_receipts,
            ..
        } = &mut module.machines[1].blocks[0].operations[0].kind
        {
            completion_receipts.push(CompletionReceipt {
                claim: claim_id,
                argument_index: 0,
                path: Vec::new().into(),
            });
        }
        let mut rebound =
            crate::module_analyses::ModuleAnalyses::from_reusable(&module, reusable, &[]).unwrap();
        let mut marked = Vec::new();
        assert_eq!(rebound.mark_stale_write_frame_slots(&mut marked), 1);
        assert!(marked[1]);
        assert_eq!(rebound.mark_stale_write_frame_slots(&mut marked), 0);
        let parallel = worker_budget::ExecutionBudget::with_workers(4).unwrap();
        let shared = parallel
            .run(|| inferred_published_write_frames_in(&mut rebound, std::iter::empty()))
            .unwrap();
        let standalone = inferred_published_write_frames(&module, std::iter::empty()).unwrap();
        assert_eq!(shared.get(caller_machine_id), Some(&None));
        assert_eq!(shared, standalone);

        // Invalidating this caller must clear the historical check, even
        // when a later closure has already re-adapted other callers.
        let invalidated = crate::module_analyses::ModuleAnalyses::from_reusable(
            &module,
            rebound.into_reusable(),
            &[1],
        )
        .unwrap();
        marked.fill(true);
        marked[1] = false;
        assert_eq!(invalidated.mark_stale_write_frame_slots(&mut marked), 0);
        assert!(!marked[1]);
    }
    #[test]
    fn untiled_write_frame_validation_keeps_warm_rows_across_waves() {
        use semantic_vocabulary::{BlockId, ContractId, EdgeId, OperationId};
        use terminal_psi::{
            Block, MachineContract, Operation, OperationKind, OperationResult,
            RegisterTargetApplicability, TerminalMachine, TerminalModule, Terminator,
        };

        // A chain longer than a single wave exercises untiled row reuse.
        let mut module = TerminalModule::declarations();
        for ordinal in 1u64..=600 {
            let machine_id = MachineId::new(ordinal).unwrap();
            let contract_id = ContractId::new(ordinal).unwrap();
            let mut operations = Vec::new();
            if ordinal > 1 {
                operations.push(Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Unit,
                    OperationKind::CallUnit {
                        callee: MachineId::new(ordinal - 1).unwrap(),
                        arguments: Vec::new().into(),
                        erased_arguments: Vec::new().into(),
                        erased_proof_arguments: Vec::new().into(),
                        structural_arguments: Vec::new().into(),
                        claim_transfers: Vec::new().into(),
                        requirement_obligations: Vec::new().into(),
                        crash_continuations: Vec::new().into(),
                    },
                ));
            }
            let mut block = Block::plain(
                BlockId::new(1).unwrap(),
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            );
            block.operations = operations.into();
            let mut contract = MachineContract::empty(contract_id);
            contract.published_writes = Some(Vec::new());
            module.machines.push(TerminalMachine {
                assembly_target_requirement: RegisterTargetApplicability::Any,
                assembly_verbatim: false,
                id: machine_id,
                attachment: None,
                ranked_scc: None,
                structural_places: Default::default(),
                block_entry_claims: Default::default(),
                call_formations: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
                entry: BlockId::new(1).unwrap(),
                blocks: vec![block].into(),
                contract,
            });
        }
        let mut analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
        assert!(validate_write_frames_for_machines_with_analyses(&mut analyses, None).is_ok());

        // Negative twin: tampering with a caller's published write frame in a later wave fails.
        module.machines[599].contract.published_writes = Some(vec![(0, Vec::new())]);
        let mut analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
        let error =
            validate_write_frames_for_machines_with_analyses(&mut analyses, None).unwrap_err();
        assert_eq!(error.machine, Some(MachineId::new(600).unwrap()));
        assert_eq!(error.detail, "published write frame differs from its body");
    }

    #[test]
    fn pure_scalar_tile_write_frames_avoid_descriptor_adaptation_and_match_oracle() {
        use semantic_vocabulary::{
            BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, OperationId,
            ScalarType, ValueId,
        };
        use terminal_psi::{
            Block, MachineContract, Operation, OperationKind, OperationResult,
            RegisterTargetApplicability, SuccessorEdge, TerminalMachine, TerminalMachineResult,
            TerminalModule, Terminator, ValueDeclaration,
        };

        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let bool_ty = ScalarType::boolean_storage_type(1).unwrap();
        let scalar_decl = |id: u64, scalar_type: ScalarType| ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type,
            qualifications: Default::default(),
            secrecy: Default::default(),
        };

        // Machine 1: multi-block pure scalar CFG (accepted as `pure_scalar_tile`).
        let mut pure_contract = MachineContract::empty(ContractId::new(1).unwrap());
        pure_contract.parameters = vec![scalar_decl(1, u64_ty), scalar_decl(2, u64_ty)];
        pure_contract.result = TerminalMachineResult::Scalar(scalar_decl(1, u64_ty));
        let pure_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![
                {
                    let mut block = Block::plain(
                        BlockId::new(1).unwrap(),
                        Vec::new(),
                        Terminator::Conditional {
                            condition: ValueId::new(3).unwrap(),
                            when_true: SuccessorEdge {
                                edge: EdgeId::new(1).unwrap(),
                                target: BlockId::new(2).unwrap(),
                                arguments: Vec::new().into(),
                                erased_arguments: Vec::new().into(),
                                erased_proof_arguments: Vec::new().into(),
                                structural_arguments: Vec::new().into(),
                                cleanup_actions: Vec::new().into(),
                            }
                            .into(),
                            when_false: SuccessorEdge {
                                edge: EdgeId::new(2).unwrap(),
                                target: BlockId::new(3).unwrap(),
                                arguments: Vec::new().into(),
                                erased_arguments: Vec::new().into(),
                                erased_proof_arguments: Vec::new().into(),
                                structural_arguments: Vec::new().into(),
                                cleanup_actions: Vec::new().into(),
                            }
                            .into(),
                        },
                    );
                    block.operations = vec![Operation::unsuspended(
                        OperationId::new(1).unwrap(),
                        OperationResult::Scalar(scalar_decl(3, bool_ty)),
                        OperationKind::IntegerLessThan {
                            left: ValueId::new(1).unwrap(),
                            right: ValueId::new(2).unwrap(),
                        },
                    )]
                    .into();
                    block
                },
                Block::plain(
                    BlockId::new(2).unwrap(),
                    Vec::new(),
                    Terminator::Return {
                        edge: EdgeId::new(3).unwrap(),
                        value: ValueId::new(1).unwrap(),
                        cleanup_actions: Vec::new().into(),
                    },
                ),
                Block::plain(
                    BlockId::new(3).unwrap(),
                    Vec::new(),
                    Terminator::Return {
                        edge: EdgeId::new(4).unwrap(),
                        value: ValueId::new(2).unwrap(),
                        cleanup_actions: Vec::new().into(),
                    },
                ),
            ]
            .into(),
            contract: pure_contract,
        };

        // Machine 2: contains `IntegerBitOp` (like `resolve_u64_diff`), must fail closed
        // out of `pure_scalar_tile` and agree with unmodified `derive_write_frames` (`None`).
        let mut bitop_contract = MachineContract::empty(ContractId::new(2).unwrap());
        bitop_contract.parameters = vec![scalar_decl(1, u64_ty)];
        bitop_contract.result = TerminalMachineResult::Scalar(scalar_decl(1, u64_ty));
        let mut bitop_entry = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(1).unwrap(),
                target: BlockId::new(2).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            },
        );
        bitop_entry.operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(scalar_decl(2, u64_ty)),
                OperationKind::IntegerBitOp {
                    operation: semantic_vocabulary::ScalarBitOperation::TrailingZeros,
                    operand: ValueId::new(1).unwrap(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(scalar_decl(3, u64_ty)),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(0),
                },
            ),
        ]
        .into();
        let bitop_exit = Block::plain(
            BlockId::new(2).unwrap(),
            Vec::new(),
            Terminator::Return {
                edge: EdgeId::new(2).unwrap(),
                value: ValueId::new(2).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        let bitop_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(2).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![bitop_entry, bitop_exit].into(),
            contract: bitop_contract,
        };

        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        module.machines.push(pure_machine);
        module.machines.push(bitop_machine);

        let mut analyses = crate::module_analyses::ModuleAnalyses::new_for_storage(&module, false)
            .expect("analyses with tiles");
        assert!(
            analyses
                .tile_summary(0)
                .is_some_and(crate::module_analyses::MachineSummary::is_pure_scalar_tile)
        );
        assert!(
            !analyses
                .tile_summary(1)
                .is_some_and(crate::module_analyses::MachineSummary::is_pure_scalar_tile)
        );

        let tiled_frames =
            inferred_published_write_frames_in(&mut analyses, std::iter::empty()).expect("tiled");
        // Slot 0 settled via pure-scalar tile without adapting a `DescriptorMachine`.
        assert!(!analyses.warm_borrowed_storage_slots()[0]);

        let oracle_frames =
            inferred_published_write_frames(&module, std::iter::empty()).expect("oracle");
        assert_eq!(
            tiled_frames.get(MachineId::new(1).unwrap()),
            oracle_frames.get(MachineId::new(1).unwrap())
        );
        assert_eq!(
            tiled_frames.get(MachineId::new(1).unwrap()),
            Some(&Some(Vec::new()))
        );
        assert_eq!(
            tiled_frames.get(MachineId::new(2).unwrap()),
            oracle_frames.get(MachineId::new(2).unwrap())
        );
        assert_eq!(tiled_frames.get(MachineId::new(2).unwrap()), Some(&None));

        // Published frame round-trips through tile-less Stage 06 `validate_write_frames`.
        module.machines[0].contract.published_writes = Some(Vec::new());
        module.machines[1].contract.published_writes = None;
        assert!(validate_write_frames(&module).is_ok());
    }

    fn pack_write_frame_module_cleared(
        module: &TerminalModule,
    ) -> (WaveBodySlab, Vec<MachineBodySpan>, TerminalModule) {
        let mut builder = terminal_psi::machines::body_slab::WaveBodyBuilder::new(0);
        let spans: Vec<MachineBodySpan> = module
            .machines
            .iter()
            .map(|machine| builder.push_blocks(&machine.blocks))
            .collect();
        let slab = builder.finish();
        let mut cleared = module.clone();
        for machine in &mut cleared.machines {
            machine.blocks.clear();
        }
        assert!(cleared.machines.iter().all(|m| m.blocks.is_empty()));
        (slab, spans, cleared)
    }

    #[test]
    fn slab_write_frames_waves_and_validation_match_blocks_with_cleared_machine_blocks() {
        use crate::module_analyses::tests::machine;
        use semantic_vocabulary::{
            BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, OperationId,
            PlaceId, StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
        };
        use terminal_psi::{
            BindingRelevance, Block, MachineContract, Operation, OperationKind, OperationResult,
            RegisterTargetApplicability, StructuralAccess, StructuralFieldDeclaration,
            StructuralFieldType, StructuralMultiplicity, StructuralParameterDeclaration,
            StructuralPlaceDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
            StructuralTypeShape, TerminalIdentityIndex, TerminalMachine, Terminator,
        };

        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let record_ty = StructuralTypeId::new(1).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();
        let mut module = TerminalModule::declarations();
        module.types.structural_types = vec![StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: record_ty,
            identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: field_id,
                    field_type: StructuralFieldType::Scalar(u64_ty),
                    identity: TerminalIdentityIndex(2),
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        }];

        // Slot 0 (M1): pure scalar leaf (`scalar_leaf_slab == true`).
        let mut m1 = machine(
            1,
            vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: ValueId::new(1).unwrap(),
                    scalar_type: u64_ty,
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                }),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(7),
                },
            )],
        );
        m1.blocks[0].terminator = Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        };

        // Slot 1 (M2): writes field 1 of mutable borrow parameter place 1.
        let mut m2_contract = MachineContract::empty(ContractId::new(2).unwrap());
        m2_contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: record_ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::MutableBorrow,
            qualifications: Default::default(),
            projected_qualifications: Default::default(),
            additional_input_qualifications: Default::default(),
        }];
        let mut m2_block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        m2_block.operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: ValueId::new(1).unwrap(),
                    scalar_type: u64_ty,
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                }),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(9),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Unit,
                OperationKind::StructuralScalarFieldStore {
                    destination: PlaceId::new(1).unwrap(),
                    path: Vec::new(),
                    field: field_id,
                    value: ValueId::new(1).unwrap(),
                    range_obligation: None,
                },
            ),
        ]
        .into();
        let m2 = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(2).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: PlaceId::new(1).unwrap(),
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![m2_block].into(),
            contract: m2_contract,
        };

        // Slot 2 (M3): caller invoking M1 then forwarding mutable borrow to M2.
        let mut m3_contract = MachineContract::empty(ContractId::new(3).unwrap());
        m3_contract.structural_parameters = m2.contract.structural_parameters.clone();
        let mut m3_block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        m3_block.operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: MachineId::new(1).unwrap(),
                    arguments: Default::default(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: Default::default(),
                    claim_transfers: Default::default(),
                    requirement_obligations: Default::default(),
                    crash_continuations: Default::default(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: MachineId::new(2).unwrap(),
                    arguments: Default::default(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: vec![terminal_psi::StructuralArgument::whole(
                        PlaceId::new(1).unwrap(),
                        StructuralAccess::MutableBorrow,
                    )]
                    .into(),
                    claim_transfers: Default::default(),
                    requirement_obligations: Default::default(),
                    crash_continuations: Default::default(),
                },
            ),
        ]
        .into();
        let m3 = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(3).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: m2.structural_places.clone(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![m3_block].into(),
            contract: m3_contract,
        };

        // Slot 3 (M4): bodyless header (retains `None` for published write frames).
        let mut m4 = machine(4, Vec::new());
        m4.blocks.clear();

        module.machines.push(m1);
        module.machines.push(m2);
        module.machines.push(m3);
        module.machines.push(m4);

        let (slab, spans, mut cleared) = pack_write_frame_module_cleared(&module);

        // 1. `bottom_up_slot_waves_slab` parity (callees M1, M2 before caller M3).
        let slots = [0, 1, 2, 3];
        assert_eq!(
            bottom_up_slot_waves(&module, &slots, 2),
            bottom_up_slot_waves_slab(&cleared, &slots, 2, &slab, &spans)
        );

        // 2. `scalar_leaf_slab` parity on every machine.
        for (slot, orig) in module.machines.iter().enumerate() {
            assert_eq!(
                scalar_leaf(orig),
                scalar_leaf_slab(&cleared.machines[slot], &slab, spans[slot]),
                "scalar_leaf mismatch at slot {slot}"
            );
        }
        assert!(scalar_leaf_slab(&cleared.machines[0], &slab, spans[0]));
        assert!(!scalar_leaf_slab(&cleared.machines[1], &slab, spans[1]));

        // 3. `inferred_write_frames_slab`, `inferred_published_write_frames_slab`,
        //    `inferred_published_write_frames_in_slab`, and `for_in_slab` parity.
        let wf_blk = inferred_write_frames(&module).expect("inferred_write_frames");
        let wf_slb = inferred_write_frames_slab(&cleared, &slab, &spans)
            .expect("inferred_write_frames_slab");
        assert_eq!(wf_blk, wf_slb);

        let pub_blk =
            inferred_published_write_frames(&module, std::iter::empty()).expect("pub blocks");
        let pub_slb =
            inferred_published_write_frames_slab(&cleared, std::iter::empty(), &slab, &spans)
                .expect("pub slab");
        assert_eq!(pub_blk, pub_slb);
        assert_eq!(
            pub_slb.get(MachineId::new(1).unwrap()),
            Some(&Some(Vec::new()))
        );
        assert_eq!(pub_slb.get(MachineId::new(4).unwrap()), Some(&None));
        assert!(
            pub_slb
                .get(MachineId::new(2).unwrap())
                .and_then(Option::as_ref)
                .is_some_and(|rows| !rows.is_empty())
        );
        assert_eq!(
            pub_slb.get(MachineId::new(2).unwrap()),
            pub_slb.get(MachineId::new(3).unwrap())
        );

        let mut analyses_blk = crate::ModuleAnalyses::new(&module).unwrap();
        let mut analyses_slb = crate::ModuleAnalyses::new(&cleared).unwrap();
        let in_blk =
            inferred_published_write_frames_in(&mut analyses_blk, std::iter::empty()).unwrap();
        let in_slb = inferred_published_write_frames_in_slab(
            &mut analyses_slb,
            std::iter::empty(),
            &slab,
            &spans,
        )
        .unwrap();
        assert_eq!(in_blk, in_slb);

        let for_blk =
            inferred_published_write_frames_for_in(&mut analyses_blk, std::iter::empty(), &|m| {
                m.id == MachineId::new(3).unwrap()
            })
            .unwrap();
        let for_slb = inferred_published_write_frames_for_in_slab(
            &mut analyses_slb,
            std::iter::empty(),
            &|m| m.id == MachineId::new(3).unwrap(),
            &slab,
            &spans,
        )
        .unwrap();
        assert_eq!(for_blk, for_slb);

        // 4. `validate_write_frames*` slab parity + tampering refusal + mask skipping.
        for (orig, clr) in module.machines.iter_mut().zip(&mut cleared.machines) {
            let frame = pub_blk.get(orig.id).cloned().flatten();
            orig.contract.published_writes = frame.clone();
            clr.contract.published_writes = frame;
        }
        assert!(validate_write_frames(&module).is_ok());
        assert!(validate_write_frames_slab(&cleared, &slab, &spans).is_ok());
        let mut val_analyses_slb = crate::ModuleAnalyses::new(&cleared).unwrap();
        assert!(
            validate_write_frames_with_analyses_slab(&mut val_analyses_slb, &slab, &spans).is_ok()
        );

        // Tamper M3: both block and slab refuse with identical WriteFrameError.
        module.machines[2].contract.published_writes = Some(Vec::new());
        cleared.machines[2].contract.published_writes = Some(Vec::new());
        let err_blk = validate_write_frames(&module).unwrap_err();
        let err_slb = validate_write_frames_slab(&cleared, &slab, &spans).unwrap_err();
        assert_eq!(err_blk.machine, err_slb.machine);
        assert_eq!(err_blk.detail, err_slb.detail);
        assert_eq!(err_slb.machine, Some(MachineId::new(3).unwrap()));

        // Partial mask skipping M3 succeeds on both block and slab.
        let mask = [true, true, false, false];
        let mut m_blk = crate::ModuleAnalyses::new(&module).unwrap();
        let mut m_slb = crate::ModuleAnalyses::new(&cleared).unwrap();
        assert!(validate_write_frames_for_machines_with_analyses(&mut m_blk, Some(&mask)).is_ok());
        assert!(
            validate_write_frames_for_machines_with_analyses_slab(
                &mut m_slb,
                Some(&mask),
                &slab,
                &spans
            )
            .is_ok()
        );

        // 5. `direct_write_frame_dependencies_slab` parity with cleared blocks.
        let reqs = [
            DirectWriteFrameRequest {
                owner: MachineId::new(2).unwrap(),
                static_callbacks: &[],
                forwarded_calls: &[],
            },
            DirectWriteFrameRequest {
                owner: MachineId::new(3).unwrap(),
                static_callbacks: &[],
                forwarded_calls: &[],
            },
        ];
        let dep_blk = direct_write_frame_dependencies(&module, &reqs).expect("dep blocks");
        let dep_slb =
            direct_write_frame_dependencies_slab(&cleared, &reqs, &slab, &spans).expect("dep slab");
        assert_eq!(dep_blk.len(), dep_slb.len());
        for (l, r) in dep_blk.iter().zip(&dep_slb) {
            assert_eq!(l.term, r.term);
            assert_eq!(l.forwarded.len(), r.forwarded.len());
        }

        // 6. Negative twin: undeclared callee ID in slab body refuses identically.
        let mut bad_mod = TerminalModule::declarations();
        bad_mod.machines.push(machine(
            1,
            vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: MachineId::new(99).unwrap(),
                    arguments: Default::default(),
                    erased_arguments: Default::default(),
                    erased_proof_arguments: Default::default(),
                    structural_arguments: Default::default(),
                    claim_transfers: Default::default(),
                    requirement_obligations: Default::default(),
                    crash_continuations: Default::default(),
                },
            )],
        ));
        let (bad_slab, bad_spans, cleared_bad) = pack_write_frame_module_cleared(&bad_mod);
        let bad_blk_err = inferred_write_frames(&bad_mod).unwrap_err();
        let bad_slb_err =
            inferred_write_frames_slab(&cleared_bad, &bad_slab, &bad_spans).unwrap_err();
        assert_eq!(bad_blk_err.machine, bad_slb_err.machine);
        assert_eq!(bad_blk_err.detail, bad_slb_err.detail);
        assert_eq!(bad_slb_err.machine, Some(MachineId::new(99).unwrap()));
    }
}
