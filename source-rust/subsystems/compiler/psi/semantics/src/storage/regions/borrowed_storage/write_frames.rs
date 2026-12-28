// Infers, validates, and converts per-machine published write frames and
// generic write-frame dependencies across a module's call graph.

use crate::descriptor_results::{
    DescriptorAnalysis, DescriptorGraphError, DescriptorMachine, terminal_flow,
};
use arena::IdTable;
use semantic_vocabulary::MachineId;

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

/// An unreadable body cannot publish a precise write frame. Independent bodies
/// can still publish the paths they write through their parameters.
pub fn inferred_write_frames(
    module: &terminal_psi::TerminalModule,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames(module, None, &|_| true, &|_| Ok(()))
}

/// Every checked body infers and publishes its write frame. Bodyless headers
/// retain `None` (the conservative ceiling); a checked body that writes only
/// locals publishes `Some([])` (an empty frame).
pub fn inferred_published_write_frames(
    module: &terminal_psi::TerminalModule,
    _selected_operations: impl Iterator<Item = MachineId>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames(module, None, &|machine| !machine.blocks.is_empty(), &|_| {
        Ok(())
    })
}

/// Like [`inferred_published_write_frames`], reusing prebuilt module indices
/// (`MachineSlots`, `ZeroedCases`, `StructuralTypeIndex`) from `analyses`.
pub fn inferred_published_write_frames_in(
    analyses: &crate::module_analyses::ModuleAnalyses<'_>,
    _selected_operations: impl Iterator<Item = MachineId>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    inferred_published_write_frames_for_in(analyses, _selected_operations, &|machine| {
        !machine.blocks.is_empty()
    })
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
    let max_wave = max_wave.max(1);
    if slots.len() <= max_wave {
        return if slots.is_empty() {
            Vec::new()
        } else {
            vec![slots.to_vec()]
        };
    }
    let machine_count = module.machines.len();
    let dense_ids = module
        .machines
        .iter()
        .enumerate()
        .all(|(slot, machine)| machine.id.get() as usize == slot + 1);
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
        let mut record_callee = |callee_id: MachineId| {
            let callee_slot = if dense_ids {
                usize::try_from(callee_id.get() - 1).ok()
            } else {
                module.machine_position(callee_id)
            };
            let Some(callee_slot) = callee_slot.filter(|&index| index < machine_count) else {
                return;
            };
            let local_callee = in_subset[callee_slot];
            if local_callee != u32::MAX && local_callee as usize != local_caller {
                seen_callees.push(local_callee);
            }
        };
        for call in machine.module_invocations() {
            record_callee(call.inputs.callee);
        }
        for block in &machine.blocks {
            if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                record_callee(*callee);
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        record_callee(cleanup.cleanup_machine);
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
    let mut ready: Vec<usize> = (0..local_count)
        .filter(|&index| in_degree[index] == 0)
        .collect();
    let mut next_ready: Vec<usize> = Vec::new();
    let mut waves: Vec<Vec<usize>> = Vec::new();
    let mut scheduled_count = 0usize;
    let mut next_unscheduled = 0usize;
    while scheduled_count < local_count {
        if ready.is_empty() {
            while next_unscheduled < local_count && scheduled[next_unscheduled] {
                next_unscheduled += 1;
            }
            if next_unscheduled >= local_count {
                break;
            }
            // Pull a bounded chunk of remaining cycle members so eviction stays bounded.
            let mut cursor = next_unscheduled;
            while cursor < local_count && ready.len() < max_wave {
                if !scheduled[cursor] {
                    ready.push(cursor);
                }
                cursor += 1;
            }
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

/// Like [`inferred_published_write_frames_for_in`], streaming inference in
/// bottom-up call-graph waves and evicting adapted `DescriptorMachine` rows
/// between waves while keeping `ModuleSummaries` and callee rosters warm.
pub fn inferred_published_write_frames_streaming(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    _selected_operations: impl Iterator<Item = MachineId>,
    include: &(impl Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames_streaming(analyses, include, &|_| Ok(()))
}

/// Like [`inferred_published_write_frames_in`], computing published write frames
/// only for machines selected by `include` (while still reading callee summaries
/// for the full module graph).
pub fn inferred_published_write_frames_for_in(
    analyses: &crate::module_analyses::ModuleAnalyses<'_>,
    _selected_operations: impl Iterator<Item = MachineId>,
    include: &(impl Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames(analyses.module(), Some(analyses), include, &|_| Ok(()))
}

fn derive_write_frames_streaming(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    include: &(impl Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
    unreadable: &impl Fn(DescriptorGraphError) -> Result<(), WriteFrameError>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    const WRITE_FRAME_WAVE_MACHINES: usize = 512;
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
    if !analyses.has_no_dynamic_calls() {
        return derive_write_frames(module, Some(analyses), include, unreadable);
    }
    let mut checked_provider_slots: Vec<bool> = Vec::new();
    let mut checked_provider_count = 0usize;
    if !module.interfaces.provider_selections.is_empty() {
        let checked_ids = analyses.boundary_providers().checked_provider_ids();
        if !checked_ids.is_empty() {
            checked_provider_slots = vec![false; module.machines.len()];
            for (slot, machine) in module.machines.iter().enumerate() {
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
    checked_provider_count += analyses.mark_stale_write_frame_slots(&mut checked_provider_slots);
    let waves = bottom_up_slot_waves(module, &included_slots, WRITE_FRAME_WAVE_MACHINES);
    let wave_count = waves.len();
    let multi_wave = wave_count > 1;
    let affected_summaries = (checked_provider_count > 0)
        .then(|| crate::descriptors::dataflow::ModuleSummaries::for_replaced_rows(module));
    for (wave_index, wave_slots) in waves.into_iter().enumerate() {
        if checked_provider_count == 0 {
            let shared_rows =
                analyses.borrowed_storage_write_frame_rows_for(&wave_slots, unreadable)?;
            let new_analysis = || {
                analyses.analysis(
                    crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                    &shared_rows,
                )
            };
            let infer = |analysis: &mut DescriptorAnalysis<'_>, slot: usize| {
                let machine = &module.machines[slot];
                let result = machine_write_frame(machine, analysis)
                    .map_err(|detail| WriteFrameError::at(machine.id, detail));
                analysis.release_storage_snapshots();
                result.map(|frame| (machine.id, frame))
            };
            for result in crate::ordered_work::map_in_order(wave_slots.clone(), new_analysis, infer)
            {
                let (identity, frame) = result?;
                *frames.get_mut(identity).ok_or_else(|| {
                    WriteFrameError::at(identity, "write-frame owner disappeared")
                })? = frame;
            }
        } else {
            let affected_summaries = affected_summaries
                .as_ref()
                .expect("affected summaries prepared for hybrid write frames");
            let hybrid = analyses.hybrid_write_frame_rows(
                &wave_slots,
                &checked_provider_slots,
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
                        affected_summaries,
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
            let infer = |(shared_analysis, hybrid_analysis): &mut (
                DescriptorAnalysis<'_>,
                DescriptorAnalysis<'_>,
            ),
                         slot: usize| {
                let machine = &module.machines[slot];
                if hybrid.is_affected(slot) {
                    frame_of(machine, hybrid_analysis)
                } else {
                    frame_of(machine, shared_analysis)
                }
            };
            for result in crate::ordered_work::map_in_order(wave_slots.clone(), new_analyses, infer)
            {
                let (identity, frame) = result?;
                *frames.get_mut(identity).ok_or_else(|| {
                    WriteFrameError::at(identity, "write-frame owner disappeared")
                })? = frame;
            }
        }
        if multi_wave {
            // Because waves execute bottom-up and `ModuleSummaries` now retains
            // each completed machine's `precise_write_frame` and
            // `CalleeWriteFrameMeta`, no later wave needs this wave's adapted
            // `DescriptorMachine` rows; evict only finished slots so rows
            // already warm for future waves stay resident without re-adaptation.
            analyses.evict_slots(&wave_slots);
            if module.machines.len() >= 1024
                && ((wave_index + 1).is_multiple_of(4) || wave_index + 1 == wave_count)
            {
                worker_budget::purge_phase_memory();
            }
        }
    }
    Ok(frames)
}

fn derive_write_frames(
    module: &terminal_psi::TerminalModule,
    analyses: Option<&crate::module_analyses::ModuleAnalyses<'_>>,
    include: &(impl Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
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
        if include(machine) {
            included_slots.push(slot);
        }
    }
    if included_slots.is_empty() {
        return Ok(frames);
    }
    let mut checked_provider_slots: Vec<bool> = Vec::new();
    let mut checked_provider_count = 0usize;
    let can_use_bundle =
        analyses.is_some_and(crate::module_analyses::ModuleAnalyses::has_no_dynamic_calls);
    let can_reuse_shared_rows = if can_use_bundle {
        let analyses = analyses.expect("bundle guard checked analyses");
        if !module.interfaces.provider_selections.is_empty() {
            let checked_ids = analyses.boundary_providers().checked_provider_ids();
            if !checked_ids.is_empty() {
                checked_provider_slots = vec![false; module.machines.len()];
                for (slot, machine) in module.machines.iter().enumerate() {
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
        // A warm `BorrowedStorage` row adapted before `completion_receipts` were
        // attached (or with an earlier provider selection) can retain
        // `CheckedProvider(_)` or a stale non-`Opaque` effect even when the live
        // `boundary_call_write_effect_for_row` now returns `Opaque`. Override
        // every such row (and its reverse-caller closure) via `hybrid_write_frame_rows`.
        checked_provider_count +=
            analyses.mark_stale_write_frame_slots(&mut checked_provider_slots);
        checked_provider_count == 0
    } else {
        false
    };
    let shared_rows = if can_reuse_shared_rows {
        let analyses = analyses.expect("shared-row guard checked analyses");
        if included_slots.len() < module.machines.len() {
            Some(analyses.borrowed_storage_write_frame_rows_for(&included_slots, unreadable)?)
        } else {
            Some(analyses.borrowed_storage_write_frame_rows(unreadable)?)
        }
    } else {
        None
    };
    if shared_rows.is_none() && can_use_bundle {
        let analyses = analyses.expect("bundle guard checked analyses");
        let hybrid = analyses.hybrid_write_frame_rows(
            &included_slots,
            &checked_provider_slots,
            unreadable,
        )?;
        let shared_for_unaffected = hybrid.shared_rows();
        let affected_summaries =
            crate::descriptors::dataflow::ModuleSummaries::for_replaced_rows(module);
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
                    &affected_summaries,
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
        let infer = |(shared_analysis, hybrid_analysis): &mut (
            DescriptorAnalysis<'_>,
            DescriptorAnalysis<'_>,
        ),
                     slot: usize| {
            let machine = &module.machines[slot];
            if hybrid.is_affected(slot) {
                frame_of(machine, hybrid_analysis)
            } else {
                frame_of(machine, shared_analysis)
            }
        };
        // Rows and completed summaries are immutable once published, so the
        // frames do not depend on which worker reaches a machine first.
        for frame in crate::ordered_work::map_in_order(included_slots, new_analyses, infer) {
            let (identity, frame) = frame?;
            *frames
                .get_mut(identity)
                .ok_or_else(|| WriteFrameError::at(identity, "write-frame owner disappeared"))? =
                frame;
        }
        return Ok(frames);
    }
    let mut owned_graph = Vec::new();
    if shared_rows.is_none() {
        let rows = write_frame_rows(module, analyses);
        owned_graph.reserve(rows.len());
        for row in rows {
            match row {
                Ok(body) => owned_graph.push(body),
                Err(
                    error @ (DescriptorGraphError::IncompleteMachine { .. }
                    | DescriptorGraphError::InexactReferenceBacking { .. }),
                ) => unreadable(error)?,
                Err(DescriptorGraphError::MissingOrAmbiguousMachine(machine)) => {
                    return Err(WriteFrameError::at(
                        machine,
                        "write frame has no unique machine",
                    ));
                }
            }
        }
    }
    if let Some(rows) = &shared_rows {
        let analyses = analyses.expect("shared-row guard checked analyses");
        let new_analysis = || {
            analyses.analysis(
                crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                rows,
            )
        };
        let infer = |analysis: &mut DescriptorAnalysis<'_>, slot: usize| {
            let machine = &module.machines[slot];
            let result = machine_write_frame(machine, analysis)
                .map_err(|detail| WriteFrameError::at(machine.id, detail));
            analysis.release_storage_snapshots();
            result.map(|frame| (machine.id, frame))
        };
        for result in crate::ordered_work::map_in_order(included_slots, new_analysis, infer) {
            let (identity, frame) = result?;
            *frames
                .get_mut(identity)
                .ok_or_else(|| WriteFrameError::at(identity, "write-frame owner disappeared"))? =
                frame;
        }
        return Ok(frames);
    }
    let graph_refs: Vec<&DescriptorMachine> = owned_graph.iter().collect();
    let new_analysis = || match analyses {
        Some(analyses) => DescriptorAnalysis::with_borrowed_storage_slots_indexed(
            &module.types.structural_types,
            analyses.types(),
            &owned_graph,
        ),
        None => DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            &owned_graph,
        ),
    };
    let infer = |analysis: &mut DescriptorAnalysis<'_>, body: &&DescriptorMachine| {
        let machine = frame_owner(module, body.id)?;
        if !include(machine) {
            return Ok(None);
        }
        let result = machine_write_frame(machine, analysis)
            .map_err(|detail| WriteFrameError::at(machine.id, detail));
        analysis.release_storage_snapshots();
        result.map(|frame| Some((machine.id, frame)))
    };
    let mut analysis = new_analysis();
    for body in &graph_refs {
        if let Some((identity, frame)) = infer(&mut analysis, body)? {
            *frames
                .get_mut(identity)
                .ok_or_else(|| WriteFrameError::at(identity, "write-frame owner disappeared"))? =
                frame;
        }
    }
    Ok(frames)
}

// Frame inference visits every body in its checked table order. A dynamic
// caller resolves stored selectors from actual writes and unchanged storage
// in the initial rows. Both passes keep those reads, writes and edge bindings.
fn write_frame_rows(
    module: &terminal_psi::TerminalModule,
    analyses: Option<&crate::module_analyses::ModuleAnalyses<'_>>,
) -> Vec<Result<DescriptorMachine, DescriptorGraphError>> {
    let roster: Vec<_> = module.machines.iter().collect();
    let owned_zeroed = analyses
        .is_none()
        .then(|| crate::module_analyses::ZeroedCases::new(&module.types.structural_types));
    let zeroed = analyses
        .map(crate::module_analyses::ModuleAnalyses::zeroed_cases)
        .unwrap_or_else(|| owned_zeroed.as_ref().expect("owned zeroed cases built"));
    let owned_slots = analyses
        .is_none()
        .then(|| crate::module_analyses::MachineSlots::new(module).ok())
        .flatten();
    let machine_slots = analyses
        .map(crate::module_analyses::ModuleAnalyses::machine_slots)
        .or(owned_slots.as_ref());
    let tracks_native_addresses = analyses.map_or_else(
        || crate::storage::native_borrows::tracks_native_addresses(module),
        crate::module_analyses::ModuleAnalyses::tracks_native_addresses,
    );
    let unsafe_write_services = analyses.map_or_else(
        || crate::module_analyses::resolve_unsafe_write_services(module),
        crate::module_analyses::ModuleAnalyses::unsafe_write_services,
    );
    let adapt = |body, selectors: Option<&[DescriptorMachine]>| {
        terminal_flow::adapt(
            tracks_native_addresses,
            module,
            &roster,
            body,
            terminal_flow::RowPurpose::WriteFrame,
            &[],
            selectors,
            Default::default(),
            zeroed,
            machine_slots,
            Some(unsafe_write_services),
            analyses.map(crate::module_analyses::ModuleAnalyses::boundary_providers),
        )
    };
    let mut rows: Vec<_> = roster.iter().map(|body| adapt(body, None)).collect();
    // The closure also refuses a known callee absent from the module. The
    // caller can publish an effects body or multiple possible realizations.
    let mut missing = None;
    for row in rows.iter().flatten() {
        crate::module_analyses::for_each_callee(row, |id| {
            if id.get() > roster.len() as u64 {
                missing = Some(missing.map_or(id, |old: MachineId| old.min(id)));
            }
        });
    }
    if let Some(id) = missing {
        rows.push(Err(DescriptorGraphError::MissingOrAmbiguousMachine(id)));
    }
    rows
}

// Frame inference checked every machine ID against its table position before reading bodies.
fn frame_owner(
    module: &terminal_psi::TerminalModule,
    id: MachineId,
) -> Result<&terminal_psi::TerminalMachine, WriteFrameError> {
    usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| module.machines.get(position))
        .ok_or_else(|| WriteFrameError::at(id, "write frame has no source machine"))
}

fn machine_write_frame(
    machine: &terminal_psi::TerminalMachine,
    analysis: &mut DescriptorAnalysis<'_>,
) -> Result<terminal_psi::PublishedWriteFrame, &'static str> {
    use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;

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
pub fn direct_write_frame_dependencies(
    module: &terminal_psi::TerminalModule,
    requests: &[DirectWriteFrameRequest<'_>],
) -> Result<Vec<DirectWriteFrameDependency>, WriteFrameError> {
    use crate::descriptors::dataflow::StorageWriteTarget;
    use crate::descriptors::dataflow::engine::{
        ForwardedWriteSite, RawWriteFrameMapping, StaticCallbackWriteSite,
    };

    if requests.is_empty() {
        return Ok(Vec::new());
    }
    let mut graph = Vec::with_capacity(module.machines.len());
    for row in write_frame_rows(module, None) {
        match row {
            Ok(body) => graph.push(body),
            Err(
                DescriptorGraphError::IncompleteMachine { .. }
                | DescriptorGraphError::InexactReferenceBacking { .. },
            ) => {}
            Err(DescriptorGraphError::MissingOrAmbiguousMachine(machine)) => {
                return Err(WriteFrameError::at(
                    machine,
                    "write frame has no unique machine",
                ));
            }
        }
    }
    let tracks_native_addresses = crate::storage::native_borrows::tracks_native_addresses(module);
    let mut analysis =
        DescriptorAnalysis::with_borrowed_storage_slots(&module.types.structural_types, &graph);
    let mut results = Vec::with_capacity(requests.len());
    let mut scalar_storage_ids: Vec<semantic_vocabulary::ValueId> = Vec::new();
    let mut site_scalar_spans: Vec<(usize, usize, usize)> = Vec::new();
    for request in requests {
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
    Ok(results)
}

/// A supplied frame is usable only when the canonical body derives it.
/// Omitting a summary keeps the ceiling and grants no precision. A
/// bodyless header cannot invent an empty or narrowed write promise.
pub fn validate_write_frames(module: &terminal_psi::TerminalModule) -> Result<(), WriteFrameError> {
    validate_write_frames_inner(module, None, None)
}

/// Like [`validate_write_frames`], reusing prebuilt module indices and shared
/// borrowed-storage rows from `analyses` instead of re-adapting the module.
pub fn validate_write_frames_with_analyses(
    analyses: &crate::module_analyses::ModuleAnalyses<'_>,
) -> Result<(), WriteFrameError> {
    validate_write_frames_inner(analyses.module(), Some(analyses), None)
}

/// Like [`validate_write_frames_for_machines_with_analyses`], streaming
/// validation in bottom-up call-graph waves and evicting adapted
/// `DescriptorMachine` rows between waves while retaining `ModuleSummaries`.
pub fn validate_write_frames_streaming(
    analyses: &mut crate::module_analyses::ModuleAnalyses<'_>,
    changed_non_scalar: Option<&[bool]>,
) -> Result<(), WriteFrameError> {
    let module = analyses.module();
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
    let matches_mask = |machine: &terminal_psi::TerminalMachine| {
        let Some(mask) = changed_non_scalar else {
            return true;
        };
        if mask.len() != module.machines.len() {
            return true;
        }
        !matches!(usize::try_from(machine.id.get() - 1), Ok(slot) if mask.get(slot) == Some(&false))
    };
    if module
        .machines
        .iter()
        .all(|machine| machine.contract.published_writes.is_none() || !matches_mask(machine))
    {
        return Ok(());
    }
    let inferred = derive_write_frames_streaming(
        analyses,
        &|machine| machine.contract.published_writes.is_some() && matches_mask(machine),
        &|error| {
            let machine = error.machine();
            if frame_owner(module, machine)?
                .contract
                .published_writes
                .is_some()
            {
                return Err(WriteFrameError::at(
                    machine,
                    error.detail().unwrap_or(
                        "cannot read the storage used by a body with a published write frame",
                    ),
                ));
            }
            Ok(())
        },
    )?;
    for machine in &module.machines {
        if !matches_mask(machine) {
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

/// Like [`validate_write_frames_with_analyses`], restricting validation to
/// machines marked `true` in `changed_non_scalar` when `Some` (Pass 2
/// optimization rechecks where pure scalar rewrites cannot add structural writes).
pub fn validate_write_frames_for_machines_with_analyses(
    analyses: &crate::module_analyses::ModuleAnalyses<'_>,
    changed_non_scalar: Option<&[bool]>,
) -> Result<(), WriteFrameError> {
    validate_write_frames_inner(analyses.module(), Some(analyses), changed_non_scalar)
}

fn validate_write_frames_inner(
    module: &terminal_psi::TerminalModule,
    analyses: Option<&crate::module_analyses::ModuleAnalyses<'_>>,
    changed_non_scalar: Option<&[bool]>,
) -> Result<(), WriteFrameError> {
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
    let matches_mask = |machine: &terminal_psi::TerminalMachine| {
        let Some(mask) = changed_non_scalar else {
            return true;
        };
        if mask.len() != module.machines.len() {
            return true;
        }
        // A missing or invalid machine slot must be checked.
        !matches!(usize::try_from(machine.id.get() - 1), Ok(slot) if mask.get(slot) == Some(&false))
    };
    if module
        .machines
        .iter()
        .all(|machine| machine.contract.published_writes.is_none() || !matches_mask(machine))
    {
        return Ok(());
    }
    let inferred = derive_write_frames(
        module,
        analyses,
        &|machine| machine.contract.published_writes.is_some() && matches_mask(machine),
        &|error| {
            let machine = error.machine();
            if frame_owner(module, machine)?
                .contract
                .published_writes
                .is_some()
            {
                return Err(WriteFrameError::at(
                    machine,
                    error.detail().unwrap_or(
                        "cannot read the storage used by a body with a published write frame",
                    ),
                ));
            }
            Ok(())
        },
    )?;
    for machine in &module.machines {
        if !matches_mask(machine) {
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
    fn omitting_scalar_premises_still_refuses_conflicting_formal_types() {
        let mut body = crate::module_analyses::tests::machine(1, Vec::new());
        let id = body.id;
        let formal = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Boolean,
            qualifications: ScalarQualificationSetId::ZERO,
        };
        body.parameters.push(formal);
        body.erased_scalar_formals.push(formal);
        body.requires.push(Proposition::Truth);
        body.published_writes = Some(Vec::new());
        let mut module = TerminalModule::for_entry(id);
        module.machines.push(body);
        assert!(validate_write_frames(&module).is_ok());
        let row = write_frame_rows(&module, None).pop().unwrap().unwrap();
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
            scalar_type: ScalarType::Boolean,
            qualifications: ScalarQualificationSetId::ZERO,
        };
        let mut machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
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
                    cleanup_actions: Vec::new(),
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
                        cleanup_actions: Vec::new(),
                    },
                )]
                .into(),
                contract: MachineContract::empty(contract_id),
            });
        }

        let analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
        let shared = inferred_published_write_frames_in(&analyses, std::iter::empty()).unwrap();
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
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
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
                crash_routes: Vec::new(),
                structural_parameters: vec![structural_parameter.clone()],
                result: BoundaryMachineResult::Unit,
                result_reference_regions: Vec::new(),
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
                    cleanup_actions: Vec::new(),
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
                cleanup_actions: Vec::new(),
            },
        );
        caller_block.operations.push(Operation::unsuspended(
            op_id,
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: boundary_id,
                arguments: Vec::new(),
                structural_arguments: vec![StructuralArgument {
                    place: place_id,
                    path: Vec::new(),
                    access: StructuralAccess::Owned,
                }],
                completion_receipts: Vec::new(),
                requirement_obligations: Vec::new(),
            },
        ));
        module.machines.push(TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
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
        // Warm the BorrowedStorage row while `completion_receipts` is empty,
        // caching `CheckedProvider(provider_machine_id)` in the shared family.
        let analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
        let rows = analyses
            .descriptor_closure(
                crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                [caller_machine_id],
            )
            .unwrap();
        let warm_row = rows.machine(caller_machine_id).unwrap();
        assert!(warm_row.known_invocations().any(|(_, call)| matches!(
            call.target,
            DescriptorInvocationTarget::Provider {
                write_effect: crate::descriptor_results::ProviderWriteEffect::CheckedProvider(id),
                ..
            } if id == provider_machine_id
        )));
        drop(rows);
        let reusable = analyses.into_reusable();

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
                path: Vec::new(),
            });
        }
        let rebound =
            crate::module_analyses::ModuleAnalyses::from_reusable(&module, reusable, &[]).unwrap();
        let parallel = worker_budget::ExecutionBudget::with_workers(4).unwrap();
        let shared = parallel
            .run(|| inferred_published_write_frames_in(&rebound, std::iter::empty()))
            .unwrap();
        let standalone = inferred_published_write_frames(&module, std::iter::empty()).unwrap();
        assert_eq!(shared.get(caller_machine_id), Some(&None));
        assert_eq!(shared, standalone);
    }

    #[test]
    fn streaming_write_frame_validation_agrees_across_multi_wave_evictions() {
        use semantic_vocabulary::{BlockId, ContractId, EdgeId, OperationId};
        use terminal_psi::{
            Block, MachineContract, Operation, OperationKind, OperationResult,
            RegisterTargetApplicability, TerminalMachine, TerminalModule, Terminator,
        };

        // 600 machines forces multiple bottom-up waves (> WRITE_FRAME_WAVE_MACHINES = 512)
        // with inter-wave call edges so `evict_descriptor_rows()` exercises `callees_by_slot`
        // and `ModuleSummaries` handoff across wave boundaries.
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
                        arguments: Vec::new(),
                        erased_arguments: Vec::new(),
                        erased_proof_arguments: Vec::new(),
                        structural_arguments: Vec::new(),
                        claim_transfers: Vec::new(),
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                    },
                ));
            }
            let mut block = Block::plain(
                BlockId::new(1).unwrap(),
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new(),
                },
            );
            block.operations = operations.into();
            let mut contract = MachineContract::empty(contract_id);
            contract.published_writes = Some(Vec::new());
            module.machines.push(TerminalMachine {
                assembly_target_requirement: RegisterTargetApplicability::Any,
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
        assert!(validate_write_frames_streaming(&mut analyses, None).is_ok());

        // Negative twin: tampering with a caller's published write frame in a later wave fails.
        module.machines[599].contract.published_writes = Some(vec![(0, Vec::new())]);
        let mut analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
        let error = validate_write_frames_streaming(&mut analyses, None).unwrap_err();
        assert_eq!(error.machine, Some(MachineId::new(600).unwrap()));
        assert_eq!(error.detail, "published write frame differs from its body");
    }
}
