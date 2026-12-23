// Infers, validates, and converts per-machine published write frames and
// generic write-frame dependencies across a module's call graph.

use crate::descriptor_results::{
    DescriptorAnalysis, DescriptorGraphError, DescriptorInvocationTarget, DescriptorMachine,
    terminal_flow,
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
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.detail)?;
        if let Some(machine) = self.machine {
            write!(f, " in {machine:?}")?;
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

/// Like [`inferred_published_write_frames_in`], computing published write frames
/// only for machines selected by `include` (while still reading callee summaries
/// for the full module graph).
pub fn inferred_published_write_frames_for_in(
    analyses: &crate::module_analyses::ModuleAnalyses<'_>,
    _selected_operations: impl Iterator<Item = MachineId>,
    include: &(dyn Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames(analyses.module(), Some(analyses), include, &|_| Ok(()))
}

fn derive_write_frames(
    module: &terminal_psi::TerminalModule,
    analyses: Option<&crate::module_analyses::ModuleAnalyses<'_>>,
    include: &(dyn Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
    unreadable: &dyn Fn(DescriptorGraphError) -> Result<(), WriteFrameError>,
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
    let can_reuse_shared_rows = analyses.is_some_and(|analyses| {
        module.interfaces.external_providers.is_empty()
            && module.interfaces.provider_candidates.is_empty()
            && analyses.has_no_dynamic_calls()
    });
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
    let mut owned_graph = Vec::new();
    if shared_rows.is_none() {
        owned_graph.reserve(module.machines.len());
        for row in write_frame_rows(module, analyses) {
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
    let graph_refs: Vec<&DescriptorMachine> = match &shared_rows {
        Some(rows) => rows.iter().collect(),
        None => owned_graph.iter().collect(),
    };
    if worker_budget::current_workers() <= 1 || graph_refs.len() < 32 {
        let mut analysis = match (analyses, &shared_rows) {
            (Some(analyses), Some(rows)) => analyses.analysis(
                crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                rows,
            ),
            (Some(analyses), None) => DescriptorAnalysis::with_borrowed_storage_slots_indexed(
                &module.types.structural_types,
                analyses.types(),
                &owned_graph,
            ),
            (None, _) => DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &owned_graph,
            ),
        };
        for &body in &graph_refs {
            let machine = frame_owner(module, body.id)?;
            if !include(machine) {
                continue;
            }
            let frame = machine_write_frame(machine, &mut analysis)
                .map_err(|detail| WriteFrameError::at(machine.id, detail))?;
            *frames.get_mut(machine.id).ok_or_else(|| {
                WriteFrameError::at(machine.id, "write-frame owner disappeared")
            })? = frame;
            analysis.release_storage_snapshots();
        }
        return Ok(frames);
    }

    // Partition acyclic machines into callee-first waves so each wave's
    // write frames run in parallel while borrowing completed callee summaries
    // from earlier waves. Cyclic machines (and their callers) finish in the
    // sequential tail with the same precomputed callee summaries.
    struct FlatCsr {
        offsets: Vec<usize>,
        values: Vec<usize>,
    }

    impl FlatCsr {
        #[inline]
        fn slice(&self, index: usize) -> &[usize] {
            &self.values[self.offsets[index]..self.offsets[index + 1]]
        }
    }

    let mut slot_by_id = vec![None; module.machines.len() + 1];
    for (slot, body) in graph_refs.iter().enumerate() {
        let index = body.id.get() as usize;
        if let Some(entry) = slot_by_id.get_mut(index) {
            *entry = Some(slot);
        }
    }
    let mut callee_offsets = Vec::with_capacity(graph_refs.len() + 1);
    let mut callee_values = Vec::new();
    callee_offsets.push(0);
    for (slot, body) in graph_refs.iter().enumerate() {
        let row_start = callee_values.len();
        let mut add_callee = |target: MachineId| {
            if let Some(&Some(callee_slot)) = slot_by_id.get(target.get() as usize)
                && callee_slot != slot
            {
                callee_values.push(callee_slot);
            }
        };
        for (position, call) in body.known_invocations() {
            if let Some(crate::descriptor_lifetimes::ActivationAccess::Step(worker)) =
                body.activation_access(*position, call.owner)
            {
                add_callee(worker);
                continue;
            }
            match &call.target {
                DescriptorInvocationTarget::Machine(id) => add_callee(*id),
                DescriptorInvocationTarget::Public {
                    effects_machine,
                    realizations,
                    ..
                } => {
                    effects_machine
                        .iter()
                        .chain(realizations)
                        .copied()
                        .for_each(&mut add_callee);
                }
                DescriptorInvocationTarget::Provider { .. }
                | DescriptorInvocationTarget::PrepareWorker { .. } => {}
            }
        }
        if callee_values.len() - row_start > 1
            && !callee_values[row_start..].is_sorted_by(|left, right| left < right)
        {
            callee_values[row_start..].sort_unstable();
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
        callee_offsets.push(callee_values.len());
    }
    let callees = FlatCsr {
        offsets: callee_offsets,
        values: callee_values,
    };

    let mut needed = vec![false; graph_refs.len()];
    let mut worklist = Vec::new();
    for (slot, body) in graph_refs.iter().enumerate() {
        let machine = frame_owner(module, body.id)?;
        if include(machine) {
            needed[slot] = true;
            worklist.push(slot);
        }
    }
    while let Some(slot) = worklist.pop() {
        for &callee_slot in callees.slice(slot) {
            if !needed[callee_slot] {
                needed[callee_slot] = true;
                worklist.push(callee_slot);
            }
        }
    }

    // Condense the needed call graph into Tarjan SCCs and partition SCCs into
    // callee-first waves so every independent SCC (including callers above a
    // cycle) runs in parallel while borrowing completed callee summaries from
    // earlier waves.
    let n = graph_refs.len();
    let mut index_of = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut scc_of = vec![usize::MAX; n];
    let mut scc_offsets = vec![0usize];
    let mut scc_values = Vec::with_capacity(n);
    let mut next_index = 0u32;
    for start in 0..n {
        if !needed[start] || index_of[start] != u32::MAX {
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
            let row_callees = callees.slice(v);
            if *edge_pos < row_callees.len() {
                let w = row_callees[*edge_pos];
                *edge_pos += 1;
                if !needed[w] {
                    continue;
                }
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
                    if scc_values.len() - member_start > 1
                        && !scc_values[member_start..].is_sorted()
                    {
                        scc_values[member_start..].sort_unstable();
                    }
                    scc_offsets.push(scc_values.len());
                }
            }
        }
    }
    let sccs = FlatCsr {
        offsets: scc_offsets,
        values: scc_values,
    };

    let scc_count = sccs.offsets.len() - 1;
    let mut remaining_callees = vec![0usize; scc_count];
    let mut caller_counts = vec![0usize; scc_count];
    let mut scc_dep_edges: Vec<(usize, usize)> = Vec::new();
    let mut deps = Vec::new();
    for (scc_id, remaining_slot) in remaining_callees.iter_mut().enumerate() {
        deps.clear();
        for &slot in sccs.slice(scc_id) {
            for &callee_slot in callees.slice(slot) {
                if needed[callee_slot] {
                    let dep_scc = scc_of[callee_slot];
                    if dep_scc != scc_id {
                        deps.push(dep_scc);
                    }
                }
            }
        }
        if deps.len() > 1 && !deps.is_sorted_by(|left, right| left < right) {
            deps.sort_unstable();
            deps.dedup();
        }
        *remaining_slot = deps.len();
        for &dep_scc in &deps {
            caller_counts[dep_scc] += 1;
            scc_dep_edges.push((dep_scc, scc_id));
        }
    }
    let mut scc_caller_offsets = Vec::with_capacity(scc_count + 1);
    let mut running_offset = 0usize;
    scc_caller_offsets.push(0);
    for &count in &caller_counts {
        running_offset += count;
        scc_caller_offsets.push(running_offset);
    }
    let mut scc_caller_values = vec![0usize; running_offset];
    let mut write_cursors = scc_caller_offsets[..scc_count].to_vec();
    for (dep_scc, caller_scc) in scc_dep_edges {
        let cursor = write_cursors[dep_scc];
        scc_caller_values[cursor] = caller_scc;
        write_cursors[dep_scc] = cursor + 1;
    }
    let scc_callers = FlatCsr {
        offsets: scc_caller_offsets,
        values: scc_caller_values,
    };

    let initial_ready: Vec<usize> = (0..scc_count)
        .filter(|&scc_id| remaining_callees[scc_id] == 0)
        .collect();
    let remaining: Vec<std::sync::atomic::AtomicUsize> = remaining_callees
        .into_iter()
        .map(std::sync::atomic::AtomicUsize::new)
        .collect();

    let owned_type_index = analyses.is_none().then(|| {
        crate::descriptor_lifetimes::locations::StructuralTypeIndex::new(
            &module.types.structural_types,
        )
    });
    let type_index = analyses
        .map(crate::module_analyses::ModuleAnalyses::types)
        .unwrap_or_else(|| owned_type_index.as_ref().expect("owned type index built"));
    let slice_rows = shared_rows
        .is_none()
        .then(|| DescriptorAnalysis::index_rows(&owned_graph));
    let completed: Vec<
        std::sync::OnceLock<Option<std::sync::Arc<crate::descriptors::dataflow::engine::Summary>>>,
    > = if shared_rows.is_none() {
        (0..=module.machines.len())
            .map(|_| std::sync::OnceLock::new())
            .collect()
    } else {
        Vec::new()
    };
    let validated_graphs: Vec<
        std::sync::OnceLock<
            Option<std::sync::Arc<crate::descriptors::dataflow::case_flow::ValidatedGraph>>,
        >,
    > = if shared_rows.is_none() {
        (0..=module.machines.len())
            .map(|_| std::sync::OnceLock::new())
            .collect()
    } else {
        Vec::new()
    };
    let empty_interface_status: Vec<std::sync::atomic::AtomicU8> = if shared_rows.is_none() {
        (0..=module.machines.len())
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect()
    } else {
        Vec::new()
    };
    let typed_storage_status: Vec<std::sync::atomic::AtomicU8> = if shared_rows.is_none() {
        (0..=module.machines.len())
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect()
    } else {
        Vec::new()
    };
    let scc_results: Vec<
        std::sync::OnceLock<
            Result<Vec<(MachineId, Option<terminal_psi::PublishedWriteFrame>)>, WriteFrameError>,
        >,
    > = (0..scc_count).map(|_| std::sync::OnceLock::new()).collect();

    #[derive(Clone, Copy)]
    enum WorkerAnalysisSource<'scope, 'm> {
        Shared {
            analyses: &'scope crate::module_analyses::ModuleAnalyses<'m>,
            rows: &'scope crate::module_analyses::DescriptorRows<'scope>,
        },
        Precomputed {
            type_index: &'scope crate::descriptor_lifetimes::locations::StructuralTypeIndex<'scope>,
            graph: &'scope [DescriptorMachine],
            slice_rows: &'scope crate::descriptors::dataflow::engine::SliceRowsById<'scope>,
            completed: &'scope [std::sync::OnceLock<
                Option<std::sync::Arc<crate::descriptors::dataflow::engine::Summary>>,
            >],
            validated_graphs: &'scope [std::sync::OnceLock<
                Option<std::sync::Arc<crate::descriptors::dataflow::case_flow::ValidatedGraph>>,
            >],
            empty_interface_status: &'scope [std::sync::atomic::AtomicU8],
            typed_storage_status: &'scope [std::sync::atomic::AtomicU8],
        },
    }

    fn run_scc_chain<'scope, 'm>(
        scope: &worker_budget::Scope<'scope>,
        start_scc: usize,
        module: &'scope terminal_psi::TerminalModule,
        include: &'scope (dyn Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
        graph_refs: &'scope [&'scope DescriptorMachine],
        source: WorkerAnalysisSource<'scope, 'm>,
        sccs: &'scope FlatCsr,
        scc_callers: &'scope FlatCsr,
        remaining: &'scope [std::sync::atomic::AtomicUsize],
        scc_results: &'scope [std::sync::OnceLock<
            Result<Vec<(MachineId, Option<terminal_psi::PublishedWriteFrame>)>, WriteFrameError>,
        >],
    ) {
        let mut analysis = match source {
            WorkerAnalysisSource::Shared { analyses, rows } => analyses.analysis(
                crate::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                rows,
            ),
            WorkerAnalysisSource::Precomputed {
                type_index,
                graph,
                slice_rows,
                completed,
                validated_graphs,
                empty_interface_status,
                typed_storage_status,
            } => DescriptorAnalysis::with_borrowed_storage_slots_precomputed(
                &module.types.structural_types,
                type_index,
                graph,
                slice_rows,
                completed,
                validated_graphs,
                empty_interface_status,
                typed_storage_status,
            ),
        };
        let mut current = start_scc;
        loop {
            let members = sccs.slice(current);
            let mut out = Vec::with_capacity(members.len());
            let mut err = None;
            for &slot in members {
                let body = graph_refs[slot];
                let machine = match frame_owner(module, body.id) {
                    Ok(machine) => machine,
                    Err(error) => {
                        err = Some(error);
                        break;
                    }
                };
                let want_frame = include(machine);
                let frame = if want_frame {
                    match machine_write_frame(machine, &mut analysis) {
                        Ok(frame) => Some(frame),
                        Err(detail) => {
                            err = Some(WriteFrameError::at(machine.id, detail));
                            break;
                        }
                    }
                } else {
                    if let Err(detail) = analysis.prepare_write_frame_only(machine.id) {
                        err = Some(WriteFrameError::at(machine.id, detail));
                        break;
                    }
                    None
                };
                if let WorkerAnalysisSource::Precomputed { completed, .. } = source
                    && let Some(summary) = analysis.summary_for(machine.id)
                    && let Some(slot) = completed.get(machine.id.get() as usize)
                {
                    let _ = slot.set(summary);
                }
                analysis.release_storage_snapshots();
                out.push((machine.id, frame));
            }
            let _ = scc_results[current].set(match err {
                Some(error) => Err(error),
                None => Ok(out),
            });
            let mut next_inline = None;
            for &caller_scc in scc_callers.slice(current) {
                if remaining[caller_scc].fetch_sub(1, std::sync::atomic::Ordering::AcqRel) == 1 {
                    if next_inline.is_none() {
                        next_inline = Some(caller_scc);
                    } else {
                        scope.spawn(move |s| {
                            run_scc_chain(
                                s,
                                caller_scc,
                                module,
                                include,
                                graph_refs,
                                source,
                                sccs,
                                scc_callers,
                                remaining,
                                scc_results,
                            );
                        });
                    }
                }
            }
            match next_inline {
                Some(next) => current = next,
                None => break,
            }
        }
    }

    let source = match (analyses, &shared_rows) {
        (Some(analyses), Some(rows)) => WorkerAnalysisSource::Shared { analyses, rows },
        _ => WorkerAnalysisSource::Precomputed {
            type_index,
            graph: &owned_graph,
            slice_rows: slice_rows.as_ref().expect("standalone slice rows indexed"),
            completed: &completed,
            validated_graphs: &validated_graphs,
            empty_interface_status: &empty_interface_status,
            typed_storage_status: &typed_storage_status,
        },
    };
    let graph_refs_slice: &[&DescriptorMachine] = &graph_refs;
    let sccs_ref = &sccs;
    let scc_callers_ref = &scc_callers;
    let remaining_ref: &[_] = &remaining;
    let scc_results_ref: &[_] = &scc_results;

    worker_budget::scope(|scope| {
        for scc_id in initial_ready {
            scope.spawn(move |s| {
                run_scc_chain(
                    s,
                    scc_id,
                    module,
                    include,
                    graph_refs_slice,
                    source,
                    sccs_ref,
                    scc_callers_ref,
                    remaining_ref,
                    scc_results_ref,
                );
            });
        }
    });

    for cell in scc_results {
        if let Some(scc_result) = cell.into_inner() {
            for (id, frame) in scc_result? {
                if let Some(frame) = frame {
                    *frames.get_mut(id).ok_or_else(|| {
                        WriteFrameError::at(id, "write-frame owner disappeared")
                    })? = frame;
                }
            }
        }
    }
    drop(graph_refs);
    drop(shared_rows);
    drop(slice_rows);
    if worker_budget::current_workers() > 1 && owned_graph.len() >= 256 {
        use worker_budget::prelude::*;
        worker_budget::join(
            || owned_graph.into_par_iter().for_each(drop),
            || {
                worker_budget::join(
                    || completed.into_par_iter().for_each(drop),
                    || validated_graphs.into_par_iter().for_each(drop),
                );
            },
        );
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
        )
    };
    let mut rows: Vec<_> = if worker_budget::current_workers() > 1 && roster.len() >= 16 {
        use worker_budget::prelude::*;
        roster
            .par_iter()
            .with_min_len(8)
            .map(|body| adapt(body, None))
            .collect()
    } else {
        roster.iter().map(|body| adapt(body, None)).collect()
    };
    // The closure also refuses a known callee absent from the module. The
    // caller can publish an effects body or multiple possible realizations.
    let mut missing = None;
    let mut check_target = |id: &MachineId| {
        if id.get() > roster.len() as u64 {
            missing = Some(missing.map_or(*id, |old: MachineId| old.min(*id)));
        }
    };
    for row in rows.iter().flatten() {
        for (_, call) in row.known_invocations() {
            match &call.target {
                DescriptorInvocationTarget::Machine(id) => check_target(id),
                DescriptorInvocationTarget::Public {
                    effects_machine,
                    realizations,
                    ..
                } => {
                    effects_machine
                        .iter()
                        .chain(realizations)
                        .for_each(&mut check_target);
                }
                DescriptorInvocationTarget::Provider { .. }
                | DescriptorInvocationTarget::PrepareWorker { .. } => {}
            }
        }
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
        portable_fields.push((owner_identity.to_owned(), field_identity.to_owned()));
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
    if module
        .machines
        .iter()
        .all(|machine| machine.contract.published_writes.is_none())
    {
        return Ok(());
    }
    let inferred = derive_write_frames(
        module,
        None,
        &|machine| machine.contract.published_writes.is_some(),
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
        let param = ValueDeclaration {
            id: formal,
            scalar_type: ScalarType::Boolean,
            qualifications: ScalarQualificationSetId::ZERO,
        };
        let mut machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![Block::plain(
                BlockId::new(1).unwrap(),
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new(),
                },
            )],
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        };
        machine.contract.parameters.push(param);
        assert_eq!(translate_native_formal(&machine, formal), Ok(0));

        machine.contract.parameters.push(param);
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
                structural_places: Vec::new(),
                block_entry_claims: Vec::new(),
                call_formations: Vec::new(),
                loan_completions: Vec::new(),
                content_identity_reshuffles: Vec::new(),
                content_partition_compositions: Vec::new(),
                entry: BlockId::new(1).unwrap(),
                blocks: vec![Block::plain(
                    BlockId::new(1).unwrap(),
                    Vec::new(),
                    Terminator::ReturnUnit {
                        edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new(),
                    },
                )],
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
}
