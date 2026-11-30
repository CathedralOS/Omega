//! Infer which parameter fields a machine can write and check any frame it publishes.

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
    derive_write_frames(module, &|_| true, &|_| Ok(()))
}

/// Every checked body infers and publishes its write frame. Bodyless headers
/// retain `None` (the conservative ceiling); a checked body that writes only
/// locals publishes `Some([])` (an empty frame).
pub fn inferred_published_write_frames(
    module: &terminal_psi::TerminalModule,
    _selected_operations: impl Iterator<Item = MachineId>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    derive_write_frames(module, &|machine| !machine.blocks.is_empty(), &|_| Ok(()))
}

fn derive_write_frames(
    module: &terminal_psi::TerminalModule,
    include: &(dyn Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
    unreadable: &dyn Fn(DescriptorGraphError) -> Result<(), WriteFrameError>,
) -> Result<IdTable<MachineId, terminal_psi::PublishedWriteFrame>, WriteFrameError> {
    let mut frames = IdTable::default();
    let mut any_included = false;
    for machine in &module.machines {
        if frames.push(None) != machine.id {
            return Err(WriteFrameError::at(
                machine.id,
                "write-frame machines are not at their declared positions",
            ));
        }
        any_included |= include(machine);
    }
    if !any_included {
        return Ok(frames);
    }
    let mut graph = Vec::new();
    for row in write_frame_rows(module) {
        match row {
            Ok(body) => graph.push(body),
            Err(error @ DescriptorGraphError::IncompleteMachine { .. }) => unreadable(error)?,
            Err(DescriptorGraphError::MissingOrAmbiguousMachine(machine)) => {
                return Err(WriteFrameError::at(
                    machine,
                    "write frame has no unique machine",
                ));
            }
        }
    }
    if worker_budget::current_workers() <= 1 || graph.len() < 2 {
        let mut analysis =
            DescriptorAnalysis::with_borrowed_storage_slots(&module.types.structural_types, &graph);
        for body in &graph {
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
    let mut slot_by_id = vec![None; module.machines.len() + 1];
    for (slot, body) in graph.iter().enumerate() {
        let index = body.id.get() as usize;
        if let Some(entry) = slot_by_id.get_mut(index) {
            *entry = Some(slot);
        }
    }
    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); graph.len()];
    for (slot, body) in graph.iter().enumerate() {
        let row_callees = &mut callees[slot];
        let mut add_callee = |target: MachineId| {
            if let Some(&Some(callee_slot)) = slot_by_id.get(target.get() as usize)
                && callee_slot != slot
            {
                row_callees.push(callee_slot);
            }
        };
        for (_, call) in body.known_invocations() {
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
        row_callees.sort_unstable();
        row_callees.dedup();
    }

    let mut needed = vec![false; graph.len()];
    let mut worklist = Vec::new();
    for (slot, body) in graph.iter().enumerate() {
        let machine = frame_owner(module, body.id)?;
        if include(machine) {
            needed[slot] = true;
            worklist.push(slot);
        }
    }
    while let Some(slot) = worklist.pop() {
        for &callee_slot in &callees[slot] {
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
    let n = graph.len();
    let mut index_of = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut scc_of = vec![usize::MAX; n];
    let mut sccs: Vec<Vec<usize>> = Vec::new();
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
            if *edge_pos < callees[v].len() {
                let w = callees[v][*edge_pos];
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
                    let scc_id = sccs.len();
                    let mut members = Vec::new();
                    while let Some(member) = tarjan_stack.pop() {
                        on_stack[member] = false;
                        scc_of[member] = scc_id;
                        members.push(member);
                        if member == v {
                            break;
                        }
                    }
                    members.sort_unstable();
                    sccs.push(members);
                }
            }
        }
    }

    let scc_count = sccs.len();
    let mut scc_callers: Vec<Vec<usize>> = vec![Vec::new(); scc_count];
    let mut remaining_callees = vec![0usize; scc_count];
    for (scc_id, members) in sccs.iter().enumerate() {
        let mut deps = Vec::new();
        for &slot in members {
            for &callee_slot in &callees[slot] {
                if needed[callee_slot] {
                    let dep_scc = scc_of[callee_slot];
                    if dep_scc != scc_id {
                        deps.push(dep_scc);
                    }
                }
            }
        }
        deps.sort_unstable();
        deps.dedup();
        remaining_callees[scc_id] = deps.len();
        for dep_scc in deps {
            scc_callers[dep_scc].push(scc_id);
        }
    }

    let initial_ready: Vec<usize> = (0..scc_count)
        .filter(|&scc_id| remaining_callees[scc_id] == 0)
        .collect();
    let remaining: Vec<std::sync::atomic::AtomicUsize> = remaining_callees
        .into_iter()
        .map(std::sync::atomic::AtomicUsize::new)
        .collect();

    let type_index = crate::descriptor_lifetimes::locations::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let slice_rows = DescriptorAnalysis::index_rows(&graph);
    let completed: Vec<std::sync::OnceLock<Option<std::sync::Arc<_>>>> =
        (0..=module.machines.len())
            .map(|_| std::sync::OnceLock::new())
            .collect();
    let scc_results: Vec<
        std::sync::OnceLock<
            Result<Vec<(MachineId, Option<terminal_psi::PublishedWriteFrame>)>, WriteFrameError>,
        >,
    > = (0..scc_count).map(|_| std::sync::OnceLock::new()).collect();

    #[allow(clippy::too_many_arguments)]
    fn run_scc_chain<'scope>(
        scope: &rayon::Scope<'scope>,
        start_scc: usize,
        module: &'scope terminal_psi::TerminalModule,
        include: &'scope (dyn Fn(&terminal_psi::TerminalMachine) -> bool + Sync),
        type_index: &'scope crate::descriptor_lifetimes::locations::StructuralTypeIndex<'scope>,
        graph: &'scope [DescriptorMachine],
        slice_rows: &'scope crate::descriptors::replay::engine::SliceRowsById<'scope>,
        completed: &'scope [std::sync::OnceLock<
            Option<std::sync::Arc<crate::descriptors::replay::engine::Summary>>,
        >],
        sccs: &'scope [Vec<usize>],
        scc_callers: &'scope [Vec<usize>],
        remaining: &'scope [std::sync::atomic::AtomicUsize],
        scc_results: &'scope [std::sync::OnceLock<
            Result<Vec<(MachineId, Option<terminal_psi::PublishedWriteFrame>)>, WriteFrameError>,
        >],
    ) {
        let mut analysis = DescriptorAnalysis::with_borrowed_storage_slots_precomputed(
            &module.types.structural_types,
            type_index,
            graph,
            slice_rows,
            completed,
        );
        let mut current = start_scc;
        loop {
            let members = &sccs[current];
            let mut out = Vec::with_capacity(members.len());
            let mut err = None;
            for &slot in members {
                let body = &graph[slot];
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
                if let Some(summary) = analysis.summary_for(machine.id)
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
            for &caller_scc in &scc_callers[current] {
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
                                type_index,
                                graph,
                                slice_rows,
                                completed,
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

    let type_index_ref = &type_index;
    let graph_ref: &[DescriptorMachine] = &graph;
    let slice_rows_ref = &slice_rows;
    let completed_ref: &[_] = &completed;
    let sccs_ref: &[_] = &sccs;
    let scc_callers_ref: &[_] = &scc_callers;
    let remaining_ref: &[_] = &remaining;
    let scc_results_ref: &[_] = &scc_results;

    rayon::scope(|scope| {
        for scc_id in initial_ready {
            scope.spawn(move |s| {
                run_scc_chain(
                    s,
                    scc_id,
                    module,
                    include,
                    type_index_ref,
                    graph_ref,
                    slice_rows_ref,
                    completed_ref,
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
    Ok(frames)
}

// Frame inference visits every body in its checked table order. A dynamic
// caller resolves stored selectors from actual writes and unchanged storage
// in the initial rows. Both passes keep those reads, writes and edge bindings.
fn write_frame_rows(
    module: &terminal_psi::TerminalModule,
) -> Vec<Result<DescriptorMachine, DescriptorGraphError>> {
    let roster: Vec<_> = module.machines.iter().collect();
    let zeroed = crate::module_analyses::ZeroedCases::new(&module.types.structural_types);
    let tracks_native_addresses = crate::storage::native_borrows::tracks_native_addresses(module);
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
            &zeroed,
        )
    };
    let mut rows: Vec<_> = if worker_budget::current_workers() > 1 && roster.len() >= 2 {
        use rayon::prelude::*;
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
    // Direct and forwarded selectors resolve on the first pass. The stored
    // selector lookup starts with a scalar read in the calling body.
    let callers: Vec<_> = rows
        .iter()
        .flatten()
        .enumerate()
        .filter_map(|(index, row)| {
            let body = roster[row.id.get() as usize - 1];
            (!row.scalar_payload_reads.is_empty()
                && body
                    .operations()
                    .any(|op| matches!(op.kind, terminal_psi::OperationKind::CallDynamic { .. })))
            .then_some((index, body))
        })
        .collect();
    if callers.is_empty() {
        return rows;
    }
    let mut initial = Vec::new();
    let mut failures = Vec::new();
    for row in rows {
        match row {
            Ok(row) => initial.push(row),
            Err(error) => failures.push(Err(error)),
        }
    }
    let replacements: Vec<_> = if worker_budget::current_workers() > 1 && callers.len() >= 2 {
        use rayon::prelude::*;
        callers
            .into_par_iter()
            .with_min_len(4)
            .map(|(index, body)| (index, adapt(body, Some(&initial))))
            .collect()
    } else {
        callers
            .into_iter()
            .map(|(index, body)| (index, adapt(body, Some(&initial))))
            .collect()
    };
    let mut rows: Vec<_> = initial.into_iter().map(Ok).chain(failures).collect();
    for (index, replacement) in replacements {
        rows[index] = replacement;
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
        use crate::descriptors::replay::StorageWriteTarget;
        let StorageWriteTarget::Storage(region) = target else {
            let StorageWriteTarget::NativeAddress(formal) = target else {
                return Ok(None);
            };
            let scalar = machine
                .parameters
                .iter()
                .position(|parameter| parameter.id == formal)
                .ok_or("native write frame has no corresponding scalar formal")?;
            let ordinal = machine
                .structural_parameters
                .len()
                .checked_add(scalar)
                .and_then(|index| u32::try_from(index).ok())
                .ok_or("native write formal exceeds ordinal range")?;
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
    paths.sort_unstable();
    paths.dedup();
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
    paths.sort();
    paths.dedup();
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
    concrete.sort_unstable();
    concrete.dedup();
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
    parameters.sort_unstable();
    parameters.dedup();
    Ok(Some(terminal_psi::ContractDependency {
        concrete,
        parameters,
    }))
}

/// One forwarded generic call site's argument mapping for write-frame propagation.
#[derive(Debug, Clone)]
pub struct ForwardedWriteFrameSite {
    pub site: terminal_psi::CallSite,
    pub callee: MachineId,
    pub bindings: Vec<(u32, u32)>,
    pub arg_targets:
        Vec<Vec<terminal_psi::WriteFrameTarget<semantic_vocabulary::StructuralFieldId>>>,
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
    let scalar = machine
        .parameters
        .iter()
        .position(|parameter| parameter.id == formal)
        .ok_or("native write frame has no corresponding scalar formal")?;
    machine
        .structural_parameters
        .len()
        .checked_add(scalar)
        .and_then(|index| u32::try_from(index).ok())
        .ok_or("native write formal exceeds ordinal range")
}

fn translate_raw_target(
    machine: &terminal_psi::TerminalMachine,
    target: &crate::descriptors::replay::engine::RawWriteFrameTarget,
) -> Result<terminal_psi::WriteFrameTarget<semantic_vocabulary::StructuralFieldId>, &'static str> {
    use crate::descriptors::replay::engine::RawWriteFrameTarget;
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
    use crate::descriptors::replay::StorageWriteTarget;
    use crate::descriptors::replay::engine::{
        ForwardedWriteSite, RawWriteFrameMapping, StaticCallbackWriteSite,
    };

    if requests.is_empty() {
        return Ok(Vec::new());
    }
    let mut graph = Vec::new();
    for row in write_frame_rows(module) {
        match row {
            Ok(body) => graph.push(body),
            Err(DescriptorGraphError::IncompleteMachine { .. }) => {}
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
    for request in requests {
        let machine = frame_owner(module, request.owner)?;
        if !analysis.has_machine(request.owner) {
            results.push(DirectWriteFrameDependency {
                term: None,
                forwarded: Vec::new(),
            });
            continue;
        }
        let mut scalar_storage: Vec<Vec<semantic_vocabulary::ValueId>> = Vec::new();
        for &(_, _, callee_id) in request.static_callbacks {
            let callee = frame_owner(module, callee_id)?;
            scalar_storage.push(callee.parameters.iter().map(|p| p.id).collect());
        }
        let fwd_offset = scalar_storage.len();
        for call in request.forwarded_calls {
            let callee = frame_owner(module, call.callee)?;
            scalar_storage.push(callee.parameters.iter().map(|p| p.id).collect());
        }
        let static_sites: Vec<_> = request
            .static_callbacks
            .iter()
            .enumerate()
            .map(|(idx, &(site, binder, callee_id))| {
                let callee = frame_owner(module, callee_id)?;
                Ok(StaticCallbackWriteSite {
                    site,
                    binder,
                    callee_structural_count: callee.structural_parameters.len(),
                    callee_scalar_ids: &scalar_storage[idx],
                })
            })
            .collect::<Result<Vec<_>, WriteFrameError>>()?;
        let forwarded_sites: Vec<_> = request
            .forwarded_calls
            .iter()
            .enumerate()
            .map(|(idx, call)| {
                let callee = frame_owner(module, call.callee)?;
                Ok(ForwardedWriteSite {
                    call,
                    callee_structural_count: callee.structural_parameters.len(),
                    callee_scalar_ids: &scalar_storage[fwd_offset + idx],
                })
            })
            .collect::<Result<Vec<_>, WriteFrameError>>()?;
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
            let mut arg_targets = Vec::with_capacity(site.arg_targets.len());
            for targets in site.arg_targets {
                let mut translated = Vec::with_capacity(targets.len());
                for target in targets {
                    translated.push(
                        translate_raw_target(machine, &target)
                            .map_err(|detail| WriteFrameError::at(request.owner, detail))?,
                    );
                }
                translated.sort_unstable();
                translated.dedup();
                arg_targets.push(translated);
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
    fn a_stored_dynamic_selector_uses_the_actual_write_in_both_row_modes() {
        use crate::descriptor_results::{DescriptorSlotKind, terminal_graph_rows};
        use crate::module_analyses::tests::machine;
        use semantic_vocabulary::{OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId};
        use terminal_psi::{
            BoundaryMachineResult, Operation, OperationKind, OperationResult,
            StructuralMultiplicity, StructuralOperationResult, StructuralPlaceDeclaration,
            StructuralTypeDeclaration, StructuralTypeShape, TerminalDynamicInterface,
            TerminalDynamicSlot, TerminalDynamicTable, TerminalIdentityIndex,
        };
        let callee = machine(2, vec![]);
        let callee_id = callee.id;
        let place = PlaceId::new(1).unwrap();
        let ty = StructuralTypeId::new(1).unwrap();
        let scalar = |id| ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::Boolean,
            qualifications: ScalarQualificationSetId::ZERO,
        };
        let op =
            |id, result, kind| Operation::unsuspended(OperationId::new(id).unwrap(), result, kind);
        let mut body = machine(
            1,
            vec![
                op(
                    1,
                    OperationResult::Scalar(scalar(1)),
                    OperationKind::SelectImplementation { table: 0 },
                ),
                op(
                    2,
                    OperationResult::Structural(StructuralOperationResult {
                        place,
                        structural_type: ty,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: vec![],
                        projected_qualifications: vec![],
                        additional_input_qualifications: vec![],
                        qualification_establishments: vec![],
                        claims: vec![],
                    }),
                    OperationKind::EstablishPrimitiveLocal {
                        value: scalar(1).id,
                        range_obligation: None,
                    },
                ),
                op(
                    3,
                    OperationResult::Scalar(scalar(2)),
                    OperationKind::PrimitiveScalarRead {
                        source: place,
                        path: vec![],
                    },
                ),
                op(
                    4,
                    OperationResult::Unit,
                    OperationKind::CallDynamic {
                        selector: scalar(2).id,
                        interface: 0,
                        slot: 0,
                        arguments: vec![],
                        family_actuals: vec![],
                        erased_arguments: vec![],
                        erased_proof_arguments: vec![],
                        structural_arguments: vec![],
                        claim_transfers: vec![],
                        requirement_obligations: vec![],
                        crash_continuations: vec![],
                    },
                ),
            ],
        );
        body.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::OperationResult {
                producer: OperationId::new(2).unwrap(),
                structural_type: ty,
            },
        });
        let mut module = TerminalModule::for_entry(body.id);
        module.machines = vec![body, callee];
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                id: ty,
                identity: TerminalIdentityIndex::ABSENT,
                declaration_identity: Default::default(),
                shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
                multiplicity: StructuralMultiplicity::Unrestricted,
                requires: vec![],
                quotient_carrier: None,
                owns_linear_claim: false,
                descriptor_cleanup: true,
                no_code_affine_cleanup: true,
                nominal_cleanup: None,
                scalar_restriction: None,
            });
        let dispatch = &mut module.execution.dynamic_dispatch;
        dispatch.interfaces.push(TerminalDynamicInterface {
            id: 0,
            identity: TerminalIdentityIndex(7),
            slots: vec![TerminalDynamicSlot {
                slot: 0,
                declaring_trait_identity: TerminalIdentityIndex(7),
                requirement_identity: TerminalIdentityIndex(8),
                family_tuple: vec![],
                scalar_parameters: vec![],
                structural_parameters: vec![],
                entry_claim_paths: vec![],
                result: BoundaryMachineResult::Unit,
                result_claim_paths: vec![],
                result_reference_regions: vec![],
            }],
        });
        dispatch.tables.push(TerminalDynamicTable {
            id: 0,
            interface: 0,
            implementation_identity: TerminalIdentityIndex(9),
            rows: vec![Some(callee_id)],
        });
        for expected in [Some(callee_id), None] {
            if expected.is_none() {
                module.machines[0].blocks[0].operations[0].kind =
                    OperationKind::BooleanConstant { value: true };
            }
            let full = terminal_graph_rows(
                &module,
                module.machines.iter().map(|body| body.id),
                DescriptorSlotKind::BorrowedStorage,
                &[],
            );
            let frames = write_frame_rows(&module);
            for rows in [&full, &frames] {
                let row = rows[0].as_ref().unwrap();
                let (_, call) = row.known_invocations().next().unwrap();
                let DescriptorInvocationTarget::Public {
                    effects_machine, ..
                } = &call.target
                else {
                    panic!("expected a dynamic call")
                };
                assert_eq!(*effects_machine, expected);
            }
            assert!(frames[0].as_ref().unwrap().scalar_payload_writes.is_empty());
        }
    }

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
        let row = write_frame_rows(&module).pop().unwrap().unwrap();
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
}
