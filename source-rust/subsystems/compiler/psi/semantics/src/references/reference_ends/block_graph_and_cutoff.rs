// Module candidate orchestration, call-owner validation, block-graph cycle detection, and dead-tail cutoffs.

use super::*;

pub fn candidates(module: &TerminalModule) -> Result<IdTable<MachineId, Candidates>, Error> {
    candidates_with(&DescriptorRowSource::new(module), None)
}

/// `candidates`, restricted to the machines named in `only_machines` when
/// `Some`. Unselected machines receive empty `Candidates` in the returned
/// dense `IdTable`.
pub fn candidates_for_machines(
    module: &TerminalModule,
    only_machines: Option<&[MachineId]>,
) -> Result<IdTable<MachineId, Candidates>, Error> {
    candidates_with(&DescriptorRowSource::new(module), only_machines)
}

/// `candidates`, reading the borrowed-storage rows from the module's shared
/// analyses instead of adapting them again. The replays take and publish
/// callee summaries through the bundle's table, which the bundle's affine
/// walks (`ModuleAnalyses::affine`) share: their graphs are the same rows,
/// so a summary from the table is the one their own replay would produce.
pub fn candidates_in(
    analyses: &crate::ModuleAnalyses<'_>,
) -> Result<IdTable<MachineId, Candidates>, Error> {
    candidates_with(&DescriptorRowSource::of(analyses), None)
}

/// `candidates_in`, restricted to the machines named in `only_machines` when
/// `Some`. Unselected machines receive empty `Candidates` in the returned
/// dense `IdTable`, avoiding redundant descriptor-flow and liveness walks on
/// machines whose bodies and callees have not changed since an earlier pass.
pub fn candidates_for_machines_in(
    analyses: &crate::ModuleAnalyses<'_>,
    only_machines: Option<&[MachineId]>,
) -> Result<IdTable<MachineId, Candidates>, Error> {
    candidates_with(&DescriptorRowSource::of(analyses), only_machines)
}

pub(super) fn sort_dedup_if_needed<T: Ord>(items: &mut Vec<T>) {
    if items.len() <= 1 || items.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    if !items.is_sorted() {
        items.sort_unstable();
    }
    items.dedup();
}

/// One validated union of the requested machines' descriptor closures.
/// Workers consume each root's candidates immediately with its affine check.
pub struct CandidateWave<'a> {
    analyses: &'a crate::ModuleAnalyses<'a>,
    graph: DescriptorRows<'a>,
    // Dynamic rows are specific to this closure and cannot use the
    // module family's summary table. Share only within this exact graph.
    owned_summaries: Option<crate::descriptors::dataflow::ModuleSummaries<'a>>,
    requested: Option<Box<[MachineId]>>,
    active: Box<[usize]>,
    has_caller: Box<[bool]>,
}

type Worker<'a> = (DescriptorAnalysis<'a>, MachineCandidatesScratch);

fn active_slots(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    selected_filter: Option<&[MachineId]>,
    analyses: Option<&crate::ModuleAnalyses<'_>>,
) -> Vec<usize> {
    let has_borrowed_storage =
        |machine| crate::module_analyses::machine_has_borrowed_storage(type_index, machine);
    module
        .machines
        .iter()
        .enumerate()
        .filter_map(|(slot, machine)| {
            if let Some(allowed) = selected_filter
                && !contains_machine_id(allowed, machine.id)
            {
                return None;
            }
            (!machine.blocks.is_empty()
                && analyses
                    .and_then(|bundle| bundle.tile_summary(slot))
                    .map_or_else(
                        || has_borrowed_storage(machine),
                        |row| row.has_borrowed_storage(),
                    ))
            .then_some(slot)
        })
        .collect()
}

impl<'a> CandidateWave<'a> {
    pub fn new(
        analyses: &'a crate::ModuleAnalyses<'a>,
        mut requested: Vec<MachineId>,
    ) -> Result<Self, Error> {
        let module = analyses.module();
        let slots = analyses.machine_slots();
        if let Some(machine) = slots.first_non_dense {
            return Err(Error::local(
                machine,
                None,
                "reference disposition machines are not dense",
            ));
        }
        sort_dedup_if_needed(&mut requested);
        // Dense machine order makes the selected slots sorted and unique.
        let active = requested
            .iter()
            .filter_map(|&id| slots.slot(id))
            .filter(|&slot| {
                let machine = &module.machines[slot];
                !machine.blocks.is_empty()
                    && analyses.tile_summary(slot).map_or_else(
                        || {
                            crate::module_analyses::machine_has_borrowed_storage(
                                analyses.types(),
                                machine,
                            )
                        },
                        |row| row.has_borrowed_storage(),
                    )
            })
            .collect();
        Self::prepare(analyses, Some(requested.into_boxed_slice()), active)
    }

    fn prepare(
        analyses: &'a crate::ModuleAnalyses<'a>,
        requested: Option<Box<[MachineId]>>,
        active: Vec<usize>,
    ) -> Result<Self, Error> {
        let module = analyses.module();
        let mut graph = if active.is_empty() {
            DescriptorRows::Owned(Vec::new())
        } else {
            analyses
                .descriptor_closure(
                    DescriptorSlotKind::BorrowedStorage,
                    active.iter().map(|&slot| module.machines[slot].id),
                )
                .map_err(|error| Error::from_graph(module, error))?
        };
        // The analysis reads rows in identity order. Shared rows come in module
        // order, which is identity order in the dense modules this check
        // accepts; rows adapted for this closure alone are sorted here.
        if let DescriptorRows::Owned(owned) = &mut graph
            && !owned.is_sorted_by_key(|machine| machine.id)
        {
            owned.sort_unstable_by_key(|machine| machine.id);
        }
        let machine_count = module.machines.len();
        let mut has_caller = vec![false; machine_count];
        graph.visit_callees(|id| {
            if let Some(slot) = analyses.machine_slots().slot(id) {
                has_caller[slot] = true;
            }
        });
        let owned_summaries = match &graph {
            DescriptorRows::Owned(rows) if active.len() > 1 => {
                Some(crate::descriptors::dataflow::ModuleSummaries::over(
                    &module.types.structural_types,
                    analyses.nominal_calls,
                    rows.iter().map(|row| row.id),
                    Vec::new(),
                ))
            }
            DescriptorRows::Owned(_) | DescriptorRows::Shared { .. } => None,
        };
        Ok(Self {
            analyses,
            graph,
            owned_summaries,
            requested,
            active: active.into_boxed_slice(),
            has_caller: has_caller.into_boxed_slice(),
        })
    }

    fn worker(&self) -> Worker<'_> {
        let mut analysis = self
            .analyses
            .analysis(DescriptorSlotKind::BorrowedStorage, &self.graph);
        if let Some(summaries) = &self.owned_summaries {
            assert!(analysis.share_summaries(summaries, self.analyses.nominal_calls));
        }
        (analysis, MachineCandidatesScratch::default())
    }

    fn compute(&self, worker: &mut Worker<'_>, slot: usize) -> Result<Candidates, Error> {
        let machine = &self.analyses.module().machines[slot];
        self.compute_with(worker, slot, MachineBodyView::Blocks(&machine.blocks))
    }

    fn compute_with(
        &self,
        (analysis, scratch): &mut Worker<'_>,
        slot: usize,
        body: MachineBodyView<'_>,
    ) -> Result<Candidates, Error> {
        let module = self.analyses.module();
        let graph = &self.graph;
        let machine = &module.machines[slot];
        let prepared = graph.machine(machine.id).ok_or_else(|| Error {
            machine: machine.id,
            operation: None,
            edge: None,
            block: None,
            kind: ErrorKind::InvalidIdentity,
            detail: "reference disposition lost its prepared descriptor graph".into(),
        })?;
        let flow = analysis
            .compact_flow_arc(machine.id)
            .map_err(|error| Error::from_graph(module, error))?;
        if self.has_caller[slot] {
            analysis.publish_summary(machine.id);
        }
        machine_candidates_with(
            self.analyses,
            machine,
            body,
            prepared,
            &flow,
            analysis,
            scratch,
        )
    }

    fn dependency_waves(&self) -> Vec<Vec<usize>> {
        // The graph is retained for the whole pass, so wide levels need no
        // eviction boundary. Use the tile SCC levels directly.
        self.analyses.tiles().descriptor_waves(
            self.analyses.module(),
            &self.active,
            self.active.len(),
        )
    }

    /// Consume each candidate set beside its prepared history. The callback
    /// cannot retain the history across machines or across a module edit.
    pub fn map_nonempty<Output: Send>(
        &self,
        parallel: bool,
        plan: impl Fn(usize, &Candidates, Option<&ReferenceHistory<'_>>) -> Output + Sync,
    ) -> Result<Vec<Output>, Error> {
        let run = |worker: &mut Worker<'_>, slot: usize| {
            let candidates = self.compute(worker, slot)?;
            let output = if candidates.is_empty() {
                None
            } else {
                let history = worker
                    .0
                    .reference_history(self.analyses.module().machines[slot].id);
                Some(plan(slot, &candidates, history.as_ref()))
            };
            worker.0.release_storage_snapshots();
            Ok(output)
        };
        if parallel && self.active.len() > 1 && self.analyses.tiles().get(0).is_some() {
            let mut ordered = Vec::with_capacity(self.active.len());
            let mut serial_worker = None;
            for wave in self.dependency_waves() {
                if crate::ordered_work::workers_for(wave.len()) == 1 {
                    let worker = serial_worker.get_or_insert_with(|| self.worker());
                    ordered.extend(wave.into_iter().map(|slot| (slot, run(worker, slot))));
                    continue;
                }
                ordered.extend(crate::ordered_work::map_in_order(
                    wave,
                    || self.worker(),
                    |worker, slot| (slot, run(worker, slot)),
                ));
            }
            // Active slots are sorted and unique. Restore that order before
            // selecting the first error or dropping empty candidate sets.
            ordered.sort_unstable_by_key(|&(slot, _)| slot);
            return ordered
                .into_iter()
                .filter_map(|(_, result)| result.transpose())
                .collect();
        }
        let results: Vec<_> = if parallel {
            crate::ordered_work::map_in_order(self.active.to_vec(), || self.worker(), run)
        } else {
            let mut worker = self.worker();
            self.active
                .iter()
                .map(|&slot| run(&mut worker, slot))
                .collect()
        };
        results.into_iter().filter_map(Result::transpose).collect()
    }

    /// None distinguishes an unrequested machine from an empty, checked set.
    pub fn for_machine(
        &self,
        machine: MachineId,
    ) -> Result<Option<(Candidates, Option<ReferenceHistory<'_>>)>, Error> {
        if self
            .requested
            .as_deref()
            .is_some_and(|selected| !contains_machine_id(selected, machine))
        {
            return Ok(None);
        }
        let slot =
            self.analyses.machine_slots().slot(machine).ok_or_else(|| {
                Error::local(machine, None, "reference disposition lost its machine")
            })?;
        if self.active.binary_search(&slot).is_err() {
            return Ok(Some((Candidates::new(), None)));
        }
        let mut worker = self.worker();
        let candidates = self.compute(&mut worker, slot)?;
        let history = worker.0.reference_history(machine);
        Ok(Some((candidates, history)))
    }

    /// Like [`Self::for_machine`], reading the machine's block and operation rows
    /// directly from a [`WaveBodySlab`] without consulting `machine.blocks`.
    pub fn for_machine_slab(
        &self,
        machine: MachineId,
        slab: &WaveBodySlab,
        span: MachineBodySpan,
    ) -> Result<Option<(Candidates, Option<ReferenceHistory<'_>>)>, Error> {
        if self
            .requested
            .as_deref()
            .is_some_and(|selected| !contains_machine_id(selected, machine))
        {
            return Ok(None);
        }
        let slot =
            self.analyses.machine_slots().slot(machine).ok_or_else(|| {
                Error::local(machine, None, "reference disposition lost its machine")
            })?;
        if span.blocks_len == 0 || self.active.binary_search(&slot).is_err() {
            return Ok(Some((Candidates::new(), None)));
        }
        let mut worker = self.worker();
        let candidates =
            self.compute_with(&mut worker, slot, MachineBodyView::Slab { slab, span })?;
        let history = worker.0.reference_history(machine);
        Ok(Some((candidates, history)))
    }
}

/// Compute reference-end candidates for a single machine whose body lives in a
/// [`WaveBodySlab`], sharing the module's prepared analyses.
pub fn candidates_for_machine_slab(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: MachineId,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
) -> Result<Candidates, Error> {
    let wave = CandidateWave::new(analyses, vec![machine])?;
    Ok(wave
        .for_machine_slab(machine, slab, span)?
        .map_or_else(Candidates::new, |(candidates, _)| candidates))
}

pub(super) fn candidates_with(
    rows: &DescriptorRowSource<'_, '_>,
    only_machines: Option<&[MachineId]>,
) -> Result<IdTable<MachineId, Candidates>, Error> {
    let module = rows.module();
    let selected = only_machines.map(|machines| {
        let mut sorted = machines.to_vec();
        sort_dedup_if_needed(&mut sorted);
        sorted
    });
    let active = active_slots(
        module,
        rows.type_index(),
        selected.as_deref(),
        rows.analyses().ok(),
    );
    let results = if active.is_empty() {
        Vec::new()
    } else {
        let analyses = rows
            .analyses()
            .map_err(|error| Error::from_graph(module, error))?;
        let mut wave = CandidateWave::prepare(analyses, None, active)?;
        let active = std::mem::take(&mut wave.active).into_vec();
        // Each worker reuses its own flow scratch. Indexed collection keeps
        // identity checks and the first refusal in module order.
        crate::ordered_work::map_in_order(
            active,
            || wave.worker(),
            |worker, slot| {
                let candidates = wave.compute(worker, slot);
                worker.0.release_storage_snapshots();
                (slot, candidates)
            },
        )
    };
    let mut completed = results.into_iter().peekable();
    let mut result = IdTable::default();
    for (slot, machine) in module.machines.iter().enumerate() {
        let candidates = match completed.next_if(|(index, _)| *index == slot) {
            Some((_, outcome)) => outcome?,
            None => Candidates::new(),
        };
        let owner = result.push(candidates);
        if owner != machine.id {
            return Err(Error {
                machine: machine.id,
                operation: None,
                edge: None,
                block: None,
                kind: ErrorKind::InvalidIdentity,
                detail: "reference disposition machines are not dense".into(),
            });
        }
    }
    Ok(result)
}

fn validate_cleanup_owner(
    type_index: &StructuralTypeIndex<'_>,
    prepared: &crate::descriptor_results::DescriptorMachine,
    terminator: &Terminator,
    call: &crate::descriptor_results::DescriptorInvocation,
    edge: EdgeId,
    action_ordinal: u32,
) -> Result<(), String> {
    let actions = terminator
        .cleanup_rosters()
        .find(|(identity, _)| *identity == edge)
        .map(|(_, actions)| actions)
        .ok_or("reference cleanup lost its selected source edge")?;
    let Some(terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup)) =
        actions.get(action_ordinal as usize)
    else {
        return Err("reference cleanup lost its exact source action".into());
    };
    if call.callee() != Some(cleanup.cleanup_machine) || call.result.is_some() {
        return Err("reference cleanup mapping changes its ordinary target".into());
    }
    let root = prepared
        .place_types
        .get(&cleanup.subject.place)
        .ok_or("reference cleanup source has no declared type")?;
    let expected = type_index
        .descriptor_location(cleanup.subject.place, *root, &cleanup.subject.path, None)
        .ok_or("reference cleanup source has no exact captured path")?;
    if call.arguments.as_slice() != [Some(expected)] {
        return Err("reference cleanup mapping changes its exact subject".into());
    }
    Ok(())
}

// Liveness uses genuine source cuts. Edge cleanup keeps its own action owner
// at the terminator cut, so no candidate can be assigned a fabricated source
// operation or lose the selected edge on which its last observation occurs.
pub(super) fn validate_call_owners_with(
    type_index: &StructuralTypeIndex<'_>,
    body: MachineBodyView<'_>,
    prepared: &crate::descriptor_results::DescriptorMachine,
) -> Result<(), String> {
    use crate::descriptor_results::DescriptorInvocationOwner;
    for (&(block, ordinal), calls) in &prepared.calls {
        let block_slot = body
            .block_slot(block)
            .ok_or("reference call mapping lost its source block")?;
        let Some(calls) = calls else {
            continue;
        };
        let operation_count = body.block_operation_count(block_slot);
        let mut seen_owners = SeenInvocationOwners::for_call_count(calls.len());
        for call in calls {
            if !seen_owners.insert(call.owner) {
                return Err("reference call mapping repeats one executable owner".into());
            }
            match call.owner {
                DescriptorInvocationOwner::Operation(operation) => {
                    if body.operation_id_at_slot(block_slot, ordinal as usize) != Some(operation) {
                        return Err("reference invocation has a different source operation".into());
                    }
                }
                DescriptorInvocationOwner::InvokeNoNormal(edge) => {
                    if usize::try_from(ordinal).ok() != Some(operation_count) {
                        return Err("reference invocation has a different source terminator".into());
                    }
                    let matches_invoke = match body {
                        MachineBodyView::Blocks(blocks) => matches!(
                            blocks[block_slot].terminator,
                            Terminator::InvokeNoNormal { edge: actual, .. } if actual == edge
                        ),
                        MachineBodyView::Slab { slab, span } => {
                            let term_row = slab.terminator(&slab.blocks(span)[block_slot]);
                            term_row.term_tag() == Some(TermTag::InvokeNoNormal)
                                && matches!(
                                    term_row.decode_terminator(slab),
                                    Terminator::InvokeNoNormal { edge: actual, .. } if actual == edge
                                )
                        }
                    };
                    if !matches_invoke {
                        return Err("reference invocation has a different source terminator".into());
                    }
                }
                DescriptorInvocationOwner::Cleanup {
                    edge,
                    action_ordinal,
                } => {
                    if usize::try_from(ordinal).ok() != Some(operation_count) {
                        return Err(
                            "reference cleanup is not mapped to its source terminator".into()
                        );
                    }
                    match body {
                        MachineBodyView::Blocks(blocks) => validate_cleanup_owner(
                            type_index,
                            prepared,
                            &blocks[block_slot].terminator,
                            call,
                            edge,
                            action_ordinal,
                        )?,
                        MachineBodyView::Slab { slab, span } => {
                            let terminator = slab
                                .terminator(&slab.blocks(span)[block_slot])
                                .decode_terminator(slab);
                            validate_cleanup_owner(
                                type_index,
                                prepared,
                                &terminator,
                                call,
                                edge,
                                action_ordinal,
                            )?;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn record_indexed_store_content(
    machine_id: MachineId,
    type_index: &StructuralTypeIndex<'_>,
    prepared: &crate::descriptor_results::DescriptorMachine,
    block_id: BlockId,
    ordinal: usize,
    operation_id: OperationId,
    destination: PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
    contents: &mut Vec<(DescriptorPosition, DescriptorLocation)>,
) -> Result<(), Error> {
    if !prepared
        .place_definition(destination)
        .is_some_and(|definition| definition.has_independent_storage())
    {
        return Ok(());
    }
    let root_type = *prepared.place_types.get(&destination).ok_or_else(|| {
        Error::local(
            machine_id,
            Some(operation_id),
            "indexed store lost its destination type",
        )
    })?;
    let Some(array) = crate::plain_affine::runtime_array_region(type_index, root_type, path) else {
        return Ok(());
    };
    if !crate::projection_stays_in_inline_storage(type_index, root_type, path) {
        return Ok(());
    }
    let location = type_index
        .canonical_descriptor_location(destination, root_type, &array)
        .ok_or_else(|| {
            Error::local(
                machine_id,
                Some(operation_id),
                "indexed store lost its inline array",
            )
        })?;
    let ordinal = u32::try_from(ordinal).map_err(|_| {
        Error::local(
            machine_id,
            Some(operation_id),
            "indexed store position overflows",
        )
    })?;
    contents.push(((block_id, ordinal), location));
    Ok(())
}

pub(super) fn required_contents_with(
    _module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    body: MachineBodyView<'_>,
    prepared: &crate::descriptor_results::DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
) -> Result<Vec<(DescriptorPosition, DescriptorLocation)>, Error> {
    let mut contents = Vec::new();
    // A scalar actual can point to a cell holding a live descriptor. Read its
    // storage at exposure and retain the cell at the invocation, including calls
    // that leave through a terminator. A dynamic selector retains its enclosing array.
    for (&position, calls) in &prepared.calls {
        let observed = calls
            .iter()
            .flatten()
            .flat_map(|call| &call.native_address_arguments)
            .flat_map(|actual| &actual.sources);
        for actual in observed {
            if !actual.storage_address
                || !actual
                    .pointee
                    .is_some_and(|ty| type_index.has_borrowed_storage(ty))
            {
                continue;
            }
            let origins = analysis
                .observed_storage_family(machine, actual.at, &actual.location)
                .map_err(|detail| Error::local(machine.id, None, detail))?;
            for origin in origins.into_iter().flatten() {
                let DescriptorCallOrigin::Argument { source, projection } = origin else {
                    continue;
                };
                let root = prepared.place_types.get(&source).ok_or_else(|| {
                    Error::local(
                        machine.id,
                        None,
                        "addressed reference cell lost its root type",
                    )
                })?;
                let cell = projection
                    .captured_storage_path()
                    .and_then(|path| type_index.descriptor_location(source, *root, &path, None))
                    .unwrap_or_else(|| DescriptorLocation::whole(source));
                contents.push((position, cell));
            }
        }
    }
    match body {
        MachineBodyView::Blocks(blocks) => {
            for block in blocks {
                for (ordinal, operation) in block.operations.iter().enumerate() {
                    let (OperationKind::StoreStructuralField {
                        destination, path, ..
                    }
                    | OperationKind::StructuralByteViewFieldStore {
                        destination, path, ..
                    }) = &operation.kind
                    else {
                        continue;
                    };
                    record_indexed_store_content(
                        machine.id,
                        type_index,
                        prepared,
                        block.id,
                        ordinal,
                        operation.id,
                        *destination,
                        path,
                        &mut contents,
                    )?;
                }
            }
        }
        MachineBodyView::Slab { slab, span } => {
            for (block_slot, block_row) in slab.blocks(span).iter().enumerate() {
                let block_id = slab.block_fields(span, block_slot).id;
                for (ordinal, operation_row) in slab.block_ops(block_row).iter().enumerate() {
                    let Some(tag) = operation_row.op_tag() else {
                        return Err(Error::local(
                            machine.id,
                            None,
                            "indexed store encountered an invalid operation tag",
                        ));
                    };
                    if !is_indexed_store_op_tag(tag) {
                        continue;
                    }
                    let (OperationKind::StoreStructuralField {
                        destination, path, ..
                    }
                    | OperationKind::StructuralByteViewFieldStore {
                        destination, path, ..
                    }) = operation_row.decode_kind(slab)
                    else {
                        continue;
                    };
                    record_indexed_store_content(
                        machine.id,
                        type_index,
                        prepared,
                        block_id,
                        ordinal,
                        operation_row.header(slab).id,
                        destination,
                        &path,
                        &mut contents,
                    )?;
                }
            }
        }
    }
    sort_dedup_if_needed(&mut contents);
    Ok(contents)
}

#[cfg(test)]
pub(super) fn analyze_block_graph(
    machine: &terminal_psi::TerminalMachine,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
) -> BlockGraphCycles {
    analyze_block_graph_with(MachineBodyView::Blocks(&machine.blocks), flow)
}

#[cfg(test)]
pub(super) fn analyze_block_graph_slab(
    slab: &WaveBodySlab,
    span: MachineBodySpan,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
) -> BlockGraphCycles {
    analyze_block_graph_with(MachineBodyView::Slab { slab, span }, flow)
}

pub(super) fn analyze_block_graph_with(
    body: MachineBodyView<'_>,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
) -> BlockGraphCycles {
    let count = body.block_count();
    let dense = (0..count).all(|slot| body.block_id_at(slot).get() == (slot as u64) + 1);
    let ids = if dense {
        Vec::new()
    } else {
        let mut sorted: Vec<BlockId> = (0..count).map(|slot| body.block_id_at(slot)).collect();
        if !sorted.is_sorted() {
            sorted.sort_unstable();
        }
        sorted
    };
    let mut graph = BlockGraphCycles {
        is_acyclic: true,
        dense,
        ids,
        flags: vec![0u8; count],
    };
    let mut visits = vec![BlockVisit::default(); count];
    let mut successors = Vec::with_capacity(count);
    // FlatIdMap orders positions by (block, ordinal), so all successors of
    // each source occupy one contiguous range, including for sparse IDs.
    for (&(source_id, source_ordinal), step) in flow.iter() {
        let Some(source) = graph.slot_of(source_id) else {
            graph.is_acyclic = false;
            continue;
        };
        let range = &mut visits[source].successors;
        if range.start == range.end {
            range.start = successors.len();
        }
        step.for_each_successor_target(|(target_id, target_ordinal)| {
            if target_id == source_id {
                if target_ordinal <= source_ordinal {
                    graph.flags[source] |= BLOCK_IN_CYCLE | BLOCK_UNSAFE;
                }
                return;
            }
            let Some(target) = graph.slot_of(target_id) else {
                graph.is_acyclic = false;
                return;
            };
            if target_ordinal != 0 {
                graph.flags[target] |= BLOCK_UNSAFE;
            }
            successors.push(target);
        });
        range.end = successors.len();
    }
    if !successors.is_empty() {
        mark_block_cycles(&mut visits, &successors, &mut graph.flags);
    }
    graph.is_acyclic &= !graph
        .flags
        .iter()
        .any(|&flags| (flags & BLOCK_IN_CYCLE) != 0);
    graph
}

// Iterative Tarjan traversal. A singleton retains its intra-block backedge
// flag. Every member of a larger component is necessarily on a cycle.
pub(super) fn mark_block_cycles(visits: &mut [BlockVisit], successors: &[usize], flags: &mut [u8]) {
    let mut discovery = 0;
    for start in 0..visits.len() {
        if visits[start].discovery != 0 {
            continue;
        }
        let mut current = start + 1;
        let mut component_head = 0;
        while current != 0 {
            let block = current - 1;
            if visits[block].discovery == 0 {
                discovery += 1;
                visits[block].discovery = discovery;
                visits[block].lowlink = discovery;
                visits[block].previous = component_head;
                component_head = current;
            }
            if let Some(edge) = visits[block].successors.next() {
                let target = successors[edge];
                if visits[target].discovery == 0 {
                    visits[target].parent = current;
                    current = target + 1;
                } else if visits[target].lowlink != 0 {
                    visits[block].lowlink = visits[block].lowlink.min(visits[target].discovery);
                }
                continue;
            }
            let lowlink = visits[block].lowlink;
            if lowlink == visits[block].discovery {
                let multiple = component_head != current;
                loop {
                    let member = component_head - 1;
                    component_head = visits[member].previous;
                    visits[member].lowlink = 0;
                    if multiple {
                        flags[member] |= BLOCK_IN_CYCLE;
                    }
                    if member == block {
                        break;
                    }
                }
            }
            current = visits[block].parent;
            if let Some(parent) = current.checked_sub(1) {
                visits[parent].lowlink = visits[parent].lowlink.min(lowlink);
            }
        }
    }
}

/// Build a dead-tail cutoff for machines whose descriptor queries do
/// not require additional content observations.
pub fn dead_tail_cutoff(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
) -> DeadTailCutoff {
    build_dead_tail_cutoff_with(
        module,
        None,
        machine,
        MachineBodyView::Blocks(&machine.blocks),
        flow,
        predecessors,
        &[],
    )
}

/// Like [`dead_tail_cutoff`], reusing a prebuilt `StructuralTypeIndex`.
pub fn dead_tail_cutoff_indexed(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
) -> DeadTailCutoff {
    build_dead_tail_cutoff_with(
        module,
        Some(type_index),
        machine,
        MachineBodyView::Blocks(&machine.blocks),
        flow,
        predecessors,
        &[],
    )
}

/// Like [`dead_tail_cutoff`], reading block and operation rows directly from a
/// [`WaveBodySlab`] without consulting `machine.blocks`.
pub fn dead_tail_cutoff_slab(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
) -> DeadTailCutoff {
    build_dead_tail_cutoff_with(
        module,
        None,
        machine,
        MachineBodyView::Slab { slab, span },
        flow,
        predecessors,
        &[],
    )
}

/// Like [`dead_tail_cutoff_indexed`], reading block and operation rows directly
/// from a [`WaveBodySlab`] without consulting `machine.blocks`.
pub fn dead_tail_cutoff_indexed_slab(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
) -> DeadTailCutoff {
    build_dead_tail_cutoff_with(
        module,
        Some(type_index),
        machine,
        MachineBodyView::Slab { slab, span },
        flow,
        predecessors,
        &[],
    )
}

pub(super) fn build_dead_tail_cutoff_with(
    module: &TerminalModule,
    type_index: Option<&StructuralTypeIndex<'_>>,
    machine: &terminal_psi::TerminalMachine,
    body: MachineBodyView<'_>,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
    contents: &[(DescriptorPosition, DescriptorLocation)],
) -> DeadTailCutoff {
    let graph = analyze_block_graph_with(body, flow);
    #[derive(Default, Clone)]
    struct Touch {
        ineligible: bool,
        escapes_block: bool,
        block: Option<BlockId>,
        last_ordinal: u32,
        first_whole_def: Option<u32>,
        first_non_def_touch: Option<u32>,
    }
    let mut touches: Vec<Touch> = Vec::new();
    fn touch_slot(touches: &mut Vec<Touch>, place: PlaceId) -> &mut Touch {
        let idx = usize::try_from(place.get() - 1).unwrap_or(usize::MAX);
        if idx >= touches.len() {
            touches.resize_with(idx + 1, Touch::default);
        }
        &mut touches[idx]
    }
    let mark_ineligible = |touches: &mut Vec<Touch>, place: PlaceId| {
        touch_slot(touches, place).ineligible = true;
    };
    let mark_escapes = |touches: &mut Vec<Touch>, place: PlaceId| {
        let entry = touch_slot(touches, place);
        entry.ineligible = true;
        entry.escapes_block = true;
    };
    let record = |touches: &mut Vec<Touch>, place: PlaceId, block: BlockId, ordinal: u32| {
        let entry = touch_slot(touches, place);
        match entry.block {
            None => {
                entry.block = Some(block);
                entry.last_ordinal = ordinal;
            }
            Some(existing) if existing == block => {
                if ordinal > entry.last_ordinal {
                    entry.last_ordinal = ordinal;
                }
            }
            Some(_) => {
                entry.ineligible = true;
                entry.escapes_block = true;
            }
        }
    };
    let result_has_borrowed_storage = |structural_type| {
        if let Some(index) = type_index {
            index.has_borrowed_storage(structural_type)
        } else {
            terminal_psi::structural_type_has_borrowed_storage_by(
                |id| module.structural_type(id),
                structural_type,
            )
        }
    };
    for param in &machine.structural_parameters {
        mark_escapes(&mut touches, param.place);
    }
    for block_slot in 0..body.block_count() {
        for param in body.block_structural_parameters(block_slot) {
            mark_escapes(&mut touches, param.place);
        }
    }
    for (_, loc) in contents {
        mark_escapes(&mut touches, loc.root);
    }
    match body {
        MachineBodyView::Blocks(blocks) => {
            for block in blocks {
                for (ordinal, operation) in block.operations.iter().enumerate() {
                    let Ok(ordinal) = u32::try_from(ordinal) else {
                        continue;
                    };
                    if let Some(output) = operation.result.as_structural() {
                        record(&mut touches, output.place, block.id, ordinal);
                    }
                    if let Some(source) = retained_loan_source(&operation.kind) {
                        mark_ineligible(&mut touches, source.place);
                    }
                    for arg in operation.kind.structural_arguments() {
                        record(&mut touches, arg.place, block.id, ordinal);
                    }
                    if (operation.declared_invocation().is_some()
                        || operation.kind.callable_invocation().is_some())
                        && operation.result.as_structural().is_some_and(|result| {
                            result_has_borrowed_storage(result.structural_type)
                        })
                    {
                        for arg in operation.kind.structural_arguments() {
                            mark_ineligible(&mut touches, arg.place);
                        }
                    }
                }
            }
        }
        MachineBodyView::Slab { slab, span } => {
            for (block_slot, block_row) in slab.blocks(span).iter().enumerate() {
                let block_id = slab.block_fields(span, block_slot).id;
                for (ordinal, operation_row) in slab.block_ops(block_row).iter().enumerate() {
                    let Ok(ordinal) = u32::try_from(ordinal) else {
                        continue;
                    };
                    let output = operation_row.structural_result(slab);
                    if let Some(output) = output {
                        record(&mut touches, output.place, block_id, ordinal);
                    }
                    let Some(tag) = operation_row.op_tag() else {
                        continue;
                    };
                    if is_retained_loan_source_op_tag(tag) {
                        let kind = operation_row.decode_kind(slab);
                        if let Some(source) = retained_loan_source(&kind) {
                            mark_ineligible(&mut touches, source.place);
                        }
                    }
                    let call_arguments = operation_row.call_arguments(slab);
                    for argument in call_arguments {
                        record(&mut touches, argument.place, block_id, ordinal);
                    }
                    if is_invocation_op_tag(tag)
                        && output.is_some_and(|result| {
                            result_has_borrowed_storage(result.structural_type)
                        })
                    {
                        for argument in call_arguments {
                            mark_ineligible(&mut touches, argument.place);
                        }
                    }
                }
            }
        }
    }
    let is_constant_source = |place: PlaceId| {
        machine.structural_place(place).is_some_and(|decl| {
            matches!(
                decl.kind,
                semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral { .. }
                    | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. }
            )
        })
    };
    let mut derived_pairs: Vec<(PlaceId, PlaceId)> = Vec::new();
    for (&(block, ordinal), step) in flow.iter() {
        for input in step.observed_inputs() {
            record(&mut touches, input.root, block, ordinal);
            let entry = touch_slot(&mut touches, input.root);
            entry.first_non_def_touch = Some(
                entry
                    .first_non_def_touch
                    .map_or(ordinal, |prev| prev.min(ordinal)),
            );
            if step.may_escape {
                mark_escapes(&mut touches, input.root);
            }
        }
        for def in &step.definitions {
            record(&mut touches, def.root, block, ordinal);
            if def.path.is_empty() {
                let entry = touch_slot(&mut touches, def.root);
                entry.first_whole_def = Some(
                    entry
                        .first_whole_def
                        .map_or(ordinal, |prev| prev.min(ordinal)),
                );
            }
        }
        for (src, dst) in step.derivations.iter().chain(&step.authority_derivations) {
            record(&mut touches, src.root, block, ordinal);
            record(&mut touches, dst.root, block, ordinal);
            let src_entry = touch_slot(&mut touches, src.root);
            src_entry.first_non_def_touch = Some(
                src_entry
                    .first_non_def_touch
                    .map_or(ordinal, |prev| prev.min(ordinal)),
            );
            if src.root != dst.root && !is_constant_source(src.root) {
                derived_pairs.push((src.root, dst.root));
            }
        }
        for edge in &step.successors {
            for loc in &edge.parameters {
                mark_escapes(&mut touches, loc.root);
            }
            for loc in &edge.definitions {
                mark_ineligible(&mut touches, loc.root);
            }
            for (_, effect) in &edge.effects {
                for loc in &effect.definitions {
                    mark_ineligible(&mut touches, loc.root);
                }
                for (src, dst) in effect
                    .derivations
                    .iter()
                    .chain(&effect.authority_derivations)
                {
                    mark_escapes(&mut touches, src.root);
                    mark_escapes(&mut touches, dst.root);
                }
            }
            for binding in &edge.bindings {
                mark_escapes(&mut touches, binding.parameter.root);
                mark_escapes(&mut touches, binding.source.observation().root);
            }
        }
    }
    // A source must live through every place derived from it. Propagate
    // escape first, including edges between different blocks. Among the
    // remaining places, walk backward from the latest uses first. A marked
    // source already has its largest reachable use, even on a derivation cycle.
    let place_count = touches.len();
    let has_derivation = if derived_pairs.is_empty() {
        Vec::new()
    } else {
        let mut offsets = vec![0usize; place_count + 1];
        for &(_, destination) in &derived_pairs {
            offsets[destination.get() as usize] += 1;
        }
        for i in 1..offsets.len() {
            offsets[i] += offsets[i - 1];
        }
        let mut cursors = offsets[..place_count].to_vec();
        let mut sources = vec![0usize; derived_pairs.len()];
        let mut has_derivation = vec![false; place_count];
        for (source, destination) in derived_pairs {
            let src = (source.get() - 1) as usize;
            let dst = (destination.get() - 1) as usize;
            has_derivation[src] = true;
            has_derivation[dst] = true;
            sources[cursors[dst]] = src;
            cursors[dst] += 1;
            if touches[src].block != touches[dst].block {
                touches[src].escapes_block = true;
                touches[src].ineligible = true;
            }
        }
        let mut pending: Vec<_> = (0..place_count)
            .filter(|&i| touches[i].escapes_block)
            .collect();
        while let Some(dst) = pending.pop() {
            for &src in &sources[offsets[dst]..offsets[dst + 1]] {
                if !touches[src].escapes_block {
                    touches[src].escapes_block = true;
                    touches[src].ineligible = true;
                    pending.push(src);
                }
            }
        }

        // Within a block ordinals are dense. Bound the bucket allocation by
        // the actual flow size even when supplied an independently built graph.
        let max = touches.iter().map(|t| t.last_ordinal).max().unwrap_or(0) as usize;
        let mut latest_first: Vec<usize> = Vec::with_capacity(place_count);
        if max <= flow.len().saturating_add(body.operation_count()) {
            let mut heads = vec![None; max + 1];
            let mut next = vec![None; place_count];
            for (i, touch) in touches.iter().enumerate() {
                next[i] = heads[touch.last_ordinal as usize].replace(i);
            }
            for mut head in heads.into_iter().rev() {
                while let Some(i) = head {
                    latest_first.push(i);
                    head = next[i];
                }
            }
        } else {
            latest_first.extend(0..place_count);
            if !latest_first.is_sorted_by_key(|&slot| Reverse(touches[slot].last_ordinal)) {
                latest_first.sort_unstable_by_key(|&slot| Reverse(touches[slot].last_ordinal));
            }
        }
        let mut settled = vec![false; place_count];
        for seed in latest_first {
            if touches[seed].escapes_block || std::mem::replace(&mut settled[seed], true) {
                continue;
            }
            let last = touches[seed].last_ordinal;
            pending.push(seed);
            while let Some(dst) = pending.pop() {
                for &src in &sources[offsets[dst]..offsets[dst + 1]] {
                    if !touches[src].escapes_block && !std::mem::replace(&mut settled[src], true) {
                        touches[src].last_ordinal = last;
                        pending.push(src);
                    }
                }
            }
        }
        has_derivation
    };
    let stops: Vec<Option<DescriptorPosition>> = touches
        .iter()
        .enumerate()
        .map(|(i, entry)| {
            if entry.ineligible {
                return None;
            }
            let block = entry.block?;
            let block_idx = graph.slot_of(block)?;
            if graph.is_unsafe_block(block_idx) {
                return None;
            }
            if graph.is_in_cycle(block_idx) {
                if has_derivation.get(i).copied().unwrap_or(false) {
                    return None;
                }
                let def_ord = entry.first_whole_def?;
                if entry
                    .first_non_def_touch
                    .is_some_and(|touch_ord| touch_ord <= def_ord)
                {
                    return None;
                }
            }
            let last_pos = (block, entry.last_ordinal);
            let next_pos = (block, entry.last_ordinal.checked_add(1)?);
            let step = flow.get(&last_pos)?;
            if step.plain_fallthrough_target() == Some(next_pos)
                && predecessors.count(next_pos) == 1
            {
                Some(next_pos)
            } else {
                None
            }
        })
        .collect();
    DeadTailCutoff::new(graph.is_acyclic, stops)
}
