// Computes backward place liveness (including reference-backing dependencies)
// and per-block last-use positions for borrowed address headers.

use super::*;

/// The inline array whose established contents a retained runtime selector
/// needs. It covers any element the operation could select, so it grants no
/// exact extraction or vacant initialization.
pub(crate) fn runtime_array_region<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<Segment>> {
    let indexed = path
        .iter()
        .position(|segment| segment.runtime_index().is_some())?;
    let (array, indexed_type) =
        crate::canonical_static_projection(types.clone(), root, &path[..indexed])?;
    // An element view's elements are outside the storage that holds the
    // view. Only a fixed inline array's region covers its elements.
    (matches!(indexed_type.shape, StructuralTypeShape::FixedArray { .. })
        && matches!(
            crate::runtime_read_projection_tip(types, root, path),
            Some(crate::Position::Declared(_) | crate::Position::ScalarField(_))
        ))
    .then_some(array)
}

pub(super) fn index(raw: u64) -> Result<usize, Error> {
    usize::try_from(raw)
        .ok()
        .and_then(|raw| raw.checked_sub(1))
        .ok_or(Error::malformed("zero or oversized dense identity"))
}

/// Sorted table mapping descriptor positions to unique backing root places.
#[derive(Default)]
pub(super) struct ReferenceBackingUses {
    entries: Vec<(
        crate::descriptor_lifetimes::DescriptorPosition,
        Vec<PlaceId>,
    )>,
}

impl ReferenceBackingUses {
    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn get(
        &self,
        position: crate::descriptor_lifetimes::DescriptorPosition,
    ) -> &[PlaceId] {
        self.entries
            .binary_search_by_key(&position, |(entry_position, _)| *entry_position)
            .ok()
            .map_or(&[], |entry_index| self.entries[entry_index].1.as_slice())
    }
}

#[cfg(test)]
impl<const COUNT: usize>
    From<
        [(
            crate::descriptor_lifetimes::DescriptorPosition,
            Vec<PlaceId>,
        ); COUNT],
    > for ReferenceBackingUses
{
    fn from(
        rows: [(
            crate::descriptor_lifetimes::DescriptorPosition,
            Vec<PlaceId>,
        ); COUNT],
    ) -> Self {
        let mut entries = rows.into_iter().collect::<Vec<_>>();
        entries.sort_unstable_by_key(|(position, _)| *position);
        for (_, places) in &mut entries {
            places.sort_unstable();
            places.dedup();
        }
        Self { entries }
    }
}

/// A carrier's use also keeps its original storage alive. Descriptor homes
/// and their backing are different owners: disposing the latter just because
/// its authored name is dead invalidates a still-live reference.
pub(super) fn reference_backing_uses(
    machine: &TerminalMachine,
    graph: &crate::descriptor_results::DescriptorMachine,
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    references: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    candidates: Option<&crate::reference_ends::Candidates>,
) -> Result<ReferenceBackingUses, Error> {
    use crate::descriptor_lifetimes::{DescriptorLocation, DescriptorPathSegment};
    use crate::descriptor_results::{DescriptorSlotKind, DescriptorSourceOrigin, FlowFeasibility};
    // A placed view has a distinct access origin even when interpreting local
    // RAM. A use of that descriptor also observes its original lender.
    let mut local_formations: Vec<(semantic_vocabulary::OperationId, PlaceId)> = Vec::new();
    for block in &machine.blocks {
        for (ordinal, operation) in block.operations.iter().enumerate() {
            if let terminal_psi::OperationKind::EstablishAccessReference {
                source,
                resident: None,
            } = &operation.kind
            {
                let position = (
                    block.id,
                    u32::try_from(ordinal)
                        .map_err(|_| Error::malformed("access formation position overflows"))?,
                );
                // Residence only needs a lender root. Use the same capture
                // vocabulary as loan formation, including a runtime index's
                // enclosing array, and keep the source home for opaque origins.
                let lender = machine
                    .structural_place_type(source.place)
                    .and_then(|ty| {
                        crate::descriptor_results::terminal_flow::captured_storage_source_indexed(
                            type_index,
                            source.place,
                            &source.path,
                            ty,
                            position,
                        )
                    })
                    .and_then(|(location, _, _)| {
                        references.location(machine.id, position, &location)
                    })
                    .map_or(source.place, |resolved| resolved.root);
                local_formations.push((operation.id, lender));
            }
        }
    }
    if local_formations.len() > 1 && !local_formations.is_sorted_by_key(|(op_id, _)| *op_id) {
        local_formations.sort_unstable_by_key(|(op_id, _)| *op_id);
    }
    let mut entries: Vec<(
        crate::descriptor_lifetimes::DescriptorPosition,
        Vec<PlaceId>,
    )> = Vec::new();
    let mut templates_by_root: Vec<
        Option<Option<&crate::descriptor_lifetimes::locations::SlotInventoryTemplate>>,
    > = Vec::new();
    let mut position_roots: Vec<PlaceId> = Vec::new();
    let mut slot_buf = DescriptorLocation {
        root: PlaceId::new(1).ok_or(Error::malformed("zero place identity"))?,
        path: Vec::new(),
    };
    let mut subject_buf: Vec<DescriptorPathSegment> = Vec::new();
    let mut origins_buf: Vec<DescriptorSourceOrigin> = Vec::new();
    enum PendingInput<'a> {
        Observed(&'a DescriptorLocation),
        Candidate(usize),
    }
    let mut pending_inputs: Vec<(
        PendingInput<'_>,
        &crate::descriptor_lifetimes::locations::SlotInventoryTemplate,
    )> = Vec::new();
    let mut candidate_locations: Vec<DescriptorLocation> = Vec::new();
    let mut deferred_fallbacks: Vec<(
        crate::descriptor_lifetimes::DescriptorPosition,
        PlaceId,
        Vec<DescriptorPathSegment>,
    )> = Vec::new();
    let mut fallback_steps: Vec<(
        crate::descriptor_lifetimes::DescriptorPosition,
        Vec<DescriptorLocation>,
    )> = Vec::new();
    // Prepare snapshots once per machine lazily on the first non-empty slot.
    let mut backing_session = None;
    let mut backing_prepared = false;
    for (at, step) in &graph.flow {
        position_roots.clear();
        pending_inputs.clear();
        candidate_locations.clear();
        for candidate in candidates
            .and_then(|candidates| candidates.get(at))
            .into_iter()
            .flatten()
        {
            let argument = &candidate.argument;
            let ty = *graph
                .place_types
                .get(&argument.place)
                .ok_or(Error::malformed(
                    "reference disposition lost its source type",
                ))?;
            let location = type_index
                .descriptor_location(argument.place, ty, &argument.path, None)
                .ok_or(Error::unsupported(
                    "reference disposition has no exact source path",
                ))?;
            candidate_locations.push(location);
        }
        for input in step.observed_inputs() {
            let root_slot = index(input.root.get())?;
            if root_slot >= templates_by_root.len() {
                templates_by_root.resize_with(root_slot + 1, || None);
            }
            let template = match templates_by_root[root_slot] {
                Some(Some(template)) => template,
                Some(None) => {
                    return Err(Error::unsupported(
                        "reference observation has no owned contents inventory",
                    ));
                }
                None => {
                    if !graph.place_types.contains_key(&input.root)
                        || graph.place_definition(input.root).is_none()
                    {
                        return Err(Error::malformed(
                            "reference observation lost its place declaration",
                        ));
                    }
                    let built = DescriptorSlotKind::BorrowedStorage
                        .entry_inventory_template_indexed(type_index, graph, input.root);
                    templates_by_root[root_slot] = Some(built);
                    built.ok_or(Error::unsupported(
                        "reference observation has no owned contents inventory",
                    ))?
                }
            };
            for (unknown_path, _) in &template.unknown_contents {
                let carrier_path =
                    if unknown_path.last() == Some(&DescriptorPathSegment::UnknownContents) {
                        &unknown_path[..unknown_path.len() - 1]
                    } else {
                        &unknown_path[..]
                    };
                if input.path.starts_with(carrier_path) || carrier_path.starts_with(&input.path) {
                    position_roots.push(input.root);
                }
            }
            if !template.slots.is_empty() {
                pending_inputs.push((PendingInput::Observed(input), template));
            }
        }
        for (candidate_index, input) in candidate_locations.iter().enumerate() {
            let root_slot = index(input.root.get())?;
            if root_slot >= templates_by_root.len() {
                templates_by_root.resize_with(root_slot + 1, || None);
            }
            let template = match templates_by_root[root_slot] {
                Some(Some(template)) => template,
                Some(None) => {
                    return Err(Error::unsupported(
                        "reference observation has no owned contents inventory",
                    ));
                }
                None => {
                    if !graph.place_types.contains_key(&input.root)
                        || graph.place_definition(input.root).is_none()
                    {
                        return Err(Error::malformed(
                            "reference observation lost its place declaration",
                        ));
                    }
                    let built = DescriptorSlotKind::BorrowedStorage
                        .entry_inventory_template_indexed(type_index, graph, input.root);
                    templates_by_root[root_slot] = Some(built);
                    built.ok_or(Error::unsupported(
                        "reference observation has no owned contents inventory",
                    ))?
                }
            };
            for (unknown_path, _) in &template.unknown_contents {
                let carrier_path =
                    if unknown_path.last() == Some(&DescriptorPathSegment::UnknownContents) {
                        &unknown_path[..unknown_path.len() - 1]
                    } else {
                        &unknown_path[..]
                    };
                if input.path.starts_with(carrier_path) || carrier_path.starts_with(&input.path) {
                    // An unknown packet has no address we can resolve. Keep
                    // its entire carrier live; this supplies no access to its
                    // hidden referents and does not authorize their release.
                    position_roots.push(input.root);
                }
            }
            if !template.slots.is_empty() {
                pending_inputs.push((PendingInput::Candidate(candidate_index), template));
            }
        }
        if !pending_inputs.is_empty() {
            if !backing_prepared {
                backing_session = references.prepare_backing_state(graph.id);
                backing_prepared = true;
            }
            if let Some(session) = backing_session.as_ref()
                && let Some(backing_state) = session.state_at(*at)
            {
                for &(ref pending, template) in &pending_inputs {
                    let input = match *pending {
                        PendingInput::Observed(input) => input,
                        PendingInput::Candidate(candidate_index) => {
                            &candidate_locations[candidate_index]
                        }
                    };
                    let mut impossible_prefix: Option<&[DescriptorPathSegment]> = None;
                    let mut last_feasible_case: Option<(
                        &[DescriptorPathSegment],
                        semantic_vocabulary::StructuralCaseId,
                    )> = None;
                    let mut observe_slot = |slot_index: usize| -> Result<(), Error> {
                        let slot_path = template.slots[slot_index].as_slice();
                        if impossible_prefix.is_some_and(|prefix| slot_path.starts_with(prefix)) {
                            return Ok(());
                        }
                        for (position, segment) in slot_path.iter().enumerate() {
                            let DescriptorPathSegment::Case(case) = *segment else {
                                continue;
                            };
                            let subject_path = &slot_path[..position];
                            if last_feasible_case == Some((subject_path, case)) {
                                continue;
                            }
                            if backing_state.case_is_impossible(
                                input.root,
                                subject_path,
                                case,
                                &mut subject_buf,
                            ) {
                                impossible_prefix = Some(&slot_path[..=position]);
                                return Ok(());
                            }
                            last_feasible_case = Some((subject_path, case));
                        }
                        slot_buf.root = input.root;
                        slot_buf.path.clear();
                        slot_buf.path.extend_from_slice(slot_path);
                        let collected = backing_state.collect_slot_roots(
                            graph.id,
                            &local_formations,
                            &mut slot_buf,
                            &mut origins_buf,
                            &mut position_roots,
                        );
                        match collected {
                            Ok(true) => Ok(()),
                            Ok(false) => {
                                deferred_fallbacks.push((
                                    *at,
                                    slot_buf.root,
                                    slot_buf.path.clone(),
                                ));
                                Ok(())
                            }
                            Err(()) => {
                                Err(Error::malformed("reference backing is outside its machine"))
                            }
                        }
                    };
                    let sorted = &template.sorted_slot_indices;
                    if sorted.len() <= 8 {
                        for &slot_index in sorted {
                            let slot_path = template.slots[slot_index as usize].as_slice();
                            if slot_path.starts_with(&input.path)
                                || input.path.starts_with(slot_path)
                            {
                                observe_slot(slot_index as usize)?;
                            }
                        }
                    } else {
                        for len in 0..input.path.len() {
                            let prefix = &input.path[..len];
                            let mut k = sorted.partition_point(|&i| {
                                template.slots[i as usize].as_slice() < prefix
                            });
                            while k < sorted.len()
                                && template.slots[sorted[k] as usize].as_slice() == prefix
                            {
                                observe_slot(sorted[k] as usize)?;
                                k += 1;
                            }
                        }
                        let mut k = sorted.partition_point(|&i| {
                            template.slots[i as usize].as_slice() < input.path.as_slice()
                        });
                        while k < sorted.len()
                            && template.slots[sorted[k] as usize].starts_with(&input.path)
                        {
                            observe_slot(sorted[k] as usize)?;
                            k += 1;
                        }
                    }
                }
            } else {
                let mut inputs = Vec::with_capacity(pending_inputs.len());
                for (pending, _) in &pending_inputs {
                    let input = match *pending {
                        PendingInput::Observed(input) => input.clone(),
                        PendingInput::Candidate(candidate_index) => {
                            candidate_locations[candidate_index].clone()
                        }
                    };
                    inputs.push(input);
                }
                fallback_steps.push((*at, inputs));
            }
        }
        if !position_roots.is_empty() {
            if position_roots.len() > 1 && !position_roots.windows(2).all(|pair| pair[0] < pair[1])
            {
                position_roots.sort_unstable();
                position_roots.dedup();
            }
            entries.push((*at, position_roots.clone()));
        }
    }
    for (at, root, path) in deferred_fallbacks.drain(..) {
        slot_buf.root = root;
        slot_buf.path = path;
        let family = references
            .captured_storage_family(graph.id, at, &slot_buf)
            .map_err(|_| Error::unsupported("reference observation has no exact live backing"))?;
        position_roots.clear();
        for origin in family {
            match origin {
                crate::descriptor_results::DescriptorCallOrigin::Argument { source, .. } => {
                    position_roots.push(source);
                }
                crate::descriptor_results::DescriptorCallOrigin::Empty
                | crate::descriptor_results::DescriptorCallOrigin::Literal { .. }
                | crate::descriptor_results::DescriptorCallOrigin::NativeAddress { .. }
                | crate::descriptor_results::DescriptorCallOrigin::AccessFormation { .. } => {}
                crate::descriptor_results::DescriptorCallOrigin::Invocation { .. } => {
                    return Err(Error::unsupported(
                        "reference observation has no exact live backing",
                    ));
                }
            }
        }
        if !position_roots.is_empty() {
            entries.push((at, position_roots.clone()));
        }
    }
    for (at, inputs) in fallback_steps.drain(..) {
        position_roots.clear();
        for input in &inputs {
            let root_slot = index(input.root.get())?;
            let template =
                templates_by_root[root_slot]
                    .and_then(|entry| entry)
                    .ok_or(Error::unsupported(
                        "reference observation has no owned contents inventory",
                    ))?;
            let mut impossible_prefix: Option<&[DescriptorPathSegment]> = None;
            let mut last_feasible_case: Option<(
                &[DescriptorPathSegment],
                semantic_vocabulary::StructuralCaseId,
            )> = None;
            let sorted = &template.sorted_slot_indices;
            let mut observe_slot = |slot_index: usize| -> Result<(), Error> {
                let slot_path = template.slots[slot_index].as_slice();
                if impossible_prefix.is_some_and(|prefix| slot_path.starts_with(prefix)) {
                    return Ok(());
                }
                for (position, segment) in slot_path.iter().enumerate() {
                    let DescriptorPathSegment::Case(case) = *segment else {
                        continue;
                    };
                    let subject_path = &slot_path[..position];
                    if last_feasible_case == Some((subject_path, case)) {
                        continue;
                    }
                    let predicate = crate::descriptor_results::DescriptorCasePredicate {
                        subject: DescriptorLocation {
                            root: input.root,
                            path: subject_path.to_vec(),
                        }
                        .into(),
                        case,
                    };
                    if references.case_feasibility(graph.id, at, &predicate)
                        == FlowFeasibility::ProvedImpossible
                    {
                        impossible_prefix = Some(&slot_path[..=position]);
                        return Ok(());
                    }
                    last_feasible_case = Some((subject_path, case));
                }
                slot_buf.root = input.root;
                slot_buf.path.clear();
                slot_buf.path.extend_from_slice(slot_path);
                slot_buf.path.push(DescriptorPathSegment::Referent);
                let family = references
                    .captured_storage_family(graph.id, at, &slot_buf)
                    .map_err(|_| {
                        Error::unsupported("reference observation has no exact live backing")
                    })?;
                for origin in family {
                    match origin {
                        crate::descriptor_results::DescriptorCallOrigin::Argument {
                            source,
                            ..
                        } => {
                            position_roots.push(source);
                        }
                        crate::descriptor_results::DescriptorCallOrigin::Empty
                        | crate::descriptor_results::DescriptorCallOrigin::Literal { .. }
                        | crate::descriptor_results::DescriptorCallOrigin::NativeAddress {
                            ..
                        }
                        | crate::descriptor_results::DescriptorCallOrigin::AccessFormation {
                            ..
                        } => {}
                        crate::descriptor_results::DescriptorCallOrigin::Invocation { .. } => {
                            return Err(Error::unsupported(
                                "reference observation has no exact live backing",
                            ));
                        }
                    }
                }
                Ok(())
            };
            if sorted.len() <= 8 {
                for &slot_index in sorted {
                    let slot_path = template.slots[slot_index as usize].as_slice();
                    if slot_path.starts_with(&input.path) || input.path.starts_with(slot_path) {
                        observe_slot(slot_index as usize)?;
                    }
                }
            } else {
                for len in 0..input.path.len() {
                    let prefix = &input.path[..len];
                    let mut k =
                        sorted.partition_point(|&i| template.slots[i as usize].as_slice() < prefix);
                    while k < sorted.len()
                        && template.slots[sorted[k] as usize].as_slice() == prefix
                    {
                        observe_slot(sorted[k] as usize)?;
                        k += 1;
                    }
                }
                let mut k = sorted.partition_point(|&i| {
                    template.slots[i as usize].as_slice() < input.path.as_slice()
                });
                while k < sorted.len()
                    && template.slots[sorted[k] as usize].starts_with(&input.path)
                {
                    observe_slot(sorted[k] as usize)?;
                    k += 1;
                }
            }
        }
        if !position_roots.is_empty() {
            entries.push((at, position_roots.clone()));
        }
    }
    if !entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        if !entries.is_sorted_by_key(|(position, _)| *position) {
            entries.sort_unstable_by_key(|(position, _)| *position);
        }
        let mut merged: Vec<(
            crate::descriptor_lifetimes::DescriptorPosition,
            Vec<PlaceId>,
        )> = Vec::with_capacity(entries.len());
        for (position, roots) in entries {
            if let Some(last) = merged.last_mut()
                && last.0 == position
            {
                last.1.extend(roots);
                if last.1.len() > 1 && !last.1.windows(2).all(|pair| pair[0] < pair[1]) {
                    last.1.sort_unstable();
                    last.1.dedup();
                }
            } else {
                merged.push((position, roots));
            }
        }
        entries = merged;
    }
    Ok(ReferenceBackingUses { entries })
}

pub(super) fn live_entries(
    machine: &TerminalMachine,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    reference_candidates: Option<&crate::reference_ends::Candidates>,
    reference_backing: &ReferenceBackingUses,
) -> Result<Vec<IdSet<PlaceId>>, Error> {
    let valid = |place: PlaceId| -> Result<PlaceId, Error> {
        if index(place.get())? < machine.structural_places.len() {
            Ok(place)
        } else {
            Err(Error::malformed("live place is outside the machine"))
        }
    };
    let mut header_backing: Vec<Option<(BlockId, Option<Vec<PlaceId>>)>> =
        vec![None; machine.structural_places.len()];
    for block in &machine.blocks {
        for parameter in &block.structural_parameters {
            if parameter.access == StructuralAccess::Owned
                || types.is_descriptor(parameter.structural_type)
            {
                continue;
            }
            if let Ok(slot) = index(parameter.place.get())
                && slot < header_backing.len()
            {
                header_backing[slot] = Some((block.id, None));
            }
        }
    }
    // A borrowed header observes its captured backing in any block that
    // uses it. Add those dependencies at each use, so preceding definitions
    // still stop the backward walk at their establishment points.
    let mut predecessors = None;
    let mut observe = |before: &mut IdSet<PlaceId>, place| -> Result<(), Error> {
        let place = valid(place)?;
        before.insert(place);
        let slot = index(place.get())?;
        if let Some((block, backing)) = header_backing[slot].as_mut() {
            let roots = backing.get_or_insert_with(|| {
                let incoming = predecessors.get_or_insert_with(|| {
                    crate::storage::arrival_storage::StoragePredecessors::new(machine)
                });
                let names = incoming.storage_names(*block, place);
                let mut roots: Vec<_> = names.captured_roots().collect();
                if roots.len() > 1 && !roots.windows(2).all(|pair| pair[0] < pair[1]) {
                    roots.sort_unstable();
                    roots.dedup();
                }
                roots
            });
            for &root in roots.iter() {
                before.insert(valid(root)?);
            }
        }
        Ok(())
    };
    // Walking backwards folds instruction order into one transfer per block:
    // entry = local uses before a definition, plus successor liveness minus definitions.
    #[derive(Default)]
    struct BlockTransfer {
        uses: IdSet<PlaceId>,
        definitions: Vec<PlaceId>,
        successors: Vec<usize>,
    }
    let block_count = machine.blocks.len();
    let mut transfers = Vec::with_capacity(block_count);
    transfers.resize_with(block_count, BlockTransfer::default);
    let mut incoming_offsets = vec![0usize; block_count + 1];
    let mut queued = vec![false; block_count];
    let mut work = std::collections::VecDeque::with_capacity(block_count);
    for block in machine.blocks.iter().rev() {
        let mut transfer = BlockTransfer::default();
        for target in block.terminator.successor_target_iter() {
            let target = index(target.get())?;
            if target >= block_count {
                return Err(Error::malformed("edge target is outside the machine"));
            }
            transfer.successors.push(target);
        }
        let before = &mut transfer.uses;
        // Cleanup is output of this analysis, never an input that keeps its
        // own root alive. Use the shared execution-input reader so forwarded
        // case-arm arguments are counted alongside every other terminator use.
        for projection in block.terminator.execution_storage_uses() {
            observe(before, projection.root)?;
        }
        let end = u32::try_from(block.operations.len())
            .map_err(|_| Error::malformed("reference observation position overflows"))?;
        if !reference_backing.is_empty() {
            for &root in reference_backing.get((block.id, end)) {
                observe(before, root)?;
            }
        }
        for (position, operation) in block.operations.iter().enumerate().rev() {
            if let Some(result) = operation.result.as_structural() {
                let place = valid(result.place)?;
                before.remove(place);
                transfer.definitions.push(place);
            }
            for used in operation
                .kind
                .storage_uses()
                .into_iter()
                .filter_map(|(storage, _)| crate::storage::storage_use_root(storage))
            {
                observe(before, used)?;
            }
            // A planned release is a real future use of its owned
            // descriptor home. Keep that home until the planner can emit
            // it; otherwise edge cleanup could close a parent while its
            // child still runs. The final verifier reads emitted uses.
            let position = u32::try_from(position)
                .map_err(|_| Error::malformed("reference end position overflows"))?;
            if !reference_backing.is_empty() {
                for &root in reference_backing.get((block.id, position)) {
                    observe(before, root)?;
                }
            }
            for candidate in reference_candidates
                .and_then(|candidates| candidates.get(&(block.id, position)))
                .into_iter()
                .flatten()
            {
                observe(before, candidate.argument.place)?;
            }
        }
        // A borrowed header receives an already captured address. Its
        // backing must survive the incoming edge's cleanup even when
        // the destination never reads its formal.
        for parameter in &block.structural_parameters {
            if parameter.access != StructuralAccess::Owned {
                observe(before, parameter.place)?;
            }
            let place = valid(parameter.place)?;
            before.remove(place);
            transfer.definitions.push(place);
        }
        let block_index = index(block.id.get())?;
        let slot = transfers
            .get_mut(block_index)
            .ok_or(Error::malformed("block is outside the machine"))?;
        if queued[block_index] {
            return Err(Error::malformed("block is not at its identity"));
        }
        for &target in &transfer.successors {
            incoming_offsets[target + 1] += 1;
        }
        *slot = transfer;
        queued[block_index] = true;
        work.push_back(block_index);
    }
    for block_index in 0..block_count {
        incoming_offsets[block_index + 1] += incoming_offsets[block_index];
    }
    let mut incoming_slots = vec![0usize; incoming_offsets[block_count]];
    let mut write_cursors = incoming_offsets[..block_count].to_vec();
    for (block_index, transfer) in transfers.iter().enumerate() {
        for &target in &transfer.successors {
            let write_slot = write_cursors[target];
            incoming_slots[write_slot] = block_index;
            write_cursors[target] = write_slot + 1;
        }
    }
    let mut live = vec![IdSet::new(); block_count];
    let mut before = IdSet::new();
    while let Some(block) = work.pop_front() {
        queued[block] = false;
        let transfer = &transfers[block];
        let changed = if transfer.successors.is_empty() {
            if live[block] != transfer.uses {
                live[block] = transfer.uses.clone();
                true
            } else {
                false
            }
        } else {
            before.clear();
            for &target in &transfer.successors {
                before.union_with(&live[target]);
            }
            for &place in &transfer.definitions {
                before.remove(place);
            }
            before.union_with(&transfer.uses);
            if live[block] != before {
                std::mem::swap(&mut live[block], &mut before);
                true
            } else {
                false
            }
        };
        if changed {
            let preds = &incoming_slots[incoming_offsets[block]..incoming_offsets[block + 1]];
            for &predecessor in preds {
                if !queued[predecessor] {
                    queued[predecessor] = true;
                    work.push_back(predecessor);
                }
            }
        }
    }
    Ok(live)
}

/// Future uses of a non-owning header, independently of loans held in its contents.
/// Each block retains the last actual use, rather than a set at every operation.
pub struct BorrowedAddressLiveness {
    headers: IdSet<PlaceId>,
    blocks: Vec<Option<BorrowedAddressUses>>,
}

pub(super) struct BorrowedAddressUses {
    end: u32,                       // Operation count of the block (the terminator position).
    last_uses: Vec<(PlaceId, u32)>, // Sorted by `PlaceId`; maps each live header to its latest use position in the block.
}

impl BorrowedAddressLiveness {
    pub fn is_address_header(&self, place: PlaceId) -> bool {
        self.headers.contains(place)
    }

    pub fn is_live(
        &self,
        place: PlaceId,
        at: crate::descriptor_lifetimes::DescriptorPosition,
    ) -> Option<bool> {
        let block = self.blocks.get(index(at.0.get()).ok()?)?.as_ref()?;
        if at.1 > block.end {
            return None;
        }
        Some(
            block
                .last_uses
                .binary_search_by_key(&place, |(place, _)| *place)
                .is_ok_and(|position| at.1 <= block.last_uses[position].1),
        )
    }
}

pub fn borrowed_address_liveness(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
) -> Result<BorrowedAddressLiveness, Error> {
    let has_borrowed_block_param = machine.blocks.iter().any(|block| {
        block
            .structural_parameters
            .iter()
            .any(|parameter| parameter.access != StructuralAccess::Owned)
    });
    if !has_borrowed_block_param {
        return Ok(BorrowedAddressLiveness {
            headers: IdSet::new(),
            blocks: (0..machine.blocks.len()).map(|_| None).collect(),
        });
    }
    let type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(types);
    let mut headers = IdSet::new();
    let mut header_places = Vec::new();
    for block in &machine.blocks {
        for parameter in &block.structural_parameters {
            if parameter.access == StructuralAccess::Owned {
                continue;
            }
            let place = machine
                .structural_places
                .get(index(parameter.place.get())?)
                .ok_or(Error::malformed(
                    "borrowed address header is outside the place domain",
                ))?;
            if place.id != parameter.place
                || !matches!(place.kind,
                semantic_vocabulary::StructuralPlaceKind::BlockParameter { block: owner, position }
                if owner == block.id && position == parameter.position)
            {
                return Err(Error::malformed(
                    "borrowed address header has another block owner",
                ));
            }
            type_index
                .find(parameter.structural_type)
                .ok_or(Error::malformed(
                    "borrowed address header lost its declared carrier",
                ))?;
            if crate::descriptor_results::DescriptorSlotKind::BorrowedStorage
                .borrows_inline_storage_indexed(
                    &type_index,
                    parameter.place,
                    parameter.structural_type,
                )
                && headers.insert(parameter.place)
            {
                header_places.push(parameter.place);
            }
        }
    }
    let mut result = BorrowedAddressLiveness {
        headers,
        blocks: (0..machine.blocks.len()).map(|_| None).collect(),
    };
    if header_places.is_empty() {
        return Ok(result);
    }
    let backing = Default::default();
    let live = live_entries(machine, &type_index, None, &backing)?;
    for block in &machine.blocks {
        let end = u32::try_from(block.operations.len())
            .map_err(|_| Error::malformed("reference observation position overflows"))?;
        let mut last_uses = Vec::new();
        let mut retain = |place, at| {
            if result.headers.contains(place) {
                last_uses.push((place, at));
            }
        };
        for target in block.terminator.successor_target_iter() {
            let target_live = live
                .get(index(target.get())?)
                .ok_or(Error::malformed("edge target is outside the machine"))?;
            for &place in &header_places {
                if target_live.contains(place) {
                    retain(place, end);
                }
            }
        }
        for projection in block.terminator.execution_storage_uses() {
            retain(projection.root, end);
        }
        for (position, operation) in block.operations.iter().enumerate() {
            // A block parameter cannot be defined again by an operation.
            if operation
                .result
                .as_structural()
                .is_some_and(|result_place| result.headers.contains(result_place.place))
            {
                return Err(Error::malformed(
                    "borrowed address header is redefined inside its block",
                ));
            }
            let position = u32::try_from(position)
                .map_err(|_| Error::malformed("reference observation position overflows"))?;
            for place in operation
                .kind
                .storage_uses()
                .into_iter()
                .filter_map(|(storage, _)| crate::storage::storage_use_root(storage))
            {
                retain(place, position);
            }
        }
        if last_uses.len() > 1 && !last_uses.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            last_uses
                .sort_unstable_by_key(|(place, position)| (*place, std::cmp::Reverse(*position)));
            last_uses.dedup_by_key(|(place, _)| *place);
        }
        let row = result
            .blocks
            .get_mut(index(block.id.get())?)
            .ok_or(Error::malformed("block is outside the machine"))?;
        if row.is_some() {
            return Err(Error::malformed("borrowed address block is repeated"));
        }
        *row = Some(BorrowedAddressUses { end, last_uses });
    }
    Ok(result)
}
