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

/// Flat CSR table mapping sorted descriptor positions to unique backing root
/// places, reused across machines via `PlainAffineArena`.
#[derive(Default)]
pub(super) struct ReferenceBackingUses {
    entries: Vec<(crate::descriptor_lifetimes::DescriptorPosition, u32, u32)>,
    places: Vec<PlaceId>,
}

const BACKING_RETENTION_LIMIT: usize = 4_096;

impl ReferenceBackingUses {
    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.places.clear();
    }

    pub(super) fn trim_oversized(&mut self) {
        self.clear();
        if self.entries.capacity() > BACKING_RETENTION_LIMIT {
            self.entries = Vec::new();
        }
        if self.places.capacity() > BACKING_RETENTION_LIMIT {
            self.places = Vec::new();
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn get(
        &self,
        position: crate::descriptor_lifetimes::DescriptorPosition,
    ) -> &[PlaceId] {
        self.entries
            .binary_search_by_key(&position, |(entry_position, _, _)| *entry_position)
            .ok()
            .map_or(&[], |entry_index| {
                let (_, start, len) = self.entries[entry_index];
                let start = start as usize;
                &self.places[start..start + len as usize]
            })
    }

    fn append_sorted_dedup_slice(
        &mut self,
        position: crate::descriptor_lifetimes::DescriptorPosition,
        roots: &[PlaceId],
    ) {
        if roots.is_empty() {
            return;
        }
        let start = u32::try_from(self.places.len()).expect("backing places slab fits in u32");
        let len = u32::try_from(roots.len()).expect("backing place count fits in u32");
        self.places.extend_from_slice(roots);
        self.entries.push((position, start, len));
    }

    fn finalize(&mut self, scratch: &mut Vec<PlaceId>) {
        if self.entries.len() <= 1 || self.entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            return;
        }
        if !self.entries.is_sorted_by_key(|(position, _, _)| *position) {
            self.entries
                .sort_unstable_by_key(|(position, _, _)| *position);
        }
        let mut merged_entries: Vec<(crate::descriptor_lifetimes::DescriptorPosition, u32, u32)> =
            Vec::with_capacity(self.entries.len());
        let mut merged_places: Vec<PlaceId> = Vec::with_capacity(self.places.len());
        let mut index = 0usize;
        while index < self.entries.len() {
            let position = self.entries[index].0;
            let mut end_group = index + 1;
            while end_group < self.entries.len() && self.entries[end_group].0 == position {
                end_group += 1;
            }
            scratch.clear();
            for &(_, start, len) in &self.entries[index..end_group] {
                let start = start as usize;
                scratch.extend_from_slice(&self.places[start..start + len as usize]);
            }
            if scratch.len() > 1 && !scratch.windows(2).all(|pair| pair[0] < pair[1]) {
                scratch.sort_unstable();
                scratch.dedup();
            }
            let start = u32::try_from(merged_places.len()).expect("backing slab fits in u32");
            let len = u32::try_from(scratch.len()).expect("backing count fits in u32");
            merged_places.extend_from_slice(scratch);
            merged_entries.push((position, start, len));
            index = end_group;
        }
        self.entries = merged_entries;
        self.places = merged_places;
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
        let mut uses = Self::default();
        let mut sorted = rows.into_iter().collect::<Vec<_>>();
        sorted.sort_unstable_by_key(|(position, _)| *position);
        for (position, mut places) in sorted {
            places.sort_unstable();
            places.dedup();
            uses.append_sorted_dedup_slice(position, &places);
        }
        let mut scratch = Vec::new();
        uses.finalize(&mut scratch);
        uses
    }
}

/// Reusable scratch buffers for `populate_reference_backing_uses`.
#[derive(Default)]
pub(super) struct BackingScratch {
    local_formations: Vec<(semantic_vocabulary::OperationId, PlaceId)>,
    position_roots: Vec<PlaceId>,
    subject_buf: Vec<crate::descriptor_lifetimes::DescriptorPathSegment>,
    candidate_locations: Vec<crate::descriptor_lifetimes::DescriptorLocation>,
    deferred_fallbacks: Vec<(
        crate::descriptor_lifetimes::DescriptorPosition,
        PlaceId,
        Vec<crate::descriptor_lifetimes::DescriptorPathSegment>,
    )>,
    fallback_steps: Vec<(
        crate::descriptor_lifetimes::DescriptorPosition,
        Vec<crate::descriptor_lifetimes::DescriptorLocation>,
    )>,
}

impl BackingScratch {
    pub(super) fn clear(&mut self) {
        self.local_formations.clear();
        self.position_roots.clear();
        self.subject_buf.clear();
        self.candidate_locations.clear();
        self.deferred_fallbacks.clear();
        self.fallback_steps.clear();
    }

    pub(super) fn trim_oversized(&mut self) {
        self.clear();
        if self.local_formations.capacity() > BACKING_RETENTION_LIMIT {
            self.local_formations = Vec::new();
        }
        if self.position_roots.capacity() > BACKING_RETENTION_LIMIT {
            self.position_roots = Vec::new();
        }
        if self.subject_buf.capacity() > BACKING_RETENTION_LIMIT {
            self.subject_buf = Vec::new();
        }
        if self.candidate_locations.capacity() > BACKING_RETENTION_LIMIT {
            self.candidate_locations = Vec::new();
        }
        if self.deferred_fallbacks.capacity() > BACKING_RETENTION_LIMIT {
            self.deferred_fallbacks = Vec::new();
        }
        if self.fallback_steps.capacity() > BACKING_RETENTION_LIMIT {
            self.fallback_steps = Vec::new();
        }
    }
}

/// A carrier's use also keeps its original storage alive. Descriptor homes
/// and their backing are different owners: disposing the latter just because
/// its authored name is dead invalidates a still-live reference.
pub(super) fn populate_reference_backing_uses(
    machine: &TerminalMachine,
    body: BodyView<'_>,
    graph: &crate::descriptor_results::DescriptorMachine,
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    references: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    candidates: Option<&crate::reference_ends::Candidates>,
    scratch: &mut BackingScratch,
    output: &mut ReferenceBackingUses,
) -> Result<(), Error> {
    use crate::descriptor_lifetimes::{DescriptorLocation, DescriptorPathSegment};
    use crate::descriptor_results::{DescriptorSlotKind, FlowFeasibility};
    output.clear();
    scratch.clear();
    // A placed view has a distinct access origin even when interpreting local
    // RAM. A use of that descriptor also observes its original lender.
    let BackingScratch {
        local_formations,
        position_roots,
        subject_buf,
        candidate_locations,
        deferred_fallbacks,
        fallback_steps,
    } = scratch;
    for block_slot in 0..body.block_count() {
        let block_id = body.block_id_at(block_slot);
        for ordinal in 0..body.block_op_count(block_slot) {
            if let Some((_, row)) = body.slab_op_row(block_slot, ordinal) {
                let Some(tag) = row.op_tag() else {
                    return Err(Error::malformed("corrupt wave slab operation tag"));
                };
                if tag != terminal_psi::machines::body_slab::OpTag::EstablishAccessReference {
                    continue;
                }
            }
            let operation = body.op_ref_at(block_slot, ordinal)?;
            if let terminal_psi::OperationKind::EstablishAccessReference {
                source,
                resident: None,
            } = &operation.kind
            {
                let position = (
                    block_id,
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
    let mut templates_by_root: Vec<
        Option<Option<&crate::descriptor_lifetimes::locations::SlotInventoryTemplate>>,
    > = Vec::new();
    let mut slot_buf = DescriptorLocation {
        root: PlaceId::new(1).ok_or(Error::malformed("zero place identity"))?,
        path: Vec::new(),
    };
    enum PendingInput<'a> {
        Observed(&'a DescriptorLocation),
        Candidate(usize),
    }
    let mut pending_inputs: Vec<(
        PendingInput<'_>,
        &crate::descriptor_lifetimes::locations::SlotInventoryTemplate,
    )> = Vec::new();
    // Prepare snapshots once per machine lazily on the first non-empty slot.
    let mut backing_session = None;
    let mut backing_prepared = false;
    let mut backing_cursor = 0usize;
    let mut last_single_identity = None;
    let mut last_single_root = PlaceId::new(1).ok_or(Error::malformed("zero place identity"))?;
    let mut last_single_path: Vec<DescriptorPathSegment> = Vec::new();
    let mut last_single_roots: Vec<PlaceId> = Vec::new();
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
                && let Some(backing_state) = session.state_at_cursor(*at, &mut backing_cursor)
            {
                let state_identity = backing_state.state_identity();
                let single_hit = if let [(pending, _)] = pending_inputs.as_slice() {
                    let input = match *pending {
                        PendingInput::Observed(input) => input,
                        PendingInput::Candidate(candidate_index) => {
                            &candidate_locations[candidate_index]
                        }
                    };
                    last_single_identity == Some(state_identity)
                        && last_single_root == input.root
                        && last_single_path.as_slice() == input.path.as_slice()
                } else {
                    false
                };
                if single_hit {
                    position_roots.extend_from_slice(&last_single_roots);
                } else {
                    let roots_before = position_roots.len();
                    let deferred_before = deferred_fallbacks.len();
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
                            if impossible_prefix.is_some_and(|prefix| slot_path.starts_with(prefix))
                            {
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
                                    subject_buf,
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
                                local_formations,
                                &mut slot_buf,
                                position_roots,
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
                                Err(()) => Err(Error::malformed(
                                    "reference backing is outside its machine",
                                )),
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
                    if let [(pending, _)] = pending_inputs.as_slice()
                        && deferred_fallbacks.len() == deferred_before
                    {
                        let input = match *pending {
                            PendingInput::Observed(input) => input,
                            PendingInput::Candidate(candidate_index) => {
                                &candidate_locations[candidate_index]
                            }
                        };
                        last_single_identity = Some(state_identity);
                        last_single_root = input.root;
                        last_single_path.clear();
                        last_single_path.extend_from_slice(&input.path);
                        last_single_roots.clear();
                        last_single_roots.extend_from_slice(&position_roots[roots_before..]);
                        if last_single_roots.len() > 1
                            && !last_single_roots.windows(2).all(|pair| pair[0] < pair[1])
                        {
                            last_single_roots.sort_unstable();
                            last_single_roots.dedup();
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
            output.append_sorted_dedup_slice(*at, position_roots);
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
            output.append_sorted_dedup_slice(at, position_roots);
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
            output.append_sorted_dedup_slice(at, position_roots);
        }
    }
    output.finalize(position_roots);
    Ok(())
}

/// Flat bitset + CSR backward liveness table reused across machines via
/// `PlainAffineArena`. Replaces per-block `BlockTransfer` and `Vec<IdSet<PlaceId>>`.
#[derive(Default)]
pub(super) struct LiveBits {
    block_count: usize,
    words_per_block: usize,
    live_words: Vec<u64>,
    uses_words: Vec<u64>,
    defs_words: Vec<u64>,
    succ_offsets: Vec<u32>,
    succ_targets: Vec<u32>,
    pred_offsets: Vec<u32>,
    pred_sources: Vec<u32>,
    pred_write_cursors: Vec<u32>,
    queued: Vec<u8>,
    work_queue: std::collections::VecDeque<u32>,
    header_backing: Vec<Option<(BlockId, Option<Vec<PlaceId>>)>>,
}

const LIVE_WORDS_RETENTION_LIMIT: usize = 16_384;
const LIVE_BLOCKS_RETENTION_LIMIT: usize = 4_096;

impl LiveBits {
    pub(super) fn clear(&mut self) {
        self.block_count = 0;
        self.words_per_block = 0;
        self.live_words.clear();
        self.uses_words.clear();
        self.defs_words.clear();
        self.succ_offsets.clear();
        self.succ_targets.clear();
        self.pred_offsets.clear();
        self.pred_sources.clear();
        self.pred_write_cursors.clear();
        self.queued.clear();
        self.work_queue.clear();
        self.header_backing.clear();
    }

    pub(super) fn trim_oversized(&mut self) {
        self.clear();
        if self.live_words.capacity() > LIVE_WORDS_RETENTION_LIMIT {
            self.live_words = Vec::new();
        }
        if self.uses_words.capacity() > LIVE_WORDS_RETENTION_LIMIT {
            self.uses_words = Vec::new();
        }
        if self.defs_words.capacity() > LIVE_WORDS_RETENTION_LIMIT {
            self.defs_words = Vec::new();
        }
        if self.succ_offsets.capacity() > LIVE_BLOCKS_RETENTION_LIMIT {
            self.succ_offsets = Vec::new();
        }
        if self.succ_targets.capacity() > LIVE_WORDS_RETENTION_LIMIT {
            self.succ_targets = Vec::new();
        }
        if self.pred_offsets.capacity() > LIVE_BLOCKS_RETENTION_LIMIT {
            self.pred_offsets = Vec::new();
        }
        if self.pred_sources.capacity() > LIVE_WORDS_RETENTION_LIMIT {
            self.pred_sources = Vec::new();
        }
        if self.pred_write_cursors.capacity() > LIVE_BLOCKS_RETENTION_LIMIT {
            self.pred_write_cursors = Vec::new();
        }
        if self.queued.capacity() > LIVE_BLOCKS_RETENTION_LIMIT {
            self.queued = Vec::new();
        }
        if self.work_queue.capacity() > LIVE_BLOCKS_RETENTION_LIMIT {
            self.work_queue = std::collections::VecDeque::new();
        }
        if self.header_backing.capacity() > LIVE_BLOCKS_RETENTION_LIMIT {
            self.header_backing = Vec::new();
        }
    }

    #[inline]
    pub(super) fn contains(&self, block_slot: usize, place: PlaceId) -> bool {
        if block_slot >= self.block_count || self.words_per_block == 0 {
            return false;
        }
        let Some(raw) = usize::try_from(place.get() - 1).ok() else {
            return false;
        };
        let word = raw / 64;
        if word >= self.words_per_block {
            return false;
        }
        (self.live_words[block_slot * self.words_per_block + word] & (1u64 << (raw % 64))) != 0
    }

    #[inline]
    pub(super) fn block_count(&self) -> usize {
        self.block_count
    }

    #[cfg(test)]
    pub(super) fn empty_for_blocks(block_count: usize) -> Self {
        Self {
            block_count,
            ..Self::default()
        }
    }
}

enum LiveStoragePredecessors<'a> {
    Blocks(crate::storage::arrival_storage::StoragePredecessors<'a>),
    Body(super::body_view::BodyStoragePredecessors<'a>),
}

pub(super) fn populate_live_entries(
    machine: &TerminalMachine,
    body: BodyView<'_>,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    reference_candidates: Option<&crate::reference_ends::Candidates>,
    reference_backing: &ReferenceBackingUses,
    live: &mut LiveBits,
    summary: Option<&crate::module_analyses::MachineSummary>,
) -> Result<(), Error> {
    let place_count = machine.structural_places.len();
    let block_count = body.block_count();
    let summary = summary.filter(|_| place_count <= 64 && block_count <= 64);
    let tiled = summary.is_some();
    let words_per_block = place_count.div_ceil(64);
    let total_words = block_count.saturating_mul(words_per_block);

    live.block_count = block_count;
    live.words_per_block = words_per_block;
    live.live_words.clear();
    live.live_words.resize(total_words, 0);
    if reference_candidates.is_none()
        && reference_backing.is_empty()
        && let Some(row) = summary.filter(|row| row.initial_live_valid())
    {
        for (slot, word) in live.live_words.iter_mut().enumerate() {
            *word = row.initial_live(slot, place_count);
        }
        return Ok(());
    }
    live.uses_words.clear();
    live.uses_words.resize(total_words, 0);
    live.defs_words.clear();
    live.defs_words.resize(total_words, 0);
    live.succ_offsets.clear();
    if !tiled {
        live.succ_offsets.resize(block_count + 1, 0);
    }
    live.succ_targets.clear();
    live.pred_offsets.clear();
    if !tiled {
        live.pred_offsets.resize(block_count + 1, 0);
    }
    live.queued.clear();
    live.queued.resize(block_count, 0);
    live.work_queue.clear();
    live.header_backing.clear();
    live.header_backing.resize_with(place_count, || None);

    let valid_slot = |place: PlaceId| -> Result<usize, Error> {
        let slot = index(place.get())?;
        if slot < place_count {
            Ok(slot)
        } else {
            Err(Error::malformed("live place is outside the machine"))
        }
    };
    for block_slot in 0..block_count {
        let block_id = body.block_id_at(block_slot);
        for parameter in body.block_structural_parameters(block_slot) {
            if parameter.access == StructuralAccess::Owned
                || types.is_descriptor(parameter.structural_type)
            {
                continue;
            }
            if let Ok(slot) = index(parameter.place.get())
                && slot < place_count
            {
                live.header_backing[slot] = Some((block_id, None));
            }
        }
    }
    let header_backing = &mut live.header_backing;
    let uses_words = &mut live.uses_words;
    let defs_words = &mut live.defs_words;
    // A borrowed header observes its captured backing in any block that
    // uses it. Add those dependencies at each use, so preceding definitions
    // still stop the backward walk at their establishment points.
    let mut predecessors: Option<LiveStoragePredecessors<'_>> = None;
    let mut observe = |uses_slice: &mut [u64], place: PlaceId| -> Result<(), Error> {
        let slot = valid_slot(place)?;
        uses_slice[slot / 64] |= 1u64 << (slot % 64);
        if let Some((block, backing)) = header_backing[slot].as_mut() {
            let roots = if let Some(cached) = backing.as_ref() {
                cached
            } else {
                if predecessors.is_none() {
                    predecessors = Some(match body {
                        BodyView::Blocks(_) => LiveStoragePredecessors::Blocks(
                            crate::storage::arrival_storage::StoragePredecessors::new(machine),
                        ),
                        BodyView::Slab { .. } => LiveStoragePredecessors::Body(
                            super::body_view::BodyStoragePredecessors::new(machine, body)?,
                        ),
                    });
                }
                let computed = match predecessors.as_ref().expect("initialized above") {
                    LiveStoragePredecessors::Blocks(incoming) => {
                        let names = incoming.storage_names(*block, place);
                        let mut roots: Vec<_> = names.captured_roots().collect();
                        if roots.len() > 1 && !roots.windows(2).all(|pair| pair[0] < pair[1]) {
                            roots.sort_unstable();
                            roots.dedup();
                        }
                        roots
                    }
                    LiveStoragePredecessors::Body(incoming) => {
                        incoming.captured_roots(*block, place)?
                    }
                };
                backing.insert(computed)
            };
            for &root in roots.iter() {
                let root_slot = valid_slot(root)?;
                uses_slice[root_slot / 64] |= 1u64 << (root_slot % 64);
            }
        }
        Ok(())
    };

    // First pass: validate block indices, count successor degrees & predecessor degrees,
    // and populate per-block `uses_words` / `defs_words`.
    for block_slot in (0..block_count).rev() {
        let block_id = body.block_id_at(block_slot);
        let block_index = index(block_id.get())?;
        if block_index >= block_count {
            return Err(Error::malformed("block is outside the machine"));
        }
        if live.queued[block_index] != 0 {
            return Err(Error::malformed("block is not at its identity"));
        }
        live.queued[block_index] = 1;
        if !tiled {
            live.work_queue.push_back(block_index as u32);
        }

        let mut succ_degree = 0u32;
        let mut target_outcome = Ok(());
        body.visit_successor_targets_at(block_slot, |target| {
            if target_outcome.is_err() {
                return;
            }
            let target_slot = match index(target.get()) {
                Ok(slot) if slot < block_count => slot,
                Ok(_) => {
                    target_outcome = Err(Error::malformed("edge target is outside the machine"));
                    return;
                }
                Err(error) => {
                    target_outcome = Err(error);
                    return;
                }
            };
            if tiled {
                // Until the fixed point is complete the output buffer holds
                // predecessor masks. Duplicate edges coalesce by construction.
                if place_count != 0 {
                    live.live_words[target_slot] |= 1 << block_index;
                }
            } else {
                succ_degree += 1;
                live.pred_offsets[target_slot + 1] += 1;
            }
        })?;
        target_outcome?;
        if !tiled {
            live.succ_offsets[block_index + 1] = succ_degree;
        }

        let word_start = block_index * words_per_block;
        let word_end = word_start + words_per_block;
        let block_uses = &mut uses_words[word_start..word_end];
        let block_defs = &mut defs_words[word_start..word_end];
        let mut outcome = Ok(());
        body.visit_terminator_storage_roots_at(block_slot, |root| {
            if outcome.is_ok() {
                outcome = observe(block_uses, root);
            }
        })?;
        outcome?;
        let op_count = body.block_op_count(block_slot);
        let end = u32::try_from(op_count)
            .map_err(|_| Error::malformed("reference observation position overflows"))?;
        if !reference_backing.is_empty() {
            for &root in reference_backing.get((block_id, end)) {
                observe(block_uses, root)?;
            }
        }
        // A scalar step can still carry an indexed backing demand or a
        // reference-end candidate. Only skip the payload when both are absent.
        let skip = summary.is_some_and(|row| {
            row.block_masks_valid() && row.scalar_blocks & (1 << block_slot) != 0
        }) && reference_backing.is_empty()
            && reference_candidates.is_none();
        let visited_ops = if skip { 0 } else { op_count };
        for position in (0..visited_ops).rev() {
            if let Some(result) = body.op_structural_result_at(block_slot, position) {
                let slot = valid_slot(result.place)?;
                let mask = 1u64 << (slot % 64);
                block_uses[slot / 64] &= !mask;
                block_defs[slot / 64] |= mask;
            }
            let mut outcome = Ok(());
            body.visit_op_storage_roots_at(block_slot, position, |used| {
                if outcome.is_ok() {
                    outcome = observe(block_uses, used);
                }
            })?;
            outcome?;
            let position = u32::try_from(position)
                .map_err(|_| Error::malformed("reference end position overflows"))?;
            if !reference_backing.is_empty() {
                for &root in reference_backing.get((block_id, position)) {
                    observe(block_uses, root)?;
                }
            }
            for candidate in reference_candidates
                .and_then(|candidates| candidates.get(&(block_id, position)))
                .into_iter()
                .flatten()
            {
                observe(block_uses, candidate.argument.place)?;
            }
        }
        for parameter in body.block_structural_parameters(block_slot) {
            if parameter.access != StructuralAccess::Owned {
                observe(block_uses, parameter.place)?;
            }
            let slot = valid_slot(parameter.place)?;
            let mask = 1u64 << (slot % 64);
            block_uses[slot / 64] &= !mask;
            block_defs[slot / 64] |= mask;
        }
    }

    if tiled {
        if place_count != 0 {
            solve_tile(live, place_count, block_count);
        }
        return Ok(());
    }
    // Build flat CSR successor and predecessor adjacency lists.
    for block_index in 0..block_count {
        live.succ_offsets[block_index + 1] += live.succ_offsets[block_index];
        live.pred_offsets[block_index + 1] += live.pred_offsets[block_index];
    }
    let total_edges = live.succ_offsets[block_count] as usize;
    live.succ_targets.resize(total_edges, 0);
    live.pred_sources.clear();
    live.pred_sources.resize(total_edges, 0);
    live.pred_write_cursors.clear();
    live.pred_write_cursors
        .extend_from_slice(&live.pred_offsets[..block_count]);
    for block_slot in 0..block_count {
        let block_index = index(body.block_id_at(block_slot).get())?;
        let succ_start = live.succ_offsets[block_index] as usize;
        let mut offset = 0usize;
        let mut outcome = Ok(());
        body.visit_successor_targets_at(block_slot, |target| {
            if outcome.is_err() {
                return;
            }
            match index(target.get()) {
                Ok(target_slot) => {
                    live.succ_targets[succ_start + offset] = target_slot as u32;
                    let pred_cursor = live.pred_write_cursors[target_slot] as usize;
                    live.pred_sources[pred_cursor] = block_index as u32;
                    live.pred_write_cursors[target_slot] = (pred_cursor + 1) as u32;
                    offset += 1;
                }
                Err(error) => outcome = Err(error),
            }
        })?;
        outcome?;
    }

    if words_per_block == 0 {
        return Ok(());
    }

    while let Some(block_u32) = live.work_queue.pop_front() {
        let block = block_u32 as usize;
        live.queued[block] = 0;
        let succ_start = live.succ_offsets[block] as usize;
        let succ_end = live.succ_offsets[block + 1] as usize;
        let block_word_base = block * words_per_block;
        let mut changed = false;
        if succ_start == succ_end {
            for word_offset in 0..words_per_block {
                let next_word = live.uses_words[block_word_base + word_offset];
                if live.live_words[block_word_base + word_offset] != next_word {
                    live.live_words[block_word_base + word_offset] = next_word;
                    changed = true;
                }
            }
        } else {
            for word_offset in 0..words_per_block {
                let mut acc = 0u64;
                for &succ in &live.succ_targets[succ_start..succ_end] {
                    acc |= live.live_words[succ as usize * words_per_block + word_offset];
                }
                let next_word = (acc & !live.defs_words[block_word_base + word_offset])
                    | live.uses_words[block_word_base + word_offset];
                if live.live_words[block_word_base + word_offset] != next_word {
                    live.live_words[block_word_base + word_offset] = next_word;
                    changed = true;
                }
            }
        }
        if changed {
            let pred_start = live.pred_offsets[block] as usize;
            let pred_end = live.pred_offsets[block + 1] as usize;
            for &predecessor in &live.pred_sources[pred_start..pred_end] {
                let predecessor_slot = predecessor as usize;
                if live.queued[predecessor_slot] == 0 {
                    live.queued[predecessor_slot] = 1;
                    live.work_queue.push_back(predecessor);
                }
            }
        }
    }
    Ok(())
}

/// Propagate only newly live bits to predecessors. A bit enters each
/// (block, place) pair at most once, including on loops and self edges.
fn solve_tile(live: &mut LiveBits, place_count: usize, block_count: usize) {
    let mut scratch = crate::module_analyses::MachineTileScratch {
        place_count: place_count as u8,
        block_count: block_count as u8,
        block_worklist: u64::MAX.checked_shr((64 - block_count) as u32).unwrap_or(0),
        ..Default::default()
    };
    while scratch.block_worklist != 0 {
        let slot = 63 - scratch.block_worklist.leading_zeros() as usize;
        scratch.block_worklist &= !(1 << slot);
        scratch.place_written = live.defs_words[slot];
        let next = live.uses_words[slot] | (scratch.place_live_out[slot] & !scratch.place_written);
        let added = next & !scratch.place_live_in[slot];
        if added == 0 {
            continue;
        }
        scratch.place_live_in[slot] = next;
        let mut predecessors = live.live_words[slot];
        while predecessors != 0 {
            let predecessor = predecessors.trailing_zeros() as usize;
            predecessors &= predecessors - 1;
            if added & !scratch.place_live_out[predecessor] != 0 {
                scratch.place_live_out[predecessor] |= added;
                scratch.block_worklist |= 1 << predecessor;
            }
        }
    }
    live.live_words
        .copy_from_slice(&scratch.place_live_in[..block_count]);
}

#[cfg(test)]
pub(super) fn live_entries(
    machine: &TerminalMachine,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    reference_candidates: Option<&crate::reference_ends::Candidates>,
    reference_backing: &ReferenceBackingUses,
) -> Result<LiveBits, Error> {
    let mut live = LiveBits::default();
    populate_live_entries(
        machine,
        BodyView::Blocks(&machine.blocks),
        types,
        reference_candidates,
        reference_backing,
        &mut live,
        None,
    )?;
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
    borrowed_address_liveness_body(machine, BodyView::Blocks(&machine.blocks), types)
}

/// Slab-backed twin of [`borrowed_address_liveness`] reading directly from `(slab, span)`.
pub fn borrowed_address_liveness_slab(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    slab: &WaveBodySlab,
    span: MachineBodySpan,
) -> Result<BorrowedAddressLiveness, Error> {
    borrowed_address_liveness_body(machine, BodyView::Slab { slab, span }, types)
}

fn borrowed_address_liveness_body(
    machine: &TerminalMachine,
    body: BodyView<'_>,
    types: &[StructuralTypeDeclaration],
) -> Result<BorrowedAddressLiveness, Error> {
    let block_count = body.block_count();
    let has_borrowed_block_parameter = (0..block_count).any(|block_slot| {
        body.block_structural_parameters(block_slot)
            .iter()
            .any(|parameter| parameter.access != StructuralAccess::Owned)
    });
    if !has_borrowed_block_parameter {
        return Ok(BorrowedAddressLiveness {
            headers: IdSet::new(),
            blocks: (0..block_count).map(|_| None).collect(),
        });
    }
    let type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(types);
    let mut headers = IdSet::new();
    let mut header_places = Vec::new();
    for block_slot in 0..block_count {
        let block_id = body.block_id_at(block_slot);
        for parameter in body.block_structural_parameters(block_slot) {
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
                if owner == block_id && position == parameter.position)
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
        blocks: (0..block_count).map(|_| None).collect(),
    };
    if header_places.is_empty() {
        return Ok(result);
    }
    let mut arena_lease = crate::machine_arena::MachineSemanticArena::acquire(&PLAIN_AFFINE_POOL);
    let PlainAffineArena { live, backing, .. } = &mut *arena_lease;
    backing.clear();
    populate_live_entries(machine, body, &type_index, None, backing, live, None)?;
    for block_slot in 0..block_count {
        let block_id = body.block_id_at(block_slot);
        let op_count = body.block_op_count(block_slot);
        let end = u32::try_from(op_count)
            .map_err(|_| Error::malformed("reference observation position overflows"))?;
        let mut last_uses = Vec::new();
        let mut retain = |place, at| {
            if result.headers.contains(place) {
                last_uses.push((place, at));
            }
        };
        let mut target_outcome = Ok(());
        body.visit_successor_targets_at(block_slot, |target| {
            if target_outcome.is_err() {
                return;
            }
            match index(target.get()) {
                Ok(target_slot) if target_slot < live.block_count() => {
                    for &place in &header_places {
                        if live.contains(target_slot, place) {
                            retain(place, end);
                        }
                    }
                }
                Ok(_) => {
                    target_outcome = Err(Error::malformed("edge target is outside the machine"));
                }
                Err(error) => target_outcome = Err(error),
            }
        })?;
        target_outcome?;
        body.visit_terminator_storage_roots_at(block_slot, |root| {
            retain(root, end);
        })?;
        for position in 0..op_count {
            // A block parameter cannot be defined again by an operation.
            if body
                .op_structural_result_at(block_slot, position)
                .is_some_and(|result_place| result.headers.contains(result_place.place))
            {
                return Err(Error::malformed(
                    "borrowed address header is redefined inside its block",
                ));
            }
            let position_u32 = u32::try_from(position)
                .map_err(|_| Error::malformed("reference observation position overflows"))?;
            body.visit_op_storage_roots_at(block_slot, position, |place| {
                retain(place, position_u32);
            })?;
        }
        if last_uses.len() > 1 && !last_uses.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            last_uses
                .sort_unstable_by_key(|(place, position)| (*place, std::cmp::Reverse(*position)));
            last_uses.dedup_by_key(|(place, _)| *place);
        }
        let row = result
            .blocks
            .get_mut(index(block_id.get())?)
            .ok_or(Error::malformed("block is outside the machine"))?;
        if row.is_some() {
            return Err(Error::malformed("borrowed address block is repeated"));
        }
        *row = Some(BorrowedAddressUses { end, last_uses });
    }
    Ok(result)
}

#[test]
fn tile_propagates_high_place_through_cycle_and_stops_at_definition() {
    let mut live = LiveBits::default();
    live.live_words.resize(64, 0);
    live.uses_words.resize(64, 0);
    live.defs_words.resize(64, 0);
    for (successor, predecessors) in live.live_words.iter_mut().enumerate().skip(1) {
        *predecessors = 1 << (successor - 1);
    }
    live.live_words[0] = 1 << 63;
    live.uses_words[3] = 1 << 63;
    live.defs_words[5] = 1 << 63;
    solve_tile(&mut live, 64, 64);
    for (slot, word) in live.live_words.iter().enumerate() {
        assert_eq!(*word, if (4..=5).contains(&slot) { 0 } else { 1 << 63 });
    }
}
