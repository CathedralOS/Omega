// Resolves `DescriptorContentsQuery` reads and writes across references, element views,
// fixed arrays, and captured return rosters, installing merged updates into dataflow state.

use super::engine::{DescriptorReadDepth, Origin, OriginSet, State, StorageResolution, Value};
use super::*;

impl DescriptorDataflow<'_> {
    pub(crate) fn location_capture(
        &self,
        machine: &DescriptorMachine,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<(MachineId, DescriptorPosition)> {
        let completed = depth.captured.get();
        if let Some(capture) = machine.location_capture(self.types, location, completed) {
            return Some(capture);
        }
        let index = location
            .path
            .iter()
            .position(|segment| matches!(segment, DescriptorPathSegment::FixedIndex(_)))?;
        let position = self.returned_roster_position(
            machine,
            location.root,
            &location.path[..index],
            completed,
        )?;
        Some((machine.id, (position.0, position.1.checked_add(1)?)))
    }

    pub(crate) fn has_roster_source(
        &self,
        machine: &DescriptorMachine,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> bool {
        let completed = depth.captured.get();
        (location.path.is_empty()
            && machine
                .sequence_construction_indexed(&self.type_index, location.root, completed)
                .is_some())
            || self
                .returned_roster_position(machine, location.root, &location.path, completed)
                .is_some()
    }

    fn returned_roster_position(
        &self,
        machine: &DescriptorMachine,
        root: PlaceId,
        path: &[DescriptorPathSegment],
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<DescriptorPosition> {
        let (position, slot, suffix) = self.returned_roster_slot(machine, root, path, completed)?;
        slot.has_roster_origins_at(suffix).then_some(position)
    }

    pub(crate) fn returned_roster_origins<'dataflow>(
        &'dataflow self,
        machine: &DescriptorMachine,
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<(DescriptorPosition, SelectedOrigins<'dataflow>)> {
        let (position, slot, suffix) =
            self.returned_roster_slot(machine, location.root, &location.path, completed)?;
        Some((position, slot.origins_at(suffix)?))
    }

    fn returned_roster_slot<'path>(
        &self,
        machine: &DescriptorMachine,
        root: PlaceId,
        path: &'path [DescriptorPathSegment],
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<(
        DescriptorPosition,
        &DescriptorResultSlot,
        &'path [DescriptorPathSegment],
    )> {
        if !std::ptr::eq(self.machine(machine.id)?, machine)
            || completed.is_some_and(|(owner, _)| owner != machine.id)
        {
            return None;
        }
        let position = machine.producer(root)?;
        let call = machine.direct_call(position)?;
        let result = call.result.as_ref()?;
        if result.root != root {
            return None;
        }
        let suffix = path.strip_prefix(result.path.as_slice())?;
        // A public contract remains its own result account. A body that
        // merely implements it cannot supply narrower caller origins.
        let DescriptorInvocationTarget::Machine(callee) = call.target else {
            return None;
        };
        let summary = self.summaries.get(&callee).and_then(Option::as_ref)?;
        let slot = DescriptorResultSlot::matching(summary.result.slots()?, suffix)?;
        Some((position, slot, suffix))
    }

    pub(crate) fn resolved_location(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<(
        Vec<terminal_psi::StructuralPathSegment>,
        Option<StructuralTypeId>,
    )> {
        self.type_index.resolved_path(
            *machine.place_types.get(&location.root)?,
            &location.path,
            |prefix, view_type, ordinal| {
                let StructuralTypeShape::ElementView { element, .. } =
                    self.type_index.find(view_type)?.shape
                else {
                    return None;
                };
                let index = usize::try_from(ordinal).ok()?;
                let completed = depth.captured.get();
                let captured = self.target_state(machine, state, completed, depth)?;
                let origins: std::borrow::Cow<'_, OriginSet> =
                    match captured.slots.get_by_parts(location.root, prefix) {
                        Some(Some(origins)) => std::borrow::Cow::Borrowed(origins),
                        Some(None) => return None,
                        None => {
                            let selected = DescriptorLocation {
                                root: location.root,
                                path: prefix.to_vec(),
                            };
                            std::borrow::Cow::Owned(
                                self.read_with_depth(machine, captured, &selected, depth)?,
                            )
                        }
                    };
                if origins.is_empty() {
                    return None;
                }
                for origin in origins.iter() {
                    let backing = match origin {
                        Origin::CapturedStorage(account) => account.local_coordinate()?,
                        Origin::Storage(backing) => backing,
                        _ => return None,
                    };
                    if backing.path.is_empty()
                        && let Some((_, actual, step)) = machine.sequence_construction_indexed(
                            &self.type_index,
                            backing.root,
                            completed,
                        )
                    {
                        let (_, destination) = step.derivations.get(index)?;
                        if actual != element
                            || destination.root != backing.root
                            || destination.path != [DescriptorPathSegment::FixedIndex(ordinal)]
                        {
                            return None;
                        }
                    } else {
                        let (_, slot, suffix) = self.returned_roster_slot(
                            machine,
                            backing.root,
                            &backing.path,
                            completed,
                        )?;
                        if !slot.has_roster_element_at(suffix, element, index) {
                            return None;
                        }
                    }
                }
                Some(element)
            },
        )
    }

    pub(crate) fn unknown_contents_type(
        &self,
        machine: &DescriptorMachine,
        location: &DescriptorLocation,
    ) -> Option<StructuralTypeId> {
        let (last, path) = location.path.split_last()?;
        if *last != DescriptorPathSegment::UnknownContents {
            return None;
        }
        let root = *machine.place_types.get(&location.root)?;
        let carrier = self.type_index.descriptor_location_type(root, path)?;
        self.type_index
            .find(carrier)?
            .shape
            .carries_hidden_contents()
            .then_some(carrier)
    }

    pub(crate) fn unknown_contents_query_type(
        &self,
        machine: &DescriptorMachine,
        query: &DescriptorContentsQuery,
    ) -> Option<StructuralTypeId> {
        if query.steps.last()
            != Some(&DescriptorContentsStep::Address(
                DescriptorPathSegment::UnknownContents,
            ))
        {
            return None;
        }
        let root = *machine.place_types.get(&query.root)?;
        let carrier = query.selected_type_indexed(&self.type_index, root)??;
        self.type_index
            .find(carrier)?
            .shape
            .carries_hidden_contents()
            .then_some(carrier)
    }

    /// An indexed copy keeps its source array live even when the caller cannot
    /// name the individual element as a fixed slot. Its contents identify
    /// the copied value without granting access to any borrow inside it.
    pub(crate) fn returned_packet_input(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        call: &DescriptorInvocation,
        origin: &DescriptorStoredOrigin,
        expected: StructuralTypeId,
    ) -> Option<DescriptorLocation> {
        let query = match origin {
            DescriptorStoredOrigin::IncomingSlot { position, path } => {
                DescriptorContentsQuery::from_location(&self.actual_slot(call, *position, path)?)
            }
            DescriptorStoredOrigin::IncomingContents {
                position,
                steps,
                projection,
            } if *projection == Projection::new(&[]) => {
                let input = call.argument_contents.get(*position)?.as_ref()?.clone();
                self.extend_actual_contents(machine, call.actual_inputs(), input, steps)?
            }
            _ => return None,
        };
        if let Some(location) = query.exact_location() {
            let packet = self.canonical_contents_packet(machine, state, &location)?;
            return (self.unknown_contents_type(machine, &packet)? == expected).then_some(packet);
        }
        let root = *machine.place_types.get(&query.root)?;
        if query.steps.last()
            != Some(&DescriptorContentsStep::Address(
                DescriptorPathSegment::UnknownContents,
            ))
            || query.selected_type_indexed(&self.type_index, root)? != Some(expected)
        {
            return None;
        }
        self.read_contents(machine, state, &query)?;
        let source = query.observation();
        let storage = self.resolve_storage(machine, state, &source, None);
        self.flow_location(machine, state, &source, storage).ok()
    }

    pub(crate) fn canonical_contents_packet(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        packet: &DescriptorLocation,
    ) -> Option<DescriptorLocation> {
        let expected = self.unknown_contents_type(machine, packet)?;
        let mut carrier = packet.clone();
        carrier.path.pop()?;
        let mut canonical = if state.slots.is_direct_storage(&carrier) {
            carrier
        } else {
            self.resolve_indirect_storage(machine, state, &carrier, None)?
                .into_slot_coordinate(carrier)?
        };
        canonical.path.push(DescriptorPathSegment::UnknownContents);
        (self.unknown_contents_type(machine, &canonical)? == expected).then_some(canonical)
    }

    fn validate_query(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<()> {
        let root = *machine.place_types.get(&query.root)?;
        query.validate_using_indexed(&self.type_index, root, |carrier, path, original| {
            if original {
                let location = DescriptorLocation {
                    root: query.root,
                    path: path.to_vec(),
                };
                return Some(self.resolved_location(machine, state, &location, depth)?.1);
            }
            self.type_index.resolved_tip(carrier, path, |_, _, _| None)
        })
    }

    pub(crate) fn target_state<'state>(
        &'state self,
        machine: &DescriptorMachine,
        current: &'state State,
        completed: Option<(MachineId, DescriptorPosition)>,
        depth: &DescriptorReadDepth<'state>,
    ) -> Option<&'state State> {
        let Some((owner, position)) = completed else {
            return Some(current);
        };
        if owner != machine.id || !std::ptr::eq(self.machine(owner)?, machine) {
            return None;
        }
        match depth.history {
            Some((context, history)) if std::ptr::eq(context, machine) => {
                history.get(&position).or_else(|| {
                    depth
                        .history_fallback
                        .and_then(|extra| extra.get(&position))
                })
            }
            Some(_) => None,
            None => self.snapshots.get(&owner)?.ready()?.state_at(&position),
        }
    }

    fn live_state<'state>(
        &self,
        machine: &DescriptorMachine,
        current: &'state State,
        depth: &DescriptorReadDepth<'state>,
    ) -> Option<&'state State> {
        match depth.live {
            Some((owner, state)) if std::ptr::eq(owner, machine) => Some(state),
            Some(_) => None,
            None => Some(current),
        }
    }

    pub(crate) fn read_contents(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
    ) -> Value {
        self.read_contents_with_depth(
            machine,
            state,
            query,
            &DescriptorReadDepth::at(machine, state, None),
        )
    }

    pub(crate) fn read_contents_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
        depth: &DescriptorReadDepth<'_>,
    ) -> Value {
        let _read = depth.enter()?;
        if query.steps.last()
            == Some(&DescriptorContentsStep::Address(
                DescriptorPathSegment::UnknownContents,
            ))
        {
            return self.read_value_packet(machine, state, query, depth);
        }
        self.validate_query(machine, state, query, depth)?;
        if self.slot_kind == DescriptorSlotKind::AccessOrigins {
            if state.contents_path_invalidated(query) {
                return None;
            }
            if let Some(location) = query.exact_location()
                && let Some(origins) = self.read_with_depth(machine, state, &location, depth)
                && origins.iter().all(|origin| {
                    matches!(
                        origin,
                        Origin::Incoming(_)
                            | Origin::IncomingContents(_, _)
                            | Origin::Backing(DescriptorCallOrigin::AccessFormation { .. })
                    )
                })
            {
                return Some(origins);
            }
        }
        if self.slot_kind.tracks_references()
            && let Some(location) = query.exact_location()
            && self.location_capture(machine, &location, depth).is_none()
        {
            if let Some(carrier) =
                self.reference_referent_carrier(machine, state, &location, depth)?
            {
                return self.read_with_depth(machine, state, &carrier, depth);
            }
            if let Some(value) = self.known_current_contents(machine, state, &location, depth) {
                return value.clone();
            }
        }
        if state.contents_path_invalidated(query) {
            return None;
        }
        if self.slot_kind.tracks_references()
            && !state.contents_invalidated
            && let Some(origin) = self.initialized_native_reference(machine, state, query, depth)
        {
            return Some(OriginSet::singleton(Origin::Backing(origin)));
        }
        let Some(targets) = self.contents_targets_with_depth(machine, state, query, depth) else {
            return self.borrowed_view_contents(machine, state, query, depth);
        };
        let mut origins = OriginSet::new();
        for target in targets {
            match target {
                DescriptorPayloadTarget::Storage {
                    location,
                    completed,
                } => {
                    let state = self.target_state(machine, state, completed, depth)?;
                    // The target walk already checked this path using its
                    // selected return alternative. Reading the frozen slot
                    // must not require its ordinal in every other return.
                    let value = match (completed, state.slots.get(&location)) {
                        (Some(_), Some(value)) => value.clone(),
                        _ => self.read_with_depth(machine, state, &location, depth),
                    };
                    origins.extend(value?);
                }
                DescriptorPayloadTarget::Incoming(query) => {
                    origins.extend(self.read_incoming_contents(machine, state, &query, depth)?);
                }
            }
        }
        Some(origins)
    }

    /// An access-view provider or native slice can lend storage with no
    /// local stack place. Keep the origin of the view when an access stays
    /// inline. Permission checking still verifies the lender and projection.
    fn borrowed_view_contents(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
        depth: &DescriptorReadDepth<'_>,
    ) -> Value {
        let index = query.steps.iter().position(|step| {
            matches!(
                step,
                DescriptorContentsStep::Element { .. }
                    | DescriptorContentsStep::Address(DescriptorPathSegment::Referent)
            )
        })?;
        if self.inline_layout(machine, query)?.tail_start > index + 1 {
            return None;
        }
        let prefix = DescriptorContentsQuery {
            root: query.root,
            steps: query.steps[..index].to_vec(),
        };
        let origins = self.read_contents_with_depth(machine, state, &prefix, depth)?;
        for origin in origins.iter() {
            match origin {
                Origin::Provider(provider) if provider.is_access_view => {}
                Origin::Backing(DescriptorCallOrigin::NativeAddress { carrier, .. })
                    if self.slot_kind == DescriptorSlotKind::BorrowedStorage =>
                {
                    // A borrowed field inside the element has its own lender.
                    // Never substitute the enclosing address for that field.
                    let StructuralTypeShape::ElementView {
                        access: Some(StructuralAccess::SharedBorrow),
                        element,
                    } = self.type_index.find(*carrier)?.shape
                    else {
                        return None;
                    };
                    let DescriptorContentsStep::Element {
                        element: selected, ..
                    } = query.steps[index]
                    else {
                        return None;
                    };
                    if selected != element || self.type_index.has_borrowed_storage(element) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        (!origins.is_empty()).then_some(origins)
    }

    fn initialized_native_reference(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<DescriptorCallOrigin> {
        let location = query.exact_location()?;
        if self.location_capture(machine, &location, depth).is_some() {
            return None;
        }
        let (_, endpoint) = self.resolved_location(machine, state, &location, depth)?;
        if !matches!(
            self.type_index.find(endpoint?)?.shape,
            StructuralTypeShape::Reference {
                access: StructuralAccess::SharedBorrow,
                ..
            }
        ) {
            return None;
        }
        let StorageResolution::Projected(mut origin) =
            self.resolve_storage_with_depth(machine, state, &location, depth)?
        else {
            return None;
        };
        let DescriptorCallOrigin::NativeAddress { projection, .. } = &mut origin else {
            return None;
        };
        // A valid native cell contains a shared reference whose backing lies
        // one pointer read beyond the address used to borrow the cell.
        if projection.is_native_enclosing_storage() || projection.captured_address_path().is_err() {
            return None;
        }
        *projection = projection.then(&Projection::new(&[StructuralPathSegment::Referent]));
        Some(origin)
    }

    fn read_value_packet(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
        depth: &DescriptorReadDepth<'_>,
    ) -> Value {
        // An inline value owns its packet at this coordinate. A reference
        // can point into caller storage, so follow its retained origin first.
        if let Some(location) = query.exact_location()
            && !location.path.contains(&DescriptorPathSegment::Referent)
        {
            self.unknown_contents_type(machine, &location)?;
            return self.read_with_depth(machine, state, &location, depth);
        }
        if state.contents_path_invalidated(query) {
            return None;
        }
        let mut origins = OriginSet::new();
        for target in self.contents_targets_with_depth(machine, state, query, depth)? {
            match target {
                DescriptorPayloadTarget::Storage {
                    location,
                    completed,
                } => {
                    let captured = self.target_state(machine, state, completed, depth)?;
                    origins.extend(self.read_with_depth(machine, captured, &location, depth)?);
                }
                DescriptorPayloadTarget::Incoming(incoming) => {
                    origins.extend(self.read_incoming_contents(machine, state, &incoming, depth)?);
                }
            }
        }
        (!origins.is_empty()).then_some(origins)
    }

    fn known_current_contents<'state>(
        &self,
        machine: &DescriptorMachine,
        state: &'state State,
        queried: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<&'state Value> {
        let reads = DescriptorReadDepth::at(machine, state, None);
        let _capture = reads.capture(depth.captured.get());
        let resolved = self.resolve_storage_with_depth(machine, state, queried, &reads)?;
        let coordinate = resolved.local_coordinate().unwrap_or(queried);
        (!state.has_selected_inline_contents(coordinate)).then(|| state.slots.get(coordinate))?
    }

    fn read_incoming_contents(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
        depth: &DescriptorReadDepth<'_>,
    ) -> Value {
        let _read = depth.enter()?;
        let state = self.live_state(machine, state, depth)?;
        if self.slot_kind.tracks_references()
            && let Some(location) = query.exact_location()
            && self.location_capture(machine, &location, depth).is_none()
            && self.incoming_references_unchanged(machine, state, &location, depth)
            && let Some(value) = self.known_current_contents(machine, state, &location, depth)
        {
            return value.clone();
        }
        let mut origins = state.incoming_contents(query)?;
        if query.is_symbolic_location() {
            // A fixed-slot write may have happened before or after the
            // selected write. Until the selector is instantiated, a
            // local read must retain the fixed alternatives as well.
            origins.extend(self.read_contents_with_depth(
                machine,
                state,
                &query.without_selectors(),
                depth,
            )?);
        }
        Some(origins)
    }

    // A captured pointer observes the live pointee, but its old source
    // coordinate cannot follow a replacement pointer. Reuse a current
    // slot only while every reference crossed still denotes that entry
    // pointer; otherwise retain the incoming alternatives.
    fn incoming_references_unchanged(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> bool {
        let mut crossed_reference = false;
        for (index, segment) in location.path.iter().enumerate() {
            if *segment != DescriptorPathSegment::Referent {
                continue;
            }
            let prefix = DescriptorLocation {
                root: location.root,
                path: location.path[..index].to_vec(),
            };
            let expected = if crossed_reference {
                Origin::IncomingContents(
                    DescriptorContentsQuery::from_location(&prefix),
                    Projection::new(&[]),
                )
            } else {
                Origin::Incoming(prefix.clone())
            };
            if self.read_with_depth(machine, state, &prefix, depth)
                != Some(OriginSet::singleton(expected))
            {
                return false;
            }
            crossed_reference = true;
        }
        crossed_reference
    }
}

pub(crate) type PayloadTargetSet = Vec<DescriptorPayloadTarget>;
pub(crate) type PayloadReplacementMap = Vec<(DescriptorPayloadTarget, Value)>;

// Each producer returns an empty set, a singleton or a sorted union. Path
// projections that can change prefix order restore it before returning.
fn extend_sorted_targets(destination: &mut PayloadTargetSet, mut incoming: PayloadTargetSet) {
    let Some(first) = incoming.first() else {
        return;
    };
    let Some(last) = destination.last() else {
        *destination = incoming;
        return;
    };
    if last < first {
        destination.append(&mut incoming);
        return;
    }
    if incoming.len() == 1 {
        if let Err(position) = destination.binary_search(first) {
            destination.insert(position, incoming.pop().expect("one incoming target"));
        }
        return;
    }

    // Discard duplicates in the owned input before sizing the union. A
    // repeated family leaves the original allocation and its paths untouched.
    let mut position = destination.partition_point(|target| target < first);
    incoming.retain(|target| {
        while position < destination.len() && destination[position] < *target {
            position += 1;
        }
        destination.get(position) != Some(target)
    });
    let Some((first, last)) = incoming.first().zip(incoming.last()) else {
        return;
    };
    let start = destination.partition_point(|target| target < first);
    if !destination.get(start).is_some_and(|next| last >= next) {
        destination.splice(start..start, incoming);
        return;
    }

    let mut merged = Vec::with_capacity(destination.len() + incoming.len());
    let mut existing = std::mem::take(destination).into_iter().peekable();
    for target in incoming {
        while let Some(previous) = existing.next_if(|previous| *previous < target) {
            merged.push(previous);
        }
        merged.push(target);
    }
    merged.extend(existing);
    *destination = merged;
}

// Keep the usual ascending writes and repeated updates to the last target
// constant time. The insertion point is also valid for an empty table.
fn replacement_position_by(
    replacements: &[(DescriptorPayloadTarget, Value)],
    compare: impl Fn(&DescriptorPayloadTarget) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(((last, _), earlier)) = replacements.split_last() else {
        return Err(0);
    };
    match compare(last) {
        std::cmp::Ordering::Less => Err(replacements.len()),
        std::cmp::Ordering::Equal => Ok(earlier.len()),
        std::cmp::Ordering::Greater => earlier.binary_search_by(|(existing, _)| compare(existing)),
    }
}

pub(crate) fn insert_replacement(
    replacements: &mut PayloadReplacementMap,
    target: DescriptorPayloadTarget,
    value: Value,
) {
    match replacement_position_by(replacements, |existing| existing.cmp(&target)) {
        Ok(position) => replacements[position].1 = value,
        Err(position) => replacements.insert(position, (target, value)),
    }
}

pub(crate) fn merge_replacement(
    replacements: &mut PayloadReplacementMap,
    target: DescriptorPayloadTarget,
    value: Value,
) {
    match replacement_position_by(replacements, |existing| existing.cmp(&target)) {
        Err(position) => replacements.insert(position, (target, value)),
        Ok(position) => {
            let previous = &mut replacements[position].1;
            *previous = previous
                .take()
                .zip(value)
                .map(|(left, right)| left.into_union(right));
        }
    }
}

// A trailing range selects a window on the backing. Earlier ranges still
// describe how to reach that backing and must remain in the query.
fn view_backing_path(path: &[StructuralPathSegment]) -> &[StructuralPathSegment] {
    match path {
        [prefix @ .., StructuralPathSegment::FixedRange { .. }] => prefix,
        _ => path,
    }
}

/// Compact an owned capture path in place. A fixed index is relative to the
/// active subslice. A runtime index retains its selector and obligation and
/// addresses the whole family. On failure the scratch path is discarded.
fn collapse_fixed_ranges(path: &mut [StructuralPathSegment]) -> Option<&[StructuralPathSegment]> {
    let mut active: Option<std::ops::Range<u64>> = None;
    let mut written = 0;
    for read in 0..path.len() {
        match path[read] {
            StructuralPathSegment::FixedRange { start, end } => {
                if start > end {
                    return None;
                }
                active = Some(match active {
                    Some(outer) => {
                        if end > outer.end - outer.start {
                            return None;
                        }
                        outer.start + start..outer.start + end
                    }
                    None => start..end,
                });
                continue;
            }
            StructuralPathSegment::RuntimeIndex { .. } => active = None,
            StructuralPathSegment::FixedIndex(offset) => {
                if let Some(range) = active.take() {
                    if offset >= range.end - range.start {
                        return None;
                    }
                    path[written] = StructuralPathSegment::FixedIndex(range.start + offset);
                    written += 1;
                    continue;
                }
            }
            _ if active.is_some() => return None,
            StructuralPathSegment::AllElements
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::Field(_)
            | StructuralPathSegment::RepresentationView { .. }
            | StructuralPathSegment::Referent => {}
        }
        if written != read {
            path.swap(written, read);
        }
        written += 1;
    }
    active.is_none().then_some(&path[..written])
}

pub(super) fn has_frozen_target(targets: &[DescriptorPayloadTarget]) -> bool {
    targets.iter().any(|target| {
        matches!(
            target,
            DescriptorPayloadTarget::Storage {
                completed: Some(_),
                ..
            }
        )
    })
}

fn merge_target_replacements(
    mut targets: PayloadTargetSet,
    incoming: Value,
    replacements: &mut PayloadReplacementMap,
    mut read_previous: impl FnMut(&DescriptorPayloadTarget) -> Value,
) -> Option<()> {
    // A frozen cut anywhere rejects the entire write, including earlier keys.
    if has_frozen_target(&targets) {
        return None;
    }
    let last = targets.pop()?;
    let strong = targets.is_empty()
        && match &last {
            DescriptorPayloadTarget::Storage { .. } => true,
            DescriptorPayloadTarget::Incoming(query) => query.is_symbolic_location(),
        };

    // Weak writes need the same incoming origins at every target. Borrow
    // them for earlier keys and move their paths into the last union.
    for target in targets {
        let value = incoming.as_ref().and_then(|origins| {
            let mut previous = read_previous(&target)?;
            previous.extend(origins.iter().cloned());
            Some(previous)
        });
        merge_replacement(replacements, target, value);
    }
    let value = if strong {
        incoming
    } else {
        incoming
            .and_then(|origins| read_previous(&last).map(|previous| previous.into_union(origins)))
    };
    merge_replacement(replacements, last, value);
    Some(())
}

// Compare in DescriptorLocation order without building a path for the query.
// An element step sorts after every address and can never compare equal.
fn compare_transfer_location(
    location: &DescriptorLocation,
    query: &DescriptorContentsQuery,
) -> std::cmp::Ordering {
    location.root.cmp(&query.root).then_with(|| {
        for (segment, step) in location.path.iter().zip(&query.steps) {
            let order = DescriptorContentsStep::Address(*segment).cmp(step);
            if !order.is_eq() {
                return order;
            }
        }
        location.path.len().cmp(&query.steps.len())
    })
}

// A matching value transfer already installed the root and its descendants.
// Reinstalling the root would erase those facts. Only a known, nonempty
// replacement equal to the installed value can be omitted.
fn omit_redundant_replacements(
    replacements: &mut PayloadReplacementMap,
    after: &State,
    transfers: &[DescriptorContentsTransfer],
    derivations: &[(DescriptorLocation, DescriptorLocation)],
) {
    if replacements.is_empty() || transfers.is_empty() || derivations.is_empty() {
        return;
    }
    let sorted_references = (!derivations.is_sorted()).then(|| {
        let mut ordered = derivations.iter().collect::<Vec<_>>();
        ordered.sort_unstable();
        ordered
    });
    for transfer in transfers {
        let compare = |(source, destination): &(DescriptorLocation, DescriptorLocation)| {
            compare_transfer_location(source, &transfer.source)
                .then_with(|| compare_transfer_location(destination, &transfer.destination))
        };
        let matched = match &sorted_references {
            Some(ordered) => ordered
                .binary_search_by(|pair| compare(pair))
                .ok()
                .map(|index| ordered[index]),
            None => derivations
                .binary_search_by(compare)
                .ok()
                .map(|index| &derivations[index]),
        };
        let Some((_, destination)) = matched else {
            continue;
        };
        let Ok(position) = replacement_position_by(replacements, |target| match target {
            DescriptorPayloadTarget::Storage {
                location,
                completed,
            } => location.cmp(destination).then_with(|| completed.cmp(&None)),
            DescriptorPayloadTarget::Incoming(_) => std::cmp::Ordering::Greater,
        }) else {
            continue;
        };
        let Some(incoming) = &replacements[position].1 else {
            continue;
        };
        if !incoming.is_empty()
            && after.slots.get(destination).and_then(Option::as_ref) == Some(incoming)
        {
            replacements.remove(position);
            if replacements.is_empty() {
                return;
            }
        }
    }
}

impl DescriptorDataflow<'_> {
    pub(crate) fn contents_targets(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
    ) -> Option<PayloadTargetSet> {
        self.contents_targets_with_depth(
            machine,
            state,
            query,
            &DescriptorReadDepth::at(machine, state, None),
        )
    }

    pub(crate) fn contents_targets_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<PayloadTargetSet> {
        let _read = depth.enter()?;
        if state.contents_invalidated
            && query
                .steps
                .iter()
                .any(|step| matches!(step, DescriptorContentsStep::Element { .. }))
        {
            return None;
        }
        self.validate_query(machine, state, query, depth)?;
        // The packet records loans inside the selected value. Resolve the
        // carrier's address before attaching its packet to that storage.
        let packet = DescriptorPathSegment::UnknownContents;
        if query.steps.last() == Some(&DescriptorContentsStep::Address(packet)) {
            let mut carrier = query.clone();
            carrier.steps.pop()?;
            let mut targets = self.contents_targets_with_depth(machine, state, &carrier, depth)?;
            for target in &mut targets {
                match target {
                    DescriptorPayloadTarget::Storage { location, .. } => {
                        location.path.push(packet);
                    }
                    DescriptorPayloadTarget::Incoming(input) => {
                        input.steps.push(DescriptorContentsStep::Address(packet));
                    }
                }
            }
            if targets.len() > 1 && targets.windows(2).any(|pair| pair[0] >= pair[1]) {
                targets.sort_unstable();
                targets.dedup();
            }
            return Some(targets);
        }
        if self.contents_address_hidden(machine, state, query) {
            return None;
        }
        // A shared array with an open extent supplies its elements at the call.
        // A mutable open array of copy parameters uses the same caller
        // coordinates. An unknown selector merges incoming and stored loans.
        // For other exclusive inputs only an exact selector travels.
        let prefix = query.observation();
        let supplied_by_caller = query.steps.len() > prefix.path.len()
            && match self.parameter(machine, query.root) {
                Some((_, StructuralAccess::SharedBorrow, root_type)) => self
                    .type_index
                    .descriptor_location_type(root_type, &prefix.path)
                    .and_then(|ty| self.type_index.find(ty))
                    .is_some_and(|declaration| {
                        matches!(declaration.shape, StructuralTypeShape::FixedArray { length, .. }
                                if length.literal().is_none())
                    }),
                Some((_, access @ terminal_psi::exclusive_borrow_pair_pattern!(), root_type)) => {
                    query.is_symbolic_location()
                        || (access == StructuralAccess::MutableBorrow
                            && self.type_index.symbolic_copy_array(root_type, &prefix.path))
                }
                _ => false,
            };
        if supplied_by_caller && self.inline_layout(machine, query)?.is_inline() {
            return Some(vec![DescriptorPayloadTarget::Incoming(query.clone())]);
        }
        let broad = query.retains_selector().then(|| query.without_selectors());
        let query = broad.as_ref().unwrap_or(query);
        self.contents_targets_at(
            machine,
            state,
            &DescriptorLocation::whole(query.root),
            &query.steps,
            depth,
            None,
        )
    }

    /// Whether an unknown value on the way to `query`'s leaf leaves the
    /// leaf's own storage undetermined, so a store to it cannot be placed.
    ///
    /// Only a reference or view decides where the storage behind it is.
    /// An unknown strict ancestor therefore hides the leaf when the path
    /// crosses one at or below that ancestor: past it the leaf could be
    /// anywhere. A record, case payload or fixed array lays its parts out
    /// inside itself, so losing its value (a field moved out to be
    /// replaced, for example) leaves every part where it was and a store
    /// can still refill it. The leaf's own value never decides where the
    /// leaf is. Reads do not use this: they stay unknown below any unknown
    /// ancestor through `contents_path_invalidated`.
    pub(crate) fn contents_address_hidden(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        query: &DescriptorContentsQuery,
    ) -> bool {
        if state.leaf_known(query) {
            return false;
        }
        let mut layout = None;
        state.any_unknown_prefix(
            query,
            query.steps.len().saturating_sub(1),
            |prefix_length, ends_with_referent| {
                // An unknown referent already hides its target. Otherwise
                // only a crossing at or below this prefix hides the leaf.
                if ends_with_referent {
                    return true;
                }
                if layout.is_none() {
                    layout = self.inline_layout(machine, query);
                }
                !layout.is_some_and(|layout| prefix_length >= layout.tail_start)
            },
        )
    }

    pub(crate) fn inline_layout(
        &self,
        machine: &DescriptorMachine,
        query: &DescriptorContentsQuery,
    ) -> Option<contents::InlineLayout> {
        query.inline_layout_indexed(&self.type_index, *machine.place_types.get(&query.root)?)
    }

    fn contents_targets_at(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        steps: &[DescriptorContentsStep],
        depth: &DescriptorReadDepth<'_>,
        account: Option<(
            &DescriptorLocation,
            StructuralTypeId,
            &[DescriptorResultSlot],
        )>,
    ) -> Option<PayloadTargetSet> {
        let _read = depth.enter()?;
        let prefix_length = steps
            .iter()
            .position(|step| {
                matches!(
                    step,
                    DescriptorContentsStep::Element { .. }
                        | DescriptorContentsStep::Address(DescriptorPathSegment::Referent)
                )
            })
            .unwrap_or(steps.len());
        let mut selected = location.clone();
        selected.path.reserve(prefix_length);
        for step in &steps[..prefix_length] {
            let DescriptorContentsStep::Address(segment) = step else {
                return None;
            };
            selected.path.push(*segment);
        }
        let relative = match account {
            Some((root, _, _)) if root.root == selected.root => {
                selected.path.strip_prefix(root.path.as_slice())?;
                Some(root.path.len())
            }
            Some(_) => return None,
            None => None,
        };
        // Enumeration has an actual alternative's account, whereas a
        // written fixed index must be valid in every possible return.
        let resolved = match (account, relative) {
            (Some((_, ty, slots)), Some(offset)) => DescriptorResultSlot::element_path(
                self.types,
                (ty, slots),
                &selected.path[offset..],
            )?,
            _ => self.resolved_location(machine, state, &selected, depth)?,
        };
        if matches!(
            steps.get(prefix_length),
            Some(DescriptorContentsStep::Address(
                DescriptorPathSegment::Referent
            ))
        ) {
            let reference = resolved.1?;
            let StructuralTypeShape::Reference { referent, .. } =
                self.type_index.find(reference)?.shape
            else {
                return None;
            };
            let mut targets = PayloadTargetSet::new();
            let origins = match (account, relative) {
                (Some((_, _, slots)), Some(offset)) => {
                    let path = &selected.path[offset..];
                    let origins = DescriptorResultSlot::matching(slots, path)?.origins_at(path)?;
                    self.account_value(machine, state, origins, depth)?
                }
                _ => self.read_with_depth(machine, state, &selected, depth)?,
            };
            for origin in origins {
                extend_sorted_targets(
                    &mut targets,
                    self.reference_targets(
                        machine,
                        state,
                        origin,
                        reference,
                        referent,
                        &steps[prefix_length + 1..],
                        depth,
                    )?,
                );
            }
            return Some(targets);
        }
        let resolution;
        let location = if account.is_some() {
            &selected
        } else {
            resolution = self.resolve_storage_with_depth(machine, state, &selected, depth)?;
            let Some(location) = resolution.local_coordinate() else {
                // A borrowed element can contain another view. Keep the remaining
                // selection on every checked backing of the element, even when
                // its runtime index has no single local slot.
                let origins = self
                    .checked_storage_family(machine, state, resolution)
                    .ok()?;
                return self.storage_family_contents_targets(
                    machine,
                    state,
                    &origins,
                    &steps[prefix_length..],
                    depth,
                );
            };
            location
        };
        let Some(DescriptorContentsStep::Element { element, .. }) = steps.get(prefix_length) else {
            return Some(vec![DescriptorPayloadTarget::Storage {
                location: location.clone(),
                completed: depth
                    .captured
                    .get()
                    .or_else(|| self.location_capture(machine, &selected, depth)),
            }]);
        };
        let selected = location;
        let selected_type = resolved.1?;
        let declaration = self.type_index.find(selected_type)?;
        let suffix = &steps[prefix_length + 1..];
        match declaration.shape {
            StructuralTypeShape::FixedArray {
                element: actual,
                length: terminal_psi::ArrayExtent::Literal(length),
            } if actual == *element => {
                if length == 0 {
                    return Some(PayloadTargetSet::new());
                }
                // Plain owned elements carry no interior descriptors of their own, so every
                // index shares the same structural target shape and element 0 suffices.
                if crate::descriptor_results::plain_owned_shape_indexed(&self.type_index, *element)
                {
                    let mut child = selected.clone();
                    child.path.push(DescriptorPathSegment::FixedIndex(0));
                    return self
                        .contents_targets_at(machine, state, &child, suffix, depth, account);
                }
                // Cap fixed-array expansion to keep per-step target sets bounded; larger
                // descriptor-bearing arrays fail closed and fall back to invalidation.
                if length > 4096 {
                    return None;
                }
                let mut origins = PayloadTargetSet::new();
                for element_index in 0..length {
                    let mut child = selected.clone();
                    child
                        .path
                        .push(DescriptorPathSegment::FixedIndex(element_index));
                    extend_sorted_targets(
                        &mut origins,
                        self.contents_targets_at(machine, state, &child, suffix, depth, account)?,
                    );
                }
                Some(origins)
            }
            StructuralTypeShape::ElementView {
                element: actual, ..
            } if actual == *element => {
                let mut origins = PayloadTargetSet::new();
                if let (Some((_, _, slots)), Some(offset)) = (account, relative) {
                    let path = &selected.path[offset..];
                    for origin in DescriptorResultSlot::matching(slots, path)?.origins_at(path)? {
                        extend_sorted_targets(
                            &mut origins,
                            self.stored_view_targets(
                                machine,
                                state,
                                (selected, *element),
                                origin,
                                suffix,
                                depth,
                            )?,
                        );
                    }
                    return Some(origins);
                }
                for origin in self.read_with_depth(machine, state, selected, depth)? {
                    extend_sorted_targets(
                        &mut origins,
                        self.view_element_targets(machine, state, origin, *element, suffix, depth)?,
                    );
                }
                Some(origins)
            }
            _ => None,
        }
    }

    fn reference_targets(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        origin: Origin,
        reference: StructuralTypeId,
        referent: StructuralTypeId,
        suffix: &[DescriptorContentsStep],
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<PayloadTargetSet> {
        let _read = depth.enter()?;
        if let Origin::CapturedStorage(account) = &origin {
            return self.reference_targets(
                machine,
                state,
                account.singular_coordinate()?.origin(),
                reference,
                referent,
                suffix,
                depth,
            );
        }
        let state = self.live_state(machine, state, depth)?;
        let _live = depth.capture(None);
        let mut incoming = match origin {
            Origin::Storage(backing) => {
                if !self.reference_backing_matches(machine, state, &backing, reference, depth)? {
                    return None;
                }
                return self.contents_targets_at(machine, state, &backing, suffix, depth, None);
            }
            Origin::Incoming(slot) => DescriptorContentsQuery::from_location(&slot),
            Origin::IncomingContents(query, projection) if projection == Projection::new(&[]) => {
                query
            }
            Origin::IncomingContents(query, projection)
                if !projection.indirect
                    && !projection.is_native_enclosing_storage()
                    && !projection.is_within_region_enclosing_storage()
                    && !projection.is_resident_extent_view() =>
            {
                if state.contents_invalidated {
                    return None;
                }
                let (_, _, root_type) = self.parameter(machine, query.root)?;
                let base_type = query.selected_type_indexed(&self.type_index, root_type)??;
                if projection.window.is_some() {
                    let (backing_path, byte_recast) = projection
                        .captured_window_reference_backing(
                            &*self.type_index,
                            base_type,
                            reference,
                            None,
                            |at| machine.flow.contains_key(&at),
                        )?;
                    let steps = self.window_reference_backing_steps(
                        query.root,
                        base_type,
                        &backing_path,
                        byte_recast,
                        referent,
                        suffix,
                    )?;
                    return self
                        .incoming_targets_at(machine, state, query, base_type, &steps, depth);
                }
                let raw_path = projection
                    .finite_captured_path(|at| machine.flow.contains_key(&at))
                    .ok()??;
                if raw_path.is_empty() {
                    return None;
                }
                if !crate::reference_source_projection_compatible(
                    &*self.type_index,
                    base_type,
                    &raw_path,
                    reference,
                ) {
                    return None;
                }
                let mut steps = crate::descriptors::descriptor_results::contents::descriptor_contents_query_indexed(
                    &self.type_index,
                    query.root,
                    base_type,
                    &raw_path,
                    None,
                )?
                .steps;
                steps.extend_from_slice(suffix);
                return self.incoming_targets_at(machine, state, query, base_type, &steps, depth);
            }
            Origin::Backing(DescriptorCallOrigin::Argument { source, projection })
                if !projection.indirect
                    && !projection.is_native_enclosing_storage()
                    && !projection.is_within_region_enclosing_storage()
                    && !projection.is_resident_extent_view() =>
            {
                let root = *machine.place_types.get(&source)?;
                if projection.window.is_some() {
                    let direct_view_access =
                        self.parameter(machine, source).map(|(_, access, _)| access);
                    let (backing_path, byte_recast) = projection
                        .captured_window_reference_backing(
                            &*self.type_index,
                            root,
                            reference,
                            direct_view_access,
                            |at| machine.flow.contains_key(&at),
                        )?;
                    let steps = self.window_reference_backing_steps(
                        source,
                        root,
                        &backing_path,
                        byte_recast,
                        referent,
                        suffix,
                    )?;
                    if direct_view_access.is_some() && steps.is_empty() && self.is_descriptor(root)
                    {
                        return Some(vec![DescriptorPayloadTarget::Incoming(
                            DescriptorContentsQuery::from_location(&DescriptorLocation::whole(
                                source,
                            )),
                        )]);
                    }
                    return self.contents_targets_at(
                        machine,
                        state,
                        &DescriptorLocation::whole(source),
                        &steps,
                        depth,
                        None,
                    );
                }
                if projection.exact && projection.captured_at.is_none() {
                    let backing = self.type_index.descriptor_location(
                        source,
                        root,
                        &projection.path,
                        None,
                    )?;
                    if !self
                        .reference_backing_matches(machine, state, &backing, reference, depth)?
                    {
                        return None;
                    }
                    return self.contents_targets_at(machine, state, &backing, suffix, depth, None);
                }
                let Ok(Some(raw_path)) =
                    projection.finite_captured_path(|at| machine.flow.contains_key(&at))
                else {
                    // The callee's selector is gone, but an inline array can
                    // still bound the returned reference. Check the suffix
                    // against every member, as for an exact storage origin.
                    let paths = projection.returned_element_addresses(self.types, source, root)?;
                    let mut targets = PayloadTargetSet::new();
                    for path in paths.iter() {
                        let backing = self
                            .type_index
                            .descriptor_location(source, root, path, None)?;
                        extend_sorted_targets(
                            &mut targets,
                            self.reference_targets(
                                machine,
                                state,
                                Origin::Storage(backing),
                                reference,
                                referent,
                                suffix,
                                depth,
                            )?,
                        );
                    }
                    return (!targets.is_empty()).then_some(targets);
                };
                if !crate::reference_source_projection_compatible(
                    &*self.type_index,
                    root,
                    &raw_path,
                    reference,
                ) {
                    return None;
                }
                let mut backing = crate::descriptors::descriptor_results::contents::descriptor_contents_query_indexed(
                    &self.type_index,
                    source,
                    root,
                    &raw_path,
                    None,
                )?;
                backing.steps.extend_from_slice(suffix);
                backing.validate_indexed(&self.type_index, root)?;
                return self.contents_targets_at(
                    machine,
                    state,
                    &DescriptorLocation::whole(source),
                    &backing.steps,
                    depth,
                    None,
                );
            }
            _ => return None,
        };
        if state.contents_invalidated {
            return None;
        }
        incoming.steps.push(DescriptorContentsStep::Address(
            DescriptorPathSegment::Referent,
        ));
        self.incoming_targets_at(machine, state, incoming, referent, suffix, depth)
    }

    fn incoming_targets_at(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        mut query: DescriptorContentsQuery,
        carrier: StructuralTypeId,
        steps: &[DescriptorContentsStep],
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<PayloadTargetSet> {
        let _read = depth.enter()?;
        if state.contents_invalidated {
            return None;
        }
        let length = steps
            .iter()
            .position(|step| {
                matches!(
                    step,
                    DescriptorContentsStep::Element { .. }
                        | DescriptorContentsStep::Address(DescriptorPathSegment::Referent)
                )
            })
            .unwrap_or(steps.len());
        let mut path = Vec::with_capacity(length);
        for step in &steps[..length] {
            let DescriptorContentsStep::Address(segment) = step else {
                return None;
            };
            path.push(*segment);
        }
        query.steps.extend_from_slice(&steps[..length]);
        query.validate_indexed(&self.type_index, self.parameter(machine, query.root)?.2)?;
        let Some(boundary) = steps.get(length) else {
            return Some(vec![DescriptorPayloadTarget::Incoming(query)]);
        };
        let selected = self.type_index.descriptor_location_type(carrier, &path)?;
        let mut targets = PayloadTargetSet::new();
        match boundary {
            DescriptorContentsStep::Address(DescriptorPathSegment::Referent) => {
                let StructuralTypeShape::Reference { referent, .. } =
                    self.type_index.find(selected)?.shape
                else {
                    return None;
                };
                for origin in self.read_incoming_contents(machine, state, &query, depth)? {
                    extend_sorted_targets(
                        &mut targets,
                        self.reference_targets(
                            machine,
                            state,
                            origin,
                            selected,
                            referent,
                            &steps[length + 1..],
                            depth,
                        )?,
                    );
                }
            }
            DescriptorContentsStep::Element { element, .. } => {
                match self.type_index.find(selected)?.shape {
                    StructuralTypeShape::FixedArray {
                        element: actual,
                        length: terminal_psi::ArrayExtent::Literal(count),
                    } if actual == *element
                        && (count <= 4096
                            || crate::descriptor_results::plain_owned_shape_indexed(
                                &self.type_index,
                                *element,
                            )) =>
                    {
                        if count == 0 {
                        } else if crate::descriptor_results::plain_owned_shape_indexed(
                            &self.type_index,
                            *element,
                        ) {
                            let mut child = query.clone();
                            child.steps.push(DescriptorContentsStep::Address(
                                DescriptorPathSegment::FixedIndex(0),
                            ));
                            extend_sorted_targets(
                                &mut targets,
                                self.incoming_targets_at(
                                    machine,
                                    state,
                                    child,
                                    *element,
                                    &steps[length + 1..],
                                    depth,
                                )?,
                            );
                        } else {
                            for index in 0..count {
                                let mut child = query.clone();
                                child.steps.push(DescriptorContentsStep::Address(
                                    DescriptorPathSegment::FixedIndex(index),
                                ));
                                extend_sorted_targets(
                                    &mut targets,
                                    self.incoming_targets_at(
                                        machine,
                                        state,
                                        child,
                                        *element,
                                        &steps[length + 1..],
                                        depth,
                                    )?,
                                );
                            }
                        }
                    }
                    StructuralTypeShape::ElementView {
                        element: actual, ..
                    } if actual == *element => {
                        for origin in self.read_incoming_contents(machine, state, &query, depth)? {
                            extend_sorted_targets(
                                &mut targets,
                                self.view_element_targets(
                                    machine,
                                    state,
                                    origin,
                                    *element,
                                    &steps[length + 1..],
                                    depth,
                                )?,
                            );
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
        Some(targets)
    }

    fn window_reference_backing_steps(
        &self,
        source: PlaceId,
        root: StructuralTypeId,
        backing_path: &[StructuralPathSegment],
        byte_recast: bool,
        referent: StructuralTypeId,
        suffix: &[DescriptorContentsStep],
    ) -> Option<Vec<DescriptorContentsStep>> {
        let mut backing =
            crate::descriptors::descriptor_results::contents::descriptor_contents_query_indexed(
                &self.type_index,
                source,
                root,
                backing_path,
                None,
            )?;
        if suffix.is_empty() {
            backing.validate_indexed(&self.type_index, root)?;
            return Some(backing.steps);
        }
        DescriptorContentsQuery {
            root: source,
            steps: suffix.to_vec(),
        }
        .validate_indexed(&self.type_index, referent)?;
        if byte_recast {
            backing.validate_indexed(&self.type_index, root)?;
            return Some(backing.steps);
        }
        let backing_tip = backing
            .selected_type_indexed(&self.type_index, root)
            .flatten()?;
        match self.type_index.find(backing_tip)?.shape {
            StructuralTypeShape::ByteSequence(_) => {}
            StructuralTypeShape::FixedArray { element, .. }
            | StructuralTypeShape::ElementView { element, .. } => {
                let scalar_element = matches!(
                    self.type_index.find(element)?.shape,
                    StructuralTypeShape::PrimitiveScalar(_)
                );
                if !scalar_element {
                    let (first, tail) = suffix.split_first()?;
                    if !matches!(
                        first,
                        DescriptorContentsStep::Address(DescriptorPathSegment::FixedIndex(_))
                    ) {
                        return None;
                    }
                    backing.steps.push(DescriptorContentsStep::Element {
                        element,
                        selector: None,
                    });
                    backing.steps.extend_from_slice(tail);
                }
            }
            _ => return None,
        }
        backing.validate_indexed(&self.type_index, root)?;
        Some(backing.steps)
    }

    fn account_value<'origin>(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        origins: impl IntoIterator<Item = &'origin DescriptorStoredOrigin>,
        depth: &DescriptorReadDepth<'_>,
    ) -> Value {
        let (owner, (block, completed)) = depth.captured.get()?;
        if owner != machine.id {
            return None;
        }
        let position = (block, completed.checked_sub(1)?);
        let call = machine.direct_call(position)?;
        let before = self.target_state(machine, state, Some((owner, position)), depth)?;
        let reads = match (
            depth.history.map(|(_, states)| states),
            depth.history_fallback,
        ) {
            (Some(history), Some(fallback)) => {
                DescriptorReadDepth::at_history_with_fallback(machine, before, history, fallback)
            }
            (history, _) => DescriptorReadDepth::at_history(machine, before, history),
        };
        let mut value = OriginSet::new();
        for origin in origins {
            value.extend(self.substitute_result_with_depth(machine, before, call, origin, &reads)?);
        }
        (!value.is_empty()).then_some(value)
    }

    fn stored_view_targets(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        source: (&DescriptorLocation, StructuralTypeId),
        origin: &DescriptorStoredOrigin,
        suffix: &[DescriptorContentsStep],
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<PayloadTargetSet> {
        let _read = depth.enter()?;
        match origin {
            DescriptorStoredOrigin::Empty => Some(PayloadTargetSet::new()),
            DescriptorStoredOrigin::Carried { element, elements } if *element == source.1 => {
                let mut targets = PayloadTargetSet::new();
                for (ordinal, slots) in elements.iter().enumerate() {
                    let mut child = source.0.clone();
                    child
                        .path
                        .push(DescriptorPathSegment::FixedIndex(ordinal as u64));
                    // This enumeration has the selected alternative's
                    // actual element account. A direct fixed index still
                    // needs the ordinal in every possible alternative.
                    extend_sorted_targets(
                        &mut targets,
                        self.contents_targets_at(
                            machine,
                            state,
                            &child,
                            suffix,
                            depth,
                            Some((&child, *element, slots)),
                        )?,
                    );
                }
                Some(targets)
            }
            DescriptorStoredOrigin::Carried { .. } => None,
            _ => {
                let mut targets = PayloadTargetSet::new();
                for origin in self.account_value(machine, state, [origin], depth)? {
                    extend_sorted_targets(
                        &mut targets,
                        self.view_element_targets(machine, state, origin, source.1, suffix, depth)?,
                    );
                }
                Some(targets)
            }
        }
    }

    fn view_element_targets(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        origin: Origin,
        element: StructuralTypeId,
        suffix: &[DescriptorContentsStep],
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<PayloadTargetSet> {
        let _read = depth.enter()?;
        if let Origin::CapturedStorage(account) = &origin {
            return self.view_element_targets(
                machine,
                state,
                account.singular_coordinate()?.origin(),
                element,
                suffix,
                depth,
            );
        }
        let incoming = match origin {
            Origin::Backing(DescriptorCallOrigin::Empty) => return Some(PayloadTargetSet::new()),
            Origin::Storage(location) => {
                if location.path.is_empty()
                    && let Some((producer, actual, step)) = machine.sequence_construction_indexed(
                        &self.type_index,
                        location.root,
                        depth.captured.get(),
                    )
                {
                    if actual != element {
                        return None;
                    }
                    let completed = (producer.0, producer.1.checked_add(1)?);
                    let owner = (machine.id, completed);
                    let captured = self.target_state(machine, state, Some(owner), depth)?;
                    let _capture = depth.capture(Some(owner));
                    let mut targets = PayloadTargetSet::new();
                    for (_, destination) in &step.derivations {
                        extend_sorted_targets(
                            &mut targets,
                            self.contents_targets_at(
                                machine,
                                captured,
                                destination,
                                suffix,
                                depth,
                                None,
                            )?,
                        );
                    }
                    return Some(targets);
                }
                if let Some((producer, origins)) =
                    self.returned_roster_origins(machine, &location, depth.captured.get())
                {
                    let owner = (machine.id, (producer.0, producer.1.checked_add(1)?));
                    let captured = self.target_state(machine, state, Some(owner), depth)?;
                    let _capture = depth.capture(Some(owner));
                    let mut targets = PayloadTargetSet::new();
                    for origin in origins {
                        extend_sorted_targets(
                            &mut targets,
                            self.stored_view_targets(
                                machine,
                                captured,
                                (&location, element),
                                origin,
                                suffix,
                                depth,
                            )?,
                        );
                    }
                    return Some(targets);
                }
                let mut steps = Vec::with_capacity(1 + suffix.len());
                steps.push(DescriptorContentsStep::any_element(element));
                steps.extend_from_slice(suffix);
                let state = self.live_state(machine, state, depth)?;
                let _live = depth.capture(None);
                return self.contents_targets_at(machine, state, &location, &steps, depth, None);
            }
            Origin::Incoming(location) => Some(DescriptorContentsQuery::from_location(&location)),
            Origin::IncomingContents(query, projection) if projection == Projection::new(&[]) => {
                Some(query)
            }
            Origin::IncomingContents(query, projection) => {
                if state.contents_invalidated {
                    return None;
                }
                let (_, _, root_type) = self.parameter(machine, query.root)?;
                let base_type = query.selected_type_indexed(&self.type_index, root_type)??;
                let raw_path = projection
                    .captured_window_or_storage_address(|at| machine.flow.contains_key(&at))?;
                let path = view_backing_path(&raw_path);
                let mut backing_steps =
                    crate::descriptors::descriptor_results::contents::descriptor_contents_query_indexed(
                        &self.type_index,
                        query.root,
                        base_type,
                        path,
                        None,
                    )?
                    .steps;
                backing_steps.reserve(1 + suffix.len());
                backing_steps.push(DescriptorContentsStep::any_element(element));
                backing_steps.extend_from_slice(suffix);
                let state = self.live_state(machine, state, depth)?;
                let _live = depth.capture(None);
                return self.incoming_targets_at(
                    machine,
                    state,
                    query,
                    base_type,
                    &backing_steps,
                    depth,
                );
            }
            Origin::CapturedStorage(_) => return None,
            Origin::Backing(DescriptorCallOrigin::Argument { source, projection }) => {
                if projection.indirect
                    || projection.is_native_enclosing_storage()
                    || projection.is_within_region_enclosing_storage()
                    || projection.is_resident_extent_view()
                {
                    return None;
                }
                let root_type = *machine.place_types.get(&source)?;
                if self.is_descriptor(root_type)
                    && projection.path.is_empty()
                    && self.parameter(machine, source).is_some()
                {
                    Some(DescriptorContentsQuery::from_location(
                        &DescriptorLocation::whole(source),
                    ))
                } else {
                    let raw_path = if projection.exact && projection.captured_at.is_none() {
                        std::borrow::Cow::Borrowed(projection.path.as_slice())
                    } else {
                        projection.captured_window_or_storage_address(|at| {
                            machine.flow.contains_key(&at)
                        })?
                    };
                    let path = view_backing_path(&raw_path);
                    let mut backing =
                        crate::descriptors::descriptor_results::contents::descriptor_contents_query_indexed(
                            &self.type_index,
                            source,
                            root_type,
                            path,
                            None,
                        )?;
                    backing.steps.reserve(1 + suffix.len());
                    backing
                        .steps
                        .push(DescriptorContentsStep::any_element(element));
                    backing.steps.extend_from_slice(suffix);
                    backing.validate_indexed(&self.type_index, root_type)?;
                    return self.contents_targets_at(
                        machine,
                        state,
                        &DescriptorLocation::whole(source),
                        &backing.steps,
                        depth,
                        None,
                    );
                }
            }
            _ => return None,
        };
        let mut incoming = incoming?;
        incoming
            .steps
            .push(DescriptorContentsStep::any_element(element));
        let state = self.live_state(machine, state, depth)?;
        let _live = depth.capture(None);
        self.incoming_targets_at(machine, state, incoming, element, suffix, depth)
    }

    pub(crate) fn transfer_contents(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        after: &mut State,
        transfers: &[DescriptorContentsTransfer],
        derivations: &[(DescriptorLocation, DescriptorLocation)],
        reads: &DescriptorReadDepth<'_>,
    ) {
        if transfers.is_empty() {
            return;
        }
        let mut replacements = PayloadReplacementMap::new();
        for transfer in transfers {
            if transfer.removes_source
                && self
                    .contents_targets_with_depth(machine, before, &transfer.source, reads)
                    .is_none()
            {
                after.contents_invalidated = true;
            }
            let incoming = self.read_contents_with_depth(machine, before, &transfer.source, reads);
            if self
                .contents_replacements_with_depth(
                    machine,
                    before,
                    &transfer.destination,
                    incoming,
                    &mut replacements,
                    reads,
                )
                .is_none()
            {
                after.contents_invalidated = true;
            }
        }
        omit_redundant_replacements(&mut replacements, after, transfers, derivations);
        Self::install_contents(after, replacements);
    }

    #[cfg(test)]
    pub(crate) fn contents_replacements(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        query: &DescriptorContentsQuery,
        incoming: Value,
        replacements: &mut PayloadReplacementMap,
    ) -> Option<()> {
        self.contents_replacements_with_depth(
            machine,
            before,
            query,
            incoming,
            replacements,
            &DescriptorReadDepth::at(machine, before, None),
        )
    }

    /// Resolve validated captured-storage origins (from a `Projected` or
    /// `Alternatives` `StorageResolution`) into canonical payload targets so
    /// writes through borrowed element or family addresses update both local
    /// aliased slots and caller `state.contents` stored effects.
    pub(crate) fn storage_family_targets(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        origins: &[DescriptorCallOrigin],
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<PayloadTargetSet> {
        self.storage_family_contents_targets(machine, state, origins, &[], depth)
    }

    fn storage_family_contents_targets(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        origins: &[DescriptorCallOrigin],
        suffix: &[DescriptorContentsStep],
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<PayloadTargetSet> {
        let _read = depth.enter()?;
        let mut targets = PayloadTargetSet::new();
        for origin in origins {
            let DescriptorCallOrigin::Argument { source, projection } = origin else {
                return None;
            };
            if projection.indirect
                || projection.is_native_enclosing_storage()
                || projection.is_within_region_enclosing_storage()
                || projection.is_resident_extent_view()
            {
                return None;
            }
            let mut path = match projection
                .validate_captured_storage_address(|at| machine.flow.contains_key(&at))
            {
                Ok(Some(path)) => path,
                Ok(None) => {
                    let (path, window_depth) = projection.captured_window_carrier_path()?;
                    if !matches!(
                        path.get(window_depth),
                        Some(StructuralPathSegment::RuntimeIndex { .. })
                    ) {
                        return None;
                    }
                    path
                }
                Err(_) => return None,
            };
            let path = collapse_fixed_ranges(&mut path)?;
            let root_type = *machine.place_types.get(source)?;
            let mut query =
                crate::descriptors::descriptor_results::contents::descriptor_contents_query_indexed(
                    &self.type_index,
                    *source,
                    root_type,
                    path,
                    None,
                )?;
            query.steps.extend_from_slice(suffix);
            let origin_targets = self.contents_targets_with_depth(machine, state, &query, depth)?;
            if origin_targets.is_empty() || has_frozen_target(&origin_targets) {
                return None;
            }
            extend_sorted_targets(&mut targets, origin_targets);
        }
        (!targets.is_empty()).then_some(targets)
    }

    pub(crate) fn contents_replacements_with_depth(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        query: &DescriptorContentsQuery,
        incoming: Value,
        replacements: &mut PayloadReplacementMap,
        reads: &DescriptorReadDepth<'_>,
    ) -> Option<()> {
        let targets = self.contents_targets_with_depth(machine, before, query, reads)?;
        self.apply_target_replacements(machine, before, targets, incoming, replacements, reads)
    }

    pub(crate) fn apply_target_replacements(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        targets: PayloadTargetSet,
        incoming: Value,
        replacements: &mut PayloadReplacementMap,
        reads: &DescriptorReadDepth<'_>,
    ) -> Option<()> {
        merge_target_replacements(targets, incoming, replacements, |target| match target {
            DescriptorPayloadTarget::Storage { location, .. } => {
                self.read_with_depth(machine, before, location, reads)
            }
            DescriptorPayloadTarget::Incoming(query) => before.incoming_contents(query),
        })
    }

    pub(crate) fn install_contents(state: &mut State, replacements: PayloadReplacementMap) {
        if replacements.is_empty() {
            return;
        }
        let single = replacements.len() == 1;
        let mut live = replacements
            .into_iter()
            .filter_map(|(target, value)| match target {
                DescriptorPayloadTarget::Storage {
                    location,
                    completed: None,
                } => Some((location, value)),
                DescriptorPayloadTarget::Storage {
                    completed: Some(_), ..
                } => {
                    state.contents_invalidated = true;
                    None
                }
                DescriptorPayloadTarget::Incoming(query) => {
                    state.contents_mut().insert(query, value);
                    None
                }
            });
        if single {
            if let Some((location, value)) = live.next() {
                state.slots_mut().replace_subtree(location, value);
            }
            return;
        }

        // Consume the owned rows so the live projection can reuse their buffer.
        // Sorted maps stay ordered. Raw batches keep their last write per key.
        let mut updates = live.collect::<Vec<_>>();
        if !updates.is_empty() {
            super::location_map::sort_and_dedup_last_wins(&mut updates);
            state.slots_mut().replace_subtrees_sorted(updates);
        }
    }

    pub(crate) fn actual_contents(
        &self,
        machine: &DescriptorMachine,
        call: &DescriptorInvocation,
        parameter: usize,
        steps: &[DescriptorContentsStep],
    ) -> Option<DescriptorContentsQuery> {
        let actuals = call.actual_inputs();
        let query =
            DescriptorContentsQuery::from_location(actuals.arguments.get(parameter)?.as_ref()?);
        self.extend_actual_contents(machine, actuals, query, steps)
    }

    pub(crate) fn extend_actual_contents(
        &self,
        machine: &DescriptorMachine,
        actuals: DescriptorActualInputs<'_>,
        mut query: DescriptorContentsQuery,
        steps: &[DescriptorContentsStep],
    ) -> Option<DescriptorContentsQuery> {
        if !steps.iter().any(|step| {
            matches!(
                step,
                DescriptorContentsStep::Element {
                    selector: Some(_),
                    ..
                }
            )
        }) {
            query.steps.extend_from_slice(steps);
            return Some(query);
        }
        let mut carrier = *machine.place_types.get(&query.root)?;
        let mut path = Vec::with_capacity(query.steps.len());
        for step in &query.steps {
            match step {
                DescriptorContentsStep::Address(segment) => path.push(*segment),
                DescriptorContentsStep::Element { element, .. } => {
                    carrier = *element;
                    path.clear();
                }
            }
        }
        for step in steps {
            match step {
                DescriptorContentsStep::Address(segment) => {
                    path.push(*segment);
                    query.steps.push(step.clone());
                }
                DescriptorContentsStep::Element { element, selector } => {
                    let selected = self.type_index.descriptor_location_type(carrier, &path)?;
                    let shape = &self.type_index.find(selected)?.shape;
                    let term = selector.as_ref().and_then(|selector| {
                        crate::substitution::substitute_bound_scalar_term(
                            selector,
                            actuals.scalar_arguments,
                        )
                    });
                    let index = super::inline_selected_index(shape, term.as_ref());
                    query.steps.push(match index {
                        Some(index) => DescriptorContentsStep::Address(
                            DescriptorPathSegment::FixedIndex(index),
                        ),
                        None => DescriptorContentsStep::Element {
                            element: *element,
                            selector: term
                                .filter(|term| term.integer_value().is_none())
                                .map(std::sync::Arc::new),
                        },
                    });
                    carrier = *element;
                    path.clear();
                }
            }
        }
        Some(query)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BlockId, PlaceId};

    #[test]
    fn view_backing_omits_only_the_last_range() {
        use StructuralPathSegment::{FixedIndex, FixedRange};
        let path = [
            FixedRange { start: 2, end: 8 },
            FixedIndex(3),
            FixedRange { start: 0, end: 4 },
            FixedRange { start: 1, end: 2 },
        ];
        assert_eq!(view_backing_path(&[]), &[]);
        assert_eq!(view_backing_path(&path[..1]), &[]);
        assert_eq!(view_backing_path(&path[..2]), &path[..2]);
        assert_eq!(view_backing_path(&path[..3]), &path[..2]);
        assert_eq!(view_backing_path(&path), &path[..3]);
    }

    #[test]
    fn fixed_ranges_translate_only_the_next_index_and_keep_runtime_evidence() {
        use StructuralPathSegment::{FixedIndex, FixedRange, Referent, RuntimeIndex};
        use semantic_vocabulary::{ObligationId, ValueId};
        let runtime = RuntimeIndex {
            index: ValueId::new(9).unwrap(),
            obligation: ObligationId::new(7).unwrap(),
        };
        let mut path = [
            Referent,
            FixedRange { start: 2, end: 8 },
            FixedRange { start: 1, end: 5 },
            FixedIndex(2),
            FixedIndex(4),
            FixedRange { start: 7, end: 7 },
            runtime.clone(),
            Referent,
            FixedRange {
                start: u64::MAX - 5,
                end: u64::MAX,
            },
            FixedRange { start: 1, end: 5 },
            FixedIndex(3),
            FixedIndex(u64::MAX),
            FixedRange { start: 1, end: 4 },
            runtime.clone(),
            FixedIndex(9),
        ];
        let expected = [
            Referent,
            FixedIndex(5),
            FixedIndex(4),
            runtime.clone(),
            Referent,
            FixedIndex(u64::MAX - 1),
            FixedIndex(u64::MAX),
            runtime,
            FixedIndex(9),
        ];
        assert_eq!(collapse_fixed_ranges(&mut path), Some(expected.as_slice()));
        assert_eq!(collapse_fixed_ranges(&mut []), Some([].as_slice()));
        let mut plain = [Referent, FixedIndex(u64::MAX)];
        assert_eq!(
            collapse_fixed_ranges(&mut plain),
            Some([Referent, FixedIndex(u64::MAX)].as_slice())
        );
    }

    #[test]
    fn fixed_ranges_reject_missing_indices_and_out_of_bounds_steps() {
        use StructuralPathSegment::{FixedIndex, FixedRange, Referent};
        let range = || FixedRange { start: 2, end: 8 };
        for mut path in [
            vec![range()],
            vec![range(), Referent],
            vec![range(), FixedIndex(6)],
            vec![range(), FixedIndex(u64::MAX)],
            vec![FixedRange { start: 3, end: 2 }, FixedIndex(0)],
            vec![FixedRange { start: 2, end: 2 }, FixedIndex(0)],
            vec![range(), FixedRange { start: 1, end: 7 }, FixedIndex(0)],
            vec![range(), FixedRange { start: 1, end: 5 }, FixedIndex(4)],
        ] {
            assert!(collapse_fixed_ranges(&mut path).is_none());
        }
    }

    fn result_slot(origins: Vec<DescriptorStoredOrigin>) -> DescriptorResultSlot {
        DescriptorResultSlot {
            path: Vec::new(),
            origins,
        }
    }

    fn carried(slots: Vec<DescriptorResultSlot>) -> DescriptorStoredOrigin {
        DescriptorStoredOrigin::Carried {
            element: StructuralTypeId::new(1).unwrap(),
            elements: vec![slots],
        }
    }

    #[test]
    fn roster_element_path_checks_the_extent_and_type_of_every_alternative() {
        let element = StructuralTypeId::new(1).unwrap();
        let view = StructuralTypeId::new(2).unwrap();
        let types = [StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: view,
            identity: terminal_psi::TerminalIdentityIndex(2),
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::ElementView {
                element,
                access: None,
            },
            scalar_restriction: None,
        }];
        let select = |slot: &DescriptorResultSlot, ordinal| {
            DescriptorResultSlot::element_path(
                &types,
                (view, std::slice::from_ref(slot)),
                &[DescriptorPathSegment::FixedIndex(ordinal)],
            )
            .and_then(|(_, tip)| tip)
        };
        let mut roster = result_slot(Vec::new());
        assert_eq!(select(&roster, 0), None);
        roster.origins.push(DescriptorStoredOrigin::Carried {
            element,
            elements: vec![Vec::new(), Vec::new()],
        });
        assert_eq!(select(&roster, 1), Some(element));
        assert_eq!(select(&roster, 2), None);
        assert_eq!(select(&roster, u64::MAX), None);
        roster.origins.push(carried(Vec::new()));
        assert_eq!(select(&roster, 0), Some(element));
        assert_eq!(select(&roster, 1), None);
        for invalid in [
            DescriptorStoredOrigin::Empty,
            DescriptorStoredOrigin::Carried {
                element,
                elements: Vec::new(),
            },
            DescriptorStoredOrigin::Carried {
                element: view,
                elements: vec![Vec::new()],
            },
        ] {
            roster.origins.push(invalid);
            assert_eq!(select(&roster, 0), None);
            roster.origins.pop();
        }
    }

    #[test]
    fn nested_element_selection_distinguishes_no_origins_from_an_empty_origin() {
        let element = StructuralTypeId::new(1).unwrap();
        let path = [DescriptorPathSegment::FixedIndex(0)];
        let selected = carried(vec![result_slot(vec![carried(Vec::new())])]);
        let mut roster = result_slot(vec![selected; 9]);
        roster.origins.push(carried(vec![result_slot(Vec::new())]));
        assert!(roster.has_roster_element_at(&path, element, 0));
        assert!(!roster.has_roster_element_at(&path, element, 1));
        roster.origins.push(carried(vec![result_slot(vec![
            DescriptorStoredOrigin::Empty,
        ])]));
        assert!(roster.has_roster_origins_at(&path));
        assert!(!roster.has_roster_element_at(&path, element, 0));
    }

    #[test]
    fn roster_validation_distinguishes_absent_empty_and_unrelated_origins() {
        let missing = result_slot(Vec::new());
        assert_eq!(missing.origins_at(&[]).unwrap().len(), 0);
        assert!(!missing.has_roster_origins_at(&[]));
        let mut roster = result_slot(vec![DescriptorStoredOrigin::Empty]);
        assert!(roster.has_roster_origins_at(&[]));
        roster.origins.extend((0..8).map(|_| carried(Vec::new())));
        assert!(roster.has_roster_origins_at(&[]));
        roster.origins.push(DescriptorStoredOrigin::IncomingSlot {
            position: 0,
            path: Vec::new(),
        });
        assert!(!roster.has_roster_origins_at(&[]));
        assert_eq!(roster.origins_at(&[]).unwrap().len(), 10);
    }

    #[test]
    fn result_slot_matching_agrees_with_linear_search_for_sparse_rosters() {
        use DescriptorPathSegment::FixedIndex;

        // All subsets of the paths through depth two, including the root.
        // Deeper queries exercise gaps between siblings and missing parents.
        let paths = [
            vec![],
            vec![FixedIndex(0)],
            vec![FixedIndex(0), FixedIndex(0)],
            vec![FixedIndex(0), FixedIndex(u64::MAX)],
            vec![FixedIndex(u64::MAX)],
            vec![FixedIndex(u64::MAX), FixedIndex(0)],
            vec![FixedIndex(u64::MAX), FixedIndex(u64::MAX)],
        ];
        for mask in 0..(1 << paths.len()) {
            let slots: Vec<_> = paths
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .map(|(_, path)| DescriptorResultSlot {
                    path: path.clone(),
                    origins: Vec::new(),
                })
                .collect();
            for first in [0, 1, u64::MAX] {
                for second in [0, 1, u64::MAX] {
                    let query = [FixedIndex(first), FixedIndex(second), FixedIndex(7)];
                    for length in 0..=query.len() {
                        let path = &query[..length];
                        let expected = slots
                            .iter()
                            .filter(|slot| path.starts_with(&slot.path))
                            .max_by_key(|slot| slot.path.len());
                        let actual = DescriptorResultSlot::matching(&slots, path);
                        assert_eq!(
                            actual.map(std::ptr::from_ref),
                            expected.map(std::ptr::from_ref),
                            "mask {mask}, first {first}, second {second}, length {length}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn indexed_rosters_select_the_longest_recorded_prefix() {
        let index = DescriptorPathSegment::FixedIndex(0);
        let referent = DescriptorPathSegment::Referent;
        let mut selected = result_slot(vec![DescriptorStoredOrigin::Empty]);
        selected.path.push(referent);
        let roster = result_slot(vec![carried(vec![result_slot(Vec::new()), selected])]);
        assert!(roster.has_roster_origins_at(&[index, referent]));
        let origins = roster.origins_at(&[index, referent]).unwrap();
        assert!(origins.into_iter().eq([&DescriptorStoredOrigin::Empty]));
        assert!(!roster.has_roster_origins_at(&[index]));
        assert!(roster.origins_at(&[index]).is_none());
    }

    #[test]
    fn selected_origins_preserve_duplicates_across_nonempty_leaves() {
        let incoming = |position| DescriptorStoredOrigin::IncomingSlot {
            position,
            path: Vec::new(),
        };
        let leaf = |positions: &[usize]| {
            carried(vec![result_slot(
                positions.iter().copied().map(incoming).collect(),
            )])
        };
        let index = DescriptorPathSegment::FixedIndex(0);
        let mut roster = result_slot(vec![leaf(&[]), leaf(&[7, 2, 7]), leaf(&[])]);
        let selected = roster.origins_at(&[index]).unwrap();
        assert_eq!(selected.len(), 3);
        assert!(
            selected
                .into_iter()
                .eq([&incoming(7), &incoming(2), &incoming(7)])
        );

        roster
            .origins
            .extend([leaf(&[7]), leaf(&[4, 1]), leaf(&[])]);
        let selected = roster.origins_at(&[index]).unwrap();
        let expected = [7, 2, 7, 7, 4, 1].map(incoming);
        assert_eq!(selected.len(), expected.len());
        assert!(selected.into_iter().eq(&expected));
        let exact = roster.origins_at(&[]).unwrap();
        assert!(exact.into_iter().eq(&roster.origins));
        roster.origins.push(carried(Vec::new()));
        assert!(roster.origins_at(&[index]).is_none());
    }

    #[test]
    fn indexed_rosters_keep_origin_order_and_validate_every_branch() {
        let index = DescriptorPathSegment::FixedIndex(0);
        let empty_leaf = carried(vec![result_slot(Vec::new())]);
        let explicit_empty = carried(vec![result_slot(vec![DescriptorStoredOrigin::Empty])]);
        let nested = carried(vec![result_slot(vec![carried(Vec::new())])]);
        let mut roster = result_slot(vec![empty_leaf.clone(), explicit_empty.clone(), nested]);
        assert!(roster.has_roster_origins_at(&[index]));
        let origins = roster.origins_at(&[index]).unwrap();
        assert_eq!(origins.len(), 2);
        let mut selected = origins.into_iter();
        assert!(matches!(
            selected.next(),
            Some(DescriptorStoredOrigin::Empty)
        ));
        assert!(matches!(
            selected.next(),
            Some(DescriptorStoredOrigin::Carried { .. })
        ));
        assert!(selected.next().is_none());
        assert!(
            roster
                .origins_at(&[DescriptorPathSegment::FixedIndex(1)])
                .is_none()
        );
        assert!(
            roster
                .origins_at(&[DescriptorPathSegment::Referent])
                .is_none()
        );
        roster.origins.push(DescriptorStoredOrigin::Empty);
        assert!(roster.origins_at(&[index]).is_none());
        assert!(!roster.has_roster_origins_at(&[index]));

        // A successful first branch cannot mask a later indexed
        // selection that found no origins at its own level.
        let nested = result_slot(vec![
            carried(vec![result_slot(vec![explicit_empty])]),
            carried(vec![result_slot(vec![empty_leaf])]),
        ]);
        assert!(nested.origins_at(&[index, index]).is_none());
        assert!(!nested.has_roster_origins_at(&[index, index]));
    }

    #[test]
    fn empty_and_frozen_target_sets_reject_the_whole_write() {
        let location = |root| DescriptorLocation::whole(PlaceId::new(root).unwrap());
        let existing = (
            DescriptorPayloadTarget::current(location(1)),
            Some(OriginSet::new()),
        );
        let mut replacements = vec![existing.clone()];
        let mut targets: PayloadTargetSet = (1..=9)
            .map(|root| DescriptorPayloadTarget::current(location(root)))
            .collect();
        targets.push(DescriptorPayloadTarget::Storage {
            location: location(9),
            completed: Some((MachineId::new(1).unwrap(), (BlockId::new(1).unwrap(), 0))),
        });
        for invalid in [Vec::new(), targets] {
            assert_eq!(
                merge_target_replacements(
                    invalid,
                    Some(OriginSet::new()),
                    &mut replacements,
                    |_| panic!("rejected write read a target")
                ),
                None
            );
            assert_eq!(replacements, std::slice::from_ref(&existing));
        }
    }

    #[test]
    fn only_single_live_or_symbolic_writes_discard_previous_origins() {
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarTerm, ScalarType, ValueId};
        let location = |root| DescriptorLocation::whole(PlaceId::new(root).unwrap());
        let live = DescriptorPayloadTarget::current(location(1));
        let fixed =
            DescriptorPayloadTarget::Incoming(DescriptorContentsQuery::from_location(&location(1)));
        let symbolic = DescriptorPayloadTarget::Incoming(DescriptorContentsQuery {
            root: location(1).root,
            steps: vec![DescriptorContentsStep::Element {
                element: StructuralTypeId::new(1).unwrap(),
                selector: Some(std::sync::Arc::new(ScalarTerm::value(
                    ValueId::new(1).unwrap(),
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
                ))),
            }],
        });
        let incoming = Some(OriginSet::singleton(Origin::Storage(location(2))));
        let old = Origin::Storage(location(3));
        let joined = Some(OriginSet::from([Origin::Storage(location(2)), old.clone()]));
        for target in [live.clone(), symbolic.clone()] {
            let mut replacements = Vec::new();
            merge_target_replacements(
                vec![target.clone()],
                incoming.clone(),
                &mut replacements,
                |_| panic!("strong write read previous origins"),
            )
            .unwrap();
            assert_eq!(replacements, [(target, incoming.clone())]);
        }
        for targets in [vec![fixed], vec![live, symbolic]] {
            let mut replacements = Vec::new();
            merge_target_replacements(targets.clone(), incoming.clone(), &mut replacements, |_| {
                Some(OriginSet::singleton(old.clone()))
            })
            .unwrap();
            assert_eq!(replacements.len(), targets.len());
            for (target, replacement) in targets.iter().zip(&replacements) {
                assert_eq!(&replacement.0, target);
                assert_eq!(replacement.1, joined);
            }
            merge_target_replacements(targets, None, &mut replacements, |_| {
                panic!("unknown write read previous origins")
            })
            .unwrap();
            assert!(replacements.iter().all(|(_, value)| value.is_none()));
        }
    }

    #[test]
    fn installation_routes_only_live_storage_to_slots() {
        let root = DescriptorLocation::whole(PlaceId::new(1).unwrap());
        let child = DescriptorLocation {
            root: root.root,
            path: vec![DescriptorPathSegment::FixedIndex(2)],
        };
        let query = DescriptorContentsQuery::from_location(&root);
        let frozen = DescriptorPayloadTarget::Storage {
            location: root.clone(),
            completed: Some((MachineId::new(1).unwrap(), (BlockId::new(1).unwrap(), 0))),
        };
        let old = Some(OriginSet::singleton(Origin::Storage(child.clone())));
        let empty = Some(OriginSet::new());
        let mut before = State::default();
        before.slots_mut().insert(root.clone(), old.clone());
        before.slots_mut().insert(child.clone(), old.clone());
        before.contents_mut().insert(query.clone(), old.clone());

        let mut after = before.clone();
        DescriptorDataflow::install_contents(&mut after, Vec::new());
        assert!(after == before);
        DescriptorDataflow::install_contents(&mut after, vec![(frozen.clone(), None)]);
        assert!(after.contents_invalidated);
        assert!(std::sync::Arc::ptr_eq(&before.slots, &after.slots));
        assert!(std::sync::Arc::ptr_eq(&before.contents, &after.contents));

        let incoming = DescriptorPayloadTarget::Incoming(query.clone());
        DescriptorDataflow::install_contents(&mut after, vec![(incoming.clone(), None)]);
        assert_eq!(after.contents.get(&query), Some(&None));
        assert!(std::sync::Arc::ptr_eq(&before.slots, &after.slots));
        let live = DescriptorPayloadTarget::current(root.clone());
        DescriptorDataflow::install_contents(&mut after, vec![(live.clone(), empty.clone())]);
        assert_eq!(after.slots.get(&root), Some(&empty));
        assert!(after.slots.get(&child).is_none());
        assert!(after.contents_invalidated);

        let mut mixed = before.clone();
        DescriptorDataflow::install_contents(
            &mut mixed,
            vec![
                (live, None),
                (frozen, old.clone()),
                (
                    DescriptorPayloadTarget::current(child.clone()),
                    empty.clone(),
                ),
                (incoming, empty.clone()),
            ],
        );
        assert!(mixed.contents_invalidated);
        assert_eq!(mixed.slots.get(&root), Some(&None));
        assert_eq!(mixed.slots.get(&child), Some(&empty));
        assert_eq!(mixed.contents.get(&query), Some(&empty));
        assert_eq!(before.slots.get(&child), Some(&old));
        assert_eq!(before.contents.get(&query), Some(&old));
        assert!(!before.contents_invalidated);
    }

    #[test]
    fn installation_orders_raw_storage_and_keeps_the_last_write() {
        let root = DescriptorLocation::whole(PlaceId::new(1).unwrap());
        let child = |index| DescriptorLocation {
            root: root.root,
            path: vec![DescriptorPathSegment::FixedIndex(index)],
        };
        let mut replacements = PayloadReplacementMap::with_capacity(19);
        for index in (0..17).rev() {
            replacements.push((DescriptorPayloadTarget::current(child(index)), None));
        }
        let empty = Some(OriginSet::new());
        replacements.push((
            DescriptorPayloadTarget::current(root.clone()),
            empty.clone(),
        ));
        replacements.push((DescriptorPayloadTarget::current(child(5)), empty.clone()));
        let mut state = State::default();
        DescriptorDataflow::install_contents(&mut state, replacements);
        assert_eq!(state.slots.get(&root), Some(&empty));
        for index in 0..17 {
            let expected = if index == 5 { &empty } else { &None };
            assert_eq!(state.slots.get(&child(index)), Some(expected));
        }
        assert!(state.contents.is_empty());
        assert!(!state.contents_invalidated);
    }

    #[test]
    fn replacements_unite_known_origins_and_keep_unknown_until_overwritten() {
        let location = |root| DescriptorLocation::whole(PlaceId::new(root).unwrap());
        let origin = |root| Origin::Storage(location(root));
        let live = DescriptorPayloadTarget::current(location(1));
        let incoming =
            DescriptorPayloadTarget::Incoming(DescriptorContentsQuery::from_location(&location(1)));
        let mut replacements = PayloadReplacementMap::new();
        merge_replacement(&mut replacements, incoming.clone(), Some(OriginSet::new()));
        merge_replacement(
            &mut replacements,
            live.clone(),
            Some(OriginSet::from([origin(1), origin(3)])),
        );
        merge_replacement(
            &mut replacements,
            live.clone(),
            Some(OriginSet::from([origin(2), origin(3)])),
        );
        assert_eq!(
            replacements[0].1,
            Some(OriginSet::from([origin(1), origin(2), origin(3)]))
        );
        merge_replacement(&mut replacements, live.clone(), None);
        merge_replacement(
            &mut replacements,
            live.clone(),
            Some(OriginSet::singleton(origin(4))),
        );
        assert_eq!(replacements[0].1, None);
        let replacement = Some(OriginSet::singleton(origin(5)));
        insert_replacement(&mut replacements, live.clone(), replacement.clone());
        assert_eq!(
            replacements,
            [(live, replacement), (incoming, Some(OriginSet::new()))]
        );
    }

    #[test]
    fn transfer_path_order_matches_owned_locations_and_excludes_selectors() {
        let root = PlaceId::new(1).unwrap();
        let locations = [
            DescriptorLocation::whole(root),
            DescriptorLocation {
                root,
                path: vec![DescriptorPathSegment::FixedIndex(2)],
            },
            DescriptorLocation {
                root,
                path: vec![
                    DescriptorPathSegment::FixedIndex(2),
                    DescriptorPathSegment::FixedIndex(3),
                ],
            },
            DescriptorLocation {
                root,
                path: vec![DescriptorPathSegment::FixedIndex(4)],
            },
            DescriptorLocation::whole(PlaceId::new(2).unwrap()),
        ];
        for expected in &locations {
            let mut query = DescriptorContentsQuery::from_location(expected);
            for location in &locations {
                assert_eq!(
                    compare_transfer_location(location, &query),
                    location.cmp(expected)
                );
            }
            query.steps.push(DescriptorContentsStep::any_element(
                StructuralTypeId::new(1).unwrap(),
            ));
            for location in &locations {
                assert!(!compare_transfer_location(location, &query).is_eq());
            }
        }
    }

    #[test]
    fn only_matching_nonempty_derived_replacements_are_redundant() {
        let source = DescriptorLocation {
            root: PlaceId::new(1).unwrap(),
            path: vec![DescriptorPathSegment::FixedIndex(2)],
        };
        let destination = DescriptorLocation {
            root: PlaceId::new(2).unwrap(),
            path: vec![DescriptorPathSegment::FixedIndex(3)],
        };
        let transfer = DescriptorContentsTransfer {
            source: DescriptorContentsQuery::from_location(&source),
            destination: DescriptorContentsQuery::from_location(&destination),
            removes_source: false,
        };
        let transfers = [transfer];
        let matching = (source.clone(), destination.clone());
        let other = (destination.clone(), source.clone());
        let installed = Some(OriginSet::singleton(Origin::Storage(source)));
        let mut after = State::default();
        after
            .slots_mut()
            .insert(destination.clone(), installed.clone());
        let target = DescriptorPayloadTarget::current(destination.clone());
        for derivations in [
            vec![matching.clone()],
            vec![other.clone(), matching.clone()],
        ] {
            let mut replacements = vec![(target.clone(), installed.clone())];
            omit_redundant_replacements(
                &mut replacements,
                &after,
                &transfers,
                std::slice::from_ref(&other),
            );
            assert_eq!(replacements.len(), 1);
            omit_redundant_replacements(&mut replacements, &after, &transfers, &derivations);
            assert!(replacements.is_empty());
            let protected = [
                (
                    DescriptorPayloadTarget::Storage {
                        location: destination.clone(),
                        completed: Some((
                            MachineId::new(1).unwrap(),
                            (BlockId::new(1).unwrap(), 1),
                        )),
                    },
                    installed.clone(),
                ),
                (
                    DescriptorPayloadTarget::Incoming(DescriptorContentsQuery::from_location(
                        &destination,
                    )),
                    installed.clone(),
                ),
            ];
            let mut replacements = protected.to_vec();
            omit_redundant_replacements(&mut replacements, &after, &transfers, &derivations);
            assert_eq!(replacements, protected);
            for value in [
                None,
                Some(OriginSet::new()),
                Some(OriginSet::singleton(Origin::Storage(other.0.clone()))),
            ] {
                let mut replacements = vec![(target.clone(), value.clone())];
                omit_redundant_replacements(&mut replacements, &after, &transfers, &derivations);
                assert_eq!(replacements, [(target.clone(), value)]);
            }
        }
        after
            .slots_mut()
            .insert(destination, Some(OriginSet::new()));
        let mut empty = vec![(target, Some(OriginSet::new()))];
        omit_redundant_replacements(&mut empty, &after, &transfers, &[matching]);
        assert_eq!(empty.len(), 1);
    }

    #[test]
    fn payload_target_unions_preserve_order_and_distinguish_capture_cuts() {
        let location = DescriptorLocation {
            root: PlaceId::new(1).unwrap(),
            path: vec![DescriptorPathSegment::FixedIndex(2)],
        };
        let frozen = |cut| DescriptorPayloadTarget::Storage {
            location: location.clone(),
            completed: Some((MachineId::new(1).unwrap(), (BlockId::new(1).unwrap(), cut))),
        };
        let targets = [
            DescriptorPayloadTarget::current(DescriptorLocation::whole(location.root)),
            DescriptorPayloadTarget::current(location.clone()),
            frozen(1),
            frozen(2),
            DescriptorPayloadTarget::Incoming(DescriptorContentsQuery::from_location(&location)),
        ];
        let subset = |mask: usize| {
            targets
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .map(|(_, target)| target.clone())
                .collect::<PayloadTargetSet>()
        };
        for previous in 0..1 << targets.len() {
            for incoming in 0..1 << targets.len() {
                let mut actual = subset(previous);
                extend_sorted_targets(&mut actual, subset(incoming));
                assert_eq!(actual, subset(previous | incoming));
            }
        }
    }
}
