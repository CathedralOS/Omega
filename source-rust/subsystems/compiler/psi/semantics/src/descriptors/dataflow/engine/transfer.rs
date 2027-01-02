//! Initial state setup, operation/edge transfers, invocations, and cleanup effects.

use super::super::contents_queries::{PayloadTargetSet, has_frozen_target, merge_replacement};
use super::super::location_map::{LocationId, ValueId as SlotValueId};
use super::super::location_map::{merge_sorted_owned, sort_and_dedup_last_wins};
use super::state::RootStorage;
use super::*;

/// The assignments are sorted and unique. Keep a missing slot even when
/// its incoming value is unknown, since that still creates a new entry.
fn retain_changed_assignments(
    slots: &state::Slots,
    assigned: &mut Vec<(DescriptorLocation, Value)>,
) {
    const DIRECT_LOOKUP_LIMIT: usize = 8;
    if assigned.len() <= DIRECT_LOOKUP_LIMIT {
        assigned.retain(|(location, value)| slots.get(location) != Some(value));
        return;
    }

    let mut retained = 0;
    let mut index = 0;
    while index < assigned.len() {
        let root = assigned[index].0.root;
        // One lookahead selects a linear merge without counting the entire run.
        let scan_root = assigned
            .get(index + DIRECT_LOOKUP_LIMIT)
            .is_some_and(|(location, _)| location.root == root);
        let mut existing = slots.values.rows_for_root(root).peekable();
        let root_absent = existing.peek().is_none();
        while index < assigned.len() && assigned[index].0.root == root {
            let (location, value) = &assigned[index];
            let unchanged = if root_absent {
                false
            } else if scan_root {
                while existing.next_if(|(key, _)| *key < location).is_some() {}
                existing
                    .next_if(|(key, _)| *key == location)
                    .is_some_and(|(_, previous)| previous == value)
            } else {
                slots.get(location) == Some(value)
            };
            if !unchanged {
                if retained != index {
                    assigned.swap(retained, index);
                }
                retained += 1;
            }
            index += 1;
        }
    }
    assigned.truncate(retained);
}

impl<'a> DescriptorDataflow<'a> {
    pub(crate) fn initial(&self, machine: &DescriptorMachine) -> Option<State> {
        if let Some(cell) =
            self.machines
                .entry_state_cell(machine, self.slot_kind, self.types.len())
        {
            let mut initial = cell.get_or_init(|| self.build_initial(machine)).clone()?;
            initial.slots_mut().values.start_analysis();
            return Some(initial);
        }
        self.build_initial(machine)
    }

    /// Allocation-free check that matches `build_initial(machine).is_some()`.
    pub(crate) fn can_build_initial(&self, machine: &DescriptorMachine) -> bool {
        if let Some(cell) =
            self.machines
                .entry_state_cell(machine, self.slot_kind, self.types.len())
            && let Some(cached) = cell.get()
        {
            return cached.is_some();
        }
        machine.places.iter().all(|row| {
            machine
                .place_types
                .get(&row.place)
                .is_some_and(|&structural_type| {
                    self.slot_kind
                        .entry_inventory_template_for_place_indexed(
                            &self.type_index,
                            structural_type,
                            &row.definition,
                        )
                        .is_some()
                })
        })
    }

    fn build_initial(&self, machine: &DescriptorMachine) -> Option<State> {
        let mut independent = Vec::with_capacity(machine.places.len());
        let mut root_entries = Vec::with_capacity(machine.places.len());
        let mut known_values = Vec::new();
        let mut indirect = Vec::new();
        let mut unknown_projected_roots = Vec::new();
        let mut places_strictly_sorted = true;
        let mut previous_place = None;

        for row in &machine.places {
            if previous_place.is_some_and(|previous| previous >= row.place) {
                places_strictly_sorted = false;
            }
            previous_place = Some(row.place);
            let structural_type = *machine.place_types.get(&row.place)?;
            let storage = if !row.definition.has_independent_storage() {
                RootStorage::Dependent
            } else if self
                .type_index
                .find(structural_type)
                .is_some_and(|declaration| {
                    !matches!(declaration.shape, StructuralTypeShape::Reference { .. })
                        && !self.is_descriptor(structural_type)
                })
            {
                RootStorage::DirectFields
            } else {
                RootStorage::DirectRoot
            };
            if storage != RootStorage::Dependent {
                independent.push((row.place, storage));
            }
            let template = self.slot_kind.entry_inventory_template_for_place_indexed(
                &self.type_index,
                structural_type,
                &row.definition,
            )?;
            let whole = root_entries.len();
            root_entries.push((DescriptorLocation::whole(row.place), SlotValueId::UNKNOWN));
            let sorted_non_empty = &template.sorted_non_empty;
            root_entries.reserve(sorted_non_empty.len());
            let mut has_unknown_projected = false;

            let is_initialized_parameter = match row.definition {
                DescriptorDefinition::Parameter {
                    structural_type,
                    access,
                    ..
                } => {
                    !(access == StructuralAccess::WriteOnlyBorrow
                        && self.is_descriptor(structural_type))
                }
                _ => false,
            };

            let all_projected_redirect = storage != RootStorage::DirectFields;
            let check_per_path_redirect = !all_projected_redirect && template.any_path_may_redirect;
            if all_projected_redirect {
                indirect.reserve(
                    sorted_non_empty.len() + usize::from(storage == RootStorage::Dependent),
                );
            }
            // Push the whole root before its sorted non-empty paths so `indirect`
            // stays strictly sorted whenever `machine.places` is strictly ordered.
            if storage == RootStorage::Dependent {
                indirect.push(LocationId::at(whole));
            }

            if is_initialized_parameter
                && let DescriptorDefinition::Parameter {
                    structural_type,
                    access,
                    ..
                } = row.definition
            {
                // Only initialized parameters supply known values. Reserve their
                // inventory here so local-only machines need no value buffer.
                known_values.reserve(1 + sorted_non_empty.len());
                let origin = if (access != StructuralAccess::WriteOnlyBorrow
                    && template.whole_unknown_value)
                    || self
                        .slot_kind
                        .parameter_is_incoming_slot_indexed(&self.type_index, structural_type)
                {
                    Origin::Incoming(DescriptorLocation::whole(row.place))
                } else if self.is_descriptor(structural_type) {
                    Origin::Backing(DescriptorCallOrigin::Argument {
                        source: row.place,
                        projection: Projection::new(&[]),
                    })
                } else {
                    Origin::Storage(DescriptorLocation::whole(row.place))
                };
                root_entries[whole].1 =
                    SlotValueId::append(&mut known_values, Some(OriginSet::singleton(origin)));
                let allow_unknown_value = access != StructuralAccess::WriteOnlyBorrow;
                for entry in sorted_non_empty {
                    let location = DescriptorLocation {
                        root: row.place,
                        path: entry.path.clone(),
                    };
                    if all_projected_redirect
                        || (check_per_path_redirect && entry.path_may_redirect)
                    {
                        indirect.push(LocationId::at(root_entries.len()));
                    }
                    let is_known = match entry.kind {
                        crate::descriptor_lifetimes::locations::InitialSlotKind::Slot => true,
                        crate::descriptor_lifetimes::locations::InitialSlotKind::UnknownValue => {
                            allow_unknown_value
                        }
                        crate::descriptor_lifetimes::locations::InitialSlotKind::UnknownOther => {
                            false
                        }
                    };
                    if is_known {
                        let origin = Origin::Incoming(location.clone());
                        let value = SlotValueId::append(
                            &mut known_values,
                            Some(OriginSet::singleton(origin)),
                        );
                        root_entries.push((location, value));
                    } else {
                        has_unknown_projected = true;
                        root_entries.push((location, SlotValueId::UNKNOWN));
                    }
                }
            } else if !sorted_non_empty.is_empty() {
                has_unknown_projected = true;
                for entry in sorted_non_empty {
                    let slot = DescriptorLocation {
                        root: row.place,
                        path: entry.path.clone(),
                    };
                    if all_projected_redirect
                        || (check_per_path_redirect && entry.path_may_redirect)
                    {
                        indirect.push(LocationId::at(root_entries.len()));
                    }
                    root_entries.push((slot, SlotValueId::UNKNOWN));
                }
            }

            if has_unknown_projected {
                unknown_projected_roots.push(row.place);
            }
        }

        if !places_strictly_sorted {
            independent.sort_unstable_by_key(|&(root, _)| root);
            independent.dedup_by_key(|(root, _)| *root);
            if unknown_projected_roots.len() > 1
                && unknown_projected_roots
                    .windows(2)
                    .any(|pair| pair[0] >= pair[1])
            {
                unknown_projected_roots.sort_unstable();
                unknown_projected_roots.dedup();
            }
        }
        debug_assert!(independent.windows(2).all(|pair| pair[0].0 < pair[1].0));

        debug_assert!(
            unknown_projected_roots
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        );

        let values = LocationMap::from_indexed_entries(root_entries, known_values, None);
        let independent = super::state::IndependentRoots::from_sorted(independent);
        if !places_strictly_sorted {
            // Sorting or coalescing duplicate places changed their dense IDs.
            indirect.clear();
            indirect.extend(
                values
                    .ids()
                    .filter(|&id| independent.may_redirect(values.key(id))),
            );
        }
        let state = State {
            slots: Arc::new(super::state::Slots {
                values,
                alias_index: Some(AliasIndex {
                    independent,
                    indirect: Arc::new(indirect),
                }),
                unknown_projected_roots: Arc::new(unknown_projected_roots),
            }),
            ..State::default()
        };
        Some(state)
    }
    pub(crate) fn project(
        &self,
        machine: &DescriptorMachine,
        value: Value,
        projection: Option<&Projection>,
    ) -> Value {
        let Some(projection) = projection else {
            return value;
        };
        if *projection == Projection::new(&[]) {
            return value;
        }
        // Presenting a view as an array leaves its slot, access and loan
        // unchanged. Only a captured window needs the type at its start.
        if projection.only_presents_array() {
            let present = |origin: &mut DescriptorCallOrigin| {
                if let DescriptorCallOrigin::Argument {
                    projection: address,
                    ..
                } = origin
                    && address.window.is_some()
                {
                    *address = address.then(projection);
                }
            };
            return Some(
                value?
                    .into_iter()
                    .map(|mut origin| {
                        match &mut origin {
                            Origin::Backing(source)
                            | Origin::CapturedStorage(
                                StorageResolution::Projected(source)
                                | StorageResolution::OpaqueProjection(source, _),
                            ) => present(source),
                            Origin::CapturedStorage(
                                StorageResolution::Alternatives(sources)
                                | StorageResolution::OpaqueAlternatives(sources, _),
                            ) => {
                                for source in sources {
                                    present(source);
                                }
                            }
                            Origin::IncomingContents(_, address) if address.window.is_some() => {
                                *address = address.then(projection);
                            }
                            Origin::Provider(_)
                            | Origin::Incoming(_)
                            | Origin::IncomingContents(..)
                            | Origin::ProducedContents(_)
                            | Origin::OwnerBacking(_)
                            | Origin::Storage(_)
                            | Origin::CapturedStorage(_) => {}
                        }
                        origin
                    })
                    .collect(),
            );
        }
        value?
            .into_iter()
            .map(|origin| match origin {
                Origin::OwnerBacking(mut held) => {
                    held.projection = held.projection.then(projection);
                    Some(Origin::OwnerBacking(held))
                }
                Origin::ProducedContents(_) => None,
                Origin::CapturedStorage(account) => {
                    let reason = account.unavailable().or_else(|| {
                        (projection.has_captured_reference_crossing() != Ok(false)).then_some(
                            "projected captured reference crossing needs its actual prestate",
                        )
                    });
                    let origin = account.singular_coordinate()?.origin();
                    let values = self.project(
                        machine,
                        Some(OriginSet::singleton(origin)),
                        Some(projection),
                    )?;
                    let Origin::Backing(origin) = values.into_first()? else {
                        return None;
                    };
                    Some(Origin::CapturedStorage(match reason {
                        Some(reason) => StorageResolution::OpaqueProjection(origin, reason),
                        None => StorageResolution::Projected(origin),
                    }))
                }
                Origin::Storage(location) => {
                    match self.storage_projection(machine, &location)? {
                        DescriptorCallOrigin::Argument {
                            source,
                            projection: prefix,
                        } => {
                            let composed = prefix.then(projection);
                            if composed.exact
                                && !composed.upgraded_mutability
                                && !composed.is_native_enclosing_storage()
                                && !composed.is_resident_extent_view()
                                && !composed.indirect
                                && composed.window.is_none()
                                && composed.captured_at.is_none()
                            {
                                // Exact projections keep their original
                                // storage identity, including any checked
                                // presentation step between its fields.
                                self.type_index
                                    .descriptor_location(
                                        source,
                                        *machine.place_types.get(&source)?,
                                        &composed.path,
                                        None,
                                    )
                                    .map(Origin::Storage)
                            } else {
                                Some(Origin::Backing(DescriptorCallOrigin::Argument {
                                    source,
                                    projection: composed,
                                }))
                            }
                        }
                        _ => None,
                    }
                }
                Origin::Backing(DescriptorCallOrigin::Invocation {
                    carrier_type,
                    projection: prefix,
                }) => Some(Origin::Backing(DescriptorCallOrigin::Invocation {
                    carrier_type,
                    projection: prefix.then(projection),
                })),
                Origin::Provider(mut provider) => {
                    provider.projection = provider.projection.then(projection);
                    Some(Origin::Provider(provider))
                }
                Origin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection: prefix,
                }) => Some(Origin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection: prefix.then(projection),
                })),
                Origin::Backing(DescriptorCallOrigin::AccessFormation {
                    machine,
                    operation,
                    place,
                    carrier,
                    projection: prefix,
                }) => Some(Origin::Backing(DescriptorCallOrigin::AccessFormation {
                    machine,
                    operation,
                    place,
                    carrier,
                    projection: prefix.then(projection),
                })),
                Origin::Backing(DescriptorCallOrigin::NativeAddress {
                    opaque,
                    exact_parameters,
                    parameters,
                    machine,
                    operation,
                    place,
                    carrier,
                    projection: prefix,
                }) => Some(Origin::Backing(DescriptorCallOrigin::NativeAddress {
                    opaque,
                    exact_parameters,
                    parameters,
                    machine,
                    operation,
                    place,
                    carrier,
                    projection: prefix.then(projection),
                })),
                literal @ Origin::Backing(
                    DescriptorCallOrigin::Literal { .. } | DescriptorCallOrigin::Empty,
                ) => Some(literal),
                Origin::Incoming(location) => Some(Origin::IncomingContents(
                    DescriptorContentsQuery::from_location(&location),
                    projection.clone(),
                )),
                Origin::IncomingContents(query, prefix) => {
                    Some(Origin::IncomingContents(query, prefix.then(projection)))
                }
            })
            .collect()
    }
    pub(crate) fn transfer<'locations>(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        definitions: &[DescriptorLocation],
        consumed: &[DescriptorLocation],
        derivations: impl Clone
        + Iterator<
            Item = (
                &'locations DescriptorLocation,
                &'locations DescriptorLocation,
            ),
        >,
        transfer: super::super::case_flow::Transfer<'_>,
        case_storage: &super::super::case_flow::Storage,
    ) -> Option<State> {
        self.transfer_states(
            machine,
            (before, before),
            definitions,
            consumed,
            derivations,
            transfer,
            case_storage,
            &mut Vec::new(),
        )
    }
    pub(crate) fn captured_source_value(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        source: &DescriptorLocation,
        projection: Option<&Projection>,
        reads: &DescriptorReadDepth<'_>,
    ) -> Value {
        let storage = || {
            Some(self.captured_storage_origins(self.resolve_storage(machine, state, source, None)?))
        };
        let Some(projection) = projection else {
            return storage();
        };
        let value_type = self.resolved_location(machine, state, source, reads)?.1?;
        let value = if self.is_descriptor(value_type) {
            let held = self.read_with_depth(machine, state, source, reads);
            // A descriptor in an element of an incoming view, such as
            // `partitions[selected].records`, reads as the entry contents
            // of some element: its contents query cannot name the runtime
            // selector. While those contents are unchanged, the descriptor's
            // own captured address names the same payload and keeps the
            // selector, so an element of it has an exact address.
            let unlocated_entry = !state.contents_invalidated
                && held.as_ref().is_some_and(|origins| {
                    !origins.is_empty()
                        && origins.iter().all(|origin| {
                            matches!(
                                origin,
                                Origin::IncomingContents(query, entry)
                                    if !query.is_exact_location()
                                        && *entry == Projection::new(&[])
                            )
                        })
                });
            if unlocated_entry { storage() } else { held }
        } else {
            storage()
        };
        self.project(machine, value, Some(projection))
    }

    pub(super) fn observed_native_source(
        &self,
        machine: &DescriptorMachine,
        source: &NativeAddressObservation,
        reads: &DescriptorReadDepth<'_>,
    ) -> Value {
        let (state, history) = if let Some((owner, primary)) =
            reads.history.filter(|(owner, _)| owner.id == machine.id)
        {
            let state = primary.get(&source.at)?;
            (state, Some((owner, primary)))
        } else {
            let prepared = self.snapshots.get(&machine.id)?.ready()?;
            let state = prepared.state_at(&source.at)?;
            (
                state,
                Some((machine, HistoryStates::Map(prepared.before.as_ref()))),
            )
        };
        let observed = DescriptorReadDepth {
            history,
            live: Some((machine, state)),
            ..Default::default()
        };
        if source.storage_address {
            let value = self.capture_storage(machine, state, &source.location, &observed);
            self.project(machine, value, source.projection.as_ref())
        } else {
            self.captured_source_value(
                machine,
                state,
                &source.location,
                source.projection.as_ref(),
                &observed,
            )
        }
    }

    /// Capture the address that a reference or inline collection view
    /// borrows. Replacing a resident value never changes that address.
    pub(super) fn capture_storage(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        source: &DescriptorLocation,
        reads: &DescriptorReadDepth<'_>,
    ) -> Value {
        if let Some(carrier) = self.reference_referent_carrier(machine, state, source, reads)? {
            return self.read_with_depth(machine, state, &carrier, reads);
        }
        if matches!(
            machine.place_definition(source.root),
            Some(DescriptorDefinition::Arrival { access })
                if *access != StructuralAccess::Owned
        ) && let Some(origins) = self.read_with_depth(
            machine,
            state,
            &DescriptorLocation::whole(source.root),
            reads,
        ) && !origins.is_empty()
            && origins
                .iter()
                .all(|origin| matches!(origin, Origin::Provider(_)))
        {
            if source.path.is_empty() {
                return Some(origins);
            }
            let suffix = machine.location_path_indexed(&self.type_index, source, None)?;
            return self.project(machine, Some(origins), Some(&Projection::new(&suffix)));
        }
        Some(self.captured_storage_origins(
            self.resolve_storage_with_depth(machine, state, source, reads)?,
        ))
    }

    pub(super) fn location_carries_backing(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        reads: &DescriptorReadDepth<'_>,
    ) -> Option<bool> {
        let (path, endpoint) = self.resolved_location(machine, state, location, reads)?;
        if let Some(endpoint) = endpoint {
            return Some(carries_backing(&self.type_index.find(endpoint)?.shape));
        }
        // Inline scalar and byte-view fields do not need separate type
        // declarations. Only a borrowed view field carries a payload.
        let field = crate::runtime_structural_field(
            &*self.type_index,
            *machine.place_types.get(&location.root)?,
            &path,
        )?;
        Some(
            field
                .field_type
                .byte_sequence_carrier()
                .is_some_and(|carrier| carrier.is_borrowed()),
        )
    }

    fn relative_tracked_slots(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        reads: &DescriptorReadDepth<'_>,
    ) -> Option<crate::borrowed_storage::SegmentPool<DescriptorPathSegment>> {
        let (_, endpoint) = self.resolved_location(machine, state, location, reads)?;
        let mut slots = crate::borrowed_storage::SegmentPool::default();
        if let Some(endpoint) = endpoint {
            let inventory = self.slot_kind.owned_inventory_indexed(
                &self.type_index,
                location.root,
                endpoint,
            )?;
            for slot in inventory.into_observations() {
                slots.push(&slot.path)?;
            }
            return Some(slots);
        }
        if matches!(
            self.slot_kind,
            DescriptorSlotKind::Views | DescriptorSlotKind::BorrowedStorage
        ) && self.location_carries_backing(machine, state, location, reads)?
        {
            slots.push(&[])?;
        }
        Some(slots)
    }

    /// True when `location` is a subfield in `BorrowedStorage` whose static
    /// type holds no borrowed descriptors, unknown descriptor contents, or
    /// erased lifetimes. Writing a plain value into such a subfield cannot
    /// change any descriptor backing, so inserting a `None` tombstone would
    /// only spuriously invalidate inline element queries beneath it.
    fn is_descriptor_free_subfield(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        reads: &DescriptorReadDepth<'_>,
    ) -> bool {
        self.slot_kind == DescriptorSlotKind::BorrowedStorage
            && !location.path.is_empty()
            && self
                .resolved_location(machine, state, location, reads)
                .is_some_and(|(_, endpoint)| match endpoint {
                    Some(ty) => self
                        .slot_kind
                        .owned_inventory_template_indexed(&self.type_index, ty)
                        .is_some_and(|template| {
                            template.slots.is_empty() && template.unknown_contents.is_empty()
                        }),
                    None => {
                        self.location_carries_backing(machine, state, location, reads)
                            == Some(false)
                    }
                })
    }

    fn project_payload_targets(
        targets: &mut PayloadTargetSet,
        relative: &[DescriptorPathSegment],
        remaining_slots: usize,
    ) -> PayloadTargetSet {
        // The final projection owns the original paths, including the
        // common case of a single write at the root.
        let mut extended = if remaining_slots == 0 {
            std::mem::take(targets)
        } else {
            targets.clone()
        };
        if relative.is_empty() {
            return extended;
        }
        for target in &mut extended {
            match target {
                DescriptorPayloadTarget::Storage { location, .. } => {
                    location.path.extend_from_slice(relative);
                }
                DescriptorPayloadTarget::Incoming(query) => {
                    query.steps.extend(
                        relative
                            .iter()
                            .copied()
                            .map(DescriptorContentsStep::Address),
                    );
                }
            }
        }
        if !extended.is_sorted_by(|left, right| left < right) {
            extended.sort_unstable();
            extended.dedup();
        }
        extended
    }

    pub(super) fn transfer_states<'locations>(
        &self,
        machine: &DescriptorMachine,
        states: (&State, &State),
        definitions: &[DescriptorLocation],
        consumed: &[DescriptorLocation],
        derivations: impl Clone
        + Iterator<
            Item = (
                &'locations DescriptorLocation,
                &'locations DescriptorLocation,
            ),
        >,
        transfer: super::super::case_flow::Transfer<'_>,
        case_storage: &super::super::case_flow::Storage,
        assigned: &mut Vec<(DescriptorLocation, Value)>,
    ) -> Option<State> {
        let (before, base) = states;
        if definitions.is_empty() && consumed.is_empty() && derivations.clone().next().is_none() {
            return Some(base.clone());
        }
        let reads = transfer.reads();
        let position = transfer.position();
        let canonical = |location: &DescriptorLocation| {
            if position.is_none() || before.slots.is_direct_storage(location) {
                return Some(TransferDestination::Slot(location.clone()));
            }
            if location.path.last() == Some(&DescriptorPathSegment::UnknownContents) {
                return self
                    .canonical_contents_packet(machine, before, location)
                    .map(TransferDestination::Slot);
            }
            let Some(resolution) = self.resolve_indirect_storage(machine, before, location, None)
            else {
                // Under slot kinds that do not track view descriptors (such as
                // `DescriptorSlotKind::References`), a borrowed block arrival
                // captured from a local view (e.g. an indexed slice element)
                // has no `arrival_backing`. When the written destination itself
                // carries no tracked slots under `self.slot_kind`, the write
                // cannot modify any tracked slot; mark it `UntrackedFamily` so
                // case flow still clears affected case facts conservatively.
                // Any write whose destination carries tracked slots (or whose
                // inventory cannot be enumerated) still fails closed (`None`).
                if !self.slot_kind.tracks_views()
                    && self
                        .relative_tracked_slots(machine, before, location, reads)
                        .is_some_and(|slots| slots.is_empty())
                {
                    return Some(TransferDestination::UntrackedFamily);
                }
                return None;
            };
            match resolution {
                StorageResolution::Unique(slot)
                | StorageResolution::CapturedEntry { location: slot, .. }
                | StorageResolution::OpaqueLocation(slot, _) => {
                    Some(TransferDestination::Slot(slot))
                }
                StorageResolution::Projected(ref origin)
                | StorageResolution::OpaqueProjection(ref origin, _) => {
                    let slot = location.clone();
                    let guest_storage = match origin {
                        DescriptorCallOrigin::Argument { projection, .. } => {
                            !projection.is_native_enclosing_storage()
                                && !projection.is_resident_extent_view()
                        }
                        DescriptorCallOrigin::NativeAddress { .. }
                        | DescriptorCallOrigin::AccessFormation { .. } => false,
                        DescriptorCallOrigin::Invocation { .. }
                        | DescriptorCallOrigin::Empty
                        | DescriptorCallOrigin::Literal { .. } => true,
                    };
                    if !guest_storage {
                        return Some(TransferDestination::Slot(slot));
                    }
                    let relative_slots =
                        self.relative_tracked_slots(machine, before, location, reads);
                    if relative_slots
                        .as_ref()
                        .is_some_and(crate::borrowed_storage::SegmentPool::is_empty)
                    {
                        return Some(TransferDestination::Slot(slot));
                    }
                    // An opaque projection keeps the carrier but cannot establish
                    // the storage targets needed to apply a tracked write.
                    let origins = std::slice::from_ref(origin);
                    if let Some(relative_slots) = relative_slots
                        && resolution.unavailable().is_none()
                        && self.validate_storage_origins(machine, origins).is_ok()
                        && let Some(targets) =
                            self.storage_family_targets(machine, before, origins, reads)
                    {
                        return Some(TransferDestination::ProjectedSlot {
                            slot,
                            targets,
                            relative_slots,
                        });
                    }
                    Some(TransferDestination::UnresolvedProjectedSlot(slot))
                }
                StorageResolution::Alternatives(_) | StorageResolution::OpaqueAlternatives(..) => {
                    let origins = self
                        .checked_storage_family(machine, before, resolution)
                        .ok()?;
                    let relative_slots =
                        self.relative_tracked_slots(machine, before, location, reads)?;
                    if relative_slots.is_empty() {
                        return Some(TransferDestination::UntrackedFamily);
                    }
                    let targets = self.storage_family_targets(machine, before, &origins, reads)?;
                    Some(TransferDestination::TargetFamily {
                        targets,
                        relative_slots,
                    })
                }
            }
        };
        // Moving an owned parameter ends its name for loan liveness, but
        // its entry value stays readable here: no operation reads a moved
        // value, and the machine's summary still reads the parameter at
        // exit to report what the caller's storage behind a reference it
        // held contains. Other consumed carriers are forgotten.
        let overwritten: std::borrow::Cow<'_, [DescriptorLocation]> = if consumed.is_empty()
            || !consumed.iter().any(|consumed| {
                matches!(
                    machine.place_definition(consumed.root),
                    Some(DescriptorDefinition::Parameter { .. })
                )
            }) {
            std::borrow::Cow::Borrowed(definitions)
        } else {
            let mut filtered = definitions.to_vec();
            for consumed in consumed {
                let parameter = matches!(
                    machine.place_definition(consumed.root),
                    Some(DescriptorDefinition::Parameter { .. })
                );
                if !parameter {
                    continue;
                }
                let position = filtered
                    .iter()
                    .position(|definition| definition == consumed)?;
                filtered.swap_remove(position);
            }
            std::borrow::Cow::Owned(filtered)
        };
        let mut unlocated_write = false;
        let mut invalidate_contents = false;
        let mut target_definitions = Vec::new();
        let definitions: std::borrow::Cow<'_, [DescriptorLocation]> = if overwritten
            .iter()
            .all(|definition| position.is_none() || before.slots.is_direct_storage(definition))
        {
            overwritten
        } else {
            let mut definitions = Vec::with_capacity(overwritten.len());
            for definition in overwritten.as_ref() {
                match canonical(definition)? {
                    TransferDestination::Slot(slot) => definitions.push(slot),
                    TransferDestination::ProjectedSlot {
                        slot,
                        targets,
                        relative_slots,
                    } => {
                        definitions.push(slot);
                        target_definitions.push((definition.clone(), targets, relative_slots));
                    }
                    TransferDestination::UnresolvedProjectedSlot(slot) => {
                        definitions.push(slot);
                        invalidate_contents = true;
                    }
                    TransferDestination::TargetFamily {
                        targets,
                        relative_slots,
                    } => {
                        unlocated_write = true;
                        target_definitions.push((definition.clone(), targets, relative_slots));
                    }
                    TransferDestination::UntrackedFamily => unlocated_write = true,
                }
            }
            std::borrow::Cow::Owned(definitions)
        };
        assigned.clear();
        assigned.reserve(derivations.size_hint().0);
        let mut target_replacements = super::super::contents_queries::PayloadReplacementMap::new();
        let mut assigned_target_slots: Vec<(DescriptorLocation, Vec<DescriptorPathSegment>)> =
            Vec::new();
        let has_projection = position.is_some_and(|at| case_storage.has_projection_at(at));
        let has_storage_derivation =
            position.is_some_and(|at| case_storage.has_storage_derivation_at(at));
        let has_contents_query = position.is_some_and(|at| case_storage.has_contents_query_at(at));
        let has_derivation_metadata =
            has_projection || has_storage_derivation || has_contents_query;
        for (source, destination) in derivations.clone() {
            let (slot_destination, family_targets) = match canonical(destination)? {
                TransferDestination::Slot(slot) => (Some(slot), None),
                TransferDestination::ProjectedSlot {
                    slot,
                    targets,
                    relative_slots,
                } => (Some(slot), Some((targets, relative_slots))),
                TransferDestination::UnresolvedProjectedSlot(slot) => {
                    invalidate_contents = true;
                    (Some(slot), None)
                }
                TransferDestination::TargetFamily {
                    targets,
                    relative_slots,
                } => (None, Some((targets, relative_slots))),
                TransferDestination::UntrackedFamily => continue,
            };
            let (projection, is_storage_derivation, contents_query) =
                if has_derivation_metadata && let Some(position) = position {
                    let key = (position, source.clone(), destination.clone());
                    (
                        has_projection
                            .then(|| machine.projections.get(&key))
                            .flatten(),
                        has_storage_derivation && machine.storage_derivations.contains(&key),
                        has_contents_query
                            .then(|| machine.contents_queries.get(&key))
                            .flatten(),
                    )
                } else {
                    (None, false, None)
                };
            if let Some((mut targets, relative_slots)) = family_targets {
                let mut relative_slots = relative_slots.iter();
                while let Some(relative) = relative_slots.next() {
                    let value = if !relative.is_empty() {
                        let projected = DescriptorLocation {
                            root: source.root,
                            path: [source.path.as_slice(), relative].concat(),
                        };
                        self.read_with_depth(machine, before, &projected, reads)
                    } else if is_storage_derivation {
                        self.capture_storage(machine, before, source, reads)
                    } else if let Some(query) = contents_query {
                        self.read_contents_with_depth(machine, before, query, reads)
                    } else {
                        self.read_with_depth(machine, before, source, reads)
                    };
                    let value = self.project(machine, value, projection);
                    let extended =
                        Self::project_payload_targets(&mut targets, relative, relative_slots.len());
                    if self
                        .apply_target_replacements(
                            machine,
                            before,
                            extended,
                            value,
                            &mut target_replacements,
                            reads,
                        )
                        .is_none()
                    {
                        invalidate_contents = true;
                    }
                    if let Err(index) =
                        assigned_target_slots.binary_search_by(|(assigned, path)| {
                            assigned
                                .cmp(destination)
                                .then_with(|| path.as_slice().cmp(relative))
                        })
                    {
                        assigned_target_slots
                            .insert(index, (destination.clone(), relative.to_vec()));
                    }
                }
            }
            let Some(slot) = slot_destination else {
                continue;
            };
            if is_storage_derivation {
                let value = self.capture_storage(machine, before, source, reads);
                assigned.push((slot, self.project(machine, value, projection)));
                continue;
            }
            let value = match contents_query {
                Some(query) => self.read_contents_with_depth(machine, before, query, reads),
                None => self.read_with_depth(machine, before, source, reads),
            };
            let value = self.project(machine, value, projection);
            let destination = slot;
            if base.slots.get(&destination).is_some()
                || !self.is_descriptor_free_subfield(machine, before, &destination, reads)
            {
                assigned.push((destination.clone(), value));
            }
            if contents_query.is_some() {
                continue;
            }
            let source_direct =
                before.contents.is_empty() && before.slots.is_direct_storage(source);
            let source_external_pointee = source_direct
                && before
                    .slots
                    .get_whole(source.root)
                    .and_then(Option::as_ref)
                    .is_some_and(|origins| {
                        origins.iter().any(|origin| {
                            matches!(origin, Origin::Storage(backing) if backing.root != source.root)
                        })
                    });
            for (location, slot_val) in before.slots.values.descendants(source) {
                if location != source
                    && let Some(target) = location.transported(source, &destination)
                {
                    let read = if source_direct
                        && (!source_external_pointee || slot_val.is_some())
                        && !location.path.iter().any(|seg| {
                            matches!(
                                seg,
                                DescriptorPathSegment::Referent
                                    | DescriptorPathSegment::UnknownContents
                            )
                        })
                        && before.slots.is_direct_storage(location)
                    {
                        slot_val.clone()
                    } else {
                        self.read_with_depth(machine, before, location, reads)
                    };
                    let projected = if projection.is_some() {
                        self.project(machine, read, projection)
                    } else {
                        read
                    };
                    assigned.push((target, projected));
                }
            }
        }
        sort_and_merge_assigned(assigned);
        for (definition, mut targets, relative_slots) in target_definitions {
            let mut relative_slots = relative_slots.iter();
            while let Some(relative) = relative_slots.next() {
                if assigned_target_slots
                    .binary_search_by(|(assigned, path)| {
                        assigned
                            .cmp(&definition)
                            .then_with(|| path.as_slice().cmp(relative))
                    })
                    .is_ok()
                {
                    continue;
                }
                let extended =
                    Self::project_payload_targets(&mut targets, relative, relative_slots.len());
                if self
                    .apply_target_replacements(
                        machine,
                        before,
                        extended,
                        None,
                        &mut target_replacements,
                        reads,
                    )
                    .is_none()
                {
                    invalidate_contents = true;
                }
            }
        }
        let mut after = base.clone();
        after.cases = super::super::case_flow::transport(
            self,
            machine,
            (before, base),
            (!unlocated_write).then_some(definitions.as_ref()),
            derivations,
            transfer,
            case_storage,
        )?;
        let mut cleared: Vec<(DescriptorLocation, Value)> = Vec::new();
        if !definitions.is_empty() && !base.slots.values.is_empty() {
            let has_assigned = !assigned.is_empty();
            for definition in definitions.as_ref() {
                let mut cursor = if has_assigned {
                    assigned.partition_point(|(existing, _)| existing < definition)
                } else {
                    0
                };
                let def_in_assigned =
                    has_assigned && cursor < assigned.len() && &assigned[cursor].0 == definition;
                let mut saw_exact = false;
                for (location, value) in base.slots.values.descendants(definition) {
                    if location == definition {
                        saw_exact = true;
                    }
                    let in_assigned = if has_assigned {
                        while cursor < assigned.len() && &assigned[cursor].0 < location {
                            cursor += 1;
                        }
                        cursor < assigned.len() && &assigned[cursor].0 == location
                    } else {
                        false
                    };
                    if value.is_some() && !in_assigned {
                        cleared.push((location.clone(), None));
                    }
                }
                // `descendants` yields `definition` whenever it is present in
                // `base.slots.values`, so `!saw_exact` already rules out `Some(&None)`.
                if !saw_exact
                    && !def_in_assigned
                    && !self.is_descriptor_free_subfield(machine, before, definition, reads)
                {
                    cleared.push((definition.clone(), None));
                }
            }
        }
        if !assigned.is_empty() {
            retain_changed_assignments(&base.slots, assigned);
        }
        if !cleared.is_empty() {
            sort_and_dedup_last_wins(&mut cleared);
            after.slots_mut().insert_sorted_batch(cleared);
        }
        if !assigned.is_empty() {
            after.slots_mut().insert_sorted_batch(assigned.drain(..));
        }
        Self::install_contents(&mut after, target_replacements);
        after.contents_invalidated |= invalidate_contents;
        Some(after)
    }
    pub(super) fn transfer_edge(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        base: &State,
        edge: &descriptor_lifetimes::DescriptorFlowEdge,
        case_storage: &super::super::case_flow::Storage,
        reads: &DescriptorReadDepth<'_>,
    ) -> Option<State> {
        let mut assigned = Vec::new();
        self.transfer_edge_with_scratch(
            machine,
            before,
            base,
            edge,
            case_storage,
            reads,
            &mut assigned,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn transfer_edge_with_scratch(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        base: &State,
        edge: &descriptor_lifetimes::DescriptorFlowEdge,
        case_storage: &super::super::case_flow::Storage,
        reads: &DescriptorReadDepth<'_>,
        assigned: &mut Vec<(DescriptorLocation, Value)>,
    ) -> Option<State> {
        let definitions: std::borrow::Cow<'_, [DescriptorLocation]> = if edge.parameters.is_empty()
        {
            std::borrow::Cow::Borrowed(&edge.definitions)
        } else if edge.definitions.is_empty() {
            std::borrow::Cow::Borrowed(&edge.parameters)
        } else {
            let mut combined = Vec::with_capacity(edge.parameters.len() + edge.definitions.len());
            combined.extend(edge.parameters.iter().cloned());
            combined.extend(edge.definitions.iter().cloned());
            std::borrow::Cow::Owned(combined)
        };
        let mut after = self.transfer_states(
            machine,
            (before, base),
            definitions.as_ref(),
            &[],
            edge.derivations(),
            super::super::case_flow::Transfer::Arrival { edge, reads },
            case_storage,
            assigned,
        )?;
        // A captured indexed address is an exact projection, even when
        // it cannot be expressed as a descriptor-slot location. Forward
        // that address before installing the destination header.
        let storage_origin = |source: &DescriptorLocation| {
            let carrier = if source.path.last() == Some(&DescriptorPathSegment::Referent) {
                DescriptorLocation {
                    root: source.root,
                    path: source.path[..source.path.len() - 1].to_vec(),
                }
            } else {
                source.clone()
            };
            if let Some(origins) = self.read_with_depth(machine, before, &carrier, reads)
                && !origins.is_empty()
                && origins
                    .iter()
                    .all(|origin| matches!(origin, Origin::Provider(_)))
            {
                return Some(origins);
            }
            Some(
                self.captured_storage_origins(self.resolve_storage(machine, before, source, None)?),
            )
        };
        for binding in &edge.bindings {
            let query = match &binding.source {
                DescriptorFlowSource::Location(location) => {
                    Some(DescriptorContentsQuery::from_location(location))
                }
                DescriptorFlowSource::Contents(query) => Some(query.clone()),
                DescriptorFlowSource::Unavailable(_) => None,
            };
            let structural_type = *machine.place_types.get(&binding.parameter.root)?;
            // The address of a borrowed scalar need not have a descriptor
            // contents slot. Retain its captured address independently;
            // nested descriptor contents still require their own query.
            let borrowed_storage =
                binding.access != StructuralAccess::Owned && !self.is_descriptor(structural_type);
            if borrowed_storage || query.is_some() {
                let value = if borrowed_storage {
                    if let Some((descriptor, projection)) = &binding.captured_storage {
                        self.captured_source_value(
                            machine,
                            before,
                            descriptor,
                            Some(projection),
                            reads,
                        )
                    } else {
                        binding.source.exact_location().and_then(&storage_origin)
                    }
                } else {
                    self.read_contents_with_depth(machine, before, query.as_ref()?, reads)
                };
                let mut captured: Vec<(DescriptorLocation, Value)> = Vec::new();
                if borrowed_storage {
                    if after.arrival_backing.get(&binding.parameter) != Some(&value) {
                        Arc::make_mut(&mut after.arrival_backing)
                            .insert(binding.parameter.clone(), value);
                    }
                } else {
                    captured.push((binding.parameter.clone(), value));
                }

                let inventory = self.slot_kind.owned_inventory_indexed(
                    &self.type_index,
                    binding.parameter.root,
                    structural_type,
                )?;
                for slot in inventory.into_observations() {
                    // Owned and descriptor arrivals already wrote `binding.parameter`
                    // into `captured` above; borrowed non-descriptor arrivals wrote
                    // only `arrival_backing`, so an erased-lifetime retainer at the
                    // root still needs its slot contents read from `query`.
                    if !borrowed_storage && slot == binding.parameter {
                        continue;
                    }
                    let mut source = query.as_ref()?.clone();
                    source.steps.extend(
                        slot.path
                            .iter()
                            .cloned()
                            .map(DescriptorContentsStep::Address),
                    );
                    captured.push((
                        slot,
                        self.read_contents_with_depth(machine, before, &source, reads),
                    ));
                }
                for (location, value) in captured {
                    if after.slots.get(&location) != Some(&value) {
                        after.slots_mut().insert(location, value);
                    }
                }
            }
            if binding.access != StructuralAccess::Owned {
                continue;
            }
            let parameter = &binding.parameter;
            if !parameter.path.is_empty() {
                return None;
            }
            // An owned aggregate can retain a loan at its root even when its
            // inline fields are plain data. Keep the transferred slot instead
            // of replacing its lender with the arrival parameter itself.
            let declaration = self.type_index.find(structural_type)?;
            if carries_backing(&declaration.shape)
                || self.slot_kind.is_slot_declaration(declaration)
            {
                continue;
            }
            let value = Some(OriginSet::singleton(Origin::Storage(parameter.clone())));
            if after.slots.get(parameter) != Some(&value) {
                after.slots_mut().insert(parameter.clone(), value);
            }
        }
        Some(after)
    }
    pub(crate) fn unobserved_effect_replacements(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        call: &DescriptorInvocation,
        writes: &Option<Vec<UnobservedWrite>>,
        reads: &DescriptorReadDepth<'_>,
        mut retire: impl FnMut(&DescriptorContentsQuery),
    ) -> Option<super::super::contents_queries::PayloadReplacementMap> {
        let mut replacements = super::super::contents_queries::PayloadReplacementMap::new();
        for write in writes.as_ref()? {
            let query = self.actual_contents(machine, call, write.parameter, &write.steps)?;
            if query.steps.last()
                == Some(&DescriptorContentsStep::Address(
                    DescriptorPathSegment::UnknownContents,
                ))
            {
                // The carrier has a storage address. Its packet records the
                // evidence about every loan the value can contain.
                let mut carrier = query.clone();
                carrier.steps.pop();
                let location = carrier.exact_location()?;
                let root_type = *machine.place_types.get(&location.root)?;
                let selected = self
                    .type_index
                    .descriptor_location_type(root_type, &location.path)?;
                if self.location_capture(machine, &location, reads).is_some() {
                    return None;
                }
                let inventory = self.slot_kind.owned_inventory_indexed(
                    &self.type_index,
                    location.root,
                    selected,
                )?;
                if !inventory.slots.is_empty() {
                    return None;
                }
                if !inventory.unknown_contents.is_empty() {
                    let packet =
                        self.canonical_contents_packet(machine, before, &query.exact_location()?)?;
                    super::super::contents_queries::insert_replacement(
                        &mut replacements,
                        DescriptorPayloadTarget::Storage {
                            location: packet,
                            completed: None,
                        },
                        None,
                    );
                }
                retire(&carrier);
                continue;
            }
            retire(&query);
            self.contents_replacements_with_depth(
                machine,
                before,
                &query,
                None,
                &mut replacements,
                reads,
            )?;
        }
        Some(replacements)
    }

    pub(super) fn apply_invocation(
        &mut self,
        machine: &DescriptorMachine,
        before: &State,
        after: &mut State,
        call: &DescriptorInvocation,
        depth: usize,
        case_storage: &super::super::case_flow::Storage,
        reads: &DescriptorReadDepth<'_>,
    ) -> Result<(), &'static str> {
        let summary = self
            .invocation_summary(call, depth + 1)
            .ok_or("the callee's borrowed-storage summary is unavailable")?;
        let summary = self.result_for_arguments(machine.id, call, summary, depth + 1);
        after.contents_invalidated |= summary.invalidates_contents;
        if summary.invalidates_contents {
            after.cases = Arc::default();
            let mut changed = Vec::new();
            for actual in call.arguments.iter().flatten() {
                for (location, value) in after.slots.values.descendants(actual) {
                    if value.is_some()
                        && location.path.last() == Some(&DescriptorPathSegment::UnknownContents)
                    {
                        changed.push(location.clone());
                    }
                }
            }
            for query in call.argument_contents.iter().flatten() {
                let actual = query.observation();
                for (location, value) in after.slots.values.descendants(&actual) {
                    if value.is_some()
                        && location.path.last() == Some(&DescriptorPathSegment::UnknownContents)
                    {
                        changed.push(location.clone());
                    }
                }
            }
            if changed.len() > 1 && changed.windows(2).any(|pair| pair[0] >= pair[1]) {
                changed.sort_unstable();
                changed.dedup();
            }
            // The value remains established, but an unknown mutation
            // cannot preserve its entry contents as an exact snapshot.
            for location in changed {
                after.slots_mut().insert(location, None);
            }
        }
        if let Some(result) = &call.result
            && summary.result.is_unobserved()
        {
            // Ordinary observed calls keep canonical definition/contract
            // handling. This account has no normal observation to refill
            // the retired result, including when a loop reuses its home.
            let value_type = *machine
                .place_types
                .get(&result.root)
                .ok_or("the call result has no declared storage type")?;
            self.slot_kind
                .owned_slots_indexed(&self.type_index, result.root, value_type)
                .ok_or("the call result's borrowed fields cannot be identified")?;
            after.slots_mut().replace_subtree(result.clone(), None);
            after.retire_contents_under(result);
            super::super::case_flow::retire_location(after, result);
        }
        let mut replacements = match &summary.effects {
            EffectObservations::Observed(_) => {
                super::super::contents_queries::PayloadReplacementMap::new()
            }
            EffectObservations::Incomplete {
                unobserved: writes, ..
            } => {
                let unknown = self
                    .unobserved_effect_replacements(machine, before, call, writes, reads, |query| {
                        super::super::case_flow::retire_query(
                            self,
                            machine,
                            before,
                            after,
                            query,
                            case_storage,
                            reads,
                        );
                    })
                    .ok_or("cannot locate a write through a borrowed call argument")?;
                if unknown.iter().any(|(target, _)| {
                    matches!(
                        target,
                        DescriptorPayloadTarget::Storage {
                            completed: Some(_),
                            ..
                        }
                    )
                }) {
                    return Err("a call write targets an earlier result");
                }
                unknown
            }
        };
        let known_writes = summary.effects.known_writes();
        let result_slot_count = call
            .result
            .as_ref()
            .and_then(|_| (!summary.result.is_unobserved()).then(|| summary.result.slots()))
            .flatten()
            .map_or(0, Vec::len);
        let reuse_origins = known_writes.len() + result_slot_count > 4;
        let mut substituted_origins: Vec<(SubstitutionKey<'_>, Value)> = Vec::new();
        let is_within_region = matches!(
            call.target,
            DescriptorInvocationTarget::Public {
                extent: semantic_vocabulary::ReferenceOriginExtent::WithinRegion,
                ..
            }
        );
        let mut destinations = DestinationOverlapTracker::new();
        for effect in known_writes {
            let mut precomputed_origins: Option<OriginSet> = None;
            if !effect.origins.is_empty()
                && effect
                    .origins
                    .iter()
                    .all(|origin| effect.keeps_incoming_slot(origin))
            {
                let mut combined = OriginSet::new();
                let mut any_none = false;
                for origin in &effect.origins {
                    let substituted = substitute_origin(
                        self,
                        machine,
                        before,
                        call,
                        origin,
                        reads,
                        reuse_origins,
                        &mut substituted_origins,
                    );
                    match substituted {
                        Some(origins) => combined.extend(origins),
                        None => {
                            any_none = true;
                            break;
                        }
                    }
                }
                if any_none {
                    continue;
                }
                precomputed_origins = Some(combined);
            }
            let destination = self
                .actual_contents(machine, call, effect.parameter, &effect.steps)
                .ok_or("a callee write has no corresponding caller argument")?;
            let targets = self
                .contents_targets_with_depth(machine, before, &destination, reads)
                .ok_or("cannot locate the storage a borrowed call argument writes")?;
            super::super::case_flow::retire_targets(after, &targets, case_storage);
            if has_frozen_target(&targets) {
                return Err("a call write targets an earlier result");
            }
            let strong = targets.len() == 1;
            for target in &targets {
                if let DescriptorPayloadTarget::Storage { location, .. } = target {
                    destinations.check_and_insert(location, strong, effect.parameter)?;
                }
            }
            let origins = if let Some(origins) = precomputed_origins {
                origins
            } else {
                let mut origins = OriginSet::new();
                let mut dropped_retired_incoming = false;
                for origin in &effect.origins {
                    let substituted = substitute_origin(
                        self,
                        machine,
                        before,
                        call,
                        origin,
                        reads,
                        reuse_origins,
                        &mut substituted_origins,
                    );
                    match substituted {
                        Some(substituted) => origins.extend(substituted),
                        None if effect.keeps_incoming_slot(origin) => {
                            dropped_retired_incoming = true;
                        }
                        None => {
                            return Err(
                                "a reference written by the callee has no source in this call",
                            );
                        }
                    }
                }
                if origins.is_empty() && dropped_retired_incoming {
                    continue;
                }
                origins
            };
            self.apply_target_replacements(
                machine,
                before,
                targets,
                Some(origins),
                &mut replacements,
                reads,
            )
            .ok_or("cannot record the references written by the callee")?;
        }
        let mut direct_result_updates: Option<Vec<(DescriptorLocation, Value)>> = None;
        if let Some(result) = &call.result {
            let result_type = *machine
                .place_types
                .get(&result.root)
                .ok_or("the call result has no declared storage type")?;
            let empty = Vec::new();
            let slots = if summary.result.is_unobserved() {
                &empty
            } else {
                summary
                    .result
                    .slots()
                    .ok_or("the callee has no account of its returned references")?
            };
            let has_contents = !summary.result.contents().is_empty();
            let has_unknown =
                summary.result.is_unobserved() || !summary.result.unknown().is_empty();
            if slots.is_empty() && !has_contents && !has_unknown {
                if replacements.is_empty() {
                    direct_result_updates = Some(Vec::new());
                }
            } else {
                let within_region_projection = (is_within_region && !slots.is_empty()).then(|| {
                    let mut region = Projection::new(&[]);
                    region.forget_address();
                    region.into_within_region_enclosing_storage()
                });
                let mut substituted_results: Vec<(SubstitutionKey<'_>, Value)> = Vec::new();
                let use_direct_vec = replacements.is_empty();
                let mut slot_updates: Vec<(DescriptorLocation, Value)> = if use_direct_vec {
                    Vec::with_capacity(slots.len())
                } else {
                    Vec::new()
                };
                let mut visit_path = Vec::new();
                for slot in slots {
                    visit_path.clear();
                    slot.visit(
                        result_type,
                        &mut visit_path,
                        &mut |path, containing_type, slot| {
                            let mut destination = result.clone();
                            if !path.is_empty() {
                                destination.path.extend_from_slice(path);
                            }
                            if slot.path.is_empty() {
                                self.type_index.find(containing_type).ok_or(())?;
                            } else {
                                self.type_index
                                    .descriptor_path(containing_type, &slot.path)
                                    .ok_or(())?;
                            }
                            let incoming = match slot.origins.as_slice() {
                                [] => Some(OriginSet::new()),
                                [origin] => {
                                    if matches!(origin, DescriptorStoredOrigin::Carried { .. }) {
                                        Some(OriginSet::singleton(Origin::Storage(
                                            destination.clone(),
                                        )))
                                    } else if let Some(region) = &within_region_projection
                                        && !matches!(
                                            origin,
                                            DescriptorStoredOrigin::NativeAddress { .. }
                                        )
                                    {
                                        if reuse_origins
                                            && let Some(key) = SubstitutionKey::from_origin(origin)
                                        {
                                            match substituted_results.binary_search_by(
                                                |(existing, _)| existing.cmp(&key),
                                            ) {
                                                Ok(index) => substituted_results[index].1.clone(),
                                                Err(index) => {
                                                    let base = substitute_origin(
                                                        self,
                                                        machine,
                                                        before,
                                                        call,
                                                        origin,
                                                        reads,
                                                        true,
                                                        &mut substituted_origins,
                                                    );
                                                    let projected =
                                                        self.project(machine, base, Some(region));
                                                    substituted_results
                                                        .insert(index, (key, projected.clone()));
                                                    projected
                                                }
                                            }
                                        } else {
                                            self.substitute_result_with_depth(
                                                machine, before, call, origin, reads,
                                            )
                                        }
                                    } else {
                                        substitute_origin(
                                            self,
                                            machine,
                                            before,
                                            call,
                                            origin,
                                            reads,
                                            reuse_origins,
                                            &mut substituted_origins,
                                        )
                                    }
                                }
                                many => {
                                    let mut origins = OriginSet::new();
                                    let mut known = true;
                                    for origin in many {
                                        if matches!(origin, DescriptorStoredOrigin::Carried { .. })
                                        {
                                            origins.insert(Origin::Storage(destination.clone()));
                                            continue;
                                        }
                                        let substituted = if let Some(region) =
                                            &within_region_projection
                                            && !matches!(
                                                origin,
                                                DescriptorStoredOrigin::NativeAddress { .. }
                                            ) {
                                            if reuse_origins
                                                && let Some(key) =
                                                    SubstitutionKey::from_origin(origin)
                                            {
                                                match substituted_results.binary_search_by(
                                                    |(existing, _)| existing.cmp(&key),
                                                ) {
                                                    Ok(index) => {
                                                        substituted_results[index].1.clone()
                                                    }
                                                    Err(index) => {
                                                        let base = substitute_origin(
                                                            self,
                                                            machine,
                                                            before,
                                                            call,
                                                            origin,
                                                            reads,
                                                            true,
                                                            &mut substituted_origins,
                                                        );
                                                        let projected = self.project(
                                                            machine,
                                                            base,
                                                            Some(region),
                                                        );
                                                        substituted_results.insert(
                                                            index,
                                                            (key, projected.clone()),
                                                        );
                                                        projected
                                                    }
                                                }
                                            } else {
                                                self.substitute_result_with_depth(
                                                    machine, before, call, origin, reads,
                                                )
                                            }
                                        } else {
                                            substitute_origin(
                                                self,
                                                machine,
                                                before,
                                                call,
                                                origin,
                                                reads,
                                                reuse_origins,
                                                &mut substituted_origins,
                                            )
                                        };
                                        match substituted {
                                            Some(substituted) => origins.extend(substituted),
                                            None => {
                                                known = false;
                                                break;
                                            }
                                        }
                                    }
                                    known.then_some(origins)
                                }
                            };
                            if use_direct_vec {
                                slot_updates.push((destination, incoming));
                            } else {
                                merge_replacement(
                                    &mut replacements,
                                    DescriptorPayloadTarget::current(destination),
                                    incoming,
                                );
                            }
                            Ok::<(), ()>(())
                        },
                    )
                    .map_err(
                        |()| "a returned reference does not match the result's declared type",
                    )?;
                }
                if use_direct_vec {
                    state::sort_and_merge_assigned(&mut slot_updates);
                }
                let mut direct_overwrites: Vec<(DescriptorLocation, Value)> = Vec::new();
                for packet in summary.result.contents() {
                    let mut destination = result.clone();
                    destination.path.extend_from_slice(&packet.path);
                    let expected = self
                        .unknown_contents_type(machine, &destination)
                        .ok_or("borrowed contents do not match the result's declared type")?;
                    let mut origins = OriginSet::new();
                    for origin in &packet.origins {
                        if let DescriptorStoredOrigin::ProducedContents(produced) = origin {
                            if produced.structural_type != expected {
                                return Err("returned contents changed their generic value type");
                            }
                            let dependencies = self
                                .substitute_lifetime_dependencies(
                                    machine,
                                    before,
                                    call,
                                    &produced.lifetime_dependencies,
                                    reads,
                                )
                                .ok_or("returned contents do not retain their input loans")?;
                            let activation_backing = match &produced.activation_backing {
                                Some(backing) => {
                                    let mut sources = Vec::new();
                                    for source in &backing.sources {
                                        sources.extend(
                                            self.substitute_with_depth(
                                                machine, before, call, source, reads,
                                            )
                                            .ok_or("activation lost its private backing")?,
                                        );
                                    }
                                    if sources.len() > 1
                                        && sources.windows(2).any(|pair| pair[0] >= pair[1])
                                    {
                                        sources.sort();
                                        sources.dedup();
                                    }
                                    let mut worker_result =
                                        super::super::WorkerResultTable::default();
                                    let mut bound = Vec::new();
                                    for (path, inputs) in backing.worker_result.iter() {
                                        bound.clear();
                                        for input in inputs {
                                            bound.extend(
                                                self.substitute_with_depth(
                                                    machine, before, call, input, reads,
                                                )
                                                .ok_or(
                                                    "activation lost a worker result's input loan",
                                                )?,
                                            );
                                        }
                                        if bound.len() > 1
                                            && bound.windows(2).any(|pair| pair[0] >= pair[1])
                                        {
                                            bound.sort();
                                            bound.dedup();
                                        }
                                        worker_result.push(path, bound.drain(..));
                                    }
                                    Some(ActivationBacking {
                                        preparation: backing.preparation,
                                        sources,
                                        worker_result,
                                    })
                                }
                                None => None,
                            };
                            origins.insert(Origin::ProducedContents(
                                produced.with_mapped_sources(dependencies, activation_backing),
                            ));
                            continue;
                        }
                        origins.extend(
                            self.substitute_result_with_depth(machine, before, call, origin, reads)
                                .ok_or("returned borrowed contents have no source in this call")?,
                        );
                    }
                    let value = if origins.is_empty() {
                        if !summary.result_cases.excludes_payload(
                            &*self.type_index,
                            result_type,
                            &packet.path,
                        ) {
                            return Err(
                                "a reachable result contains borrowed storage with no source",
                            );
                        }
                        // Absence supplies no contents or access. The result's
                        // case facts below keep this payload unreachable.
                        None
                    } else {
                        Some(origins)
                    };
                    if use_direct_vec {
                        direct_overwrites.push((destination, value));
                    } else {
                        super::super::contents_queries::insert_replacement(
                            &mut replacements,
                            DescriptorPayloadTarget::current(destination),
                            value,
                        );
                    }
                }
                let unknown: std::borrow::Cow<'_, [Vec<DescriptorPathSegment>]> =
                    if summary.result.is_unobserved() {
                        std::borrow::Cow::Owned(
                            self.slot_kind
                                .owned_slots_indexed(&self.type_index, result.root, result_type)
                                .ok_or("the call result's borrowed fields cannot be identified")?
                                .into_iter()
                                .map(|slot| slot.path)
                                .collect::<Vec<_>>(),
                        )
                    } else {
                        std::borrow::Cow::Borrowed(summary.result.unknown())
                    };
                for path in unknown.as_ref() {
                    let mut destination = result.clone();
                    destination.path.extend_from_slice(path);
                    if use_direct_vec {
                        direct_overwrites.push((destination, None));
                    } else {
                        super::super::contents_queries::insert_replacement(
                            &mut replacements,
                            DescriptorPayloadTarget::current(destination),
                            None,
                        );
                    }
                }
                if use_direct_vec {
                    if !direct_overwrites.is_empty() {
                        // Unknown contents follow explicit writes and take precedence.
                        sort_and_dedup_last_wins(&mut direct_overwrites);
                        slot_updates = if slot_updates.is_empty() {
                            direct_overwrites
                        } else {
                            merge_sorted_owned(slot_updates, direct_overwrites.into_iter())
                        };
                    }
                    direct_result_updates = Some(slot_updates);
                }
            }
        }
        if let Some(storage_updates) = direct_result_updates {
            if !storage_updates.is_empty() {
                after.slots_mut().replace_subtrees_sorted(storage_updates);
            }
        } else {
            Self::install_contents(after, replacements);
        }
        if let Some(result) = &call.result {
            summary
                .result_cases
                .install(self, machine, after, result, case_storage)
                .ok_or("the callee's returned cases do not match the call result")?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_cleanup_calls(
        &mut self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
        cleanups: states::CleanupCalls<'_>,
        mut current: State,
        history: HistoryStates<'_>,
        depth: usize,
        case_storage: &super::super::case_flow::Storage,
        snapshots: &mut InvocationStates,
    ) -> Option<State> {
        let mut previous_ordinal = None;
        for call in cleanups.candidates {
            let DescriptorInvocationOwner::Cleanup {
                edge: owner_edge,
                action_ordinal,
            } = call.owner
            else {
                return None;
            };
            if owner_edge != cleanups.edge {
                break;
            }
            if previous_ordinal.is_some_and(|ordinal| ordinal >= action_ordinal)
                || call.argument_contents.iter().any(Option::is_none)
            {
                return None;
            }
            previous_ordinal = Some(action_ordinal);
            let reads = DescriptorReadDepth::at(machine, &current, Some(history));
            let mut after = current.clone();
            let applied = self.apply_invocation(
                machine,
                &current,
                &mut after,
                call,
                depth,
                case_storage,
                &reads,
            );
            // Preserve the pre-call state even when application failed.
            snapshots.insert((position, call.owner), current);
            applied.ok()?;
            current = after;
        }
        Some(current)
    }

    pub(crate) fn invocation_state(
        &self,
        machine: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
    ) -> Option<&State> {
        self.machine(machine)?.invocation(position, owner)?;
        match owner {
            DescriptorInvocationOwner::Operation(_)
            | DescriptorInvocationOwner::InvokeNoNormal(_) => {
                self.snapshots.get(&machine)?.ready()?.state_at(&position)
            }
            DescriptorInvocationOwner::Cleanup { .. } => self
                .snapshots
                .get(&machine)?
                .ready()?
                .invocations
                .get(&(position, owner)),
        }
    }
}

const OVERLAP_INDEX_THRESHOLD: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SubstitutionKey<'a> {
    Empty,
    Parameter(usize, &'a Projection),
    IncomingSlot(usize, &'a [DescriptorPathSegment]),
    IncomingContents(usize, &'a [DescriptorContentsStep], &'a Projection),
    Literal(MachineId, PlaceId),
    Invocation(StructuralTypeId, &'a Projection),
}

impl<'a> SubstitutionKey<'a> {
    fn from_origin(origin: &'a DescriptorStoredOrigin) -> Option<Self> {
        match origin {
            DescriptorStoredOrigin::Empty => Some(Self::Empty),
            DescriptorStoredOrigin::Parameter {
                position,
                projection,
            } => Some(Self::Parameter(*position, projection)),
            DescriptorStoredOrigin::IncomingSlot { position, path } => {
                Some(Self::IncomingSlot(*position, path.as_slice()))
            }
            DescriptorStoredOrigin::IncomingContents {
                position,
                steps,
                projection,
            } => Some(Self::IncomingContents(
                *position,
                steps.as_slice(),
                projection,
            )),
            DescriptorStoredOrigin::Literal { machine, place } => {
                Some(Self::Literal(*machine, *place))
            }
            DescriptorStoredOrigin::Invocation {
                carrier_type,
                projection,
            } => Some(Self::Invocation(*carrier_type, projection)),
            _ => None,
        }
    }
}

fn substitute_origin<'a>(
    dataflow: &DescriptorDataflow<'_>,
    machine: &DescriptorMachine,
    before: &State,
    call: &DescriptorInvocation,
    origin: &'a DescriptorStoredOrigin,
    reads: &DescriptorReadDepth<'_>,
    reuse: bool,
    table: &mut Vec<(SubstitutionKey<'a>, Value)>,
) -> Value {
    if reuse && let Some(key) = SubstitutionKey::from_origin(origin) {
        return match table.binary_search_by(|(existing, _)| existing.cmp(&key)) {
            Ok(index) => table[index].1.clone(),
            Err(index) => {
                let value = dataflow.substitute_with_depth(machine, before, call, origin, reads);
                table.insert(index, (key, value.clone()));
                value
            }
        };
    }
    dataflow.substitute_with_depth(machine, before, call, origin, reads)
}

// A strong write can share its exact path only with weak alternatives
// of the same parameter. It therefore subsumes those alternatives.
#[derive(Clone, Copy)]
enum DestinationWrites {
    Weak(usize),
    MultipleWeak,
    Strong(usize),
}

impl DestinationWrites {
    fn accepts_exact(self, strong: bool, parameter: usize) -> bool {
        match self {
            Self::Weak(existing) => !strong || existing == parameter,
            Self::MultipleWeak => !strong,
            Self::Strong(existing) => !strong && existing == parameter,
        }
    }
}

#[derive(Default)]
struct RootDestinations {
    rows: Vec<(Vec<DescriptorPathSegment>, DestinationWrites)>, // Sorted unique paths written under one root place.
    /// Sorted positions in `rows`. A strong path is stored only once.
    strong_rows: Vec<usize>,
}

impl RootDestinations {
    fn position(&self, path: &[DescriptorPathSegment]) -> Result<usize, usize> {
        self.rows
            .binary_search_by(|(existing, _)| existing.as_slice().cmp(path))
    }

    fn insert(
        &mut self,
        position: Result<usize, usize>,
        path: std::borrow::Cow<'_, [DescriptorPathSegment]>,
        strong: bool,
        parameter: usize,
    ) {
        let index = match position {
            Ok(index) => {
                let writes = &mut self.rows[index].1;
                debug_assert!(writes.accepts_exact(strong, parameter));
                if !strong {
                    if matches!(*writes, DestinationWrites::Weak(existing) if existing != parameter)
                    {
                        *writes = DestinationWrites::MultipleWeak;
                    }
                    return;
                }
                *writes = DestinationWrites::Strong(parameter);
                index
            }
            Err(index) => {
                let writes = if strong {
                    DestinationWrites::Strong(parameter)
                } else {
                    DestinationWrites::Weak(parameter)
                };
                self.rows.insert(index, (path.into_owned(), writes));
                index
            }
        };
        let shifted = position.is_err() && index + 1 < self.rows.len();
        if strong || shifted {
            let start = self.strong_rows.partition_point(|&row| row < index);
            if shifted {
                for row in &mut self.strong_rows[start..] {
                    *row += 1;
                }
            }
            if strong {
                self.strong_rows.insert(start, index);
            }
        }
    }

    fn accepts(
        &self,
        position: Result<usize, usize>,
        path: &[DescriptorPathSegment],
        strong: bool,
        parameter: usize,
    ) -> bool {
        if self.rows.is_empty() || (!strong && self.strong_rows.is_empty()) {
            return true;
        }
        let next = match position {
            Ok(index) => {
                if !self.rows[index].1.accepts_exact(strong, parameter) {
                    return false;
                }
                index + 1
            }
            Err(index) => index,
        };
        for length in 0..path.len() {
            if let Ok(index) = self.position(&path[..length])
                && (strong || matches!(self.rows[index].1, DestinationWrites::Strong(_)))
            {
                return false;
            }
        }
        // All descendants are contiguous. A weak write need only check the
        // first strong successor, even if weak children come before it.
        let successor = if strong {
            self.rows.get(next)
        } else {
            let start = self.strong_rows.partition_point(|&row| row < next);
            self.strong_rows.get(start).map(|&index| &self.rows[index])
        };
        !successor.is_some_and(|(candidate, _)| candidate.starts_with(path))
    }
}

struct WriteDestination {
    location: DescriptorLocation,
    strong: bool,
    parameter: usize,
}

impl WriteDestination {
    fn conflicts_with(
        &self,
        location: &DescriptorLocation,
        strong: bool,
        parameter: usize,
    ) -> bool {
        if !(self.strong || strong) || self.location.root != location.root {
            return false;
        }
        // A formal may write both an unconditional value and a selected
        // alternative to the same slot. Their origins join at that slot.
        if self.strong != strong && self.parameter == parameter && self.location == *location {
            return false;
        }
        self.location.contains(location) || location.contains(&self.location)
    }
}

// Detects overlapping strong/weak writes across a single call's effects. Stays
// in a flat list through `OVERLAP_INDEX_THRESHOLD` (8) accepted writes, then
// promotes to per-root sorted path tables to avoid O(N^2) overlap checks.
enum DestinationOverlapTracker {
    Small {
        first: Option<WriteDestination>, // Stored inline so a 1-effect call allocates no Vec at all.
        remaining: Vec<WriteDestination>,
    },
    /// Sorted by place. Each root indexes the paths written through its arguments.
    Indexed(Vec<(PlaceId, RootDestinations)>),
}

impl DestinationOverlapTracker {
    fn new() -> Self {
        Self::Small {
            first: None,
            remaining: Vec::new(),
        }
    }

    fn check_and_insert(
        &mut self,
        location: &DescriptorLocation,
        strong: bool,
        parameter: usize,
    ) -> Result<(), &'static str> {
        match self {
            Self::Small { first, remaining } => {
                if first
                    .iter()
                    .chain(remaining.iter())
                    .any(|previous| previous.conflicts_with(location, strong, parameter))
                {
                    return Err("two call writes overlap in the caller");
                }
                let destination = WriteDestination {
                    location: location.clone(),
                    strong,
                    parameter,
                };
                if first.is_none() {
                    *first = Some(destination);
                } else if remaining.len() + 1 < OVERLAP_INDEX_THRESHOLD {
                    if remaining.is_empty() {
                        remaining.reserve_exact(OVERLAP_INDEX_THRESHOLD - 1);
                    }
                    remaining.push(destination);
                } else {
                    // Move the accepted writes into the index without growing
                    // the small table to hold the write that triggered the switch.
                    let mut roots = Vec::new();
                    for write in first
                        .take()
                        .into_iter()
                        .chain(remaining.drain(..))
                        .chain(std::iter::once(destination))
                    {
                        let destinations = Self::root_destinations(&mut roots, write.location.root);
                        let position = destinations.position(&write.location.path);
                        destinations.insert(
                            position,
                            std::borrow::Cow::Owned(write.location.path),
                            write.strong,
                            write.parameter,
                        );
                    }
                    *self = Self::Indexed(roots);
                }
            }
            Self::Indexed(roots) => {
                let destinations = Self::root_destinations(roots, location.root);
                let position = destinations.position(&location.path);
                if !destinations.accepts(position, &location.path, strong, parameter) {
                    return Err("two call writes overlap in the caller");
                }
                destinations.insert(
                    position,
                    std::borrow::Cow::Borrowed(&location.path),
                    strong,
                    parameter,
                );
            }
        }
        Ok(())
    }

    fn root_destinations(
        roots: &mut Vec<(PlaceId, RootDestinations)>,
        root: PlaceId,
    ) -> &mut RootDestinations {
        let index = match roots.binary_search_by_key(&root, |(place, _)| *place) {
            Ok(index) => index,
            Err(index) => {
                roots.insert(index, (root, RootDestinations::default()));
                index
            }
        };
        &mut roots[index].1
    }
}

#[cfg(test)]
mod transfer_tests {
    use super::*;
    use semantic_vocabulary::{PlaceId, StructuralFieldId};

    fn loc(root: u64, fields: &[u64]) -> DescriptorLocation {
        DescriptorLocation {
            root: PlaceId::new(root).expect("non-zero place"),
            path: fields
                .iter()
                .map(|&id| {
                    DescriptorPathSegment::Field(
                        StructuralFieldId::new(id).expect("non-zero field"),
                    )
                })
                .collect(),
        }
    }

    #[test]
    fn payload_projections_restore_prefix_order_and_keep_the_root_for_last() {
        let target = |fields: &[u64]| DescriptorPayloadTarget::current(loc(1, fields));
        let mut targets = vec![target(&[]), target(&[1])];
        let projected =
            DescriptorDataflow::project_payload_targets(&mut targets, &loc(1, &[2]).path, 1);
        assert_eq!(projected, [target(&[1, 2]), target(&[2])]);
        let root = DescriptorDataflow::project_payload_targets(&mut targets, &[], 0);
        assert_eq!(root, [target(&[]), target(&[1])]);
    }

    #[test]
    fn assignment_compaction_matches_exact_slot_lookups_in_place() {
        let mut slots = state::Slots::default();
        let known = Some(OriginSet::singleton(Origin::Storage(loc(4, &[]))));
        for field in 1..=24 {
            let value = if field % 2 == 0 { known.clone() } else { None };
            slots.insert(loc(1, &[field]), value);
        }
        slots.insert(loc(3, &[]), None);
        slots.insert(loc(3, &[2]), known.clone());

        // Mix a chunked page with the short runs and the absent second root.
        for field in 1..=48 {
            slots.insert(loc(9, &[field]), known.clone());
        }

        let mut batch: Vec<_> = (1..=12)
            .map(|field| {
                let value = if field % 3 == 0 { known.clone() } else { None };
                (loc(1, &[field * 2 - 1]), value)
            })
            .collect();
        batch.extend([
            (loc(1, &[24]), known.clone()),
            (loc(1, &[25]), None),
            (loc(2, &[]), None),
            (loc(2, &[1]), known.clone()),
            (loc(3, &[]), None),
            (loc(3, &[1]), None),
            (loc(3, &[2]), None),
        ]);
        batch.extend((1..=24).map(|field| {
            let value = if field % 2 == 0 { known.clone() } else { None };
            (loc(9, &[field * 2]), value)
        }));

        for length in 0..=batch.len() {
            let mut assignments = batch[..length].to_vec();
            let buffer = assignments.as_ptr();
            let expected: Vec<_> = assignments
                .iter()
                .filter(|(location, value)| slots.get(location) != Some(value))
                .cloned()
                .collect();
            retain_changed_assignments(&slots, &mut assignments);
            assert_eq!(assignments.as_ptr(), buffer);
            assert_eq!(assignments, expected);
        }
    }

    fn brute_force_accepts(
        existing: &[(DescriptorLocation, bool, usize)],
        location: &DescriptorLocation,
        strong: bool,
        parameter: usize,
    ) -> bool {
        !existing.iter().any(|(previous, definite, prev_param)| {
            let selected_alternative =
                strong != *definite && *prev_param == parameter && previous == location;
            !selected_alternative
                && (strong || *definite)
                && (location.contains(previous) || previous.contains(location))
        })
    }

    #[test]
    fn strong_destinations_follow_shuffled_insertions_and_upgrades() {
        let mut tracker = DestinationOverlapTracker::new();
        for field in 10..=18 {
            tracker
                .check_and_insert(&loc(1, &[field]), false, 0)
                .unwrap();
        }
        // Insert a strong child, then shift its row with earlier weak and strong writes.
        tracker.check_and_insert(&loc(1, &[4, 2]), true, 0).unwrap();
        tracker
            .check_and_insert(&loc(1, &[4, 1]), false, 1)
            .unwrap();
        tracker.check_and_insert(&loc(1, &[2]), true, 2).unwrap();
        assert!(tracker.check_and_insert(&loc(1, &[4]), false, 1).is_err());
        assert!(
            tracker
                .check_and_insert(&loc(1, &[4, 2, 1]), false, 0)
                .is_err()
        );
        tracker
            .check_and_insert(&loc(1, &[4, 1, 1]), false, 1)
            .unwrap();

        // Upgrade an existing weak path, then insert before it again.
        tracker.check_and_insert(&loc(1, &[13]), true, 0).unwrap();
        tracker
            .check_and_insert(&loc(1, &[12, 1]), false, 1)
            .unwrap();
        assert!(
            tracker
                .check_and_insert(&loc(1, &[13, 1]), false, 0)
                .is_err()
        );
        assert!(tracker.check_and_insert(&loc(1, &[13]), false, 2).is_err());
        tracker.check_and_insert(&loc(1, &[13]), false, 0).unwrap();
        tracker
            .check_and_insert(&loc(1, &[14, 1]), false, 1)
            .unwrap();
    }

    #[test]
    fn rejected_destination_keeps_the_small_table_until_the_ninth_accepted_write() {
        let mut tracker = DestinationOverlapTracker::new();
        let first = loc(1, &[1]);
        tracker.check_and_insert(&first, true, 0).unwrap();
        assert!(matches!(&tracker, DestinationOverlapTracker::Small {
            first: Some(_), remaining
        } if remaining.capacity() == 0));
        assert!(tracker.check_and_insert(&first, true, 0).is_err());

        for field in 2..=OVERLAP_INDEX_THRESHOLD as u64 {
            tracker
                .check_and_insert(&loc(1, &[field]), true, 0)
                .unwrap();
        }
        assert!(tracker.check_and_insert(&loc(1, &[]), false, 0).is_err());
        assert!(matches!(&tracker, DestinationOverlapTracker::Small {
            first: Some(_), remaining
        } if remaining.len() == OVERLAP_INDEX_THRESHOLD - 1));

        let ninth = loc(1, &[9]);
        tracker.check_and_insert(&ninth, true, 0).unwrap();
        assert!(matches!(tracker, DestinationOverlapTracker::Indexed(_)));
        for field in 1..=9 {
            assert!(
                tracker
                    .check_and_insert(&loc(1, &[field]), true, 0)
                    .is_err()
            );
        }
        tracker.check_and_insert(&ninth, false, 0).unwrap();
        assert!(tracker.check_and_insert(&ninth, false, 1).is_err());
    }

    #[test]
    fn repeated_weak_writes_keep_parameter_zero_distinct_across_promotion() {
        let target = loc(1, &[1]);
        for other_parameter in [0, 1] {
            let mut tracker = DestinationOverlapTracker::new();
            for _ in 0..OVERLAP_INDEX_THRESHOLD {
                tracker.check_and_insert(&target, false, 0).unwrap();
            }
            tracker
                .check_and_insert(&target, false, other_parameter)
                .unwrap();
            assert!(matches!(tracker, DestinationOverlapTracker::Indexed(_)));
            assert!(tracker.check_and_insert(&target, true, 1).is_err());
            assert_eq!(
                tracker.check_and_insert(&target, true, 0).is_ok(),
                other_parameter == 0
            );
            tracker.check_and_insert(&target, false, 0).unwrap();
            assert_eq!(
                tracker.check_and_insert(&target, false, 1).is_ok(),
                other_parameter != 0
            );
        }
    }

    #[test]
    fn destination_overlap_tracker_matches_pairwise_oracle_across_promotion_and_conflicts() {
        let mut tracker = DestinationOverlapTracker::new();
        let mut accepted: Vec<(DescriptorLocation, bool, usize)> = Vec::new();

        // Populate past OVERLAP_INDEX_THRESHOLD to promote from Small to Indexed.
        for field in 1..=12u64 {
            let target = loc(1, &[field, 1]);
            assert!(brute_force_accepts(&accepted, &target, true, 0));
            assert!(tracker.check_and_insert(&target, true, 0).is_ok());
            accepted.push((target, true, 0));
        }
        assert!(matches!(tracker, DestinationOverlapTracker::Indexed(_)));

        // Positive and negative probe cases covering exact matches, selected
        // alternatives, multi-parameter weak writes, ancestors, descendants, and siblings.
        let probes: &[(DescriptorLocation, bool, usize, bool)] = &[
            // Positive: weak alternative on exact same slot and same parameter.
            (loc(1, &[3, 1]), false, 0, true),
            // Negative: weak write on exact same slot from a different parameter.
            (loc(1, &[3, 1]), false, 1, false),
            // Negative: duplicate strong write on exact same slot.
            (loc(1, &[3, 1]), true, 0, false),
            // Negative: strict ancestor strong write overlaps existing descendant.
            (loc(1, &[3]), true, 0, false),
            // Negative: strict ancestor weak write overlaps existing strong descendant.
            (loc(1, &[3]), false, 0, false),
            // Negative: whole-root strong write overlaps existing projected writes.
            (loc(1, &[]), true, 0, false),
            // Negative: strict descendant strong write overlaps existing ancestor.
            (loc(1, &[3, 1, 2]), true, 0, false),
            // Negative: strict descendant weak write overlaps existing strong ancestor.
            (loc(1, &[3, 1, 2]), false, 0, false),
            // Positive: disjoint sibling on same root.
            (loc(1, &[3, 2]), true, 0, true),
            // Positive: two weak writes from different params on a fresh slot.
            (loc(2, &[1, 1]), false, 1, true),
            (loc(2, &[1, 1]), false, 2, true),
            // Positive: weak descendant of a weak ancestor (no strong write).
            (loc(2, &[1, 1, 5]), false, 1, true),
            // Negative: strong write on a slot with multiple weak parameters.
            (loc(2, &[1, 1]), true, 1, false),
            // Negative: strong ancestor over existing weak writes.
            (loc(2, &[1]), true, 1, false),
            // Positive: weak write then strong write on same param and exact slot.
            (loc(2, &[2, 1]), false, 4, true),
            (loc(2, &[2, 1]), true, 4, true),
            // Negative: subsequent weak write from another param now conflicts with strong.
            (loc(2, &[2, 1]), false, 5, false),
        ];

        for (target, strong, param, expected_ok) in probes {
            let oracle = brute_force_accepts(&accepted, target, *strong, *param);
            assert_eq!(oracle, *expected_ok, "oracle mismatch for {target:?}");
            let result = tracker.check_and_insert(target, *strong, *param);
            assert_eq!(
                result.is_ok(),
                *expected_ok,
                "tracker mismatch for {target:?}"
            );
            if result.is_ok() {
                accepted.push((target.clone(), *strong, *param));
            }
        }
    }
}
