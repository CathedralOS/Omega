// Queries resolved storage coordinates, captured address families, write and access frames, and payload targets at flow cuts.

use super::*;

fn has_unpublishable_indirection(targets: &[StorageWriteTarget]) -> bool {
    targets.iter().any(|target| {
        matches!(
            target,
            StorageWriteTarget::Storage(write)
                if write.path.iter().any(|segment| matches!(
                    segment,
                    DescriptorPathSegment::AnyElement | DescriptorPathSegment::UnknownContents
                ))
        )
    })
}

fn normalize_write_targets(targets: &mut Vec<StorageWriteTarget>) {
    if targets.is_empty() {
        return;
    }
    for target in targets.iter_mut() {
        if let StorageWriteTarget::Storage(write) = target {
            write.path.truncate(
                write
                    .path
                    .iter()
                    .take_while(|segment| matches!(segment, DescriptorPathSegment::Field(_)))
                    .count(),
            );
        }
    }
    if targets.len() <= 1 {
        return;
    }
    if !targets.is_sorted() {
        targets.sort_unstable();
    }
    let mut write_cursor = 1usize;
    for read_cursor in 1..targets.len() {
        if !targets[write_cursor - 1].contains(&targets[read_cursor]) {
            if write_cursor != read_cursor {
                targets.swap(write_cursor, read_cursor);
            }
            write_cursor += 1;
        }
    }
    targets.truncate(write_cursor);
}

impl<'a> DescriptorAnalysis<'a> {
    pub fn location(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<DescriptorLocation> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        Self::resolved_storage(&self.dataflow, machine, state, location)?.into_local_coordinate()
    }

    /// Resolve a storage location that addresses an element of a collection
    /// or view via a captured runtime projection (such as `@mutable readers[i]`
    /// on `readers: @mutable [Reader]`).
    pub(crate) fn projected_storage_location(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<DescriptorLocation> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        let StorageResolution::Projected(DescriptorCallOrigin::Argument { source, projection }) =
            Self::resolved_storage(&self.dataflow, machine, state, location)?
        else {
            return None;
        };
        let root_type = *machine.place_types.get(&source)?;
        let raw = projection.captured_storage_path()?;
        let mut path = Vec::with_capacity(raw.len());
        let mut current = Some(root_type);
        let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
        for segment in raw {
            let owner = self.dataflow.type_index.unique(current?)?;
            match segment {
                terminal_psi::StructuralPathSegment::Field(identity) => {
                    let fields = match case_fields.take() {
                        Some(fields) => fields,
                        None => owner.shape.direct_fields()?,
                    };
                    let field = crate::exactly_one::exactly_one(fields.iter(), |field| {
                        field.identity == identity && !field.relevance.is_erased()
                    })?;
                    path.push(DescriptorPathSegment::Field(field.id));
                    current = match field.field_type {
                        terminal_psi::StructuralFieldType::Structural(id) => Some(id),
                        _ => None,
                    };
                }
                terminal_psi::StructuralPathSegment::Case(id) if case_fields.is_none() => {
                    let case =
                        crate::exactly_one::exactly_one(owner.shape.sum_cases()?.iter(), |case| {
                            case.id == id
                        })?;
                    case_fields = Some(case.fields.as_slice());
                    path.push(DescriptorPathSegment::Case(id));
                }
                terminal_psi::StructuralPathSegment::FixedIndex(index) if case_fields.is_none() => {
                    let element = match owner.shape {
                        terminal_psi::StructuralTypeShape::FixedArray { element, length } => {
                            if index >= length.literal()? {
                                return None;
                            }
                            element
                        }
                        terminal_psi::StructuralTypeShape::ElementView { element, .. } => element,
                        _ => return None,
                    };
                    current = Some(element);
                    path.push(DescriptorPathSegment::FixedIndex(index));
                }
                terminal_psi::StructuralPathSegment::RuntimeIndex { index, .. }
                    if case_fields.is_none() =>
                {
                    let element = match owner.shape {
                        terminal_psi::StructuralTypeShape::FixedArray { element, .. }
                        | terminal_psi::StructuralTypeShape::ElementView { element, .. } => element,
                        _ => return None,
                    };
                    current = Some(element);
                    path.push(DescriptorPathSegment::RuntimeIndex { selector: index });
                }
                terminal_psi::StructuralPathSegment::AllElements if case_fields.is_none() => {
                    let element = match owner.shape {
                        terminal_psi::StructuralTypeShape::FixedArray { element, .. }
                        | terminal_psi::StructuralTypeShape::ElementView { element, .. } => element,
                        _ => return None,
                    };
                    current = Some(element);
                    path.push(DescriptorPathSegment::AnyElement);
                }
                terminal_psi::StructuralPathSegment::Referent if case_fields.is_none() => {
                    let terminal_psi::StructuralTypeShape::Reference { referent, .. } = owner.shape
                    else {
                        return None;
                    };
                    current = Some(referent);
                    path.push(DescriptorPathSegment::Referent);
                }
                _ => return None,
            }
        }
        case_fields
            .is_none()
            .then_some(DescriptorLocation { root: source, path })
    }

    /// The local homes actually held by a reference value before an operation.
    /// Only direct, complete addresses can justify handing back erased storage.
    /// Incoming values, opaque accounts and indirect projections require the
    /// ordinary typed reference analysis.
    pub(crate) fn local_reference_homes(
        &mut self,
        identity: MachineId,
        at: DescriptorPosition,
        slot: &DescriptorLocation,
    ) -> Option<Vec<(PlaceId, Vec<terminal_psi::StructuralPathSegment>)>> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&at)?;
        let values = self.dataflow.read(machine, state, slot)?;
        if values.is_empty() {
            return None;
        }
        values
            .into_iter()
            .map(|origin| {
                let (source, path) = match origin {
                    Origin::Storage(location) if &location != slot => {
                        let value_type = *machine.place_types.get(&location.root)?;
                        (
                            location.root,
                            self.dataflow
                                .type_index
                                .descriptor_path(value_type, &location.path)?,
                        )
                    }
                    Origin::Backing(DescriptorCallOrigin::Argument { source, projection }) => {
                        (source, projection.captured_storage_path()?)
                    }
                    _ => return None,
                };
                (!path.contains(&terminal_psi::StructuralPathSegment::Referent))
                    .then_some((source, path))
            })
            .collect()
    }

    /// Remove lenders whose captured address and type match this initializer.
    /// An unresolved initializer supplies no evidence for any pending lender.
    pub(crate) fn match_reference_initializer(
        &mut self,
        machine: MachineId,
        at: DescriptorPosition,
        input: &DescriptorLocation,
        reference: semantic_vocabulary::StructuralTypeId,
        pending: &mut Vec<&(PlaceId, Vec<terminal_psi::StructuralPathSegment>)>,
    ) -> Option<bool> {
        if pending.is_empty() {
            return Some(true);
        }
        if let Some(captures) = self.local_reference_homes(machine, at, input) {
            let types = self.dataflow.types;
            let flow = self.dataflow.machine(machine)?;
            for capture in &captures {
                if crate::reference_source_projection_compatible(
                    types.iter(),
                    *flow.place_types.get(&capture.0)?,
                    &capture.1,
                    reference,
                ) && let Ok(index) = pending.binary_search(&capture)
                {
                    pending.remove(index);
                }
            }
        }
        Some(pending.is_empty())
    }

    /// One complete captured storage address, including indexed backing.
    /// Unknown or competing addresses cannot establish a singular projection.
    pub fn storage_projection(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<DescriptorCallOrigin> {
        let mut family = self
            .captured_storage_family(identity, position, location)
            .ok()?;
        if family.len() != 1 {
            return None;
        }
        family.pop()
    }

    /// A use through a stored input reference follows the pointer present at
    /// this cut. An indexed address can be exact without naming a static
    /// descriptor slot in the machine.
    pub fn observed_storage_family(
        &mut self,
        machine: &TerminalMachine,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Result<Option<Vec<DescriptorCallOrigin>>, &'static str> {
        let detail = match self.captured_storage_family_if_active(machine.id, position, location) {
            Ok(family) => return Ok(family),
            Err(detail) => detail,
        };
        let crossing = location
            .path
            .iter()
            .rposition(|step| *step == DescriptorPathSegment::Referent)
            .ok_or(detail)?;
        let slot = DescriptorLocation {
            root: location.root,
            path: location.path[..crossing].to_vec(),
        };
        let types = self.dataflow.types;
        let type_index = &self.dataflow.type_index;
        let reference = type_index
            .descriptor_location_type(
                machine.structural_place_type(slot.root).ok_or(detail)?,
                &slot.path,
            )
            .ok_or(detail)?;
        let StructuralTypeShape::Reference { referent, .. } =
            type_index.find(reference).ok_or(detail)?.shape
        else {
            return Err(detail);
        };
        let rest = type_index
            .descriptor_path(reference, &location.path[crossing..])
            .ok_or(detail)?;
        let Some((terminal_psi::StructuralPathSegment::Referent, suffix)) = rest.split_first()
        else {
            return Err(detail);
        };
        if !crate::projection_stays_in_inline_storage(types.iter(), referent, suffix) {
            return Err(detail);
        }
        let DescriptorCallOrigin::Argument { source, projection } = self
            .unchanged_selected_input_reference(machine, position, &slot)
            .ok_or(detail)?
        else {
            return Err(detail);
        };
        let target = DescriptorCallOrigin::Argument {
            source,
            projection: projection.then(&Projection::new(&rest)),
        };
        let graph = self.dataflow.machine(machine.id).ok_or(detail)?;
        let before = self
            .dataflow
            .snapshots
            .get(&machine.id)
            .and_then(|row| row.ready())
            .and_then(|ready| ready.state_at(&position))
            .ok_or(detail)?;
        self.dataflow.checked_storage_family_if_active(
            graph,
            before,
            StorageResolution::Projected(target),
        )
    }

    /// All captured addresses that this storage use can name. This is a
    /// complete address family, not loan permission or proof that two
    /// independently selected families choose the same member. Unknown
    /// arrivals invalidate the whole query; no partial family is returned.
    pub fn captured_storage_family(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        self.captured_storage_family_if_active(identity, position, location)?
            .ok_or("captured storage family is empty")
    }

    /// Like `captured_storage_family`, returning `Ok(None)` when every arrival
    /// of this reference slot comes from an inactive sum case (`Empty`).
    pub fn captured_storage_family_if_active(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Result<Option<Vec<DescriptorCallOrigin>>, &'static str> {
        let machine = self
            .dataflow
            .machine(identity)
            .ok_or("captured storage machine is absent or stale")?;
        self.dataflow
            .prepare_states_checked(identity)
            .map_err(|error| {
                error
                    .detail()
                    .unwrap_or("captured storage snapshots could not be reconstructed")
            })?;
        let package_homes = self.opened_call_homes(
            identity,
            position,
            machine.direct_call(position).map(|call| call.owner),
        );
        let state = self
            .dataflow
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .and_then(|ready| ready.state_at(&position))
            .ok_or("captured storage position has no reachable snapshot")?;
        let resolution = Self::resolved_storage(&self.dataflow, machine, state, location)
            .or_else(|| Self::local_input_home(location, &package_homes))
            .ok_or("captured storage family has a missing, cyclic or unknown arrival")?;
        self.dataflow
            .checked_storage_family_if_active(machine, state, resolution)
    }

    /// Capture an actual source before it is transported. This keeps
    /// its selector proofs and formation position; it grants no access.
    pub fn borrowed_source_storage_family(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        source: PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        self.dataflow
            .prepare_states_checked(identity)
            .map_err(|error| {
                error
                    .detail()
                    .unwrap_or("borrowed argument snapshots cannot be reconstructed")
            })?;
        let machine = self
            .dataflow
            .machine(identity)
            .ok_or("borrowed argument machine is absent or stale")?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .and_then(|ready| ready.state_at(&position))
            .ok_or("borrowed argument has no reachable formation snapshot")?;
        let root = *machine
            .place_types
            .get(&source)
            .ok_or("borrowed argument source has no declared type")?;
        let (prefix, projection) =
            crate::descriptors::descriptor_results::terminal_flow::borrowed_source_projection(
                &self.dataflow.type_index,
                source,
                path,
                root,
                position,
            )
            .ok_or("borrowed argument has no complete source projection")?;
        let depth = DescriptorReadDepth::at(machine, state, None);
        let values = self
            .dataflow
            .captured_source_value(machine, state, &prefix, projection.as_ref(), &depth)
            .ok_or("borrowed argument has no captured source value")?;
        let resolution = self
            .dataflow
            .captured_value_storage(
                machine,
                state,
                &DescriptorLocation::whole(source),
                &values,
                &depth,
                None,
                &mut Vec::new(),
                None,
            )
            .ok_or("borrowed argument has missing or unresolved captured storage")?;
        self.dataflow
            .checked_storage_family(machine, state, resolution)
    }

    /// Resolve the storage family lent by a view descriptor held at `location`
    /// (such as an `ElementView` or `ByteSequence` descriptor passed to a call
    /// or written through).
    pub fn descriptor_backing_storage_family(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        self.dataflow
            .prepare_states_checked(identity)
            .map_err(|error| {
                error
                    .detail()
                    .unwrap_or("descriptor backing snapshots cannot be reconstructed")
            })?;
        let machine = self
            .dataflow
            .machine(identity)
            .ok_or("descriptor backing machine is absent or stale")?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
            .and_then(|ready| ready.state_at(&position))
            .ok_or("descriptor backing has no reachable snapshot")?;
        let depth = DescriptorReadDepth::at(machine, state, None);
        let values = self
            .dataflow
            .read_with_depth(machine, state, location, &depth)
            .ok_or("descriptor backing has no captured value")?;
        let resolution = self
            .dataflow
            .descriptor_backing_storage(machine, state, location, &values, &depth)
            .ok_or("descriptor backing has missing or unresolved captured storage")?;
        self.dataflow
            .checked_storage_family(machine, state, resolution)
    }

    // Actions at one flow position can have different genuine prestates.
    // Their queries stay outside the position-only storage query table.
    pub fn location_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
        location: &DescriptorLocation,
    ) -> Option<DescriptorLocation> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        self.dataflow.canonical_storage(
            machine,
            self.dataflow.invocation_state(identity, position, owner)?,
            location,
            None,
        )
    }

    /// The same complete-family query at an invocation action's genuine
    /// prestate. Cleanup prefixes can differ at one flow position, so this
    /// follows `location_at` and deliberately stays outside position-only reuse.
    pub fn captured_storage_family_at(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
        location: &DescriptorLocation,
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        let machine = self
            .dataflow
            .machine(identity)
            .ok_or("captured storage machine is absent or stale")?;
        self.dataflow
            .prepare_states_checked(identity)
            .map_err(|error| {
                error
                    .detail()
                    .unwrap_or("captured storage snapshots could not be reconstructed")
            })?;
        let package_homes = self.opened_call_homes(identity, position, Some(owner));
        let state = self
            .dataflow
            .invocation_state(identity, position, owner)
            .ok_or("captured storage action has no reachable prestate")?;
        let resolution = self
            .dataflow
            .resolve_storage(machine, state, location, None)
            .or_else(|| Self::local_input_home(location, &package_homes))
            .ok_or("captured storage family has a missing, cyclic or unknown arrival")?;
        self.dataflow
            .checked_storage_family(machine, state, resolution)
    }

    /// Resolve `location` in the snapshot `state` of `machine`, afresh on
    /// every call (see `StorageQueries`).
    pub(super) fn resolved_storage(
        dataflow: &DescriptorDataflow<'_>,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
    ) -> Option<StorageResolution> {
        let depth = DescriptorReadDepth::at(machine, state, None);
        dataflow.resolve_storage_with_depth(machine, state, location, &depth)
    }

    pub fn storage_origins(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorLocation>> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        self.dataflow.storage_origins(machine, state, location)
    }

    /// Return the sorted set of caller local/parameter roots reachable from any
    /// writable or potentially mutating structural argument of the direct call
    /// at `position`. A `SharedBorrow` argument to a checked machine in typed
    /// memory without native write reach (and with no native-address scalar
    /// arguments) whose formal type permits no shared interior mutation
    /// (`SharedMutation::None`) cannot mutate caller storage. Returns `None`
    /// (fail-closed) if any remaining argument lacks a resolved location or
    /// carries an unresolved/opaque origin that could alias an arbitrary local.
    pub(crate) fn direct_call_exposed_roots(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
    ) -> Option<Vec<PlaceId>> {
        fn collect_call_origin(origin: &DescriptorCallOrigin, exposed: &mut Vec<PlaceId>) -> bool {
            match origin {
                DescriptorCallOrigin::Argument { source, .. } => {
                    exposed.push(*source);
                    true
                }
                DescriptorCallOrigin::Empty
                | DescriptorCallOrigin::Literal { .. }
                | DescriptorCallOrigin::AccessFormation { .. } => true,
                DescriptorCallOrigin::NativeAddress { .. }
                | DescriptorCallOrigin::Invocation { .. } => false,
            }
        }
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let call = machine.direct_call(position)?;
        let callee = match call.target {
            DescriptorInvocationTarget::Machine(callee_id) => self.dataflow.machine(callee_id),
            _ => None,
        };
        let typed_immutable_callee = callee.filter(|callee| {
            callee.private_storage.typed_memory
                && callee.private_storage.no_native_write_reach
                && call.native_address_arguments.is_empty()
        });
        let immutable_shared_arg = |arg_index: usize| -> bool {
            let Some(callee) = typed_immutable_callee else {
                return false;
            };
            let Some(formal_type) = callee
                .places
                .iter()
                .find_map(|place| match place.definition {
                    DescriptorDefinition::Parameter {
                        position,
                        access: StructuralAccess::SharedBorrow,
                        structural_type,
                    } if position == arg_index => Some(structural_type),
                    _ => None,
                })
            else {
                return false;
            };
            crate::shared_mutation_indexed(&self.dataflow.type_index, formal_type, &[])
                == crate::SharedMutation::None
        };
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        let mut exposed = Vec::new();
        for (arg_index, argument) in call.arguments.iter().enumerate() {
            if immutable_shared_arg(arg_index) {
                continue;
            }
            let location = argument.as_ref()?;
            exposed.push(location.root);
            if let Some(origins) = self.dataflow.read(machine, state, location) {
                for origin in origins.iter() {
                    match origin {
                        Origin::Storage(target) | Origin::Incoming(target) => {
                            exposed.push(target.root);
                        }
                        Origin::IncomingContents(query, _) => {
                            exposed.push(query.root);
                        }
                        Origin::Backing(call_origin) => {
                            if !collect_call_origin(call_origin, &mut exposed) {
                                return None;
                            }
                        }
                        Origin::Provider(_) => {}
                        Origin::CapturedStorage(resolution) => match resolution {
                            StorageResolution::Unique(target)
                            | StorageResolution::OpaqueLocation(target, _) => {
                                exposed.push(target.root);
                            }
                            StorageResolution::CapturedEntry { location, entry } => {
                                exposed.push(location.root);
                                exposed.push(entry.root);
                            }
                            StorageResolution::Projected(call_origin)
                            | StorageResolution::OpaqueProjection(call_origin, _) => {
                                if !collect_call_origin(call_origin, &mut exposed) {
                                    return None;
                                }
                            }
                            StorageResolution::Alternatives(origins)
                            | StorageResolution::OpaqueAlternatives(origins, _) => {
                                for call_origin in origins {
                                    if !collect_call_origin(call_origin, &mut exposed) {
                                        return None;
                                    }
                                }
                            }
                        },
                        Origin::ProducedContents(_) | Origin::OwnerBacking(_) => return None,
                    }
                }
            }
        }
        exposed.sort_unstable();
        exposed.dedup();
        Some(exposed)
    }

    /// A write matters even if the old value is restored before return.
    /// Read the operation's actual invalidations and transfers at its
    /// pre-operation cut, rather than comparing final descriptor values.
    /// `None` means the storage effect could not be placed; it must use
    /// the caller's conservative ceiling, never an empty frame.
    pub(crate) fn storage_writes(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
    ) -> Result<Option<Vec<DescriptorLocation>>, &'static str> {
        self.dataflow.storage_writes(identity, position)
    }

    /// The frame names entry storage that this body may write, including
    /// delegated writes. It says nothing about the final values or about
    /// permission to invoke the body. Unknown calls and unresolved origins
    /// keep the conservative ceiling (`None`).
    pub(crate) fn write_frame(
        &mut self,
        identity: MachineId,
    ) -> Result<Option<Vec<StorageWriteTarget>>, &'static str> {
        let cached = self
            .dataflow
            .local_write_frames
            .get(&identity)
            .map(|(frame, _)| frame.clone())
            .or_else(|| {
                (!self.dataflow.is_excluded_shared(identity))
                    .then(|| {
                        self.dataflow
                            .shared
                            .and_then(|shared| shared.precise_write_frame(identity))
                    })
                    .flatten()
            });
        let owned;
        let frame = if let Some(cached) = cached {
            owned = cached;
            let Some(frame) = owned.as_ref().as_ref() else {
                return Ok(None);
            };
            frame
        } else {
            self.dataflow.prepare_write_frame(identity)?;
            let Some(frame) = self
                .dataflow
                .cached_write_frame(identity)
                .and_then(|writes| writes.as_ref().as_ref())
            else {
                return Ok(None);
            };
            frame
        };
        // A published write frame only encodes inline parameter field paths;
        // writes through unlocated parameter references, views, or opaque owner
        // debts cannot be widened to inline fields without losing aliasing
        // soundness across callers. Keep them internal and publish the ceiling.
        if has_unpublishable_indirection(frame) {
            return Ok(None);
        }
        // Keep precise crossings in the internal transitive frame. Only
        // publication widens to the existing field-only contract shape.
        let mut published = frame.to_vec();
        normalize_write_targets(&mut published);
        Ok(Some(published))
    }

    /// Return the internal transitive write frame without coarsening
    /// sum-case payload paths to field-only prefixes.
    pub(crate) fn precise_write_frame(
        &mut self,
        identity: MachineId,
    ) -> Result<Option<std::sync::Arc<Option<Vec<StorageWriteTarget>>>>, &'static str> {
        if let Some((local, _)) = self.dataflow.local_write_frames.get(&identity) {
            return Ok(Some(local.clone()));
        }
        if !self.dataflow.is_excluded_shared(identity)
            && let Some(cached) = self
                .dataflow
                .shared
                .and_then(|shared| shared.precise_write_frame(identity))
        {
            return Ok(Some(cached));
        }
        self.dataflow.prepare_precise_write_frame(identity)?;
        Ok(self.dataflow.cached_write_frame(identity).cloned())
    }

    pub(crate) fn direct_write_frame_dependency(
        &mut self,
        identity: MachineId,
        static_callbacks: &[super::super::engine::StaticCallbackWriteSite<'_>],
        forwarded_calls: &[super::super::engine::ForwardedWriteSite<'_>],
        tracks_native_addresses: bool,
    ) -> Result<super::super::engine::RawDirectWriteFrameDependency, &'static str> {
        let mut raw = self.dataflow.infer_direct_write_frame_dependency(
            identity,
            static_callbacks,
            forwarded_calls,
            tracks_native_addresses,
        )?;
        if let Some((fixed, _)) = &mut raw.fixed {
            if has_unpublishable_indirection(fixed) {
                raw.fixed = None;
            } else {
                normalize_write_targets(fixed);
            }
        }
        Ok(raw)
    }

    /// Keep each operation at its original instruction and operand. A
    /// complete frame also requires complete frames for actual callees,
    /// reached through the existing invocation graph. Callers traverse
    /// that shared graph with their own argument context; the summary
    /// never expands all possible call paths.
    pub(crate) fn storage_access_frame(
        &mut self,
        identity: MachineId,
    ) -> Result<Option<&[(DescriptorPosition, usize)]>, &'static str> {
        self.dataflow.prepare_access_frame(identity)?;
        Ok(self
            .dataflow
            .summaries
            .get(&identity)
            .and_then(Option::as_ref)
            .and_then(|summary| summary.storage_frame.accesses.as_ref())
            .and_then(|accesses| accesses.as_ref().as_deref()))
    }

    /// The permission checker proved these abstract calls cannot reach
    /// its governed storage. Keep that local proof out of shared caller summaries.
    pub(crate) fn accesses_outside_isolated_calls(
        &mut self,
        identity: MachineId,
        sites: &[(DescriptorPosition, terminal_psi::InvocationOwner)],
    ) -> Result<Option<Vec<(DescriptorPosition, usize)>>, &'static str> {
        self.dataflow.infer_access_frame(identity, sites, true)
    }

    /// The permission walk checks known callees at their actual incoming sites.
    /// The caller has accounted for every write at the listed open invocations.
    pub(crate) fn direct_accesses_outside_checked_calls(
        &mut self,
        identity: MachineId,
        sites: &[(DescriptorPosition, terminal_psi::InvocationOwner)],
    ) -> Result<Option<Vec<(DescriptorPosition, usize)>>, &'static str> {
        self.dataflow.infer_access_frame(identity, sites, false)
    }

    pub fn storage_access(
        &self,
        identity: MachineId,
        (position, input): (DescriptorPosition, usize),
    ) -> Option<(
        access_vocabulary::AccessOperation,
        &crate::descriptor_lifetimes::DescriptorFlowSource,
    )> {
        let step = self.dataflow.machine(identity)?.flow.get(&position)?;
        let (operation, source) = step.inputs.get(input)?.1.as_ref()?;
        Some((*operation, source))
    }

    pub fn payload_targets(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
    ) -> Option<Vec<DescriptorPayloadTarget>> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        if query.steps.is_empty()
            && machine
                .private_storage
                .unexposed_locals
                .binary_search(&query.root)
                .is_ok()
            && let Some(&root_type) = machine.place_types.get(&query.root)
            && !self.dataflow.is_descriptor(root_type)
            && let Some(decl) = self.dataflow.type_index.find(root_type)
            && !matches!(
                decl.shape,
                StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record {
                        storage: terminal_psi::StructuralRecordStorage::AccessView(_)
                            | terminal_psi::StructuralRecordStorage::Accessor(_),
                        ..
                    }
            )
            && self
                .dataflow
                .snapshots
                .get(&identity)?
                .ready()?
                .state_at(&position)
                .is_some()
        {
            return Some(vec![DescriptorPayloadTarget::Storage {
                location: DescriptorLocation::whole(query.root),
                completed: None,
            }]);
        }
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .state_at(&position)?;
        self.dataflow
            .contents_targets(machine, state, query)
            .map(|targets| targets.into_iter().collect())
    }

    pub(crate) fn arrival_payload_targets(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
    ) -> Option<Vec<DescriptorPayloadTarget>> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let states = &self.dataflow.snapshots.get(&identity)?.ready()?.arrivals;
        self.dataflow
            .contents_targets(machine, states.get(&position)?, query)
            .map(|targets| targets.into_iter().collect())
    }
}
