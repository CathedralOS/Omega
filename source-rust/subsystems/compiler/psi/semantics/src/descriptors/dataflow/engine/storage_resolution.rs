//! Storage family validation, canonical coordinate resolution, and descriptor slot reads.

use super::*;

const EMPTY_STORAGE_FAMILY: &str = "captured storage family is empty";

pub(crate) struct StorageExpansion {
    equation: DescriptorLocation, // Storage place or reference prefix currently being expanded on this branch.
    remaining: usize, // Suffix length left at that equation; re-entering with >= remaining means a cycle.
}

// A branch borrows all ancestor bounds. Only rows from its own start onward
// can change, so even an early return restores the caller's history.
struct ExpansionBranch<'a> {
    entries: &'a mut Vec<StorageExpansion>, // Shared ancestor stack; `Drop` truncates back to `start` on return or `?`.
    start: usize, // Watermark owned by this branch so sibling branches stay isolated.
}

impl<'a> ExpansionBranch<'a> {
    fn new(entries: &'a mut Vec<StorageExpansion>) -> Self {
        Self {
            start: entries.len(),
            entries,
        }
    }

    fn record(&mut self, equation: DescriptorLocation, remaining: usize) -> Option<()> {
        if let Some(index) = self
            .entries
            .iter()
            .rposition(|entry| entry.equation == equation)
        {
            if remaining >= self.entries[index].remaining {
                return None;
            }
            if index >= self.start {
                self.entries[index].remaining = remaining;
                return Some(());
            }
        }
        // The nearest row supersedes any inherited bound until this branch exits.
        self.entries.push(StorageExpansion {
            equation,
            remaining,
        });
        Some(())
    }
}

impl Drop for ExpansionBranch<'_> {
    fn drop(&mut self) {
        self.entries.truncate(self.start);
    }
}

// Normalize the owned buffer in place. Only a single distinct origin can
// establish a projection, even when several branches resolve to it.
fn collapse_storage_alternatives(
    mut origins: Vec<DescriptorCallOrigin>,
    unavailable: Option<&'static str>,
) -> Option<StorageResolution> {
    if !origins.is_sorted_by(|left, right| left < right) {
        origins.sort_unstable();
        origins.dedup();
    }
    match (origins.len(), unavailable) {
        (0, _) => None,
        (1, None) => origins.pop().map(StorageResolution::Projected),
        (1, Some(reason)) => origins
            .pop()
            .map(|origin| StorageResolution::OpaqueProjection(origin, reason)),
        (_, None) => Some(StorageResolution::Alternatives(origins)),
        (_, Some(reason)) => Some(StorageResolution::OpaqueAlternatives(origins, reason)),
    }
}

impl<'a> DescriptorDataflow<'a> {
    fn access_view_provider_formation(
        &self,
        machine: &DescriptorMachine,
        place: semantic_vocabulary::PlaceId,
        reference_or_carrier: semantic_vocabulary::StructuralTypeId,
        provider: &crate::descriptor_results::DescriptorProviderOrigin<Origin>,
    ) -> Option<DescriptorCallOrigin> {
        if !provider.is_access_view {
            return None;
        }
        let operation = provider
            .invocations
            .first()
            .and_then(|site| match site.owner {
                terminal_psi::InvocationOwner::Operation(operation) => Some(operation),
                terminal_psi::InvocationOwner::InvokeNoNormal(_)
                | terminal_psi::InvocationOwner::Cleanup { .. } => None,
            })?;
        let carrier = match &self.type_index.find(reference_or_carrier)?.shape {
            StructuralTypeShape::Reference { referent, .. } => *referent,
            _ => reference_or_carrier,
        };
        Some(DescriptorCallOrigin::AccessFormation {
            machine: machine.id,
            operation,
            place,
            carrier,
            projection: Projection::new(&[]),
        })
    }

    pub(crate) fn checked_storage_family(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        resolution: StorageResolution,
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        self.checked_storage_family_if_active(machine, state, resolution)?
            .ok_or(EMPTY_STORAGE_FAMILY)
    }

    pub(crate) fn checked_storage_family_if_active(
        &self,
        machine: &DescriptorMachine,
        _state: &State,
        resolution: StorageResolution,
    ) -> Result<Option<Vec<DescriptorCallOrigin>>, &'static str> {
        if let Some(reason) = resolution.unavailable() {
            return Err(reason);
        }
        let origins = match resolution {
            StorageResolution::Unique(location)
            | StorageResolution::CapturedEntry { location, .. } => vec![
                self.storage_projection(machine, &location)
                    .ok_or("captured storage location has no exact declared path")?,
            ],
            StorageResolution::Projected(origin) => vec![origin],
            StorageResolution::Alternatives(origins) => origins,
            StorageResolution::OpaqueLocation(..)
            | StorageResolution::OpaqueProjection(..)
            | StorageResolution::OpaqueAlternatives(..) => {
                unreachable!("unavailable family was refused")
            }
        };
        if origins.is_empty() {
            return Ok(None);
        }
        self.validate_storage_origins(machine, &origins)?;
        Ok(Some(origins))
    }

    pub(super) fn validate_storage_origins(
        &self,
        machine: &DescriptorMachine,
        origins: &[DescriptorCallOrigin],
    ) -> Result<(), &'static str> {
        for origin in origins {
            if let DescriptorCallOrigin::NativeAddress {
                machine: owner,
                place,
                carrier,
                projection,
                ..
            } = origin
            {
                let owner = self
                    .machine(*owner)
                    .ok_or("native reference formation lost its machine")?;
                if owner.place_types.get(place) != Some(carrier) {
                    return Err("native reference formation lost its typed descriptor");
                }
                let declaration = self
                    .type_index
                    .find(*carrier)
                    .ok_or("native reference type is absent")?;
                let referent = match &declaration.shape {
                    StructuralTypeShape::Reference { referent, .. } => *referent,
                    // A slice's element projections start at the bounded view.
                    shape if shape.native_slice_access().is_some() => *carrier,
                    _ => return Err("native formation does not have reference type"),
                };
                let path = projection
                    .validate_captured_storage_address(|at| owner.flow.contains_key(&at))?
                    .ok_or("native reference has an unresolved captured window")?;
                if crate::runtime_read_projection_tip(&*self.type_index, referent, &path).is_none()
                    && crate::runtime_structural_field(&*self.type_index, referent, &path).is_none()
                {
                    return Err("native reference projection does not follow its pointee type");
                }
                continue;
            }
            if let DescriptorCallOrigin::AccessFormation {
                machine: owner,
                place,
                carrier,
                projection,
                ..
            } = origin
            {
                let owner = self
                    .machine(*owner)
                    .ok_or("access view formation lost its machine")?;
                if !owner.place_types.contains_key(place) {
                    return Err("access view formation lost its typed descriptor");
                }
                let path = projection
                    .validate_captured_storage_address(|at| owner.flow.contains_key(&at))?
                    .ok_or("access view reference has an unresolved captured window")?;
                if crate::runtime_read_projection_tip(&*self.type_index, *carrier, &path).is_none()
                    && crate::runtime_structural_field(&*self.type_index, *carrier, &path).is_none()
                {
                    return Err("access view projection does not follow its carrier type");
                }
                continue;
            }
            let DescriptorCallOrigin::Argument { source, projection } = origin else {
                return Err("captured storage family has no original storage source");
            };
            let value_type = *machine
                .place_types
                .get(source)
                .ok_or("captured storage source is absent or stale")?;
            machine
                .place_definition(*source)
                .ok_or("captured storage source has no current declaration")?;
            // A view the invocation's own region bounds is named by its
            // descriptor's declared path, whatever its address lost.
            let valid_within_region = || {
                self.slot_kind.tracks_references()
                    && projection.is_within_region_enclosing_storage()
                    && projection.original_descriptor_path().is_some_and(|path| {
                        path.is_empty()
                            || crate::runtime_read_projection_tip(
                                &*self.type_index,
                                value_type,
                                path,
                            )
                            .is_some()
                            || crate::runtime_structural_field(&*self.type_index, value_type, path)
                                .is_some()
                    })
            };
            match projection.validate_captured_storage_address(|at| machine.flow.contains_key(&at))
            {
                Ok(Some(path)) => {
                    if projection.has_captured_reference_crossing()?
                        && !self.slot_kind.tracks_references()
                    {
                        return Err("captured storage crossing needs reference tracking");
                    }
                    // A loan can name a range of an array before a recast gives
                    // those bytes their displayed type. Check the bounds against
                    // the array at the captured path.
                    let declared = match path.split_last() {
                        Some((StructuralPathSegment::FixedRange { start, end }, backing)) => {
                            crate::runtime_structural_path_tip(
                                &*self.type_index,
                                value_type,
                                backing,
                            )
                            .and_then(|array| array.shape.fixed_range_element(*start, *end))
                            .is_some()
                        }
                        _ => {
                            crate::runtime_read_projection_tip(&*self.type_index, value_type, &path)
                                .is_some()
                                || crate::runtime_structural_field(
                                    &*self.type_index,
                                    value_type,
                                    &path,
                                )
                                .is_some()
                        }
                    };
                    if !declared {
                        return Err("captured storage source has no exact declared path");
                    }
                }
                Ok(None) => {
                    if projection.has_captured_reference_crossing()? {
                        if !self.slot_kind.tracks_references() {
                            return Err("captured storage crossing needs reference tracking");
                        }
                        if !valid_within_region() {
                            return Err(
                                "captured storage window has an unresolved reference crossing",
                            );
                        }
                    }
                }
                Err(error) => {
                    let valid_element_reference = self.slot_kind.tracks_references()
                        && projection
                            .stripped_reference_origin_path()
                            .is_some_and(|origin_path| {
                                let Some(crossing) = origin_path.iter().rposition(|step| {
                                    *step
                                        == terminal_psi::ReferenceOriginProjection::Exact(
                                            StructuralPathSegment::Referent,
                                        )
                                }) else {
                                    return false;
                                };
                                let Some(referent) = crate::reference_origin_type(
                                    &*self.type_index,
                                    value_type,
                                    &origin_path[..=crossing],
                                ) else {
                                    return false;
                                };
                                let Some(tail) = origin_path[crossing + 1..]
                                    .iter()
                                    .map(|step| match step {
                                        terminal_psi::ReferenceOriginProjection::Exact(segment) => {
                                            Some(segment.clone())
                                        }
                                        terminal_psi::ReferenceOriginProjection::Element => None,
                                    })
                                    .collect::<Option<Vec<_>>>()
                                else {
                                    return false;
                                };
                                tail.is_empty()
                                    || crate::runtime_read_projection_tip(
                                        &*self.type_index,
                                        referent,
                                        &tail,
                                    )
                                    .is_some()
                                    || crate::runtime_structural_field(
                                        &*self.type_index,
                                        referent,
                                        &tail,
                                    )
                                    .is_some()
                            });
                    if !valid_element_reference && !valid_within_region() {
                        return Err(error);
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn flow_location(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        resolution: Option<StorageResolution>,
    ) -> Result<DescriptorLocation, FlowLocationError> {
        // Loan packets have the address of their generic carrier. Resolve
        // the real storage and verify its binder before naming the packet.
        if location.path.last() == Some(&DescriptorPathSegment::UnknownContents) {
            return self
                .canonical_contents_packet(machine, state, location)
                .ok_or(FlowLocationError::InexactReferenceBacking);
        }
        let resolution = resolution.ok_or(FlowLocationError::InexactReferenceBacking)?;
        let origins = match resolution {
            StorageResolution::Unique(location)
            | StorageResolution::CapturedEntry { location, .. }
            | StorageResolution::OpaqueLocation(location, _) => return Ok(location),
            // Unknown contents still have a local variable whose uses keep
            // its possible input loans live. This grants no address authority.
            StorageResolution::OpaqueProjection(..) => return Ok(location.clone()),
            StorageResolution::OpaqueAlternatives(_, reason) => {
                return Err(FlowLocationError::InvalidStorage(reason));
            }
            StorageResolution::Projected(ref origin) => std::slice::from_ref(origin),
            StorageResolution::Alternatives(ref origins) => origins.as_slice(),
        };
        if origins.is_empty() {
            return Err(FlowLocationError::InvalidStorage(EMPTY_STORAGE_FAMILY));
        }
        self.validate_storage_origins(machine, origins)
            .map_err(FlowLocationError::InvalidStorage)?;
        // Track the variable's own lifetime. A valid address family cannot
        // establish that another variable holds the same reference.
        Ok(location.clone())
    }

    pub(crate) fn canonical_storage(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<DescriptorLocation> {
        self.canonical_storage_cow(machine, state, location, completed)
            .map(std::borrow::Cow::into_owned)
    }

    pub(crate) fn canonical_storage_cow<'loc>(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &'loc DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<std::borrow::Cow<'loc, DescriptorLocation>> {
        if state.slots.is_direct_storage(location) {
            return Some(std::borrow::Cow::Borrowed(location));
        }
        self.resolve_indirect_storage(machine, state, location, completed)?
            .into_local_coordinate()
            .map(std::borrow::Cow::Owned)
    }

    pub(crate) fn reference_backing_matches(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        backing: &DescriptorLocation,
        reference: StructuralTypeId,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<bool> {
        let path = self.resolved_location(machine, state, backing, depth)?.0;
        let root = *machine.place_types.get(&backing.root)?;
        Some(crate::reference_source_projection_compatible(
            &*self.type_index,
            root,
            &path,
            reference,
        ))
    }

    /// The indexed form of `is_descriptor`: the type needs exactly one
    /// declaration with a view-descriptor shape. Storage steps ask this per
    /// root, so they must not scan every declaration in the module.
    pub(crate) fn is_descriptor(&self, structural_type: StructuralTypeId) -> bool {
        self.type_index
            .unique(structural_type)
            .is_some_and(|declaration| declaration.shape.is_view_descriptor())
    }

    pub(crate) fn resolve_storage(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<StorageResolution> {
        if state.slots.is_direct_storage(location) {
            return Some(StorageResolution::Unique(location.clone()));
        }
        self.resolve_indirect_storage(machine, state, location, completed)
    }

    /// The caller has already ruled out direct storage for this location.
    pub(in crate::descriptors::dataflow) fn resolve_indirect_storage(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<StorageResolution> {
        let depth = DescriptorReadDepth::at(machine, state, None);
        let _capture = depth.capture(completed);
        self.resolve_indirect_with_depth(machine, state, location, &depth)
    }

    pub(super) fn root_storage_origins<'state>(
        &self,
        machine: &DescriptorMachine,
        state: &'state State,
        root: PlaceId,
    ) -> Option<&'state Value> {
        let value_type = *machine.place_types.get(&root)?;
        if matches!(machine.place_definition(root)?, DescriptorDefinition::Arrival { access } if *access != StructuralAccess::Owned)
            && !self.is_descriptor(value_type)
        {
            state.arrival_backing.get_whole(root)
        } else {
            state.slots.get_whole(root)
        }
    }

    pub(crate) fn resolve_storage_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<StorageResolution> {
        if state.slots.is_direct_storage(location) {
            let _guard = depth.enter()?;
            return Some(StorageResolution::Unique(location.clone()));
        }
        self.resolve_indirect_with_depth(machine, state, location, depth)
    }

    /// The caller already checked the alias index for this location.
    fn resolve_indirect_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<StorageResolution> {
        self.resolve_storage_branch(
            machine,
            state,
            location.clone(),
            depth,
            None,
            &mut Vec::new(),
        )
    }

    fn storage_alternatives(
        &self,
        machine: &DescriptorMachine,
        resolutions: impl IntoIterator<Item = Option<StorageResolution>>,
    ) -> Option<StorageResolution> {
        let resolutions = resolutions.into_iter();
        let branch_count = resolutions.size_hint().0;
        let mut origins = Vec::new();
        let mut unavailable = None;
        for resolution in resolutions {
            let resolution = resolution?;
            unavailable = unavailable.or(resolution.unavailable());
            let origin = match resolution {
                StorageResolution::Unique(location)
                | StorageResolution::CapturedEntry { location, .. }
                | StorageResolution::OpaqueLocation(location, _) => {
                    self.storage_projection(machine, &location)?
                }
                StorageResolution::Projected(origin)
                | StorageResolution::OpaqueProjection(origin, _) => origin,
                StorageResolution::Alternatives(alternatives)
                | StorageResolution::OpaqueAlternatives(alternatives, _) => {
                    if origins.is_empty() {
                        origins = alternatives;
                    } else {
                        origins.extend(alternatives);
                    }
                    continue;
                }
            };
            if origins.is_empty() {
                origins.reserve_exact(branch_count);
            }
            origins.push(origin);
        }
        collapse_storage_alternatives(origins, unavailable)
    }

    pub(super) fn captured_storage_origins(&self, resolution: StorageResolution) -> OriginSet {
        match resolution {
            StorageResolution::Unique(location)
                if !location.path.contains(&DescriptorPathSegment::Referent) =>
            {
                OriginSet::singleton(Origin::Storage(location))
            }
            StorageResolution::Projected(origin)
                if matches!(
                    &origin,
                    DescriptorCallOrigin::NativeAddress { .. }
                        | DescriptorCallOrigin::AccessFormation { .. }
                ) || matches!(&origin, DescriptorCallOrigin::Argument { projection, .. } if projection.has_captured_reference_crossing() == Ok(false)) =>
            {
                OriginSet::singleton(Origin::Backing(origin))
            }
            StorageResolution::Alternatives(origins) => origins
                .into_iter()
                .flat_map(|origin| {
                    self.captured_storage_origins(StorageResolution::Projected(origin))
                })
                .collect(),
            StorageResolution::OpaqueAlternatives(origins, reason) => origins
                .into_iter()
                .map(|origin| {
                    Origin::CapturedStorage(StorageResolution::OpaqueProjection(origin, reason))
                })
                .collect(),
            other => OriginSet::singleton(Origin::CapturedStorage(other)),
        }
    }

    /// A checked view-to-array conversion preserves its captured window and
    /// gives later projections a declared array type at the window's start.
    fn window_reference_matches(
        &self,
        machine: &DescriptorMachine,
        root: StructuralTypeId,
        projection: &Projection,
        reference: StructuralTypeId,
    ) -> Option<bool> {
        let window = projection
            .captured_array_window(&*self.type_index, root, |at| machine.flow.contains_key(&at))?;
        Some(crate::reference_source_projection_compatible(
            &*self.type_index,
            window.presentation,
            window.selection(),
            reference,
        ))
    }

    pub(super) fn storage_account_matches_reference(
        &self,
        machine: &DescriptorMachine,
        account: &StorageResolution,
        reference: StructuralTypeId,
    ) -> Option<bool> {
        // This is a declared-type check. append_storage_capture retains the
        // original capture or its reason for being opaque.
        let origin = account.singular_coordinate()?.projection(self, machine)?;
        let DescriptorCallOrigin::Argument { source, projection } = origin else {
            return None;
        };
        let root = *machine.place_types.get(&source)?;
        match projection.captured_address_path() {
            Ok(path) => Some(crate::reference_source_projection_compatible(
                &*self.type_index,
                root,
                &path,
                reference,
            )),
            Err(_) => self.window_reference_matches(machine, root, &projection, reference),
        }
    }

    /// An already captured account never consults a replacement pointer for
    /// its prefix. Only a newly projected crossing needs current lineage.
    fn append_storage_capture(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        account: &StorageResolution,
        suffix: &[StructuralPathSegment],
        depth: &DescriptorReadDepth<'_>,
        expansions: &mut Vec<StorageExpansion>,
    ) -> Option<StorageResolution> {
        let (origin, entry, unavailable) = match account {
            StorageResolution::Unique(location) => {
                (self.storage_projection(machine, location)?, None, None)
            }
            StorageResolution::CapturedEntry { location, entry } => (
                self.storage_projection(machine, location)?,
                Some(entry.clone()),
                None,
            ),
            StorageResolution::OpaqueLocation(location, reason) => (
                self.storage_projection(machine, location)?,
                None,
                Some(*reason),
            ),
            StorageResolution::Projected(origin) => (origin.clone(), None, None),
            StorageResolution::OpaqueProjection(origin, reason) => {
                (origin.clone(), None, Some(*reason))
            }
            _ => return None,
        };
        if matches!(
            origin,
            DescriptorCallOrigin::NativeAddress { .. }
                | DescriptorCallOrigin::AccessFormation { .. }
        ) {
            let mut projected = origin;
            match &mut projected {
                DescriptorCallOrigin::NativeAddress { projection, .. }
                | DescriptorCallOrigin::AccessFormation { projection, .. } => {
                    *projection = projection.then(&Projection::new(suffix));
                }
                _ => unreachable!(),
            }
            return Some(match unavailable {
                Some(reason) => StorageResolution::OpaqueProjection(projected, reason),
                None => StorageResolution::Projected(projected),
            });
        }
        let DescriptorCallOrigin::Argument { source, projection } = origin else {
            return None;
        };
        let composed = DescriptorCallOrigin::Argument {
            source,
            projection: projection.then(&Projection::new(suffix)),
        };
        if let Some(reason) = unavailable {
            if matches!(account, StorageResolution::OpaqueLocation(..)) {
                let DescriptorCallOrigin::Argument { projection, .. } = &composed else {
                    return None;
                };
                if let Ok(path) = projection.captured_address_path()
                    && let Some(location) = self.type_index.descriptor_location(
                        source,
                        *machine.place_types.get(&source)?,
                        &path,
                        None,
                    )
                {
                    return Some(StorageResolution::OpaqueLocation(location, reason));
                }
            }
            return Some(StorageResolution::OpaqueProjection(composed, reason));
        }
        if !suffix.contains(&StructuralPathSegment::Referent) {
            if let Some(entry) = entry {
                let DescriptorCallOrigin::Argument { projection, .. } = &composed else {
                    return None;
                };
                let path = projection.captured_address_path().ok()?;
                let location = self.type_index.descriptor_location(
                    source,
                    *machine.place_types.get(&source)?,
                    &path,
                    None,
                )?;
                return Some(StorageResolution::CapturedEntry { location, entry });
            }
            return Some(StorageResolution::Projected(composed));
        }
        let base = projection.captured_address_path().ok()?;
        let value_type = *machine.place_types.get(&source)?;
        let target = self.type_index.descriptor_location(
            source,
            value_type,
            &projection
                .then(&Projection::new(suffix))
                .captured_address_path()
                .ok()?,
            None,
        );
        let Some(target) = target else {
            return Some(StorageResolution::OpaqueProjection(
                composed,
                "captured suffix crossing has no exact descriptor coordinate",
            ));
        };
        let entry = entry.or_else(|| {
            let crossing = base
                .iter()
                .rposition(|step| *step == StructuralPathSegment::Referent)?;
            self.type_index
                .descriptor_location(source, value_type, &base[..crossing], None)
        });
        self.resolve_storage_branch(machine, state, target, depth, entry, expansions)
    }

    /// Formation and forwarding interpret the same captured values.
    /// Each alternative inherits the same expansion bounds and entry account.
    pub(crate) fn captured_value_storage<'origin>(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        current: &DescriptorLocation,
        origins: impl IntoIterator<Item = &'origin Origin>,
        depth: &DescriptorReadDepth<'_>,
        captured_entry: Option<DescriptorLocation>,
        expansions: &mut Vec<StorageExpansion>,
        unavailable: Option<&'static str>,
    ) -> Option<StorageResolution> {
        let mut active = origins
            .into_iter()
            .filter(|origin| !matches!(origin, Origin::Backing(DescriptorCallOrigin::Empty)));
        let first = active.next()?;
        let suffix_path = machine.location_path_indexed(&self.type_index, current, None)?;
        let suffix = Projection::new(&suffix_path);
        let mut resolve = |origin: &Origin| {
            let (source, prefix) = match origin {
                Origin::CapturedStorage(account) => {
                    return self.append_storage_capture(
                        machine,
                        state,
                        account,
                        &suffix_path,
                        depth,
                        expansions,
                    );
                }
                Origin::Storage(backing) => {
                    let target =
                        self.project_storage_origin(machine, state, current, backing, depth)?;
                    return self.resolve_storage_branch(
                        machine,
                        state,
                        target,
                        depth,
                        captured_entry.clone(),
                        expansions,
                    );
                }
                Origin::Backing(
                    origin @ (DescriptorCallOrigin::NativeAddress { .. }
                    | DescriptorCallOrigin::AccessFormation { .. }),
                ) => {
                    return self.append_storage_capture(
                        machine,
                        state,
                        &StorageResolution::Projected(origin.clone()),
                        &suffix_path,
                        depth,
                        expansions,
                    );
                }
                Origin::Backing(DescriptorCallOrigin::Argument { source, projection }) => {
                    (*source, projection.clone())
                }
                Origin::Incoming(incoming) => {
                    let mut target = incoming.clone();
                    target.path.extend(current.path.iter().copied());
                    return self.resolve_storage_branch(
                        machine,
                        state,
                        target,
                        depth,
                        Some(incoming.clone()),
                        expansions,
                    );
                }
                Origin::IncomingContents(query, projection) => {
                    let location = query.exact_location()?;
                    let DescriptorCallOrigin::Argument {
                        source,
                        projection: prefix,
                    } = self.storage_projection(machine, &location)?
                    else {
                        return None;
                    };
                    (source, prefix.then(projection))
                }
                Origin::Provider(provider) => {
                    if let Some(&root_type) = machine.place_types.get(&current.root)
                        && let Some(origin) = self.access_view_provider_formation(
                            machine,
                            current.root,
                            root_type,
                            provider,
                        )
                    {
                        return self.append_storage_capture(
                            machine,
                            state,
                            &StorageResolution::Projected(origin),
                            &suffix_path,
                            depth,
                            expansions,
                        );
                    }
                    return Some(StorageResolution::OpaqueLocation(
                        current.clone(),
                        "reference descriptor has no supported captured address account",
                    ));
                }
                _ => return None,
            };
            let origin = DescriptorCallOrigin::Argument {
                source,
                projection: prefix.then(&suffix),
            };
            let reason = unavailable.or_else(|| match prefix.has_captured_reference_crossing() {
                Ok(false) => None,
                Ok(true) => {
                    Some("captured indirect projection has no retained entry-reference account")
                }
                Err(reason) => Some(reason),
            });
            Some(match reason {
                Some(reason) => StorageResolution::OpaqueProjection(origin, reason),
                None => StorageResolution::Projected(origin),
            })
        };

        // Preserve a sole resolution's exact location and entry account.
        let Some(second) = active.next() else {
            return resolve(first);
        };
        let branches = [first, second].into_iter().chain(active);
        self.storage_alternatives(machine, branches.map(resolve))
    }

    /// Resolve the backing storage lent by a view descriptor held at `location`.
    ///
    /// Unlike `captured_value_storage`, `origins` are already the descriptor's
    /// own origins at `location`, so `location.path` is the path to the
    /// descriptor slot — never a suffix to project onto its backing storage.
    /// Origins whose backing lives outside this machine (`OwnerBacking`,
    /// `ProducedContents`, `Provider`) have no separate local owner, so the
    /// displayed descriptor `location` itself supplies its declared domains.
    pub(crate) fn descriptor_backing_storage(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        origins: &OriginSet,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<StorageResolution> {
        let external_origin = |origin: &Origin| {
            matches!(
                origin,
                Origin::OwnerBacking(_) | Origin::ProducedContents(_) | Origin::Provider(_)
            )
        };
        let has_external = origins.iter().any(external_origin);
        let mut captured = origins
            .iter()
            .filter(|origin| {
                !external_origin(origin)
                    && !matches!(origin, Origin::Backing(DescriptorCallOrigin::Empty))
            })
            .peekable();
        if captured.peek().is_none() {
            return if has_external {
                self.resolve_storage_with_depth(machine, state, location, depth)
            } else {
                None
            };
        }
        let local = self.captured_value_storage(
            machine,
            state,
            &DescriptorLocation::whole(location.root),
            captured,
            depth,
            None,
            &mut Vec::new(),
            None,
        )?;
        if !has_external {
            return Some(local);
        }
        let external = self.resolve_storage_with_depth(machine, state, location, depth)?;
        self.storage_alternatives(machine, [Some(local), Some(external)])
    }

    /// Siblings can reach the same equation independently. A cycle is only
    /// possible along the active branch.
    fn resolve_storage_branch(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        mut current: DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
        mut captured_entry: Option<DescriptorLocation>,
        history: &mut Vec<StorageExpansion>,
    ) -> Option<StorageResolution> {
        let _guard = depth.enter()?;
        let mut branch = ExpansionBranch::new(history);
        let mut unavailable = None;
        loop {
            let root_type = *machine.place_types.get(&current.root)?;
            let definition = machine.place_definition(current.root)?;
            if current.path.is_empty() && definition.has_independent_storage() {
                return Some(match unavailable {
                    Some(reason) => StorageResolution::OpaqueLocation(current, reason),
                    None => StorageResolution::Unique(current),
                });
            }
            // A machine parameter names the lender's original home. A
            // whole-value store replaces its contents, not that address;
            // following the stored value would retarget retained loans to
            // the consumed replacement. Block arrivals do transport their
            // backing address, as do actual descriptor values.
            let is_borrowed_arrival_def = matches!(
                definition,
                DescriptorDefinition::Arrival { access }
                    if *access != StructuralAccess::Owned
            );
            let root_shape = &self.type_index.find(root_type)?.shape;
            let is_reference_root = matches!(root_shape, StructuralTypeShape::Reference { .. });
            let is_descriptor_root = if is_borrowed_arrival_def || !is_reference_root {
                self.is_descriptor(root_type)
            } else {
                false
            };
            let aliases_backing =
                is_borrowed_arrival_def || is_reference_root || is_descriptor_root;
            let borrowed_arrival = is_borrowed_arrival_def && !is_descriptor_root;

            // An Incoming origin names the entry value, not whatever its
            // original descriptor home holds after a later reassignment.
            let captured_crossing = captured_entry
                .as_ref()
                .filter(|entry| {
                    current.root == entry.root
                        && current.path.starts_with(&entry.path)
                        && current.path.get(entry.path.len())
                            == Some(&DescriptorPathSegment::Referent)
                })
                .map(|entry| entry.path.len());
            if aliases_backing {
                let origins = self.root_storage_origins(machine, state, current.root);
                if borrowed_arrival
                    && !origins
                        .and_then(Option::as_ref)
                        .is_some_and(|origins| !origins.is_empty())
                {
                    return None;
                }
                if borrowed_arrival
                    && let Some(Some(origins)) = origins
                    && origins
                        .iter()
                        .any(|origin| !matches!(origin, Origin::Storage(_)))
                {
                    branch.record(DescriptorLocation::whole(current.root), current.path.len())?;
                    return self.captured_value_storage(
                        machine,
                        state,
                        &current,
                        origins,
                        depth,
                        captured_entry,
                        branch.entries,
                        unavailable,
                    );
                }
                if captured_crossing.is_none()
                    && let Some(Some(origins)) = origins
                    && !origins.is_empty()
                    && !origins.iter().all(|origin| matches!(origin, Origin::Storage(backing) if *backing == DescriptorLocation::whole(current.root)))
                    && origins
                        .iter()
                        .all(|origin| matches!(origin, Origin::Storage(_)))
                    && !(matches!(root_shape, StructuralTypeShape::ElementView { .. })
                        && origins.iter().all(|origin| matches!(origin, Origin::Storage(backing)
                            if self.has_roster_source(machine, backing, depth))))
                {
                    let locations =
                        self.storage_origins_with_depth(machine, state, &current, depth)?;
                    let (first, remaining) = locations.split_first()?;
                    if remaining.iter().any(|candidate| candidate != first) {
                        branch.record(DescriptorLocation::whole(current.root), current.path.len())?;
                        let resolutions = locations.into_iter().map(|target| {
                            self.resolve_storage_branch(
                                machine,
                                state,
                                target,
                                depth,
                                captured_entry.clone(),
                                branch.entries,
                            )
                        });
                        return self.storage_alternatives(machine, resolutions);
                    }
                    if *first != current {
                        branch.record(DescriptorLocation::whole(current.root), current.path.len())?;
                        current = locations.into_iter().next()?;
                        continue;
                    }
                }
            }
            let mut next = None;
            for (position, segment) in current.path.iter().enumerate() {
                if *segment != DescriptorPathSegment::Referent {
                    continue;
                }
                if captured_crossing.is_some_and(|captured| position <= captured) {
                    continue;
                }
                let prefix_path = &current.path[..position];
                // A descriptor inside an incoming referent lives in the caller's
                // storage. Its current contents account for writes since entry.
                let incoming_contents;
                let origins = match state.slots.get_by_parts(current.root, prefix_path) {
                    Some(slot) => slot.as_ref(),
                    None if captured_entry.is_some()
                        && self.slot_kind.tracks_references()
                        && prefix_path.contains(&DescriptorPathSegment::Referent) =>
                    {
                        let prefix = DescriptorLocation {
                            root: current.root,
                            path: prefix_path.to_vec(),
                        };
                        incoming_contents = self.read_contents_with_depth(
                            machine,
                            state,
                            &DescriptorContentsQuery::from_location(&prefix),
                            depth,
                        );
                        incoming_contents.as_ref()
                    }
                    None => None,
                };
                let Some(origins) = origins else {
                    unavailable.get_or_insert("reference descriptor has no current origin account");
                    continue;
                };
                if origins.is_empty() {
                    unavailable.get_or_insert("reference descriptor origin account is empty");
                    continue;
                }
                let prefix = DescriptorLocation {
                    root: current.root,
                    path: prefix_path.to_vec(),
                };
                let reference = self.resolved_location(machine, state, &prefix, depth)?.1?;
                if !matches!(
                    self.type_index.find(reference)?.shape,
                    StructuralTypeShape::Reference { .. }
                ) {
                    return None;
                }
                if origins.len() == 1
                    && matches!(
                        origins.first(),
                        Some(Origin::Incoming(loc)) if loc == &prefix
                    )
                {
                    captured_entry = Some(prefix);
                    continue;
                }
                if origins.len() == 1
                    && matches!(
                        origins.first(),
                        Some(Origin::Storage(loc)) if loc == &prefix
                    )
                {
                    unavailable.get_or_insert("reference descriptor names only its storage home");
                    continue;
                }
                if origins.iter().any(|origin| {
                    !matches!(
                        origin,
                        Origin::Storage(_)
                            | Origin::Incoming(_)
                            | Origin::IncomingContents(_, _)
                            | Origin::Backing(
                                DescriptorCallOrigin::Argument { .. }
                                    | DescriptorCallOrigin::NativeAddress { .. }
                                    | DescriptorCallOrigin::AccessFormation { .. }
                                    | DescriptorCallOrigin::Empty
                            )
                            | Origin::CapturedStorage(_)
                    ) && !matches!(origin, Origin::Provider(provider) if provider.is_access_view)
                }) {
                    unavailable.get_or_insert(
                        "reference descriptor has no supported captured address account",
                    );
                    continue;
                }
                let mut targets = Vec::with_capacity(origins.len());
                let mut projected = Vec::new();
                for origin in origins {
                    let mut next_entry = None;
                    let mut target = match origin {
                        Origin::Backing(DescriptorCallOrigin::Empty) => continue,
                        Origin::Provider(provider) if provider.is_access_view => {
                            let Some(origin) = self.access_view_provider_formation(
                                machine,
                                prefix.root,
                                reference,
                                provider,
                            ) else {
                                unavailable.get_or_insert(
                                    "reference descriptor has no supported captured address account",
                                );
                                continue;
                            };
                            let full =
                                machine.location_path_indexed(&self.type_index, &current, None)?;
                            let prefix_path =
                                machine.location_path_indexed(&self.type_index, &prefix, None)?;
                            let [StructuralPathSegment::Referent, suffix @ ..] =
                                full.get(prefix_path.len()..)?
                            else {
                                return None;
                            };
                            projected.push(self.append_storage_capture(
                                machine,
                                state,
                                &StorageResolution::Projected(origin),
                                suffix,
                                depth,
                                branch.entries,
                            )?);
                            continue;
                        }
                        Origin::Backing(
                            origin @ (DescriptorCallOrigin::NativeAddress { .. }
                            | DescriptorCallOrigin::AccessFormation { .. }),
                        ) => {
                            let full =
                                machine.location_path_indexed(&self.type_index, &current, None)?;
                            let prefix_path =
                                machine.location_path_indexed(&self.type_index, &prefix, None)?;
                            let [StructuralPathSegment::Referent, suffix @ ..] =
                                full.get(prefix_path.len()..)?
                            else {
                                return None;
                            };
                            projected.push(self.append_storage_capture(
                                machine,
                                state,
                                &StorageResolution::Projected(origin.clone()),
                                suffix,
                                depth,
                                branch.entries,
                            )?);
                            continue;
                        }
                        Origin::Backing(DescriptorCallOrigin::Argument { source, projection }) => {
                            // A formed reference can retain an indexed address
                            // that has no descriptor-slot location. Crossing it
                            // uses that exact captured address, not its carrier home.
                            let full =
                                machine.location_path_indexed(&self.type_index, &current, None)?;
                            let prefix_path =
                                machine.location_path_indexed(&self.type_index, &prefix, None)?;
                            if full.get(prefix_path.len()) != Some(&StructuralPathSegment::Referent)
                            {
                                return None;
                            }
                            let suffix = &full[prefix_path.len() + 1..];
                            if projection.is_native_enclosing_storage()
                                || projection.is_within_region_enclosing_storage()
                            {
                                projected.push(StorageResolution::Projected(
                                    DescriptorCallOrigin::Argument {
                                        source: *source,
                                        projection: projection.clone(),
                                    },
                                ));
                                continue;
                            }
                            let root_type = *machine.place_types.get(source)?;
                            // A window may name an incoming view's payload or a
                            // checked presentation of an inline array. Both retain
                            // their original address when a reference is followed.
                            let incoming_view = self.is_descriptor(root_type)
                                && self.parameter(machine, *source).is_some();
                            if incoming_view
                                || self.window_reference_matches(
                                    machine, root_type, projection, reference,
                                ) == Some(true)
                            {
                                projected.push(self.append_storage_capture(
                                    machine,
                                    state,
                                    &StorageResolution::Projected(DescriptorCallOrigin::Argument {
                                        source: *source,
                                        projection: projection.clone(),
                                    }),
                                    suffix,
                                    depth,
                                    branch.entries,
                                )?);
                                continue;
                            }
                            let candidates = match projection.captured_address_path() {
                                Ok(path) if path.contains(&StructuralPathSegment::Referent) => {
                                    unavailable.get_or_insert(
                                        "reference backing has no retained captured-entry identity",
                                    );
                                    continue;
                                }
                                Ok(path) => vec![(path, projection.clone())],
                                Err(_) => {
                                    let Some(paths) = projection
                                        .returned_element_addresses(self.types, *source, root_type)
                                    else {
                                        unavailable.get_or_insert(
                                            "reference backing needs captured finite geometry",
                                        );
                                        continue;
                                    };
                                    paths
                                        .iter()
                                        .map(|path| {
                                            let address = Projection::new(path);
                                            (path.to_vec(), address)
                                        })
                                        .collect()
                                }
                            };
                            for (path, projection) in candidates {
                                if !crate::reference_source_projection_compatible(
                                    &*self.type_index,
                                    root_type,
                                    &path,
                                    reference,
                                ) {
                                    unavailable.get_or_insert(
                                        "reference backing changes its declared referee type",
                                    );
                                    break;
                                }
                                projected.push(self.append_storage_capture(
                                    machine,
                                    state,
                                    &StorageResolution::Projected(DescriptorCallOrigin::Argument {
                                        source: *source,
                                        projection,
                                    }),
                                    suffix,
                                    depth,
                                    branch.entries,
                                )?);
                            }
                            continue;
                        }
                        Origin::CapturedStorage(account) => {
                            if self.storage_account_matches_reference(machine, account, reference)
                                != Some(true)
                            {
                                unavailable.get_or_insert("captured reference backing changes or cannot identify its declared referee type");
                                continue;
                            }
                            let full =
                                machine.location_path_indexed(&self.type_index, &current, None)?;
                            let prefix_path =
                                machine.location_path_indexed(&self.type_index, &prefix, None)?;
                            projected.push(self.append_storage_capture(
                                machine,
                                state,
                                account,
                                &full[prefix_path.len() + 1..],
                                depth,
                                branch.entries,
                            )?);
                            continue;
                        }
                        Origin::Storage(backing) => backing.clone(),
                        Origin::IncomingContents(query, projection) => {
                            if state.contents_invalidated {
                                unavailable.get_or_insert("incoming reference contents has no unchanged exact entry account");
                                continue;
                            }
                            if *projection != Projection::new(&[]) {
                                if projection.indirect
                                    || projection.is_native_enclosing_storage()
                                    || projection.is_within_region_enclosing_storage()
                                    || projection.is_resident_extent_view()
                                {
                                    unavailable.get_or_insert("incoming reference contents has no unchanged exact entry account");
                                    continue;
                                }
                                let (_, _, root_type) = self.parameter(machine, query.root)?;
                                let base_type =
                                    query.selected_type_indexed(&self.type_index, root_type)??;
                                let projection_compatible = if projection.window.is_some() {
                                    projection
                                        .captured_window_reference_backing(
                                            &*self.type_index,
                                            base_type,
                                            reference,
                                            None,
                                            |at| machine.flow.contains_key(&at),
                                        )
                                        .is_some()
                                } else {
                                    projection
                                        .finite_captured_path(|at| machine.flow.contains_key(&at))
                                        .ok()?
                                        .is_some_and(|raw_path| {
                                            !raw_path.is_empty()
                                                && crate::reference_source_projection_compatible(
                                                    &*self.type_index,
                                                    base_type,
                                                    &raw_path,
                                                    reference,
                                                )
                                        })
                                };
                                if !projection_compatible {
                                    unavailable.get_or_insert("incoming reference contents has no unchanged exact entry account");
                                    continue;
                                }
                                let mut built = Projection::new(&[]);
                                let mut current_type = root_type;
                                let mut chunk = Vec::new();
                                for step in &query.steps {
                                    match step {
                                        DescriptorContentsStep::Address(segment) => {
                                            chunk.push(*segment);
                                        }
                                        DescriptorContentsStep::Element { element, .. } => {
                                            if !chunk.is_empty() {
                                                let resolved = self
                                                    .type_index
                                                    .descriptor_path(current_type, &chunk)?;
                                                built = built.then(&Projection::new(&resolved));
                                                chunk.clear();
                                            }
                                            built = built.then(&Projection::erased_element());
                                            current_type = *element;
                                        }
                                    }
                                }
                                if !chunk.is_empty() {
                                    let resolved =
                                        self.type_index.descriptor_path(current_type, &chunk)?;
                                    built = built.then(&Projection::new(&resolved));
                                }
                                built = built.then(projection);
                                let full = machine.location_path_indexed(
                                    &self.type_index,
                                    &current,
                                    None,
                                )?;
                                let prefix_path = machine.location_path_indexed(
                                    &self.type_index,
                                    &prefix,
                                    None,
                                )?;
                                let suffix = &full[prefix_path.len() + 1..];
                                projected.push(self.append_storage_capture(
                                    machine,
                                    state,
                                    &StorageResolution::Projected(DescriptorCallOrigin::Argument {
                                        source: query.root,
                                        projection: built,
                                    }),
                                    suffix,
                                    depth,
                                    branch.entries,
                                )?);
                                continue;
                            }
                            let Some(descriptor) = query.exact_location() else {
                                let (_, _, root_type) = self.parameter(machine, query.root)?;
                                let source =
                                    query.selected_type_indexed(&self.type_index, root_type)??;
                                let StructuralTypeShape::Reference {
                                    referent: source_referent,
                                    ..
                                } = self.type_index.find(source)?.shape
                                else {
                                    return None;
                                };
                                let StructuralTypeShape::Reference {
                                    referent: expected_referent,
                                    ..
                                } = self.type_index.find(reference)?.shape
                                else {
                                    return None;
                                };
                                if source_referent != expected_referent {
                                    return None;
                                }
                                let mut built = Projection::new(&[]);
                                let mut current_type = root_type;
                                let mut chunk = Vec::new();
                                for step in &query.steps {
                                    match step {
                                        DescriptorContentsStep::Address(segment) => {
                                            chunk.push(*segment);
                                        }
                                        DescriptorContentsStep::Element { element, .. } => {
                                            if !chunk.is_empty() {
                                                let resolved = self
                                                    .type_index
                                                    .descriptor_path(current_type, &chunk)?;
                                                built = built.then(&Projection::new(&resolved));
                                                chunk.clear();
                                            }
                                            built = built.then(&Projection::erased_element());
                                            current_type = *element;
                                        }
                                    }
                                }
                                if !chunk.is_empty() {
                                    let resolved =
                                        self.type_index.descriptor_path(current_type, &chunk)?;
                                    built = built.then(&Projection::new(&resolved));
                                }
                                built = built
                                    .then(&Projection::new(&[StructuralPathSegment::Referent]));
                                let full = machine.location_path_indexed(
                                    &self.type_index,
                                    &current,
                                    None,
                                )?;
                                let prefix_path = machine.location_path_indexed(
                                    &self.type_index,
                                    &prefix,
                                    None,
                                )?;
                                let suffix = &full[prefix_path.len() + 1..];
                                projected.push(self.append_storage_capture(
                                    machine,
                                    state,
                                    &StorageResolution::Projected(DescriptorCallOrigin::Argument {
                                        source: query.root,
                                        projection: built,
                                    }),
                                    suffix,
                                    depth,
                                    branch.entries,
                                )?);
                                continue;
                            };
                            let (_, _, root_type) = self.parameter(machine, descriptor.root)?;
                            query.validate_indexed(&self.type_index, root_type)?;
                            let source = self
                                .resolved_location(machine, state, &descriptor, depth)?
                                .1?;
                            if !matches!(
                                self.type_index.find(source)?.shape,
                                StructuralTypeShape::Reference { .. }
                            ) {
                                return None;
                            }
                            let mut backing = descriptor.clone();
                            backing.path.push(DescriptorPathSegment::Referent);
                            next_entry = Some(descriptor);
                            backing
                        }
                        Origin::Incoming(descriptor) => {
                            // A returned or copied incoming reference still names
                            // that entry descriptor's referent, not the temporary
                            // that now stores its bits. Preserve the crossing.
                            let source = self
                                .resolved_location(machine, state, descriptor, depth)?
                                .1?;
                            if !matches!(
                                self.type_index.find(source)?.shape,
                                StructuralTypeShape::Reference { .. }
                            ) {
                                return None;
                            }
                            let mut backing = descriptor.clone();
                            backing.path.push(DescriptorPathSegment::Referent);
                            next_entry = Some(descriptor.clone());
                            backing
                        }
                        _ => return None,
                    };
                    if !self.reference_backing_matches(machine, state, &target, reference, depth)? {
                        return None;
                    }
                    target.path.extend_from_slice(&current.path[position + 1..]);
                    self.resolved_location(machine, state, &target, depth)?;
                    let target = (target, next_entry);
                    if !targets.contains(&target) {
                        targets.push(target);
                    }
                }
                if unavailable.is_some() {
                    continue;
                }
                branch.record(prefix, current.path.len() - position - 1)?;
                if !projected.is_empty() || targets.len() > 1 {
                    for (target, entry) in targets {
                        projected.push(self.resolve_storage_branch(
                            machine,
                            state,
                            target,
                            depth,
                            entry.or_else(|| captured_entry.clone()),
                            branch.entries,
                        )?);
                    }
                    return if projected.len() == 1 {
                        projected.pop()
                    } else {
                        self.storage_alternatives(machine, projected.into_iter().map(Some))
                    };
                }
                let Some((target, entry)) = targets.pop() else {
                    return Some(StorageResolution::Alternatives(Vec::new()));
                };
                // Following a captured entry pointer can confirm this exact
                // crossing while leaving the storage coordinate unchanged.
                if target == current && entry.is_some() {
                    captured_entry = entry;
                    continue;
                }
                next = Some(target);
                if let Some(entry) = entry {
                    captured_entry = Some(entry);
                }
                break;
            }
            match next {
                Some(next) if next != current => current = next,
                Some(_) => return None,
                None => {
                    return Some(match unavailable {
                        Some(reason) => StorageResolution::OpaqueLocation(current, reason),
                        None => match captured_entry {
                            Some(entry) => StorageResolution::CapturedEntry {
                                location: current,
                                entry,
                            },
                            None => StorageResolution::Unique(current),
                        },
                    });
                }
            }
        }
    }
    pub(crate) fn storage_origins(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorLocation>> {
        let depth = DescriptorReadDepth::at(machine, state, None);
        self.storage_origins_with_depth(machine, state, location, &depth)
            .or_else(|| self.captured_element_origins(machine, state, location, &depth))
    }

    /// `slice[index] = value` stores through a borrowed header whose
    /// backing is a captured address rather than a descriptor slot. With a
    /// complete address into a fixed collection, the store can reach any
    /// member of that collection and nothing else, so every member is a
    /// destination. A window, a reference crossing, an unsized collection
    /// or a forgotten address names no such finite set and stays unresolved.
    pub(super) fn captured_element_origins(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<Vec<DescriptorLocation>> {
        let resolution = self.resolve_storage_with_depth(machine, state, location, depth)?;
        if !matches!(
            resolution,
            StorageResolution::Projected(_) | StorageResolution::Alternatives(_)
        ) {
            return None;
        }
        let mut locations = Vec::new();
        for origin in self
            .checked_storage_family(machine, state, resolution)
            .ok()?
        {
            let DescriptorCallOrigin::Argument { source, projection } = origin else {
                return None;
            };
            let root_type = *machine.place_types.get(&source)?;
            let path = projection.captured_storage_path()?;
            let members = if path.iter().any(|segment| segment.runtime_index().is_some()) {
                descriptor_lifetimes::fixed_runtime_index_alternatives(
                    self.types, source, root_type, &path,
                )?
            } else {
                vec![
                    self.type_index
                        .descriptor_location(source, root_type, &path, None)?,
                ]
            };
            for member in members {
                // The captured source can itself be a borrowed header. Name
                // the storage that header reaches, never the header.
                for backing in self.storage_origins_with_depth(machine, state, &member, depth)? {
                    if !locations.contains(&backing) {
                        locations.push(backing);
                    }
                }
            }
        }
        (!locations.is_empty()).then_some(locations)
    }

    pub(super) fn storage_origins_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<Vec<DescriptorLocation>> {
        // A store can fill a vacant descriptor home before its contents
        // name any backing. Its declaration still identifies the slot.
        // Likewise, moving out of a borrowed non-descriptor entry parameter
        // (`let old = $slot; $slot = new;`) vacates its payload without
        // changing the borrowed storage coordinate the parameter names.
        let definition = machine.place_definition(location.root)?;
        if location.path.is_empty()
            && (definition.has_independent_storage()
                || (matches!(definition, DescriptorDefinition::Parameter { .. })
                    && !self.is_descriptor(*machine.place_types.get(&location.root)?)))
        {
            return Some(vec![location.clone()]);
        }
        let origins = self
            .root_storage_origins(machine, state, location.root)?
            .as_ref()?;
        if origins.is_empty() {
            return None;
        }
        if location.path.is_empty() {
            let mut locations = Vec::with_capacity(origins.len());
            for origin in origins {
                let Origin::Storage(backing) = origin else {
                    return None;
                };
                if !locations.contains(backing) {
                    locations.push(backing.clone());
                }
            }
            return (!locations.is_empty()).then_some(locations);
        }
        let mut locations = Vec::with_capacity(origins.len());
        for origin in origins {
            let Origin::Storage(backing) = origin else {
                return None;
            };
            let target = self.project_storage_origin(machine, state, location, backing, depth)?;
            if !locations.contains(&target) {
                locations.push(target);
            }
        }
        Some(locations)
    }
    pub(super) fn project_storage_origin(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        backing: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<DescriptorLocation> {
        if location.path.is_empty() {
            self.resolved_location(machine, state, backing, depth)?;
            return Some(backing.clone());
        }
        let mut suffix = location.path.as_slice();
        let root_type = *machine.place_types.get(&location.root)?;
        if matches!(
            self.type_index.find(root_type)?.shape,
            StructuralTypeShape::Reference { .. }
        ) && self.reference_backing_matches(machine, state, backing, root_type, depth)?
        {
            let (first, rest) = suffix.split_first()?;
            if *first != DescriptorPathSegment::Referent {
                return None;
            }
            suffix = rest;
        }
        let target = if suffix.is_empty() {
            backing.clone()
        } else {
            let mut path = Vec::with_capacity(backing.path.len() + suffix.len());
            path.extend_from_slice(&backing.path);
            path.extend_from_slice(suffix);
            DescriptorLocation {
                root: backing.root,
                path,
            }
        };
        self.resolved_location(machine, state, &target, depth)?;
        Some(target)
    }

    pub(crate) fn reference_referent_carrier(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Option<Option<DescriptorLocation>> {
        if !self.slot_kind.tracks_references() {
            return Some(None);
        }
        let Some((DescriptorPathSegment::Referent, path)) = location.path.split_last() else {
            return Some(None);
        };
        let endpoint = self.resolved_location(machine, state, location, depth)?.1?;
        Some(
            (!self.slot_kind.is_slot_indexed(&self.type_index, endpoint)
                && !self.is_descriptor(endpoint))
            .then(|| DescriptorLocation {
                root: location.root,
                path: path.to_vec(),
            }),
        )
    }

    pub(crate) fn read(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
    ) -> Value {
        self.read_with_depth(
            machine,
            state,
            location,
            &DescriptorReadDepth::at(machine, state, None),
        )
    }

    pub(crate) fn read_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
    ) -> Value {
        self.read_slot(machine, state, location, depth, true)
    }

    pub(super) fn read_slot(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
        depth: &DescriptorReadDepth<'_>,
        include_selected: bool,
    ) -> Value {
        let _read = depth.enter()?;
        if location.path.last() == Some(&DescriptorPathSegment::UnknownContents) {
            self.unknown_contents_type(machine, location)?;
            let value = state.slots.get(location)?.clone();
            return if include_selected {
                state.selected_inline_contents(location, value)
            } else {
                value
            };
        }
        if location.path.is_empty()
            && matches!(machine.place_definition(location.root)?, DescriptorDefinition::Arrival { access } if *access != StructuralAccess::Owned)
        {
            let root_type = *machine.place_types.get(&location.root)?;
            if !self.is_descriptor(root_type)
                && !self.slot_kind.is_slot_indexed(&self.type_index, root_type)
            {
                return state.arrival_backing.get_whole(location.root)?.clone();
            }
        }
        let resolution;
        let location = if state.slots.is_direct_storage(location) {
            {
                let _direct_guard = depth.enter()?;
            }
            location
        } else {
            resolution = self.resolve_indirect_with_depth(machine, state, location, depth)?;
            resolution.local_coordinate().unwrap_or(location)
        };
        if let Some(carrier) = self.reference_referent_carrier(machine, state, location, depth)? {
            return self.read_with_depth(machine, state, &carrier, depth);
        }
        let slot = state.slots.get(location);
        if location.path.is_empty() || matches!(slot, Some(Some(_))) {
            let value = slot?.clone();
            return if include_selected {
                state.selected_inline_contents(location, value)
            } else {
                value
            };
        }

        // Access origins never follow a referent. An explicitly unknown entry
        // shadows shorter paths, including the whole root.
        if self.slot_kind == DescriptorSlotKind::AccessOrigins {
            let origins = slot
                .or_else(|| state.slots.nearest_ancestor(location))?
                .as_ref()?;
            return origins
                .iter()
                .all(|origin| {
                    matches!(
                        origin,
                        Origin::Incoming(_)
                            | Origin::IncomingContents(_, _)
                            | Origin::Backing(DescriptorCallOrigin::AccessFormation { .. })
                    )
                })
                .then(|| origins.clone());
        }

        let root_origins = state
            .slots
            .get_whole(location.root)
            .and_then(Option::as_ref);
        let has_external_pointee = |origins: &OriginSet| {
            origins.iter().any(|origin| {
                matches!(origin, Origin::Storage(backing) if backing.root != location.root)
            })
        };

        // The only remaining exact entry is an unknown projection. Only
        // storage outside this root can supply its value.
        let unknown_slot = slot.is_some();
        if unknown_slot && !root_origins.is_some_and(has_external_pointee) {
            return None;
        }
        if self.slot_kind.tracks_references()
            && location.path.contains(&DescriptorPathSegment::Referent)
            && self
                .resolved_location(machine, state, location, depth)
                .and_then(|(_, endpoint)| endpoint)
                .is_some_and(|endpoint| self.slot_kind.is_slot_indexed(&self.type_index, endpoint))
        {
            return self.read_contents_with_depth(
                machine,
                state,
                &DescriptorContentsQuery::from_location(location),
                depth,
            );
        }
        let origins = root_origins?;
        if !unknown_slot
            && state.slots.has_unknown_ancestor(location)
            && !has_external_pointee(origins)
        {
            return None;
        }
        let path = self.resolved_location(machine, state, location, depth)?.0;
        let projection = Projection::new(&path);
        origins
            .iter()
            .map(|origin| match origin {
                Origin::ProducedContents(_) | Origin::OwnerBacking(_) => None,
                Origin::CapturedStorage(account) => {
                    let values = self.project(
                        machine,
                        Some(OriginSet::singleton(Origin::CapturedStorage(
                            account.clone(),
                        ))),
                        Some(&projection),
                    )?;
                    (values.len() == 1)
                        .then(|| values.into_iter().next())
                        .flatten()
                }
                Origin::Storage(backing)
                    if backing.root == location.root && backing.path.is_empty() =>
                {
                    Some(Origin::Storage(location.clone()))
                }
                Origin::Storage(backing) if backing.root != location.root => {
                    let suffix = match location.path.first() {
                        Some(DescriptorPathSegment::Referent) => &location.path[1..],
                        _ => location.path.as_slice(),
                    };
                    let mut target = backing.clone();
                    target.path.extend_from_slice(suffix);
                    self.resolved_location(machine, state, &target, depth)?;
                    Some(Origin::Storage(target))
                }
                Origin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection: prefix,
                }) => Some(Origin::Backing(DescriptorCallOrigin::Argument {
                    source: *source,
                    projection: prefix.then(&projection),
                })),
                _ => None,
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn equation(root: u64) -> DescriptorLocation {
        DescriptorLocation::whole(PlaceId::new(root).unwrap())
    }

    #[test]
    fn expansion_bounds_are_local_to_each_branch_even_after_failure() {
        fn cyclic_branch(entries: &mut Vec<StorageExpansion>) -> Option<()> {
            let mut branch = ExpansionBranch::new(entries);
            branch.record(equation(1), 3)?;
            branch.record(equation(2), 2)?;
            branch.record(equation(1), 1)?;
            assert_eq!(branch.entries.len(), 3);
            assert_eq!(branch.entries[0].remaining, 5);
            branch.record(equation(1), 2)
        }

        let mut entries = Vec::with_capacity(3);
        let storage = entries.as_ptr();
        let mut root = ExpansionBranch::new(&mut entries);
        root.record(equation(1), 5).unwrap();
        assert!(cyclic_branch(root.entries).is_none());
        assert_eq!(root.entries.len(), 1);
        assert_eq!(root.entries[0].remaining, 5);
        {
            let mut sibling = ExpansionBranch::new(root.entries);
            sibling.record(equation(1), 4).unwrap();
            sibling.record(equation(2), 2).unwrap();
            assert!(sibling.record(equation(1), 4).is_none());
            assert_eq!(sibling.entries.as_ptr(), storage);
        }
        assert_eq!(root.entries.len(), 1);
        assert!(root.record(equation(1), 5).is_none());
    }

    #[test]
    fn expansion_history_tracks_more_than_eight_distinct_equations() {
        let mut entries = Vec::new();
        {
            let mut branch = ExpansionBranch::new(&mut entries);
            for root in 1..=12 {
                branch.record(equation(root), 3).unwrap();
            }
            branch.record(equation(1), 0).unwrap();
            assert!(branch.record(equation(1), 0).is_none());
            assert_eq!(branch.entries.len(), 12);
        }
        assert!(entries.is_empty());
    }

    fn argument(source: u64) -> DescriptorCallOrigin {
        DescriptorCallOrigin::Argument {
            source: PlaceId::new(source).unwrap(),
            projection: Projection::new(&[]),
        }
    }

    #[test]
    fn storage_alternatives_keep_distinct_origins_in_the_owned_buffer() {
        let origins = vec![argument(9), argument(9), argument(1)];
        let storage = origins.as_ptr();
        let Some(StorageResolution::Alternatives(distinct)) =
            collapse_storage_alternatives(origins, None)
        else {
            panic!("expected both origins");
        };
        assert_eq!(distinct.as_ptr(), storage);
        assert_eq!(distinct, [argument(1), argument(9)]);
        assert_eq!(
            collapse_storage_alternatives(distinct, Some("unavailable")),
            Some(StorageResolution::OpaqueAlternatives(
                vec![argument(1), argument(9)],
                "unavailable"
            ))
        );
    }

    #[test]
    fn only_a_single_distinct_origin_collapses_to_a_projection() {
        assert_eq!(
            collapse_storage_alternatives(Vec::new(), Some("empty")),
            None
        );
        assert_eq!(
            collapse_storage_alternatives(vec![argument(7), argument(7)], None),
            Some(StorageResolution::Projected(argument(7)))
        );
        assert_eq!(
            collapse_storage_alternatives(vec![argument(7), argument(7)], Some("opaque")),
            Some(StorageResolution::OpaqueProjection(argument(7), "opaque"))
        );
    }
}
