//! Write-frame and access-frame target inference across direct, forwarded, and native calls.

use super::*;

fn is_extent_access_view_origin(origin: &DescriptorSourceOrigin) -> bool {
    match origin {
        DescriptorSourceOrigin::Provider(provider) => provider.is_access_view,
        DescriptorSourceOrigin::Backing(
            DescriptorCallOrigin::Argument { projection, .. }
            | DescriptorCallOrigin::Invocation { projection, .. }
            | DescriptorCallOrigin::AccessFormation { projection, .. },
        )
        | DescriptorSourceOrigin::IncomingContents { projection, .. } => {
            projection.is_resident_extent_view()
        }
        _ => false,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RawWriteFrameTarget {
    Storage(DescriptorLocation),
    WholeStorage(DescriptorLocation),
    NativeAddress(ValueId),
    Opaque,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RawWriteFrameMapping {
    Invoked {
        binder: u32,
    },
    Formal {
        binder: u32,
        callee_formal: u32,
        target: RawWriteFrameTarget,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RawWriteFrameArgTargets {
    pub(crate) offsets: Vec<u32>, // CSR offsets (length = formal_count + 1, offsets[0] == 0); formal `i` spans `offsets[i]..offsets[i + 1]`.
    pub(crate) targets: Vec<RawWriteFrameTarget>, // Flattened write targets resolved for each callee structural and native-address formal.
}

impl RawWriteFrameArgTargets {
    pub(crate) fn slot_count(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    pub(crate) fn slot(&self, formal: usize) -> &[RawWriteFrameTarget] {
        let Some(&start) = self.offsets.get(formal) else {
            return &[];
        };
        let Some(&end) = self.offsets.get(formal + 1) else {
            return &[];
        };
        &self.targets[start as usize..end as usize]
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RawForwardedWriteFrameSite {
    pub(crate) site: terminal_psi::CallSite,
    pub(crate) callee: MachineId,
    pub(crate) bindings: Vec<(u32, u32)>,
    pub(crate) arg_targets: RawWriteFrameArgTargets,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RawDirectWriteFrameDependency {
    /// `None` means opaque ceiling.
    pub(crate) fixed: Option<(Vec<StorageWriteTarget>, Vec<RawWriteFrameMapping>)>,
    pub(crate) forwarded: Vec<RawForwardedWriteFrameSite>,
}

impl RawDirectWriteFrameDependency {
    pub(super) fn opaque() -> Self {
        Self {
            fixed: None,
            forwarded: Vec::new(),
        }
    }
}

pub(crate) struct StaticCallbackWriteSite<'a> {
    pub(crate) site: semantic_vocabulary::InvocationSite,
    pub(crate) binder: u32,
    pub(crate) callee_structural_count: usize,
    pub(crate) callee_scalar_ids: &'a [ValueId],
}

pub(crate) struct ForwardedWriteSite<'a> {
    pub(crate) call: &'a terminal_psi::ClosedForwardedCall,
    pub(crate) callee_structural_count: usize,
    pub(crate) callee_scalar_ids: &'a [ValueId],
}

impl<'a> DescriptorDataflow<'a> {
    pub(crate) fn storage_writes(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
    ) -> Result<Option<Vec<DescriptorLocation>>, &'static str> {
        let Some(targets) = self.write_targets(identity, position)? else {
            return Ok(None);
        };
        let machine = self
            .machine(identity)
            .ok_or("storage write has no owning machine")?;
        let mut writes = Vec::with_capacity(targets.len());
        for target in targets {
            let StorageWriteTarget::Storage(mut location) = target else {
                return Ok(None);
            };
            if location.path.first() == Some(&DescriptorPathSegment::Referent)
                && matches!(
                    machine.place_definition(location.root),
                    Some(DescriptorDefinition::Parameter {
                        access: StructuralAccess::Owned,
                        ..
                    })
                )
            {
                return Ok(None);
            }
            if let Some(cut) = location.path.iter().position(|segment| {
                matches!(
                    segment,
                    DescriptorPathSegment::UnknownContents | DescriptorPathSegment::AnyElement
                )
            }) {
                let is_exclusive_borrow_param = matches!(
                    machine.place_definition(location.root),
                    Some(DescriptorDefinition::Parameter {
                        access: StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow,
                        ..
                    })
                );
                if !is_exclusive_borrow_param {
                    return Ok(None);
                }
                location.path.truncate(cut);
            }
            writes.push(location);
        }
        Ok(Some(writes))
    }

    /// Recover the storage reached by the checked native descriptor. Its
    /// enclosing places limit lifetime and are also the write footprint
    /// when the native type or offset differs from the exposed storage.
    pub(super) fn native_write_targets(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        location: &DescriptorLocation,
    ) -> Option<Vec<StorageWriteTarget>> {
        let crossing = location
            .path
            .iter()
            .position(|step| *step == DescriptorPathSegment::Referent)?;
        let mut carrier = location.clone();
        carrier.path.truncate(crossing);
        let origins = self.symbolic(machine, self.read(machine, state, &carrier)?)?;
        let native = origins.iter().any(|origin| {
            matches!(
                origin,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress { .. })
                    | DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        projection: Projection {
                            upgraded_mutability: true,
                            ..
                        },
                        ..
                    })
                    | DescriptorSourceOrigin::IncomingContents {
                        projection: Projection {
                            upgraded_mutability: true,
                            ..
                        },
                        ..
                    }
            )
        });
        if !native {
            return None;
        }
        let mut targets = Vec::new();
        for origin in origins {
            match origin {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress {
                    parameters,
                    opaque,
                    ..
                }) => {
                    if opaque {
                        targets.push(StorageWriteTarget::Unlocated);
                    }
                    targets.extend(
                        parameters
                            .into_iter()
                            .map(StorageWriteTarget::NativeAddress),
                    );
                }
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    source,
                    projection,
                }) => {
                    let mut actual = self.type_index.descriptor_location(
                        source,
                        *machine.place_types.get(&source)?,
                        &projection.path,
                        None,
                    )?;
                    if !projection.is_native_enclosing_storage() {
                        actual
                            .path
                            .extend_from_slice(&location.path[crossing + 1..]);
                    }
                    targets.push(StorageWriteTarget::Storage(actual));
                }
                DescriptorSourceOrigin::IncomingContents { query, projection }
                    if projection.upgraded_mutability =>
                {
                    let mut actual = query.observation();
                    let root = *machine.place_types.get(&actual.root)?;
                    let endpoint = self
                        .type_index
                        .descriptor_location_type(root, &actual.path)?;
                    if matches!(
                        self.type_index.find(endpoint)?.shape,
                        StructuralTypeShape::Reference { .. }
                    ) {
                        actual.path.push(DescriptorPathSegment::Referent);
                    }
                    actual
                        .path
                        .extend_from_slice(&location.path[crossing + 1..]);
                    targets.push(StorageWriteTarget::Storage(actual));
                }
                _ => return None,
            }
        }
        (!targets.is_empty()).then_some(targets)
    }

    fn argument_is_access_view_provider(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        call: &DescriptorInvocation,
        position: usize,
    ) -> bool {
        let Some(query) = call
            .argument_contents
            .get(position)
            .and_then(Option::as_ref)
        else {
            return false;
        };
        let mut address_len = 0usize;
        let mut last_referent = None;
        for step in &query.steps {
            match step {
                DescriptorContentsStep::Address(segment) => {
                    if *segment == DescriptorPathSegment::Referent {
                        last_referent = Some(address_len);
                    }
                    address_len += 1;
                }
                DescriptorContentsStep::Element { .. } => break,
            }
        }
        let carrier = match last_referent {
            Some(index) => {
                let mut path = Vec::with_capacity(index);
                for step in &query.steps[..index] {
                    if let DescriptorContentsStep::Address(segment) = step {
                        path.push(*segment);
                    }
                }
                DescriptorLocation {
                    root: query.root,
                    path,
                }
            }
            None => DescriptorLocation::whole(query.root),
        };
        let Some(origins) = self
            .read(machine, before, &carrier)
            .and_then(|value| self.symbolic(machine, value))
        else {
            return false;
        };
        !origins.is_empty() && origins.iter().all(is_extent_access_view_origin)
    }

    fn query_is_access_view_provider(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        query: &DescriptorContentsQuery,
    ) -> bool {
        let Some(first_indirection) = query.steps.iter().position(|step| {
            matches!(
                step,
                DescriptorContentsStep::Address(DescriptorPathSegment::Referent)
                    | DescriptorContentsStep::Element { .. }
            )
        }) else {
            return false;
        };
        // Only a direct dereference of an access-view or lease-mut carrier writes
        // exclusively into external/resident/paused-activation backing; a nested
        // dereference could still reach caller-owned storage and must fail closed.
        if !self
            .inline_layout(machine, query)
            .is_some_and(|layout| layout.tail_start <= first_indirection + 1)
        {
            return false;
        }
        let mut carrier_path = Vec::with_capacity(first_indirection);
        for step in &query.steps[..first_indirection] {
            let DescriptorContentsStep::Address(segment) = step else {
                return false;
            };
            carrier_path.push(*segment);
        }
        let carrier = DescriptorLocation {
            root: query.root,
            path: carrier_path,
        };
        let Some(origins) = self
            .read(machine, before, &carrier)
            .and_then(|value| self.symbolic(machine, value))
        else {
            return false;
        };
        !origins.is_empty() && origins.iter().all(is_extent_access_view_origin)
    }

    fn provider_call_has_no_descriptor_writes(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        call: &DescriptorInvocation,
        write_effect: ProviderWriteEffect,
    ) -> bool {
        if matches!(write_effect, ProviderWriteEffect::None) {
            return true;
        }
        match write_effect {
            ProviderWriteEffect::Opaque | ProviderWriteEffect::CheckedProvider(_) => false,
            ProviderWriteEffect::None => unreachable!(),
            ProviderWriteEffect::AccessViewWrite => {
                self.argument_is_access_view_provider(machine, before, call, 0)
            }
        }
    }

    /// Coarsen a runtime-indexed inline fixed-array element actual (`arr[i]`)
    /// passed as a mutable call argument to its owning fixed-array slot (`arr`),
    /// matching direct indexed-write coarsening. Fails closed (`Ok(None)`) if
    /// any discarded suffix step crosses a reference or view indirection.
    fn coarsened_fixed_array_actual_slot(
        &self,
        machine: &DescriptorMachine,
        callee: &DescriptorMachine,
        call: &DescriptorInvocation,
        parameter: usize,
        written: &DescriptorLocation,
    ) -> Result<Option<DescriptorLocation>, &'static str> {
        let Some(query) = call
            .argument_contents
            .get(parameter)
            .and_then(Option::as_ref)
        else {
            return Ok(None);
        };
        let Some(root_type) = machine.place_types.get(&query.root) else {
            return Err("storage write has no declared root type");
        };
        if query
            .validate_indexed(&self.type_index, *root_type)
            .is_none()
        {
            return Err("storage write query does not follow its declared type");
        }
        let prefix = query.observation();
        if prefix.path.len() >= query.steps.len() {
            return Ok(None);
        }
        let Some(selected) = self
            .type_index
            .descriptor_location_type(*root_type, &prefix.path)
        else {
            return Err("storage write has no declared collection prefix");
        };
        if !self.type_index.find(selected).is_some_and(|declaration| {
            matches!(declaration.shape, StructuralTypeShape::FixedArray { .. })
        }) {
            return Ok(None);
        }
        if !self
            .inline_layout(machine, query)
            .is_some_and(|layout| layout.tail_start <= prefix.path.len())
            || !self
                .inline_layout(callee, &DescriptorContentsQuery::from_location(written))
                .is_some_and(|layout| layout.is_inline())
        {
            return Ok(None);
        }
        Ok(Some(prefix))
    }

    /// Conservative write ceiling for a callee whose narrow per-field frame is
    /// unavailable (for example, a recursive helper state). When the callee
    /// stays in typed memory with no native-write reach (`RawMemoryWrite` /
    /// `BorrowMutabilityUpgrade`), it can only mutate storage passed to its
    /// writable plain-owned parameters, the resolved backing storage of
    /// plain-owned `ElementView` or borrowed `ByteSequence` parameters, or
    /// shared-borrowed parameters with inline interior mutability (such as
    /// `AtomicCell`); an `AccessView` provider argument addresses
    /// external/resident memory rather than ordinary Omega descriptor storage.
    /// Parameters carrying nested references or unbounded shared mutation fail
    /// closed.
    fn append_callee_parameter_write_ceiling(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        call: &DescriptorInvocation,
        callee: &DescriptorMachine,
        located: &mut Vec<StorageWriteTarget>,
    ) -> bool {
        if !callee.private_storage.typed_memory
            || !callee.private_storage.no_native_write_reach
            || !call.native_address_arguments.is_empty()
        {
            return false;
        }
        let append_actual_target = |position: usize,
                                    located: &mut Vec<StorageWriteTarget>|
         -> bool {
            let Some(actual) = self.actual_slot(call, position, &[]) else {
                return false;
            };
            if let Some(targets) = self.native_write_targets(machine, before, &actual) {
                located.extend(targets);
            } else if let Some(storage) = self.canonical_storage(machine, before, &actual, None) {
                located.push(StorageWriteTarget::Storage(storage));
            } else {
                return false;
            }
            true
        };
        let append_view_targets = |position: usize,
                                   structural_type: StructuralTypeId,
                                   located: &mut Vec<StorageWriteTarget>|
         -> bool {
            let Some(declaration) = self.type_index.find(structural_type) else {
                return false;
            };
            let Some(actual) = self.actual_slot(call, position, &[]) else {
                return false;
            };
            match &declaration.shape {
                StructuralTypeShape::ByteSequence(carrier) if carrier.is_borrowed() => {
                    self.append_byte_sequence_write_targets(machine, before, &actual, located)
                        == Some(true)
                }
                StructuralTypeShape::ElementView { element, .. }
                    if plain_owned_shape_indexed(&self.type_index, *element) =>
                {
                    self.append_element_view_write_targets(machine, before, &actual, located)
                        == Some(true)
                }
                _ => false,
            }
        };
        for place in &callee.places {
            let DescriptorDefinition::Parameter {
                position,
                access,
                structural_type,
            } = place.definition
            else {
                continue;
            };
            match access {
                StructuralAccess::SharedBorrow => {
                    match crate::shared_mutation_indexed(&self.type_index, structural_type, &[]) {
                        crate::SharedMutation::None => continue,
                        crate::SharedMutation::Inline => {
                            if !append_actual_target(position, located) {
                                return false;
                            }
                        }
                        crate::SharedMutation::Unbounded => return false,
                    }
                }
                StructuralAccess::Owned => {
                    if plain_owned_shape_indexed(&self.type_index, structural_type) {
                        continue;
                    }
                    let Some(declaration) = self.type_index.find(structural_type) else {
                        return false;
                    };
                    match &declaration.shape {
                        StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(StructuralAccess::SharedBorrow),
                            }
                            | terminal_psi::ByteSequenceCarrier::BoundedView {
                                access: Some(StructuralAccess::SharedBorrow),
                                ..
                            },
                        ) => continue,
                        StructuralTypeShape::ElementView {
                            element,
                            access: Some(StructuralAccess::SharedBorrow),
                        } if crate::shared_mutation_indexed(&self.type_index, *element, &[])
                            == crate::SharedMutation::None =>
                        {
                            continue;
                        }
                        _ => {
                            if !append_view_targets(position, structural_type, located) {
                                return false;
                            }
                        }
                    }
                }
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {
                    if self.argument_is_access_view_provider(machine, before, call, position) {
                        continue;
                    }
                    if plain_owned_shape_indexed(&self.type_index, structural_type) {
                        if !append_actual_target(position, located) {
                            return false;
                        }
                    } else if !append_view_targets(position, structural_type, located)
                        || !append_actual_target(position, located)
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Resolve a storage write coordinate through native targets, canonical storage,
    /// or incoming reference paths (e.g. `permit.cancel.*.requested` or
    /// `job.audit.*.steps`). Fails closed (`false`) if unresolved.
    fn append_storage_write_targets(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        location: &DescriptorLocation,
        located: &mut Vec<StorageWriteTarget>,
    ) -> bool {
        if let Some(targets) = self.native_write_targets(machine, before, location) {
            located.extend(targets);
            return true;
        }
        if let Some(storage) = self.canonical_storage(machine, before, location, None) {
            located.push(StorageWriteTarget::Storage(storage));
            return true;
        }
        let Some(targets) = self.contents_targets(
            machine,
            before,
            &DescriptorContentsQuery::from_location(location),
        ) else {
            return false;
        };
        if targets.is_empty() {
            return false;
        }
        for target in targets {
            match target {
                DescriptorPayloadTarget::Storage {
                    location: target_location,
                    completed: None,
                } => {
                    if let Some(targets) =
                        self.native_write_targets(machine, before, &target_location)
                    {
                        located.extend(targets);
                    } else if let Some(storage) =
                        self.canonical_storage(machine, before, &target_location, None)
                    {
                        located.push(StorageWriteTarget::Storage(storage));
                    } else {
                        return false;
                    }
                }
                DescriptorPayloadTarget::Incoming(incoming_query) => {
                    let incoming_prefix = incoming_query.observation();
                    if incoming_query.steps.len() != incoming_prefix.path.len()
                        || self.parameter(machine, incoming_prefix.root).is_none()
                    {
                        return false;
                    }
                    located.push(StorageWriteTarget::Storage(incoming_prefix));
                }
                DescriptorPayloadTarget::Storage {
                    completed: Some(_), ..
                } => return false,
            }
        }
        true
    }

    /// Resolve a `ByteSequence` descriptor write (such as `@mutable [u8]`) to its
    /// underlying backing storage targets. Returns `Some(false)` if `location` is
    /// not a borrowed byte-sequence descriptor, `Some(true)` if resolved cleanly,
    /// or `None` to fail closed.
    fn append_byte_sequence_write_targets(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        location: &DescriptorLocation,
        located: &mut Vec<StorageWriteTarget>,
    ) -> Option<bool> {
        let Some(&root_type) = machine.place_types.get(&location.root) else {
            return Some(false);
        };
        let Some(tip) = self
            .type_index
            .descriptor_location_type(root_type, &location.path)
        else {
            return Some(false);
        };
        let Some(declaration) = self.type_index.find(tip) else {
            return Some(false);
        };
        if !matches!(declaration.shape, StructuralTypeShape::ByteSequence(_))
            || !self.is_descriptor(tip)
        {
            return Some(false);
        }
        if !self.slot_kind.tracks_views() {
            return None;
        }
        let origins = self.read(machine, before, location)?;
        if origins.is_empty() {
            return None;
        }
        let mut pending: Vec<&Origin> = origins.iter().collect();
        while let Some(origin) = pending.pop() {
            match origin {
                Origin::Incoming(incoming) => {
                    self.parameter(machine, incoming.root)?;
                    let mut target = incoming.clone();
                    if target.path.last() != Some(&DescriptorPathSegment::UnknownContents)
                        && target.path.last() != Some(&DescriptorPathSegment::AnyElement)
                    {
                        target.path.push(DescriptorPathSegment::AnyElement);
                    }
                    located.push(StorageWriteTarget::Storage(target));
                }
                Origin::Storage(storage) => {
                    if !self.append_storage_write_targets(machine, before, storage, located) {
                        return None;
                    }
                }
                Origin::OwnerBacking(backing) => {
                    pending.push(&backing.owner);
                }
                Origin::ProducedContents(contents) => {
                    for debt in &contents.lifetime_dependencies {
                        pending.push(&debt.origin);
                    }
                    if let Some(backing) = &contents.activation_backing {
                        for source in &backing.sources {
                            pending.push(source);
                        }
                    }
                }
                Origin::Provider(provider) if provider.is_access_view => {}
                Origin::Backing(
                    DescriptorCallOrigin::Invocation { projection, .. }
                    | DescriptorCallOrigin::AccessFormation { projection, .. },
                )
                | Origin::IncomingContents(_, projection)
                    if projection.is_resident_extent_view() => {}
                Origin::Backing(DescriptorCallOrigin::Argument { source, projection }) => {
                    if projection.is_resident_extent_view() {
                        continue;
                    }
                    let source_type = *machine.place_types.get(source)?;
                    let resolved = self.type_index.descriptor_location(
                        *source,
                        source_type,
                        &projection.path,
                        None,
                    )?;
                    if self
                        .type_index
                        .descriptor_location_type(source_type, &resolved.path)
                        .is_some_and(|tip| self.is_descriptor(tip))
                    {
                        self.parameter(machine, resolved.root)?;
                        let mut target = resolved;
                        if target.path.last() != Some(&DescriptorPathSegment::UnknownContents)
                            && target.path.last() != Some(&DescriptorPathSegment::AnyElement)
                        {
                            target.path.push(DescriptorPathSegment::AnyElement);
                        }
                        located.push(StorageWriteTarget::Storage(target));
                    } else if !self
                        .append_storage_write_targets(machine, before, &resolved, located)
                    {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        Some(true)
    }

    /// Resolve writes through an `ElementView` (`@mutable [T]` with plain-owned `T`)
    /// to its underlying backing storage targets. Returns `Some(false)` if `location`
    /// is not an `ElementView`, `Some(true)` if resolved cleanly, or `None` to fail closed.
    fn append_element_view_write_targets(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        location: &DescriptorLocation,
        located: &mut Vec<StorageWriteTarget>,
    ) -> Option<bool> {
        let Some(&root_type) = machine.place_types.get(&location.root) else {
            return Some(false);
        };
        let Some(tip) = self
            .type_index
            .descriptor_location_type(root_type, &location.path)
        else {
            return Some(false);
        };
        let Some(declaration) = self.type_index.find(tip) else {
            return Some(false);
        };
        let StructuralTypeShape::ElementView { element, .. } = declaration.shape else {
            return Some(false);
        };
        if !self.slot_kind.tracks_views() || !plain_owned_shape_indexed(&self.type_index, element) {
            return None;
        }
        let mut query = DescriptorContentsQuery::from_location(location);
        query
            .steps
            .push(DescriptorContentsStep::any_element(element));
        if self.query_is_access_view_provider(machine, before, &query) {
            return Some(true);
        }
        let targets = self.contents_targets(machine, before, &query)?;
        if targets.is_empty() {
            return None;
        }
        for target in targets {
            match target {
                DescriptorPayloadTarget::Storage {
                    location: target_location,
                    completed: None,
                } => {
                    if !self.append_storage_write_targets(
                        machine,
                        before,
                        &target_location,
                        located,
                    ) {
                        return None;
                    }
                }
                DescriptorPayloadTarget::Incoming(incoming_query) => {
                    let mut incoming_prefix = incoming_query.observation();
                    if incoming_query.steps.len() != incoming_prefix.path.len() + 1
                        || self.parameter(machine, incoming_prefix.root).is_none()
                    {
                        return None;
                    }
                    incoming_prefix.path.push(DescriptorPathSegment::AnyElement);
                    located.push(StorageWriteTarget::Storage(incoming_prefix));
                }
                DescriptorPayloadTarget::Storage {
                    completed: Some(_), ..
                } => return None,
            }
        }
        Some(true)
    }

    /// Resolve a view (`ElementView`), borrowed byte-sequence (`ByteSequence`),
    /// or direct storage write target cleanly. Fails closed (`false`) if unresolved.
    fn append_view_or_storage_write_targets(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        location: &DescriptorLocation,
        located: &mut Vec<StorageWriteTarget>,
    ) -> bool {
        match self.append_element_view_write_targets(machine, before, location, located) {
            Some(true) => return true,
            Some(false) => {}
            None => return false,
        }
        match self.append_byte_sequence_write_targets(machine, before, location, located) {
            Some(true) => return true,
            Some(false) => {}
            None => return false,
        }
        self.append_storage_write_targets(machine, before, location, located)
    }

    /// Resolve every caller-visible storage origin captured in an owned activation's
    /// `UnknownContents` slot (`owner_slot`), used when stepping a worker whose write
    /// frame only writes through its own formal parameters (e.g. atomic stores on
    /// shared audit/slot references). Fails closed (`false`) if any origin is unknown.
    fn append_owner_debt_write_targets(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        owner_slot: &DescriptorLocation,
        located: &mut Vec<StorageWriteTarget>,
    ) -> bool {
        let Some(origins) = self.read(machine, before, owner_slot) else {
            return false;
        };
        if origins.is_empty() {
            return false;
        }
        let mut pending: Vec<&Origin> = origins.iter().collect();
        while let Some(origin) = pending.pop() {
            match origin {
                Origin::Incoming(location) => {
                    located.push(StorageWriteTarget::Storage(location.clone()));
                }
                Origin::Storage(location) => {
                    if !self.append_storage_write_targets(machine, before, location, located) {
                        return false;
                    }
                }
                Origin::ProducedContents(contents) => {
                    for debt in &contents.lifetime_dependencies {
                        pending.push(&debt.origin);
                    }
                    if let Some(backing) = &contents.activation_backing {
                        for source in &backing.sources {
                            pending.push(source);
                        }
                    }
                }
                Origin::Provider(provider) => {
                    if provider.is_access_view {
                        continue;
                    }
                    if provider.lifetime_dependencies.is_empty() {
                        return false;
                    }
                    for debt in &provider.lifetime_dependencies {
                        pending.push(&debt.origin);
                    }
                }
                Origin::OwnerBacking(backing) => {
                    pending.push(&backing.owner);
                }
                Origin::Backing(
                    DescriptorCallOrigin::Empty | DescriptorCallOrigin::Literal { .. },
                ) => {}
                Origin::Backing(DescriptorCallOrigin::Argument { source, projection }) => {
                    if projection.is_resident_extent_view() {
                        continue;
                    }
                    let Some(&root_type) = machine.place_types.get(source) else {
                        return false;
                    };
                    let Some(location) = self.type_index.descriptor_location(
                        *source,
                        root_type,
                        &projection.path,
                        None,
                    ) else {
                        return false;
                    };
                    if !self.append_storage_write_targets(machine, before, &location, located) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }

    fn worker_frame_only_parameter_storage(
        &self,
        worker: &DescriptorMachine,
        frame: &[StorageWriteTarget],
    ) -> bool {
        frame.iter().all(|target| match target {
            StorageWriteTarget::Storage(written) => self.parameter(worker, written.root).is_some(),
            StorageWriteTarget::NativeAddress(_) | StorageWriteTarget::Unlocated => false,
        })
    }

    pub(super) fn write_targets(
        &mut self,
        identity: MachineId,
        position: DescriptorPosition,
    ) -> Result<Option<Vec<StorageWriteTarget>>, &'static str> {
        let machine = self
            .machine(identity)
            .ok_or("storage write has no owning machine")?;
        let step = machine
            .flow
            .get(&position)
            .ok_or("storage write has no operation or edge cut")?;
        if self.prepare_states(identity).is_none() {
            return Ok(None);
        }
        if machine.unresolved_contents_writes.contains(&position) {
            return Ok(None);
        }
        if matches!(machine.calls.get(&position), Some(None)) {
            return Ok(None);
        }
        let is_direct_call = machine.direct_call(position).is_some();
        for call in machine.calls_at(position) {
            if self
                .invocation_state(identity, position, call.owner)
                .is_none()
            {
                continue;
            }
            use crate::descriptor_lifetimes::ActivationAccess;
            let callee = match machine.activation_access(position, call.owner) {
                Some(ActivationAccess::Prepare(_) | ActivationAccess::Resume) => continue,
                Some(ActivationAccess::Step(worker)) => worker,
                None => {
                    let Some(step) = (match &call.target {
                        DescriptorInvocationTarget::Machine(callee) => Some(Some(*callee)),
                        DescriptorInvocationTarget::Public {
                            effects_machine: Some(callee),
                            ..
                        } if is_direct_call => Some(Some(*callee)),
                        DescriptorInvocationTarget::Provider {
                            write_effect: ProviderWriteEffect::CheckedProvider(callee),
                            ..
                        } if is_direct_call => Some(Some(*callee)),
                        DescriptorInvocationTarget::Provider {
                            write_effect:
                                ProviderWriteEffect::None | ProviderWriteEffect::AccessViewWrite,
                            ..
                        } => Some(None),
                        _ => None,
                    }) else {
                        return Ok(None);
                    };
                    let Some(callee) = step else {
                        continue;
                    };
                    callee
                }
            };
            self.prepare_write_frame(callee)?;
        }
        let states = self
            .snapshots
            .get(&identity)
            .and_then(|cached| cached.ready())
            .map(|prepared| &prepared.before)
            .ok_or("storage write has no prepared flow")?;
        let Some(before) = states.get(&position) else {
            return Ok(Some(Vec::new()));
        };
        let mut writes = step.definitions.clone();
        let mut located = Vec::new();
        // A known direct call uses its checked frame instead of the
        // conservative source-call ceiling. Cleanup remains additional to
        // the terminator's own writes and uses each action's real prestate.
        let queries = if machine.direct_call(position).is_some() {
            Vec::new()
        } else if let Some(queries) = super::super::case_flow::written_queries(machine, position) {
            queries
        } else if let Some(byte_query) = step.byte_write.as_ref()
            && machine
                .payload_invalidations
                .get(&position)
                .is_some_and(|rows| rows.len() == 1 && rows[0].is_none())
            && !machine.contents_transfers.contains_key(&position)
        {
            let Some(root_type) = machine.place_types.get(&byte_query.root) else {
                return Err("storage write has no declared root type");
            };
            if byte_query
                .validate_indexed(&self.type_index, *root_type)
                .is_none()
            {
                return Err("storage write query does not follow its declared type");
            }
            let byte_prefix = byte_query.observation();
            if byte_prefix.path.len() != byte_query.steps.len() {
                return Ok(None);
            }
            if !self.append_view_or_storage_write_targets(
                machine,
                before,
                &byte_prefix,
                &mut located,
            ) {
                return Ok(None);
            }
            Vec::new()
        } else {
            return Ok(None);
        };
        for query in queries {
            let Some(root_type) = machine.place_types.get(&query.root) else {
                return Err("storage write has no declared root type");
            };
            if query
                .validate_indexed(&self.type_index, *root_type)
                .is_none()
            {
                return Err("storage write query does not follow its declared type");
            }
            if self.query_is_access_view_provider(machine, before, query) {
                continue;
            }
            // An indexed write covers its collection. Do not enumerate
            // every possible element to infer that conservative region.
            // A view's descriptor is not its backing, so an unresolved
            // view element cannot be replaced by the descriptor's address.
            let prefix = query.observation();
            if prefix.path.len() < query.steps.len() {
                let Some(selected) = self
                    .type_index
                    .descriptor_location_type(*root_type, &prefix.path)
                else {
                    return Err("storage write has no declared collection prefix");
                };
                let is_fixed_array = self.type_index.find(selected).is_some_and(|declaration| {
                    matches!(declaration.shape, StructuralTypeShape::FixedArray { .. })
                });
                let is_element_view = self.type_index.find(selected).is_some_and(|declaration| {
                    matches!(
                        declaration.shape,
                        StructuralTypeShape::ElementView { element, .. }
                            if plain_owned_shape_indexed(&self.type_index, element)
                    )
                });
                if !is_fixed_array && !is_element_view {
                    return Ok(None);
                }
                if is_fixed_array {
                    // Coarsening a fixed-array element write may discard
                    // inline fields and indices, but never a dereference into
                    // an element's reference or view backing.
                    if !self
                        .inline_layout(machine, query)
                        .is_some_and(|layout| layout.tail_start <= prefix.path.len())
                    {
                        return Ok(None);
                    }
                } else {
                    // For a borrowed element view (`@mutable [T]` with plain-owned `T`),
                    // resolve the view's backing targets via `contents_targets(query)`
                    // instead of treating the view descriptor itself as the write target.
                    if !self.slot_kind.tracks_views()
                        || !self
                            .inline_layout(machine, query)
                            .is_some_and(|layout| layout.tail_start <= prefix.path.len() + 1)
                    {
                        return Ok(None);
                    }
                    let Some(targets) = self.contents_targets(machine, before, query) else {
                        return Ok(None);
                    };
                    if targets.is_empty() {
                        return Ok(None);
                    }
                    for target in targets {
                        match target {
                            DescriptorPayloadTarget::Storage {
                                location,
                                completed: None,
                            } => {
                                writes.push(location);
                            }
                            DescriptorPayloadTarget::Incoming(incoming_query) => {
                                let mut incoming_prefix = incoming_query.observation();
                                if incoming_query.steps.len() != incoming_prefix.path.len() + 1
                                    || self.parameter(machine, incoming_prefix.root).is_none()
                                {
                                    return Ok(None);
                                }
                                incoming_prefix.path.push(DescriptorPathSegment::AnyElement);
                                located.push(StorageWriteTarget::Storage(incoming_prefix));
                            }
                            DescriptorPayloadTarget::Storage {
                                completed: Some(_), ..
                            } => return Ok(None),
                        }
                    }
                    continue;
                }
            }
            if !self.append_storage_write_targets(machine, before, &prefix, &mut located) {
                return Ok(None);
            }
        }
        for write in writes {
            if !self.append_storage_write_targets(machine, before, &write, &mut located) {
                return Ok(None);
            }
        }
        for call in machine.calls_at(position) {
            let Some(before) = self.invocation_state(identity, position, call.owner) else {
                // An infeasible cleanup action has no executable effects.
                continue;
            };
            use crate::descriptor_lifetimes::ActivationAccess;
            if let Some(activation) = machine.activation_access(position, call.owner) {
                match activation {
                    ActivationAccess::Resume => continue,
                    ActivationAccess::Prepare(_) => {
                        let Some(stack) = call.arguments.last().and_then(Option::as_ref) else {
                            return Ok(None);
                        };
                        if !self.append_view_or_storage_write_targets(
                            machine,
                            before,
                            stack,
                            &mut located,
                        ) {
                            return Ok(None);
                        }
                        continue;
                    }
                    ActivationAccess::Step(worker) => {
                        let Some(worker_body) = self.machine(worker) else {
                            return Ok(None);
                        };
                        let Some(frame) = self
                            .summaries
                            .get(&worker)
                            .and_then(Option::as_ref)
                            .and_then(|summary| summary.storage_frame.writes.as_ref())
                            .and_then(|writes| writes.as_ref().as_ref())
                        else {
                            return Ok(None);
                        };
                        if !self.worker_frame_only_parameter_storage(worker_body, frame) {
                            return Ok(None);
                        }
                        if !frame.is_empty() {
                            let Some(owner) = call.arguments.first().and_then(Option::as_ref)
                            else {
                                return Ok(None);
                            };
                            let mut owner_slot = owner.clone();
                            owner_slot.path.push(DescriptorPathSegment::UnknownContents);
                            if !self.append_owner_debt_write_targets(
                                machine,
                                before,
                                &owner_slot,
                                &mut located,
                            ) {
                                return Ok(None);
                            }
                        }
                        if let Some(execution) = call.arguments.get(1) {
                            let Some(execution) = execution.as_ref() else {
                                return Ok(None);
                            };
                            if !self.append_view_or_storage_write_targets(
                                machine,
                                before,
                                execution,
                                &mut located,
                            ) {
                                return Ok(None);
                            }
                        }
                        continue;
                    }
                }
            }
            let Some(step) = (match &call.target {
                DescriptorInvocationTarget::Machine(callee) => Some(Some(*callee)),
                DescriptorInvocationTarget::Public {
                    effects_machine: Some(callee),
                    ..
                } if is_direct_call => Some(Some(*callee)),
                DescriptorInvocationTarget::Provider {
                    write_effect: ProviderWriteEffect::CheckedProvider(callee),
                    ..
                } if is_direct_call => Some(Some(*callee)),
                DescriptorInvocationTarget::Provider { write_effect, .. } => {
                    if self.provider_call_has_no_descriptor_writes(
                        machine,
                        before,
                        call,
                        *write_effect,
                    ) {
                        Some(None)
                    } else {
                        None
                    }
                }
                _ => None,
            }) else {
                return Ok(None);
            };
            let Some(callee) = step else {
                continue;
            };
            let callee_body = self
                .machine(callee)
                .ok_or("write frame call has no callee")?;
            let Some(frame) = self
                .summaries
                .get(&callee)
                .and_then(Option::as_ref)
                .and_then(|summary| summary.storage_frame.writes.as_ref())
                .and_then(|writes| writes.as_ref().as_ref())
            else {
                if self.append_callee_parameter_write_ceiling(
                    machine,
                    before,
                    call,
                    callee_body,
                    &mut located,
                ) {
                    continue;
                }
                return Ok(None);
            };
            let callee = callee_body;
            for written in frame {
                let StorageWriteTarget::Storage(written) = written else {
                    let StorageWriteTarget::NativeAddress(formal) = written else {
                        return Ok(None);
                    };
                    let Some(actual) = call
                        .native_address_arguments
                        .iter()
                        .find(|row| row.parameter == *formal)
                    else {
                        return Ok(None);
                    };
                    if actual.opaque {
                        return Ok(None);
                    }
                    located.extend(
                        actual
                            .parameters
                            .iter()
                            .copied()
                            .map(StorageWriteTarget::NativeAddress),
                    );
                    for observed in &actual.sources {
                        let Some(captured) = states.get(&observed.at) else {
                            return Ok(None);
                        };
                        let source = &observed.location;
                        if let Some(targets) = self.native_write_targets(machine, captured, source)
                        {
                            located.extend(targets);
                        } else if let Some(storage) =
                            self.canonical_storage(machine, captured, source, None)
                        {
                            located.push(StorageWriteTarget::Storage(storage));
                        } else {
                            return Ok(None);
                        }
                    }
                    if actual.sources.is_empty() && actual.parameters.is_empty() {
                        return Ok(None);
                    }
                    continue;
                };
                let Some((parameter, _, formal_type)) = self.parameter(callee, written.root) else {
                    return Err("published write does not name a callee formal");
                };
                let Some(actual) = (match self.actual_slot_for_formal(
                    machine,
                    call,
                    parameter,
                    formal_type,
                    &written.path,
                ) {
                    Some(actual) => Some(actual),
                    None => self.coarsened_fixed_array_actual_slot(
                        machine, callee, call, parameter, written,
                    )?,
                }) else {
                    return Ok(None);
                };
                if actual.path.last() == Some(&DescriptorPathSegment::UnknownContents) {
                    if !self.append_owner_debt_write_targets(machine, before, &actual, &mut located)
                    {
                        return Ok(None);
                    }
                } else if actual.path.last() == Some(&DescriptorPathSegment::AnyElement) {
                    let mut base = actual;
                    base.path.pop();
                    if !self.append_view_or_storage_write_targets(
                        machine,
                        before,
                        &base,
                        &mut located,
                    ) {
                        return Ok(None);
                    }
                } else if !self.append_view_or_storage_write_targets(
                    machine,
                    before,
                    &actual,
                    &mut located,
                ) {
                    return Ok(None);
                }
            }
        }
        if located.len() > 1 && located.windows(2).any(|pair| pair[0] >= pair[1]) {
            located.sort_unstable();
            located.dedup();
        }
        Ok(Some(located))
    }

    pub(crate) fn prepare_write_frame(&mut self, identity: MachineId) -> Result<(), &'static str> {
        if self.machine(identity).is_none() {
            return Err("write frame has no owning machine");
        }
        if self.summary(identity, 0).is_none() {
            return Ok(());
        }
        if self
            .summaries
            .get(&identity)
            .and_then(Option::as_ref)
            .is_some_and(|summary| summary.storage_frame.writes.is_some())
        {
            return Ok(());
        }
        let summary = self
            .summaries
            .get_mut(&identity)
            .and_then(Option::as_mut)
            .map(Arc::make_mut)
            .ok_or("write frame has no prepared body summary")?;
        // A recursive dependency sees an unknown frame. It cannot turn
        // incomplete inference into an empty set of writes.
        summary.storage_frame.writes = Some(StorageFrame::unknown_writes());
        let writes = self.infer_write_frame(identity)?;
        self.summaries
            .get_mut(&identity)
            .and_then(Option::as_mut)
            .map(Arc::make_mut)
            .ok_or("write frame body summary disappeared")?
            .storage_frame
            .writes = Some(Arc::new(writes));
        Ok(())
    }

    /// Prepare `identity`'s internal transitive write frame on demand, first
    /// preparing any direct callees in the same module so case-payload write
    /// paths stay precise across helper chains. A recursive cycle sees the
    /// conservative `None` sentinel installed before descending. Acyclic
    /// results are shared in `ModuleSummaries` so other callers reuse them
    /// instead of recomputing the transitive call graph per machine.
    pub(crate) fn prepare_precise_write_frame(
        &mut self,
        identity: MachineId,
    ) -> Result<(), &'static str> {
        let mut active = Vec::new();
        self.prepare_precise_write_frame_inner(identity, &mut active)?;
        Ok(())
    }

    fn prepare_precise_write_frame_inner(
        &mut self,
        identity: MachineId,
        active: &mut Vec<MachineId>,
    ) -> Result<usize, &'static str> {
        if let Some(active_index) = active.iter().position(|&entry| entry == identity) {
            return Ok(active_index);
        }
        let Some(machine) = self.machine(identity) else {
            return Ok(usize::MAX);
        };
        if self.summary(identity, 0).is_none() {
            return Ok(usize::MAX);
        }
        if self
            .summaries
            .get(&identity)
            .and_then(Option::as_ref)
            .is_some_and(|summary| summary.storage_frame.writes.is_some())
        {
            // A local-only frame not present in `shared` may have observed a
            // cycle sentinel earlier in this analysis or come from a non-precise
            // preparation, so treat it conservatively as cycle-dependent.
            return Ok(
                if self
                    .shared
                    .is_some_and(|shared| shared.precise_write_frame(identity).is_none())
                {
                    0
                } else {
                    usize::MAX
                },
            );
        }
        if let Some(cached) = self
            .shared
            .and_then(|shared| shared.precise_write_frame(identity))
        {
            self.summaries
                .get_mut(&identity)
                .and_then(Option::as_mut)
                .map(Arc::make_mut)
                .ok_or("write frame has no prepared body summary")?
                .storage_frame
                .writes = Some(cached);
            return Ok(usize::MAX);
        }
        let mut callees = Vec::new();
        for (&position, calls) in &machine.calls {
            let Some(calls) = calls else {
                continue;
            };
            for call in calls {
                use crate::descriptor_lifetimes::ActivationAccess;
                let callee = match machine.activation_access(position, call.owner) {
                    Some(ActivationAccess::Prepare(_) | ActivationAccess::Resume) => None,
                    Some(ActivationAccess::Step(worker)) => Some(worker),
                    None => match &call.target {
                        DescriptorInvocationTarget::Machine(callee) => Some(*callee),
                        DescriptorInvocationTarget::Public {
                            effects_machine: Some(callee),
                            ..
                        }
                        | DescriptorInvocationTarget::Provider {
                            write_effect: ProviderWriteEffect::CheckedProvider(callee),
                            ..
                        } => Some(*callee),
                        _ => None,
                    },
                };
                if let Some(callee) = callee
                    && callee != identity
                    && self.machine(callee).is_some()
                {
                    callees.push(callee);
                }
            }
        }
        if callees.len() > 1 && callees.windows(2).any(|pair| pair[0] >= pair[1]) {
            callees.sort_unstable();
            callees.dedup();
        }
        let summary = self
            .summaries
            .get_mut(&identity)
            .and_then(Option::as_mut)
            .map(Arc::make_mut)
            .ok_or("write frame has no prepared body summary")?;
        // A recursive dependency sees an unknown frame. It cannot turn
        // incomplete inference into an empty set of writes.
        summary.storage_frame.writes = Some(StorageFrame::unknown_writes());
        let my_depth = active.len();
        active.push(identity);
        let mut min_cycle_depth = usize::MAX;
        for callee in callees {
            min_cycle_depth =
                min_cycle_depth.min(self.prepare_precise_write_frame_inner(callee, active)?);
        }
        active.pop();
        let writes = Arc::new(self.infer_write_frame(identity)?);
        self.summaries
            .get_mut(&identity)
            .and_then(Option::as_mut)
            .map(Arc::make_mut)
            .ok_or("write frame body summary disappeared")?
            .storage_frame
            .writes = Some(Arc::clone(&writes));
        // If every cycle reached from `identity` stayed within `identity`'s own
        // subgraph (`min_cycle_depth >= my_depth`), `writes` never observed any
        // ancestor's sentinel and is identical to computing `identity` from
        // scratch, so it is safe to publish to `shared`.
        if min_cycle_depth >= my_depth {
            if let Some(shared) = self.shared {
                shared.publish_precise_write_frame(identity, writes);
            }
            Ok(usize::MAX)
        } else {
            Ok(min_cycle_depth)
        }
    }

    pub(crate) fn prepare_access_frame(&mut self, identity: MachineId) -> Result<(), &'static str> {
        if self.machine(identity).is_none() {
            return Err("access frame has no owning machine");
        }
        if self.summary(identity, 0).is_none() {
            return Ok(());
        }
        if self
            .summaries
            .get(&identity)
            .and_then(Option::as_ref)
            .is_some_and(|summary| summary.storage_frame.accesses.is_some())
        {
            return Ok(());
        }
        let summary = self
            .summaries
            .get_mut(&identity)
            .and_then(Option::as_mut)
            .map(Arc::make_mut)
            .ok_or("access frame has no prepared body summary")?;
        summary.storage_frame.accesses = Some(StorageFrame::unknown_accesses());
        let accesses = self.infer_access_frame(identity, &[], true)?;
        self.summaries
            .get_mut(&identity)
            .and_then(Option::as_mut)
            .map(Arc::make_mut)
            .ok_or("access frame body summary disappeared")?
            .storage_frame
            .accesses = Some(Arc::new(accesses));
        Ok(())
    }

    pub(in crate::descriptors::dataflow) fn infer_access_frame(
        &mut self,
        identity: MachineId,
        isolated: &[(DescriptorPosition, terminal_psi::InvocationOwner)],
        include_callees: bool,
    ) -> Result<Option<Vec<(DescriptorPosition, usize)>>, &'static str> {
        if self.prepare_states(identity).is_none() {
            return Ok(None);
        }
        let machine = self
            .machine(identity)
            .ok_or("storage frame owner disappeared")?;
        // Borrow the graph's inputs and retain only their coordinates.
        // Queries stay at their original pre-operation cut; a caller
        // substitutes through each actual invocation when consuming it.
        let positions: Vec<_> = self
            .snapshots
            .get(&identity)
            .and_then(|cached| cached.ready())
            .ok_or("storage frame has no prepared flow")?
            .before
            .keys()
            .copied()
            .collect();
        let mut accesses = Vec::new();
        for position in positions {
            let step = machine
                .flow
                .get(&position)
                .ok_or("storage access cut disappeared")?;
            for (input, (_, access)) in step.inputs.iter().enumerate() {
                if access.is_some() {
                    accesses.push((position, input));
                }
            }
            let Some(invocation) = machine.calls.get(&position) else {
                continue;
            };
            let Some(invocations) = invocation else {
                return Ok(None);
            };
            for invocation in invocations {
                if self
                    .invocation_state(identity, position, invocation.owner)
                    .is_none()
                {
                    continue;
                }
                // Public and provider calls need their retained interface
                // effect owner. A possible private implementation is not it.
                use crate::descriptor_lifetimes::ActivationAccess;
                let callee = match machine.activation_access(position, invocation.owner) {
                    Some(ActivationAccess::Prepare(_) | ActivationAccess::Resume) => continue,
                    Some(ActivationAccess::Step(worker)) => worker,
                    None => {
                        if let Some(callee) = invocation.callee() {
                            callee
                        } else if isolated
                            .binary_search(&(position, invocation.owner))
                            .is_ok()
                        {
                            continue;
                        } else {
                            return Ok(None);
                        }
                    }
                };
                // Direct access analysis visits every known callee separately.
                // Ordinary transitive frame queries still require its full summary.
                if !include_callees {
                    continue;
                }
                self.prepare_access_frame(callee)?;
                let complete = self
                    .summaries
                    .get(&callee)
                    .and_then(Option::as_ref)
                    .and_then(|summary| summary.storage_frame.accesses.as_ref())
                    .is_some_and(|accesses| accesses.as_ref().is_some());
                if !complete {
                    return Ok(None);
                }
            }
        }
        Ok(Some(accesses))
    }

    pub(super) fn infer_write_frame(
        &mut self,
        identity: MachineId,
    ) -> Result<Option<Vec<StorageWriteTarget>>, &'static str> {
        if self.prepare_states(identity).is_none() {
            return Ok(None);
        }
        let machine = self
            .machine(identity)
            .ok_or("write frame owner disappeared")?;
        let positions: Vec<_> = self
            .snapshots
            .get(&identity)
            .and_then(|cached| cached.ready())
            .map(|prepared| &prepared.before)
            .ok_or("write frame has no prepared storage flow")?
            .keys()
            .copied()
            .collect();
        let mut frame = Vec::new();
        for position in positions {
            let Some(writes) = self.write_targets(identity, position)? else {
                return Ok(None);
            };
            for write in writes {
                if write == StorageWriteTarget::Unlocated {
                    return Ok(None);
                }
                let StorageWriteTarget::Storage(location) = &write else {
                    frame.push(write);
                    continue;
                };
                let Some(place) = machine.unique_place(location.root) else {
                    return Err("write frame has no unique storage origin");
                };
                match place.definition {
                    DescriptorDefinition::Local => continue,
                    DescriptorDefinition::Parameter {
                        access: StructuralAccess::Owned,
                        ..
                    }
                    | DescriptorDefinition::Arrival {
                        access: StructuralAccess::Owned,
                    } if self
                        .inline_layout(machine, &DescriptorContentsQuery::from_location(location))
                        .is_some_and(|layout| layout.is_inline()) =>
                    {
                        // A value passed by ownership to a machine or a block
                        // has private inline storage. Its reference and view
                        // fields can still name storage outside the machine.
                        continue;
                    }
                    DescriptorDefinition::Parameter { .. } => {}
                    DescriptorDefinition::Literal | DescriptorDefinition::Arrival { .. } => {
                        return Ok(None);
                    }
                }
                frame.push(write);
            }
        }
        compact_sorted_write_targets(&mut frame);
        Ok(Some(frame))
    }

    pub(super) fn classify_fixed_write(
        &self,
        machine: &DescriptorMachine,
        write: StorageWriteTarget,
    ) -> Result<Option<Option<StorageWriteTarget>>, &'static str> {
        if write == StorageWriteTarget::Unlocated {
            return Ok(None);
        }
        let StorageWriteTarget::Storage(location) = &write else {
            return Ok(Some(Some(write)));
        };
        let Some(place) = machine.unique_place(location.root) else {
            return Err("write frame has no unique storage origin");
        };
        match place.definition {
            DescriptorDefinition::Local => Ok(Some(None)),
            DescriptorDefinition::Parameter {
                access: StructuralAccess::Owned,
                ..
            }
            | DescriptorDefinition::Arrival {
                access: StructuralAccess::Owned,
            } if self
                .inline_layout(machine, &DescriptorContentsQuery::from_location(location))
                .is_some_and(|layout| layout.is_inline()) =>
            {
                Ok(Some(None))
            }
            DescriptorDefinition::Parameter { .. } => Ok(Some(Some(write))),
            DescriptorDefinition::Literal | DescriptorDefinition::Arrival { .. } => Ok(None),
        }
    }

    pub(super) fn classify_arg_location(
        &self,
        machine: &DescriptorMachine,
        mut location: DescriptorLocation,
        force_whole: bool,
    ) -> Result<Option<RawWriteFrameTarget>, &'static str> {
        let Some(place) = machine.unique_place(location.root) else {
            return Err("write-frame dependency argument has no unique storage origin");
        };
        match place.definition {
            DescriptorDefinition::Local => Ok(None),
            DescriptorDefinition::Parameter {
                access: StructuralAccess::Owned,
                structural_type,
                ..
            } => {
                let inline = self
                    .inline_layout(machine, &DescriptorContentsQuery::from_location(&location))
                    .is_some_and(|layout| layout.is_inline());
                let has_indirect = !self
                    .type_index
                    .descriptor_location_type(structural_type, &location.path)
                    .is_some_and(|tip| {
                        !terminal_psi::structural_type_contains_reference_by(
                            |id| self.type_index.unique(id),
                            tip,
                        )
                    });
                if inline && !has_indirect {
                    Ok(None)
                } else {
                    Ok(Some(RawWriteFrameTarget::Opaque))
                }
            }
            DescriptorDefinition::Parameter { .. } => {
                let field_prefix_len = location
                    .path
                    .iter()
                    .take_while(|segment| matches!(segment, DescriptorPathSegment::Field(_)))
                    .count();
                let exact = !force_whole && field_prefix_len == location.path.len();
                location.path.truncate(field_prefix_len);
                if exact {
                    Ok(Some(RawWriteFrameTarget::Storage(location)))
                } else {
                    Ok(Some(RawWriteFrameTarget::WholeStorage(location)))
                }
            }
            DescriptorDefinition::Literal | DescriptorDefinition::Arrival { .. } => {
                Ok(Some(RawWriteFrameTarget::Opaque))
            }
        }
    }

    pub(super) fn resolve_call_arg_targets(
        &self,
        machine: &DescriptorMachine,
        before: &State,
        states: &States,
        call: &DescriptorInvocation,
        callee_structural_count: usize,
        callee_scalar_ids: &[ValueId],
        tracks_native_addresses: bool,
    ) -> Result<RawWriteFrameArgTargets, &'static str> {
        let total = callee_structural_count
            + if tracks_native_addresses {
                callee_scalar_ids.len()
            } else {
                0
            };
        let mut offsets = Vec::with_capacity(total + 1);
        let mut flat_targets = Vec::with_capacity(total);
        offsets.push(0);
        for parameter in 0..callee_structural_count {
            if let Some(actual) = self.actual_slot(call, parameter, &[]) {
                if let Some(targets) = self.native_write_targets(machine, before, &actual) {
                    for target in targets {
                        match target {
                            StorageWriteTarget::NativeAddress(formal) => {
                                flat_targets.push(RawWriteFrameTarget::NativeAddress(formal));
                            }
                            StorageWriteTarget::Storage(location) => {
                                if let Some(classified) =
                                    self.classify_arg_location(machine, location, true)?
                                {
                                    flat_targets.push(classified);
                                }
                            }
                            StorageWriteTarget::Unlocated => {
                                flat_targets.push(RawWriteFrameTarget::Opaque);
                            }
                        }
                    }
                } else if let Some(storage) = self.canonical_storage(machine, before, &actual, None)
                {
                    if let Some(classified) = self.classify_arg_location(machine, storage, false)? {
                        flat_targets.push(classified);
                    }
                } else {
                    flat_targets.push(RawWriteFrameTarget::Opaque);
                }
            } else {
                flat_targets.push(RawWriteFrameTarget::Opaque);
            }
            let end = u32::try_from(flat_targets.len())
                .map_err(|_| "write-frame argument target count exceeds u32 range")?;
            offsets.push(end);
        }
        if tracks_native_addresses {
            for &scalar_id in callee_scalar_ids {
                if let Some(actual) = call
                    .native_address_arguments
                    .iter()
                    .find(|row| row.parameter == scalar_id)
                {
                    if actual.opaque || (actual.sources.is_empty() && actual.parameters.is_empty())
                    {
                        flat_targets.push(RawWriteFrameTarget::Opaque);
                    } else {
                        for &formal in &actual.parameters {
                            flat_targets.push(RawWriteFrameTarget::NativeAddress(formal));
                        }
                        for observed in &actual.sources {
                            let Some(captured) = states.get(&observed.at) else {
                                flat_targets.push(RawWriteFrameTarget::Opaque);
                                continue;
                            };
                            let source = &observed.location;
                            if let Some(targets) =
                                self.native_write_targets(machine, captured, source)
                            {
                                for target in targets {
                                    match target {
                                        StorageWriteTarget::NativeAddress(formal) => {
                                            flat_targets
                                                .push(RawWriteFrameTarget::NativeAddress(formal));
                                        }
                                        StorageWriteTarget::Storage(location) => {
                                            if let Some(classified) =
                                                self.classify_arg_location(machine, location, true)?
                                            {
                                                flat_targets.push(classified);
                                            }
                                        }
                                        StorageWriteTarget::Unlocated => {
                                            flat_targets.push(RawWriteFrameTarget::Opaque);
                                        }
                                    }
                                }
                            } else if let Some(storage) =
                                self.canonical_storage(machine, captured, source, None)
                            {
                                if let Some(classified) =
                                    self.classify_arg_location(machine, storage, true)?
                                {
                                    flat_targets.push(classified);
                                }
                            } else {
                                flat_targets.push(RawWriteFrameTarget::Opaque);
                            }
                        }
                    }
                } else {
                    flat_targets.push(RawWriteFrameTarget::Opaque);
                }
                let end = u32::try_from(flat_targets.len())
                    .map_err(|_| "write-frame argument target count exceeds u32 range")?;
                offsets.push(end);
            }
        }
        Ok(RawWriteFrameArgTargets {
            offsets,
            targets: flat_targets,
        })
    }

    pub(crate) fn infer_direct_write_frame_dependency(
        &mut self,
        identity: MachineId,
        static_callbacks: &[StaticCallbackWriteSite<'_>],
        forwarded_calls: &[ForwardedWriteSite<'_>],
        tracks_native_addresses: bool,
    ) -> Result<RawDirectWriteFrameDependency, &'static str> {
        if self.prepare_states(identity).is_none() {
            return Ok(RawDirectWriteFrameDependency::opaque());
        }
        if self.machine(identity).is_none() {
            return Err("write-frame dependency owner disappeared");
        }
        let positions: Vec<_> = self
            .snapshots
            .get(&identity)
            .and_then(|cached| cached.ready())
            .map(|prepared| &prepared.before)
            .ok_or("write-frame dependency has no prepared storage flow")?
            .keys()
            .copied()
            .collect();
        let static_lookup = StaticCallbackSiteLookup::new(static_callbacks);
        let forwarded_lookup = ForwardedWriteSiteLookup::new(forwarded_calls);
        let has_any_symbolic_sites = !static_callbacks.is_empty() || !forwarded_calls.is_empty();
        let mut fixed_writes = Vec::new();
        let mut projections = Vec::new();
        let mut forwarded = Vec::new();
        let mut call_matches: Vec<SymbolicCallMatch> = Vec::new();
        let mut sibling_callees: Vec<MachineId> = Vec::new();
        for position in positions {
            let machine = self
                .machine(identity)
                .ok_or("write-frame dependency owner disappeared")?;
            call_matches.clear();
            let mut has_symbolic = false;
            if has_any_symbolic_sites {
                for call in machine.calls_at(position) {
                    let matched = if let Some(callback_index) = static_lookup.lookup(call.owner) {
                        has_symbolic = true;
                        SymbolicCallMatch::StaticCallback(callback_index)
                    } else if let Some(forwarded_index) = forwarded_lookup.lookup(call.owner)
                        && matches!(
                            &call.target,
                            DescriptorInvocationTarget::Machine(callee)
                                | DescriptorInvocationTarget::Public {
                                    effects_machine: Some(callee),
                                    ..
                                } if forwarded_calls[forwarded_index].call.callee == *callee
                        )
                    {
                        has_symbolic = true;
                        SymbolicCallMatch::ForwardedCall(forwarded_index)
                    } else {
                        SymbolicCallMatch::Sibling
                    };
                    call_matches.push(matched);
                }
            }
            if !has_symbolic {
                let Some(writes) = self.write_targets(identity, position)? else {
                    return Ok(RawDirectWriteFrameDependency::opaque());
                };
                let machine = self
                    .machine(identity)
                    .ok_or("write-frame dependency owner disappeared")?;
                for write in writes {
                    let Some(classified) = self.classify_fixed_write(machine, write)? else {
                        return Ok(RawDirectWriteFrameDependency::opaque());
                    };
                    if let Some(target) = classified {
                        fixed_writes.push(target);
                    }
                }
                continue;
            }
            let is_direct_call = machine.direct_call(position).is_some();
            // Prepare frames for any non-symbolic sibling calls (e.g. cleanup) at this position.
            sibling_callees.clear();
            for (call, &matched) in machine.calls_at(position).iter().zip(&call_matches) {
                if !matches!(matched, SymbolicCallMatch::Sibling) {
                    continue;
                }
                if self
                    .invocation_state(identity, position, call.owner)
                    .is_none()
                {
                    continue;
                }
                use crate::descriptor_lifetimes::ActivationAccess;
                let callee = match machine.activation_access(position, call.owner) {
                    Some(ActivationAccess::Prepare(_) | ActivationAccess::Resume) => continue,
                    Some(ActivationAccess::Step(worker)) => worker,
                    None => {
                        let Some(step) = (match &call.target {
                            DescriptorInvocationTarget::Machine(callee) => Some(Some(*callee)),
                            DescriptorInvocationTarget::Public {
                                effects_machine: Some(callee),
                                ..
                            } if is_direct_call => Some(Some(*callee)),
                            DescriptorInvocationTarget::Provider {
                                write_effect: ProviderWriteEffect::CheckedProvider(callee),
                                ..
                            } if is_direct_call => Some(Some(*callee)),
                            DescriptorInvocationTarget::Provider {
                                write_effect:
                                    ProviderWriteEffect::None | ProviderWriteEffect::AccessViewWrite,
                                ..
                            } => Some(None),
                            _ => None,
                        }) else {
                            return Ok(RawDirectWriteFrameDependency::opaque());
                        };
                        let Some(callee) = step else {
                            continue;
                        };
                        callee
                    }
                };
                sibling_callees.push(callee);
            }
            for &callee in &sibling_callees {
                self.prepare_write_frame(callee)?;
            }
            let machine = self
                .machine(identity)
                .ok_or("write-frame dependency owner disappeared")?;
            let states = self
                .snapshots
                .get(&identity)
                .and_then(|cached| cached.ready())
                .map(|prepared| &prepared.before)
                .ok_or("write-frame dependency has no prepared flow")?;
            let Some(_) = states.get(&position) else {
                continue;
            };
            for (call, &matched) in machine.calls_at(position).iter().zip(&call_matches) {
                let Some(before) = self.invocation_state(identity, position, call.owner) else {
                    continue;
                };
                match matched {
                    SymbolicCallMatch::StaticCallback(callback_index) => {
                        let cb = &static_callbacks[callback_index];
                        projections.push(RawWriteFrameMapping::Invoked { binder: cb.binder });
                        let arg_targets = self.resolve_call_arg_targets(
                            machine,
                            before,
                            states,
                            call,
                            cb.callee_structural_count,
                            cb.callee_scalar_ids,
                            tracks_native_addresses,
                        )?;
                        let mut target_iter = arg_targets.targets.into_iter();
                        for (callee_formal, span) in arg_targets.offsets.windows(2).enumerate() {
                            let callee_formal = u32::try_from(callee_formal).map_err(
                                |_| "write-frame dependency formal exceeds ordinal range",
                            )?;
                            let count = (span[1] - span[0]) as usize;
                            for target in target_iter.by_ref().take(count) {
                                projections.push(RawWriteFrameMapping::Formal {
                                    binder: cb.binder,
                                    callee_formal,
                                    target,
                                });
                            }
                        }
                        continue;
                    }
                    SymbolicCallMatch::ForwardedCall(forwarded_index) => {
                        let fwd = &forwarded_calls[forwarded_index];
                        let arg_targets = self.resolve_call_arg_targets(
                            machine,
                            before,
                            states,
                            call,
                            fwd.callee_structural_count,
                            fwd.callee_scalar_ids,
                            tracks_native_addresses,
                        )?;
                        forwarded.push(RawForwardedWriteFrameSite {
                            site: fwd.call.site,
                            callee: fwd.call.callee,
                            bindings: fwd.call.bindings.clone(),
                            arg_targets,
                        });
                        continue;
                    }
                    SymbolicCallMatch::Sibling => {}
                }
                // Sibling non-symbolic call (such as cleanup) at this position.
                use crate::descriptor_lifetimes::ActivationAccess;
                if let Some(activation) = machine.activation_access(position, call.owner) {
                    match activation {
                        ActivationAccess::Resume => continue,
                        ActivationAccess::Prepare(_) => {
                            let Some(stack) = call.arguments.last().and_then(Option::as_ref) else {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            };
                            if let Some(targets) = self.native_write_targets(machine, before, stack)
                            {
                                for target in targets {
                                    let Some(classified) =
                                        self.classify_fixed_write(machine, target)?
                                    else {
                                        return Ok(RawDirectWriteFrameDependency::opaque());
                                    };
                                    if let Some(target) = classified {
                                        fixed_writes.push(target);
                                    }
                                }
                            } else if let Some(storage) =
                                self.canonical_storage(machine, before, stack, None)
                            {
                                let Some(classified) = self.classify_fixed_write(
                                    machine,
                                    StorageWriteTarget::Storage(storage),
                                )?
                                else {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                };
                                if let Some(target) = classified {
                                    fixed_writes.push(target);
                                }
                            } else {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            }
                            continue;
                        }
                        ActivationAccess::Step(worker) => {
                            let Some(worker_body) = self.machine(worker) else {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            };
                            let Some(frame) = self
                                .summaries
                                .get(&worker)
                                .and_then(Option::as_ref)
                                .and_then(|summary| summary.storage_frame.writes.as_ref())
                                .and_then(|writes| writes.as_ref().as_ref())
                            else {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            };
                            if !self.worker_frame_only_parameter_storage(worker_body, frame) {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            }
                            if !frame.is_empty() {
                                let Some(owner) = call.arguments.first().and_then(Option::as_ref)
                                else {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                };
                                let mut owner_slot = owner.clone();
                                owner_slot.path.push(DescriptorPathSegment::UnknownContents);
                                let mut resolved = Vec::new();
                                if !self.append_owner_debt_write_targets(
                                    machine,
                                    before,
                                    &owner_slot,
                                    &mut resolved,
                                ) {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                }
                                for target in resolved {
                                    let Some(classified) =
                                        self.classify_fixed_write(machine, target)?
                                    else {
                                        return Ok(RawDirectWriteFrameDependency::opaque());
                                    };
                                    if let Some(target) = classified {
                                        fixed_writes.push(target);
                                    }
                                }
                            }
                            if let Some(execution) = call.arguments.get(1) {
                                let Some(execution) = execution.as_ref() else {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                };
                                let mut resolved = Vec::new();
                                let Some(handled) = self.append_element_view_write_targets(
                                    machine,
                                    before,
                                    execution,
                                    &mut resolved,
                                ) else {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                };
                                if handled {
                                    for target in resolved {
                                        let Some(classified) =
                                            self.classify_fixed_write(machine, target)?
                                        else {
                                            return Ok(RawDirectWriteFrameDependency::opaque());
                                        };
                                        if let Some(target) = classified {
                                            fixed_writes.push(target);
                                        }
                                    }
                                } else if let Some(targets) =
                                    self.native_write_targets(machine, before, execution)
                                {
                                    for target in targets {
                                        let Some(classified) =
                                            self.classify_fixed_write(machine, target)?
                                        else {
                                            return Ok(RawDirectWriteFrameDependency::opaque());
                                        };
                                        if let Some(target) = classified {
                                            fixed_writes.push(target);
                                        }
                                    }
                                } else if let Some(storage) =
                                    self.canonical_storage(machine, before, execution, None)
                                {
                                    let Some(classified) = self.classify_fixed_write(
                                        machine,
                                        StorageWriteTarget::Storage(storage),
                                    )?
                                    else {
                                        return Ok(RawDirectWriteFrameDependency::opaque());
                                    };
                                    if let Some(target) = classified {
                                        fixed_writes.push(target);
                                    }
                                } else {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                }
                            }
                            continue;
                        }
                    }
                }
                let Some(step) = (match &call.target {
                    DescriptorInvocationTarget::Machine(callee) => Some(Some(*callee)),
                    DescriptorInvocationTarget::Public {
                        effects_machine: Some(callee),
                        ..
                    } if is_direct_call => Some(Some(*callee)),
                    DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::CheckedProvider(callee),
                        ..
                    } if is_direct_call => Some(Some(*callee)),
                    DescriptorInvocationTarget::Provider { write_effect, .. } => {
                        if self.provider_call_has_no_descriptor_writes(
                            machine,
                            before,
                            call,
                            *write_effect,
                        ) {
                            Some(None)
                        } else {
                            None
                        }
                    }
                    _ => None,
                }) else {
                    return Ok(RawDirectWriteFrameDependency::opaque());
                };
                let Some(callee_id) = step else {
                    continue;
                };
                let Some(frame) = self
                    .summaries
                    .get(&callee_id)
                    .and_then(Option::as_ref)
                    .and_then(|summary| summary.storage_frame.writes.as_ref())
                    .and_then(|writes| writes.as_ref().as_ref())
                else {
                    return Ok(RawDirectWriteFrameDependency::opaque());
                };
                let callee = self
                    .machine(callee_id)
                    .ok_or("write-frame dependency sibling call has no callee")?;
                for written in frame {
                    let StorageWriteTarget::Storage(written) = written else {
                        let StorageWriteTarget::NativeAddress(formal) = written else {
                            return Ok(RawDirectWriteFrameDependency::opaque());
                        };
                        let Some(actual) = call
                            .native_address_arguments
                            .iter()
                            .find(|row| row.parameter == *formal)
                        else {
                            return Ok(RawDirectWriteFrameDependency::opaque());
                        };
                        if actual.opaque
                            || (actual.sources.is_empty() && actual.parameters.is_empty())
                        {
                            return Ok(RawDirectWriteFrameDependency::opaque());
                        }
                        for &formal in &actual.parameters {
                            fixed_writes.push(StorageWriteTarget::NativeAddress(formal));
                        }
                        for observed in &actual.sources {
                            let Some(captured) = states.get(&observed.at) else {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            };
                            let source = &observed.location;
                            if let Some(targets) =
                                self.native_write_targets(machine, captured, source)
                            {
                                for target in targets {
                                    let Some(classified) =
                                        self.classify_fixed_write(machine, target)?
                                    else {
                                        return Ok(RawDirectWriteFrameDependency::opaque());
                                    };
                                    if let Some(target) = classified {
                                        fixed_writes.push(target);
                                    }
                                }
                            } else if let Some(storage) =
                                self.canonical_storage(machine, captured, source, None)
                            {
                                let Some(classified) = self.classify_fixed_write(
                                    machine,
                                    StorageWriteTarget::Storage(storage),
                                )?
                                else {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                };
                                if let Some(target) = classified {
                                    fixed_writes.push(target);
                                }
                            } else {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            }
                        }
                        continue;
                    };
                    let Some((parameter, _, formal_type)) = self.parameter(callee, written.root)
                    else {
                        return Err("published write does not name a callee formal");
                    };
                    let Some(actual) = (match self.actual_slot_for_formal(
                        machine,
                        call,
                        parameter,
                        formal_type,
                        &written.path,
                    ) {
                        Some(actual) => Some(actual),
                        None => self.coarsened_fixed_array_actual_slot(
                            machine, callee, call, parameter, written,
                        )?,
                    }) else {
                        return Ok(RawDirectWriteFrameDependency::opaque());
                    };
                    if actual.path.last() == Some(&DescriptorPathSegment::UnknownContents) {
                        let mut resolved = Vec::new();
                        if !self.append_owner_debt_write_targets(
                            machine,
                            before,
                            &actual,
                            &mut resolved,
                        ) {
                            return Ok(RawDirectWriteFrameDependency::opaque());
                        }
                        for target in resolved {
                            let Some(classified) = self.classify_fixed_write(machine, target)?
                            else {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            };
                            if let Some(target) = classified {
                                fixed_writes.push(target);
                            }
                        }
                    } else {
                        let mut resolved = Vec::new();
                        let Some(handled) = self.append_element_view_write_targets(
                            machine,
                            before,
                            &actual,
                            &mut resolved,
                        ) else {
                            return Ok(RawDirectWriteFrameDependency::opaque());
                        };
                        if handled {
                            for target in resolved {
                                let Some(classified) =
                                    self.classify_fixed_write(machine, target)?
                                else {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                };
                                if let Some(target) = classified {
                                    fixed_writes.push(target);
                                }
                            }
                        } else if let Some(targets) =
                            self.native_write_targets(machine, before, &actual)
                        {
                            for target in targets {
                                let Some(classified) =
                                    self.classify_fixed_write(machine, target)?
                                else {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                };
                                if let Some(target) = classified {
                                    fixed_writes.push(target);
                                }
                            }
                        } else if let Some(storage) =
                            self.canonical_storage(machine, before, &actual, None)
                        {
                            let Some(classified) = self.classify_fixed_write(
                                machine,
                                StorageWriteTarget::Storage(storage),
                            )?
                            else {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            };
                            if let Some(target) = classified {
                                fixed_writes.push(target);
                            }
                        } else {
                            return Ok(RawDirectWriteFrameDependency::opaque());
                        }
                    }
                }
            }
        }
        compact_sorted_write_targets(&mut fixed_writes);
        Ok(RawDirectWriteFrameDependency {
            fixed: Some((fixed_writes, projections)),
            forwarded,
        })
    }
}

const WRITE_SITE_LINEAR_LIMIT: usize = 4;

#[derive(Clone, Copy)]
enum SymbolicCallMatch {
    StaticCallback(usize),
    ForwardedCall(usize),
    Sibling,
}

enum StaticCallbackSiteLookup<'a> {
    Linear(&'a [StaticCallbackWriteSite<'a>]),
    Sorted(Vec<(semantic_vocabulary::InvocationSite, usize)>),
}

impl<'a> StaticCallbackSiteLookup<'a> {
    fn new(rows: &'a [StaticCallbackWriteSite<'a>]) -> Self {
        if rows.len() <= WRITE_SITE_LINEAR_LIMIT {
            return Self::Linear(rows);
        }
        let mut sorted: Vec<(semantic_vocabulary::InvocationSite, usize)> = rows
            .iter()
            .enumerate()
            .map(|(row_index, row)| (row.site, row_index))
            .collect();
        sorted.sort_unstable();
        sorted.dedup_by_key(|(site, _)| *site);
        Self::Sorted(sorted)
    }

    fn lookup(&self, owner: terminal_psi::InvocationOwner) -> Option<usize> {
        use semantic_vocabulary::InvocationSite;
        use terminal_psi::InvocationOwner;
        let primary: InvocationSite = owner.into();
        match self {
            Self::Linear(rows) => rows.iter().position(|row| {
                row.site == primary
                    || matches!(
                        (owner, row.site),
                        (
                            InvocationOwner::InvokeNoNormal(edge),
                            InvocationSite::ExternalCompletion(other)
                        ) if edge == other
                    )
            }),
            Self::Sorted(sorted) => {
                let primary_hit = sorted
                    .binary_search_by_key(&primary, |(site, _)| *site)
                    .ok()
                    .map(|sorted_index| sorted[sorted_index].1);
                let secondary_hit = match owner {
                    InvocationOwner::InvokeNoNormal(edge) => sorted
                        .binary_search_by_key(
                            &InvocationSite::ExternalCompletion(edge),
                            |(site, _)| *site,
                        )
                        .ok()
                        .map(|sorted_index| sorted[sorted_index].1),
                    _ => None,
                };
                match (primary_hit, secondary_hit) {
                    (Some(first), Some(second)) => Some(first.min(second)),
                    (Some(hit), None) | (None, Some(hit)) => Some(hit),
                    (None, None) => None,
                }
            }
        }
    }
}

enum ForwardedWriteSiteLookup<'a> {
    Linear(&'a [ForwardedWriteSite<'a>]),
    Sorted(Vec<(terminal_psi::CallSite, usize)>),
}

impl<'a> ForwardedWriteSiteLookup<'a> {
    fn new(rows: &'a [ForwardedWriteSite<'a>]) -> Self {
        if rows.len() <= WRITE_SITE_LINEAR_LIMIT {
            return Self::Linear(rows);
        }
        let mut sorted: Vec<(terminal_psi::CallSite, usize)> = rows
            .iter()
            .enumerate()
            .map(|(row_index, row)| (row.call.site, row_index))
            .collect();
        sorted.sort_unstable();
        sorted.dedup_by_key(|(site, _)| *site);
        Self::Sorted(sorted)
    }

    fn lookup(&self, owner: terminal_psi::InvocationOwner) -> Option<usize> {
        use terminal_psi::{CallSite, InvocationOwner};
        let target_site = match owner {
            InvocationOwner::Operation(op) => CallSite::Operation(op),
            InvocationOwner::InvokeNoNormal(edge) | InvocationOwner::Cleanup { edge, .. } => {
                CallSite::Edge(edge)
            }
        };
        match self {
            Self::Linear(rows) => rows.iter().position(|row| row.call.site == target_site),
            Self::Sorted(sorted) => sorted
                .binary_search_by_key(&target_site, |(site, _)| *site)
                .ok()
                .map(|sorted_index| sorted[sorted_index].1),
        }
    }
}

// In lexicographic `StorageWriteTarget` order, a prefix storage path always sorts
// immediately before its descendants, so one linear pass drops every subsumed write.
fn compact_sorted_write_targets(writes: &mut Vec<StorageWriteTarget>) {
    if writes.len() <= 1 {
        return;
    }
    if !writes.is_sorted() {
        writes.sort_unstable();
    }
    let mut write_cursor = 1usize;
    for read_cursor in 1..writes.len() {
        if !writes[write_cursor - 1].contains(&writes[read_cursor]) {
            if write_cursor != read_cursor {
                writes.swap(write_cursor, read_cursor);
            }
            write_cursor += 1;
        }
    }
    writes.truncate(write_cursor);
}

#[cfg(test)]
mod slice12_write_frame_tests {
    use super::*;

    #[test]
    fn extent_access_view_origin_distinguishes_external_and_resident_from_plain_ram() {
        let boundary = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
        let place = PlaceId::new(1).unwrap();

        // Positive 1: external extent access view formed by an AccessView provider.
        let external = DescriptorSourceOrigin::Provider(DescriptorProviderOrigin {
            boundary,
            output: DescriptorProviderOutput::Result(Vec::new()),
            invocations: Vec::new(),
            projection: Projection::new(&[]),
            lifetime_dependencies: Vec::new(),
            is_access_view: true,
        });
        assert!(is_extent_access_view_origin(&external));

        // Positive 2: resident extent view projection.
        let resident_projection = Projection::new(&[]).into_resident_extent_view();
        let resident = DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
            source: place,
            projection: resident_projection,
        });
        assert!(is_extent_access_view_origin(&resident));

        // Negative twin 1: ordinary provider origin with is_access_view == false.
        let ordinary_provider = DescriptorSourceOrigin::Provider(DescriptorProviderOrigin {
            boundary,
            output: DescriptorProviderOutput::Result(Vec::new()),
            invocations: Vec::new(),
            projection: Projection::new(&[]),
            lifetime_dependencies: Vec::new(),
            is_access_view: false,
        });
        assert!(!is_extent_access_view_origin(&ordinary_provider));

        // Negative twin 2: plain RAM view (resident_extent_view == false).
        let ram = DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
            source: place,
            projection: Projection::new(&[]),
        });
        assert!(!is_extent_access_view_origin(&ram));
    }

    #[test]
    fn sorted_static_callback_site_lookup_matches_linear_position_and_dual_keys() {
        use semantic_vocabulary::{EdgeId, InvocationSite, OperationId};
        use terminal_psi::InvocationOwner;

        let op = |raw: u64| InvocationSite::Operation(OperationId::new(raw).unwrap());
        let no_normal = |raw: u64| InvocationSite::InvokeNoNormal(EdgeId::new(raw).unwrap());
        let external = |raw: u64| InvocationSite::ExternalCompletion(EdgeId::new(raw).unwrap());
        let make_row = |site: InvocationSite| StaticCallbackWriteSite {
            site,
            binder: 0,
            callee_structural_count: 0,
            callee_scalar_ids: &[],
        };

        // Six rows exceed WRITE_SITE_LINEAR_LIMIT so the sorted index activates.
        let rows = [
            make_row(op(30)),
            make_row(external(7)),
            make_row(op(10)),
            make_row(no_normal(7)),
            make_row(op(30)),
            make_row(external(9)),
        ];
        let lookup = StaticCallbackSiteLookup::new(&rows);
        assert!(matches!(lookup, StaticCallbackSiteLookup::Sorted(_)));

        // Duplicate Operation(30) must return earliest row index 0.
        assert_eq!(
            lookup.lookup(InvocationOwner::Operation(OperationId::new(30).unwrap())),
            Some(0)
        );
        // InvokeNoNormal(7) matches both ExternalCompletion(7) at 1 and InvokeNoNormal(7) at 3 -> min = 1.
        assert_eq!(
            lookup.lookup(InvocationOwner::InvokeNoNormal(EdgeId::new(7).unwrap())),
            Some(1)
        );
        // InvokeNoNormal(9) matches ExternalCompletion(9) at 5.
        assert_eq!(
            lookup.lookup(InvocationOwner::InvokeNoNormal(EdgeId::new(9).unwrap())),
            Some(5)
        );
        assert_eq!(
            lookup.lookup(InvocationOwner::Operation(OperationId::new(99).unwrap())),
            None
        );
    }
}
