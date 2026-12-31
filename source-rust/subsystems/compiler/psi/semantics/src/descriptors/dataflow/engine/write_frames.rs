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
                let is_exclusive_borrow_parameter = matches!(
                    machine.place_definition(location.root),
                    Some(DescriptorDefinition::Parameter {
                        access: StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow,
                        ..
                    })
                );
                if !is_exclusive_borrow_parameter {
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

    pub(crate) fn callee_write_frame_meta(
        &self,
        callee: MachineId,
    ) -> Option<std::borrow::Cow<'_, super::super::module_summaries::CalleeWriteFrameMeta>> {
        if let Some(meta) = self
            .summaries_for(callee)
            .and_then(|shared| shared.callee_write_frame_meta(callee))
        {
            return Some(std::borrow::Cow::Borrowed(meta));
        }
        self.machine(callee).map(|body| {
            std::borrow::Cow::Owned(
                super::super::module_summaries::CalleeWriteFrameMeta::from_machine(body),
            )
        })
    }

    /// Coarsen a runtime-indexed inline fixed-array element actual (`arr[i]`)
    /// passed as a mutable call argument to its owning fixed-array slot (`arr`),
    /// matching direct indexed-write coarsening. Fails closed (`Ok(None)`) if
    /// any discarded suffix step crosses a reference or view indirection.
    fn coarsened_fixed_array_actual_slot(
        &self,
        machine: &DescriptorMachine,
        formal_type: StructuralTypeId,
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
            || !DescriptorContentsQuery::from_location(written)
                .inline_layout_indexed(&self.type_index, formal_type)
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
        callee: &super::super::module_summaries::CalleeWriteFrameMeta,
        located: &mut Vec<StorageWriteTarget>,
    ) -> bool {
        if !callee.typed_memory
            || !callee.no_native_write_reach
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
        for param in callee.parameters.iter() {
            let position = param.position;
            let access = param.access;
            let structural_type = param.structural_type;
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
                    if crate::descriptor_results::owned_without_write_access_indexed(
                        &self.type_index,
                        structural_type,
                    ) {
                        continue;
                    }
                    if !append_view_targets(position, structural_type, located) {
                        return false;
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
        worker: &super::super::module_summaries::CalleeWriteFrameMeta,
        frame: &[StorageWriteTarget],
    ) -> bool {
        frame.iter().all(|target| match target {
            StorageWriteTarget::Storage(written) => worker.parameter(written.root).is_some(),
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
        if let Some(validated) = self.validate_graph_cached(machine)
            && self.can_build_initial(machine)
            && self.position_is_guaranteed_reachable(machine, &validated, position)
        {
            if machine.unresolved_contents_writes.contains(&position)
                || matches!(machine.calls.get(&position), Some(None))
            {
                return Ok(None);
            }
            let is_direct_call = machine.direct_call(position).is_some();
            for call in machine.calls_at(position) {
                let is_non_cleanup = matches!(
                    call.owner,
                    DescriptorInvocationOwner::Operation(_)
                        | DescriptorInvocationOwner::InvokeNoNormal(_)
                );
                if !is_non_cleanup || machine.activation_access(position, call.owner).is_some() {
                    continue;
                }
                let callee = match &call.target {
                    DescriptorInvocationTarget::Machine(callee) => *callee,
                    DescriptorInvocationTarget::Public {
                        effects_machine: Some(callee),
                        ..
                    } if is_direct_call => *callee,
                    DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::CheckedProvider(callee),
                        ..
                    } if is_direct_call => *callee,
                    DescriptorInvocationTarget::Provider {
                        write_effect:
                            ProviderWriteEffect::None | ProviderWriteEffect::AccessViewWrite,
                        ..
                    } => continue,
                    DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::Opaque,
                        ..
                    }
                    | DescriptorInvocationTarget::Public { .. }
                    | DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::CheckedProvider(_),
                        ..
                    }
                    | DescriptorInvocationTarget::PrepareWorker { .. } => {
                        return Ok(None);
                    }
                };
                if self.cached_write_frame(callee).is_none() && self.has_machine(callee) {
                    self.prepare_write_frame(callee)?;
                }
                let is_opaque = self
                    .cached_write_frame(callee)
                    .is_some_and(|frame| frame.is_none());
                if is_opaque
                    && let Some(callee_meta) = self.callee_write_frame_meta(callee)
                    && self.callee_parameter_write_ceiling_blocked(&callee_meta, call)
                {
                    return Ok(None);
                }
            }
        }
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
        let Some(before) = states.get_reachable(&position) else {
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
                        let Some(frame) = self
                            .cached_write_frame(worker)
                            .and_then(|writes| writes.as_ref().as_ref())
                        else {
                            return Ok(None);
                        };
                        if !frame.is_empty() {
                            let Some(worker_meta) = self.callee_write_frame_meta(worker) else {
                                return Ok(None);
                            };
                            if !self.worker_frame_only_parameter_storage(&worker_meta, frame) {
                                return Ok(None);
                            }
                        } else if !self.has_machine(worker) {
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
            let Some(frame) = self
                .cached_write_frame(callee)
                .and_then(|writes| writes.as_ref().as_ref())
            else {
                let callee_meta = self
                    .callee_write_frame_meta(callee)
                    .ok_or("write frame call has no callee")?;
                if self.append_callee_parameter_write_ceiling(
                    machine,
                    before,
                    call,
                    &callee_meta,
                    &mut located,
                ) {
                    continue;
                }
                return Ok(None);
            };
            if frame.is_empty() {
                if !self.has_machine(callee) {
                    return Err("write frame call has no callee");
                }
                continue;
            }
            let callee_meta = self
                .callee_write_frame_meta(callee)
                .ok_or("write frame call has no callee")?;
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
                let Some((parameter, _, formal_type)) = callee_meta.parameter(written.root) else {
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
                        machine,
                        formal_type,
                        call,
                        parameter,
                        written,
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

    #[inline]
    pub(crate) fn is_excluded_shared(&self, identity: MachineId) -> bool {
        self.replaced_rows.is_some_and(|replaced| {
            !replaced
                .slots
                .slot(identity)
                .is_some_and(|slot| replaced.affected.get(slot).copied() == Some(false))
        })
    }

    pub(crate) fn prepare_write_frame(&mut self, identity: MachineId) -> Result<(), &'static str> {
        if !self.has_machine(identity) {
            return Err("write frame has no owning machine");
        }
        self.prepare_precise_write_frame(identity)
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
        if !self.has_machine(identity) {
            return Ok(usize::MAX);
        }
        let excluded = self.is_excluded_shared(identity);
        if let Some((_, acyclic)) = self.local_write_frames.get(&identity) {
            return Ok(if *acyclic { usize::MAX } else { 0 });
        }
        if self.call_inputs.is_none()
            && let Some(cached) = self
                .summaries_for(identity)
                .and_then(|shared| shared.precise_write_frame(identity))
        {
            self.local_write_frames.insert(identity, (cached, true));
            return Ok(usize::MAX);
        }
        let Some(machine) = self.machine(identity) else {
            return Ok(usize::MAX);
        };
        if self.machine_has_only_whole_local_writes(machine) {
            let writes = if self.validate_graph_cached(machine).is_some()
                && self.can_build_initial(machine)
            {
                Arc::new(Some(Vec::new()))
            } else {
                Arc::new(None)
            };
            self.local_write_frames
                .insert(identity, (Arc::clone(&writes), true));
            if self.call_inputs.is_none()
                && let Some(shared) = self.summaries_for(identity)
            {
                shared.publish_precise_write_frame(
                    identity,
                    writes,
                    super::super::module_summaries::CalleeWriteFrameMeta::from_machine(machine),
                );
            }
            return Ok(usize::MAX);
        }
        if self.cached_write_frame(identity).is_some() {
            // A local-only frame not present in `shared` may have observed a
            // cycle sentinel earlier in this analysis or come from a non-precise
            // preparation, so treat it conservatively as cycle-dependent.
            return Ok(
                if excluded
                    || self
                        .summaries_for(identity)
                        .is_some_and(|shared| shared.precise_write_frame(identity).is_none())
                {
                    0
                } else {
                    usize::MAX
                },
            );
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
                    && self.has_machine(callee)
                {
                    callees.push(callee);
                }
            }
        }
        if callees.len() > 1 && callees.windows(2).any(|pair| pair[0] >= pair[1]) {
            callees.sort_unstable();
            callees.dedup();
        }
        // A recursive dependency sees an unknown frame. It cannot turn
        // incomplete inference into an empty set of writes.
        self.local_write_frames
            .insert(identity, (StorageFrame::unknown_writes(), false));
        let my_depth = active.len();
        active.push(identity);
        let mut min_cycle_depth = usize::MAX;
        for callee in callees {
            min_cycle_depth =
                min_cycle_depth.min(self.prepare_precise_write_frame_inner(callee, active)?);
        }
        active.pop();
        let all_calls_write_free = min_cycle_depth >= my_depth
            && self.machine_has_only_inline_local_writes(machine)
            && machine.calls.iter().all(|(&position, calls_opt)| {
                let Some(calls) = calls_opt else {
                    return false;
                };
                calls.iter().all(|call| {
                    use crate::descriptor_lifetimes::ActivationAccess;
                    if !matches!(
                        machine.activation_access(position, call.owner),
                        None | Some(ActivationAccess::Resume)
                    ) {
                        return false;
                    }
                    match &call.target {
                        DescriptorInvocationTarget::Machine(callee) => {
                            self.cached_write_frame(*callee).is_some_and(|frame| {
                                frame.as_deref() == Some(&[][..])
                                    || (frame.is_none()
                                        && self.callee_write_free_by_ceiling(*callee, call))
                            })
                        }
                        DescriptorInvocationTarget::Public {
                            effects_machine: Some(callee),
                            ..
                        }
                        | DescriptorInvocationTarget::Provider {
                            write_effect: ProviderWriteEffect::CheckedProvider(callee),
                            ..
                        } => {
                            machine.direct_call(position).is_some()
                                && self.cached_write_frame(*callee).is_some_and(|frame| {
                                    frame.as_deref() == Some(&[][..])
                                        || (frame.is_none()
                                            && self.callee_write_free_by_ceiling(*callee, call))
                                })
                        }
                        DescriptorInvocationTarget::Provider {
                            write_effect: ProviderWriteEffect::None,
                            ..
                        } => true,
                        _ => false,
                    }
                })
            });
        let writes = if all_calls_write_free
            && self.validate_graph_cached(machine).is_some()
            && self.can_build_initial(machine)
        {
            Arc::new(Some(Vec::new()))
        } else if let Some(direct) =
            self.try_direct_storage_write_frame(machine, min_cycle_depth, my_depth)
        {
            Arc::new(Some(direct))
        } else if self.try_guaranteed_opaque_write_frame(machine) {
            StorageFrame::unknown_writes()
        } else {
            Arc::new(self.infer_write_frame(identity)?)
        };
        self.local_write_frames
            .insert(identity, (Arc::clone(&writes), min_cycle_depth >= my_depth));
        if min_cycle_depth >= my_depth
            && !self.summaries.contains_key(&identity)
            && self
                .snapshots
                .get(&identity)
                .is_some_and(|cached| cached.ready().is_some())
        {
            let _ = self.summary(identity, 0);
        }
        if let Some(Some(summary)) = self.summaries.get_mut(&identity) {
            Arc::make_mut(summary).storage_frame.writes = Some(Arc::clone(&writes));
        }
        // If every cycle reached from `identity` stayed within `identity`'s own
        // subgraph (`min_cycle_depth >= my_depth`), `writes` never observed any
        // ancestor's sentinel and is identical to computing `identity` from
        // scratch, so it is safe to publish to `shared`.
        if min_cycle_depth >= my_depth {
            if self.call_inputs.is_none()
                && let Some(shared) = self.summaries_for(identity)
            {
                shared.publish_precise_write_frame(
                    identity,
                    writes,
                    super::super::module_summaries::CalleeWriteFrameMeta::from_machine(machine),
                );
            }
            Ok(usize::MAX)
        } else {
            Ok(min_cycle_depth)
        }
    }

    /// Exact direct classification for locations routed through
    /// `append_storage_write_targets` (never `append_view_or_storage_write_targets`).
    ///
    /// Matches `resolve_storage_branch` + `infer_write_frame`:
    /// 1. Whole independent storage (`Local`, owned `Parameter`, owned `Arrival`
    ///    with empty path) always resolves to itself regardless of `root_type`
    ///    and contributes no caller-visible write.
    /// 2. Any non-descriptor, non-Reference root with no `Referent` crossing has
    ///    `aliases_backing == false` in `resolve_storage_branch` for `Local`,
    ///    any `Parameter`, and owned `Arrival`, regardless of endpoint type.
    fn classify_direct_storage_location(
        &self,
        machine: &DescriptorMachine,
        location: &DescriptorLocation,
    ) -> Option<Option<DescriptorLocation>> {
        if !location
            .path
            .iter()
            .all(Self::is_inline_static_local_segment)
        {
            return None;
        }
        let place = machine.unique_place(location.root)?;
        let root_type = *machine.place_types.get(&location.root)?;
        let root_decl = self.type_index.find(root_type)?;
        if location.path.is_empty() && place.definition.has_independent_storage() {
            return match place.definition {
                DescriptorDefinition::Local
                | DescriptorDefinition::Parameter {
                    access: StructuralAccess::Owned,
                    ..
                }
                | DescriptorDefinition::Arrival {
                    access: StructuralAccess::Owned,
                } => Some(None),
                DescriptorDefinition::Literal => None,
                DescriptorDefinition::Parameter { .. } | DescriptorDefinition::Arrival { .. } => {
                    unreachable!("only owned parameters and arrivals have independent storage")
                }
            };
        }
        if self.is_descriptor(root_type)
            || matches!(
                root_decl.shape,
                StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record {
                        storage: terminal_psi::StructuralRecordStorage::AccessView(_)
                            | terminal_psi::StructuralRecordStorage::Accessor(_),
                        ..
                    }
            )
        {
            return None;
        }
        if !location.path.is_empty()
            && self
                .type_index
                .descriptor_location_type(root_type, &location.path)
                .is_none()
        {
            return None;
        }
        match place.definition {
            DescriptorDefinition::Local => Some(None),
            DescriptorDefinition::Parameter {
                access: StructuralAccess::Owned,
                ..
            }
            | DescriptorDefinition::Arrival {
                access: StructuralAccess::Owned,
            } => self
                .inline_layout(machine, &DescriptorContentsQuery::from_location(location))
                .is_some_and(|layout| layout.is_inline())
                .then_some(None),
            DescriptorDefinition::Parameter {
                access:
                    StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow
                    | StructuralAccess::SharedBorrow,
                ..
            } => Some(Some(location.clone())),
            DescriptorDefinition::Literal | DescriptorDefinition::Arrival { .. } => None,
        }
    }

    /// Direct classification for locations routed through
    /// `append_view_or_storage_write_targets` (call actuals). Fails closed when
    /// the endpoint is an `ElementView` or a borrowed `ByteSequence` descriptor
    /// because those dereference through their backing origins.
    fn classify_direct_call_actual_location(
        &self,
        machine: &DescriptorMachine,
        location: &DescriptorLocation,
    ) -> Option<Option<DescriptorLocation>> {
        if location.path.contains(&DescriptorPathSegment::Referent) {
            return None;
        }
        let root_type = *machine.place_types.get(&location.root)?;
        let endpoint = self
            .type_index
            .descriptor_location_type(root_type, &location.path)?;
        let endpoint_decl = self.type_index.find(endpoint)?;
        if matches!(endpoint_decl.shape, StructuralTypeShape::ElementView { .. })
            || (matches!(endpoint_decl.shape, StructuralTypeShape::ByteSequence(_))
                && self.is_descriptor(endpoint))
        {
            return None;
        }
        self.classify_direct_storage_location(machine, location)
    }

    // Only an inline owned buffer has the same home for its bytes and its
    // value. Never infer this from the absence of writes to other parameters.
    fn is_local_byte_write(
        &self,
        machine: &DescriptorMachine,
        query: &DescriptorContentsQuery,
    ) -> bool {
        let Some(&root_type) = machine.place_types.get(&query.root) else {
            return false;
        };
        let location = query.observation();
        if location.path.len() != query.steps.len()
            || query
                .validate_indexed(&self.type_index, root_type)
                .is_none()
            || !matches!(
                machine
                    .unique_place(query.root)
                    .map(|place| &place.definition),
                Some(DescriptorDefinition::Local)
            )
            || self.classify_direct_storage_location(machine, &location) != Some(None)
        {
            return false;
        }
        self.type_index
            .descriptor_location_type(root_type, &location.path)
            .and_then(|endpoint| self.type_index.unique(endpoint))
            .is_some_and(|declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                    )
                )
            })
    }

    /// Direct classification for `payload_invalidations` and `contents_transfers`
    /// prefixes. When the write would land in caller-visible storage, reject
    /// descriptor/view endpoints that could match `query_is_access_view_provider`
    /// and be skipped in `write_targets`.
    fn classify_direct_query_location(
        &self,
        machine: &DescriptorMachine,
        location: &DescriptorLocation,
    ) -> Option<Option<DescriptorLocation>> {
        let classified = self.classify_direct_storage_location(machine, location)?;
        let Some(target) = classified else {
            // Both `query_is_access_view_provider == true` and `false` yield zero writes.
            return Some(None);
        };
        let root_type = *machine.place_types.get(&location.root)?;
        let endpoint = self
            .type_index
            .descriptor_location_type(root_type, &location.path)?;
        let endpoint_decl = self.type_index.find(endpoint)?;
        if self.is_descriptor(endpoint)
            || matches!(
                endpoint_decl.shape,
                StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record {
                        storage: terminal_psi::StructuralRecordStorage::AccessView(_)
                            | terminal_psi::StructuralRecordStorage::Accessor(_),
                        ..
                    }
            )
        {
            return None;
        }
        Some(Some(target))
    }

    fn validate_query_no_err(
        &self,
        machine: &DescriptorMachine,
        query: &DescriptorContentsQuery,
    ) -> bool {
        let Some(&root_type) = machine.place_types.get(&query.root) else {
            return false;
        };
        if query
            .validate_indexed(&self.type_index, root_type)
            .is_none()
        {
            return false;
        }
        let prefix = query.observation();
        if prefix.path.len() < query.steps.len() {
            return self
                .type_index
                .descriptor_location_type(root_type, &prefix.path)
                .is_some();
        }
        true
    }

    fn validate_step_queries_no_err(
        &self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
        step: &DescriptorFlowStep,
    ) -> bool {
        if let Some(byte_query) = step.byte_write.as_ref()
            && !self.validate_query_no_err(machine, byte_query)
        {
            return false;
        }
        if machine.direct_call(position).is_none()
            && let Some(queries) = super::super::case_flow::written_queries(machine, position)
        {
            for query in queries {
                if !self.validate_query_no_err(machine, query) {
                    return false;
                }
            }
        }
        true
    }

    fn validate_row_calls_no_err(
        &self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
    ) -> bool {
        let is_direct_call = machine.direct_call(position).is_some();
        for call in machine.calls_at(position) {
            for argument in &call.argument_contents {
                if let Some(arg_query) = argument.as_ref()
                    && !self.validate_query_no_err(machine, arg_query)
                {
                    return false;
                }
            }
            use crate::descriptor_lifetimes::ActivationAccess;
            let callee = match machine.activation_access(position, call.owner) {
                Some(ActivationAccess::Prepare(_) | ActivationAccess::Resume) => continue,
                Some(ActivationAccess::Step(worker)) => worker,
                None => match &call.target {
                    DescriptorInvocationTarget::Machine(callee) => *callee,
                    DescriptorInvocationTarget::Public {
                        effects_machine: Some(callee),
                        ..
                    } if is_direct_call => *callee,
                    DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::CheckedProvider(callee),
                        ..
                    } if is_direct_call => *callee,
                    DescriptorInvocationTarget::Provider {
                        write_effect:
                            ProviderWriteEffect::None
                            | ProviderWriteEffect::AccessViewWrite
                            | ProviderWriteEffect::Opaque
                            | ProviderWriteEffect::CheckedProvider(_),
                        ..
                    }
                    | DescriptorInvocationTarget::Public { .. }
                    | DescriptorInvocationTarget::PrepareWorker { .. } => continue,
                },
            };
            if !self.has_machine(callee) {
                return false;
            }
            if let Some(frame) = self
                .cached_write_frame(callee)
                .and_then(|writes| writes.as_ref().as_ref())
                && !frame.is_empty()
            {
                let Some(callee_meta) = self.callee_write_frame_meta(callee) else {
                    return false;
                };
                for target in frame {
                    if let StorageWriteTarget::Storage(written) = target
                        && callee_meta.parameter(written.root).is_none()
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Returns `true` when `append_callee_parameter_write_ceiling` is guaranteed
    /// to fail closed for an opaque callee at `call` based solely on
    /// static parameter shapes and call-site metadata.
    fn callee_parameter_write_ceiling_blocked(
        &self,
        callee: &super::super::module_summaries::CalleeWriteFrameMeta,
        call: &DescriptorInvocation,
    ) -> bool {
        !callee.typed_memory
            || !callee.no_native_write_reach
            || !call.native_address_arguments.is_empty()
            || callee.parameters.iter().any(|param| match param.access {
                StructuralAccess::SharedBorrow => {
                    crate::shared_mutation_indexed(&self.type_index, param.structural_type, &[])
                        == crate::SharedMutation::Unbounded
                }
                StructuralAccess::Owned => {
                    if crate::descriptor_results::owned_without_write_access_indexed(
                        &self.type_index,
                        param.structural_type,
                    ) {
                        return false;
                    }
                    let Some(declaration) = self.type_index.find(param.structural_type) else {
                        return true;
                    };
                    !matches!(
                        &declaration.shape,
                        StructuralTypeShape::ByteSequence(carrier)
                            if carrier.is_borrowed()
                    ) && !matches!(
                        &declaration.shape,
                        StructuralTypeShape::ElementView { element, .. }
                            if plain_owned_shape_indexed(&self.type_index, *element)
                    )
                }
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {
                    if plain_owned_shape_indexed(&self.type_index, param.structural_type)
                        || call
                            .argument_contents
                            .get(param.position)
                            .and_then(Option::as_ref)
                            .is_some()
                    {
                        return false;
                    }
                    let Some(declaration) = self.type_index.find(param.structural_type) else {
                        return true;
                    };
                    !matches!(
                        &declaration.shape,
                        StructuralTypeShape::ByteSequence(carrier)
                            if carrier.is_borrowed()
                    ) && !matches!(
                        &declaration.shape,
                        StructuralTypeShape::ElementView { element, .. }
                            if plain_owned_shape_indexed(&self.type_index, *element)
                    )
                }
            })
    }

    fn row_forces_opaque_write_frame(
        &self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
        step: &DescriptorFlowStep,
    ) -> bool {
        if machine.unresolved_contents_writes.contains(&position)
            || matches!(machine.calls.get(&position), Some(None))
        {
            return true;
        }
        let is_direct_call = machine.direct_call(position).is_some();
        let mut has_late_opaque = false;
        for call in machine.calls_at(position) {
            let is_non_cleanup = matches!(
                call.owner,
                DescriptorInvocationOwner::Operation(_)
                    | DescriptorInvocationOwner::InvokeNoNormal(_)
            );
            use crate::descriptor_lifetimes::ActivationAccess;
            let callee = match machine.activation_access(position, call.owner) {
                Some(ActivationAccess::Prepare(_) | ActivationAccess::Resume) => continue,
                Some(ActivationAccess::Step(worker)) => worker,
                None => match &call.target {
                    DescriptorInvocationTarget::Machine(callee) => *callee,
                    DescriptorInvocationTarget::Public {
                        effects_machine: Some(callee),
                        ..
                    } if is_direct_call => *callee,
                    DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::CheckedProvider(callee),
                        ..
                    } if is_direct_call => *callee,
                    DescriptorInvocationTarget::Provider {
                        write_effect:
                            ProviderWriteEffect::None | ProviderWriteEffect::AccessViewWrite,
                        ..
                    } => continue,
                    DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::Opaque,
                        ..
                    }
                    | DescriptorInvocationTarget::Public {
                        effects_machine: None,
                        ..
                    } => {
                        if is_non_cleanup {
                            return true;
                        }
                        return false;
                    }
                    DescriptorInvocationTarget::Public {
                        effects_machine: Some(_),
                        ..
                    }
                    | DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::CheckedProvider(_),
                        ..
                    } => {
                        if is_non_cleanup {
                            return true;
                        }
                        return false;
                    }
                    DescriptorInvocationTarget::PrepareWorker { .. } => {
                        if is_non_cleanup {
                            return true;
                        }
                        return false;
                    }
                },
            };
            if !self.has_machine(callee) {
                return false;
            }
            if is_non_cleanup
                && machine.activation_access(position, call.owner).is_none()
                && self
                    .cached_write_frame(callee)
                    .is_some_and(|frame| frame.is_none())
                && self
                    .callee_write_frame_meta(callee)
                    .is_some_and(|callee_meta| {
                        self.callee_parameter_write_ceiling_blocked(&callee_meta, call)
                    })
            {
                has_late_opaque = true;
            }
        }
        has_late_opaque
            && self.validate_step_queries_no_err(machine, position, step)
            && self.validate_row_calls_no_err(machine, position)
    }

    fn try_guaranteed_opaque_write_frame(&self, machine: &DescriptorMachine) -> bool {
        if self.follows_current_returns || self.call_inputs.is_some() {
            return false;
        }
        let Some(validated) = self.validate_graph_cached(machine) else {
            return true;
        };
        if !self.can_build_initial(machine) {
            return true;
        }
        if !machine
            .places
            .windows(2)
            .all(|pair| pair[0].place < pair[1].place)
        {
            return false;
        }
        let rows = machine.flow.as_slice();
        if rows.is_empty() {
            return false;
        }
        let guaranteed = if machine.case_successors.is_empty() {
            if validated.order_rows.len() != rows.len() {
                return false;
            }
            vec![true; rows.len()]
        } else {
            let Some(entry_index) = rows
                .binary_search_by_key(&machine.entry, |(position, _)| *position)
                .ok()
            else {
                return false;
            };
            let mut reachable = vec![false; rows.len()];
            let mut queue = Vec::new();
            reachable[entry_index] = true;
            queue.push(entry_index);
            let mut head = 0usize;
            while head < queue.len() {
                let row_index = queue[head];
                head += 1;
                let (position, step) = &rows[row_index];
                if machine.case_successors.contains_key(position) {
                    continue;
                }
                step.for_each_successor_target(|target| {
                    if let Ok(target_index) =
                        rows.binary_search_by_key(&target, |(candidate, _)| *candidate)
                        && !reachable[target_index]
                    {
                        reachable[target_index] = true;
                        queue.push(target_index);
                    }
                });
            }
            reachable
        };
        let mut opaque_index = None;
        for (row_index, (position, step)) in rows.iter().enumerate() {
            if guaranteed[row_index] && self.row_forces_opaque_write_frame(machine, *position, step)
            {
                opaque_index = Some(row_index);
                break;
            }
        }
        let Some(opaque_index) = opaque_index else {
            return false;
        };
        for (position, step) in &rows[..opaque_index] {
            if !self.validate_step_queries_no_err(machine, *position, step)
                || !self.validate_row_calls_no_err(machine, *position)
            {
                return false;
            }
        }
        true
    }

    fn position_is_guaranteed_reachable(
        &self,
        machine: &DescriptorMachine,
        validated: &super::case_flow::ValidatedGraph,
        target: DescriptorPosition,
    ) -> bool {
        if target == machine.entry {
            return true;
        }
        let rows = machine.flow.as_slice();
        if rows.is_empty() {
            return false;
        }
        if machine.case_successors.is_empty() {
            return validated.order_rows.len() == rows.len()
                && rows
                    .binary_search_by_key(&target, |(position, _)| *position)
                    .is_ok();
        }
        let Some(entry_index) = rows
            .binary_search_by_key(&machine.entry, |(position, _)| *position)
            .ok()
        else {
            return false;
        };
        let Some(target_index) = rows
            .binary_search_by_key(&target, |(position, _)| *position)
            .ok()
        else {
            return false;
        };
        let mut reachable = vec![false; rows.len()];
        let mut queue = Vec::new();
        reachable[entry_index] = true;
        queue.push(entry_index);
        let mut head = 0usize;
        while head < queue.len() {
            let row_index = queue[head];
            head += 1;
            let (position, step) = &rows[row_index];
            if machine.case_successors.contains_key(position) {
                continue;
            }
            let mut found_target = false;
            step.for_each_successor_target(|target| {
                if found_target {
                    return;
                }
                if let Ok(next_index) =
                    rows.binary_search_by_key(&target, |(candidate, _)| *candidate)
                    && !reachable[next_index]
                {
                    if next_index == target_index {
                        found_target = true;
                        return;
                    }
                    reachable[next_index] = true;
                    queue.push(next_index);
                }
            });
            if found_target {
                return true;
            }
        }
        false
    }

    fn callee_write_free_by_ceiling(&self, callee: MachineId, call: &DescriptorInvocation) -> bool {
        let Some(callee_meta) = self.callee_write_frame_meta(callee) else {
            return false;
        };
        if !callee_meta.typed_memory
            || !callee_meta.no_native_write_reach
            || !call.native_address_arguments.is_empty()
        {
            return false;
        }
        callee_meta
            .parameters
            .iter()
            .all(|param| match param.access {
                StructuralAccess::SharedBorrow => {
                    crate::shared_mutation_indexed(&self.type_index, param.structural_type, &[])
                        == crate::SharedMutation::None
                }
                StructuralAccess::Owned => {
                    crate::descriptor_results::owned_without_write_access_indexed(
                        &self.type_index,
                        param.structural_type,
                    )
                }
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => false,
            })
    }

    fn validate_and_classify_direct_query(
        &self,
        machine: &DescriptorMachine,
        query: &DescriptorContentsQuery,
        position: DescriptorPosition,
        frame: &mut Vec<StorageWriteTarget>,
        non_entry_write: &mut bool,
    ) -> Option<()> {
        let root_type = *machine.place_types.get(&query.root)?;
        query.validate_indexed(&self.type_index, root_type)?;
        let prefix = query.observation();
        if prefix.path.len() < query.steps.len() {
            let is_fixed_array = self
                .type_index
                .descriptor_location_type(root_type, &prefix.path)
                .and_then(|selected| self.type_index.find(selected))
                .is_some_and(|declaration| {
                    matches!(declaration.shape, StructuralTypeShape::FixedArray { .. })
                });
            if !is_fixed_array
                || !query
                    .inline_layout_indexed(&self.type_index, root_type)
                    .is_some_and(|layout| layout.tail_start <= prefix.path.len())
            {
                return None;
            }
        }
        if let Some(target) = self.classify_direct_query_location(machine, &prefix)? {
            frame.push(StorageWriteTarget::Storage(target));
            if position != machine.entry {
                *non_entry_write = true;
            }
        }
        Some(())
    }

    fn try_direct_storage_write_frame(
        &self,
        machine: &DescriptorMachine,
        min_cycle_depth: usize,
        my_depth: usize,
    ) -> Option<Vec<StorageWriteTarget>> {
        if min_cycle_depth < my_depth
            || self.call_inputs.is_some()
            || !machine.unresolved_contents_writes.is_empty()
        {
            return None;
        }
        let validated = self.validate_graph_cached(machine)?;
        if !self.can_build_initial(machine) {
            return None;
        }
        let rows = machine.flow.as_slice();
        let mut frame = Vec::new();
        let mut non_entry_write = false;
        let has_contents_transfers = !machine.contents_transfers.is_empty();
        for &row_index in validated.order_rows.iter() {
            let &(position, ref step) = rows.get(row_index as usize)?;
            if step.native_borrow.is_some() || matches!(machine.calls.get(&position), Some(None)) {
                return None;
            }
            for definition in &step.definitions {
                if let Some(target) = self.classify_direct_storage_location(machine, definition)? {
                    frame.push(StorageWriteTarget::Storage(target));
                    if position != machine.entry {
                        non_entry_write = true;
                    }
                }
            }
            let is_direct_call = machine.direct_call(position).is_some();
            if let Some(query) = &step.byte_write {
                // Match the single missing payload query handled by write_targets.
                // The descriptor slot alone says nothing about its backing.
                if machine.calls.contains_key(&position)
                    || machine.contents_transfers.contains_key(&position)
                    || !matches!(machine.payload_invalidations.get(&position), Some([None]))
                    || !self.is_local_byte_write(machine, query)
                {
                    return None;
                }
            } else if !is_direct_call {
                if let Some(queries) = machine.payload_invalidations.get(&position) {
                    for query_opt in queries {
                        let query = query_opt.as_ref()?;
                        self.validate_and_classify_direct_query(
                            machine,
                            query,
                            position,
                            &mut frame,
                            &mut non_entry_write,
                        )?;
                    }
                }
                if has_contents_transfers
                    && let Some(transfers) = machine.contents_transfers.get(&position)
                {
                    for transfer in transfers {
                        self.validate_and_classify_direct_query(
                            machine,
                            &transfer.destination,
                            position,
                            &mut frame,
                            &mut non_entry_write,
                        )?;
                        if transfer.removes_source {
                            self.validate_and_classify_direct_query(
                                machine,
                                &transfer.source,
                                position,
                                &mut frame,
                                &mut non_entry_write,
                            )?;
                        }
                    }
                }
            }
            for call in machine.calls_at(position) {
                use crate::descriptor_lifetimes::ActivationAccess;
                if !matches!(
                    machine.activation_access(position, call.owner),
                    None | Some(ActivationAccess::Resume)
                ) {
                    return None;
                }
                let callee_id = match &call.target {
                    DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::None,
                        ..
                    } => continue,
                    DescriptorInvocationTarget::Machine(callee) => *callee,
                    DescriptorInvocationTarget::Public {
                        effects_machine: Some(callee),
                        ..
                    }
                    | DescriptorInvocationTarget::Provider {
                        write_effect: ProviderWriteEffect::CheckedProvider(callee),
                        ..
                    } if is_direct_call => *callee,
                    _ => return None,
                };
                let cached = self.cached_write_frame(callee_id)?;
                if cached.as_deref().is_some_and(<[_]>::is_empty) {
                    if !self.has_machine(callee_id) {
                        return None;
                    }
                    continue;
                }
                let callee_meta = self.callee_write_frame_meta(callee_id)?;
                let Some(callee_frame) = cached.as_deref() else {
                    // Opaque callee: soundly bound its writes to writable plain-owned
                    // formals and shared-borrowed inline interior-mutable formals when
                    // it stays in typed memory with no native write reach or nested-reference owned inputs.
                    if !callee_meta.typed_memory
                        || !callee_meta.no_native_write_reach
                        || !call.native_address_arguments.is_empty()
                    {
                        return None;
                    }
                    for param in callee_meta.parameters.iter() {
                        let formal_position = param.position;
                        let access = param.access;
                        let structural_type = param.structural_type;
                        match access {
                            StructuralAccess::SharedBorrow => {
                                match crate::shared_mutation_indexed(
                                    &self.type_index,
                                    structural_type,
                                    &[],
                                ) {
                                    crate::SharedMutation::None => continue,
                                    crate::SharedMutation::Inline => {
                                        let actual =
                                            self.actual_slot(call, formal_position, &[])?;
                                        if let Some(target) =
                                            self.classify_direct_storage_location(machine, &actual)?
                                        {
                                            frame.push(StorageWriteTarget::Storage(target));
                                            if position != machine.entry {
                                                non_entry_write = true;
                                            }
                                        }
                                    }
                                    crate::SharedMutation::Unbounded => return None,
                                }
                            }
                            StructuralAccess::Owned => {
                                if crate::descriptor_results::owned_without_write_access_indexed(
                                    &self.type_index,
                                    structural_type,
                                ) {
                                    continue;
                                }
                                return None;
                            }
                            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {
                                if !plain_owned_shape_indexed(&self.type_index, structural_type) {
                                    return None;
                                }
                                let actual = self.actual_slot(call, formal_position, &[])?;
                                if let Some(target) =
                                    self.classify_direct_storage_location(machine, &actual)?
                                {
                                    frame.push(StorageWriteTarget::Storage(target));
                                    if position != machine.entry {
                                        non_entry_write = true;
                                    }
                                }
                            }
                        }
                    }
                    continue;
                };
                if callee_frame.is_empty() {
                    continue;
                }
                for written in callee_frame {
                    let StorageWriteTarget::Storage(written) = written else {
                        return None;
                    };
                    let (parameter, _, formal_type) = callee_meta.parameter(written.root)?;
                    let actual = match self.actual_slot_for_formal(
                        machine,
                        call,
                        parameter,
                        formal_type,
                        &written.path,
                    ) {
                        Some(actual) => actual,
                        None => self
                            .coarsened_fixed_array_actual_slot(
                                machine,
                                formal_type,
                                call,
                                parameter,
                                written,
                            )
                            .ok()
                            .flatten()?,
                    };
                    if matches!(
                        actual.path.last(),
                        Some(
                            DescriptorPathSegment::UnknownContents
                                | DescriptorPathSegment::AnyElement
                        )
                    ) {
                        return None;
                    }
                    if let Some(target) =
                        self.classify_direct_call_actual_location(machine, &actual)?
                    {
                        frame.push(StorageWriteTarget::Storage(target));
                        if position != machine.entry {
                            non_entry_write = true;
                        }
                    }
                }
            }
        }
        if !frame.is_empty() && non_entry_write {
            if self.follows_current_returns {
                return None;
            }
            if !machine.case_successors.is_empty() {
                let mut row_rank = vec![u32::MAX; rows.len()].into_boxed_slice();
                for (order_idx, &row_index) in validated.order_rows.iter().enumerate() {
                    row_rank[row_index as usize] = u32::try_from(order_idx).unwrap_or(u32::MAX);
                }
                let strictly_acyclic =
                    validated
                        .order_rows
                        .iter()
                        .enumerate()
                        .all(|(order_idx, &row_index)| {
                            let Ok(order_rank) = u32::try_from(order_idx) else {
                                return false;
                            };
                            match rows[row_index as usize].1.flow_successors() {
                                crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(
                                    target,
                                ) => rows
                                    .binary_search_by_key(&target, |(position, _)| *position)
                                    .ok()
                                    .is_some_and(|target_row| {
                                        let target_rank = row_rank[target_row];
                                        target_rank != u32::MAX && target_rank > order_rank
                                    }),
                                crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                                    edges.iter().all(|edge| {
                                        rows.binary_search_by_key(&edge.target, |(position, _)| {
                                            *position
                                        })
                                        .ok()
                                        .is_some_and(
                                            |target_row| {
                                                let target_rank = row_rank[target_row];
                                                target_rank != u32::MAX && target_rank > order_rank
                                            },
                                        )
                                    })
                                }
                            }
                        });
                if !strictly_acyclic
                    || !machine.case_constructors.is_empty()
                    || !machine.zeroed_case_roots.is_empty()
                {
                    return None;
                }
                let mut tested_roots = Vec::new();
                for predicates in machine.case_successors.values() {
                    let mut position_root = None;
                    for (predicate, _) in predicates {
                        let crate::descriptor_lifetimes::DescriptorFlowSource::Location(loc) =
                            &predicate.subject
                        else {
                            return None;
                        };
                        if !matches!(
                            machine
                                .unique_place(loc.root)
                                .map(|place| &place.definition),
                            Some(DescriptorDefinition::Parameter {
                                access: StructuralAccess::SharedBorrow | StructuralAccess::Owned,
                                ..
                            })
                        ) {
                            return None;
                        }
                        match position_root {
                            None => position_root = Some(loc.root),
                            Some(existing) if existing == loc.root => {}
                            Some(_) => return None,
                        }
                    }
                    let root = position_root?;
                    if tested_roots.contains(&root) {
                        return None;
                    }
                    tested_roots.push(root);
                }
                let root_written =
                    tested_roots.iter().any(|&root| {
                        frame.iter().any(|target| match target {
                            StorageWriteTarget::Storage(written) => written.root == root,
                            StorageWriteTarget::NativeAddress(_)
                            | StorageWriteTarget::Unlocated => true,
                        }) || validated.order_rows.iter().any(|&row_index| {
                            let (position, step) = &rows[row_index as usize];
                            step.definitions.iter().any(|def| def.root == root)
                                || step.derivations.iter().any(|(_, dst)| dst.root == root)
                                || machine.payload_invalidations.get(position).is_some_and(
                                    |queries| {
                                        queries.iter().any(|query_opt| {
                                            if let Some(query) = query_opt.as_ref() {
                                                query.root == root
                                            } else {
                                                true
                                            }
                                        })
                                    },
                                )
                                || (has_contents_transfers
                                    && machine.contents_transfers.get(position).is_some_and(
                                        |transfers| {
                                            transfers.iter().any(|transfer| {
                                                transfer.destination.root == root
                                                    || (transfer.removes_source
                                                        && transfer.source.root == root)
                                            })
                                        },
                                    ))
                        })
                    });
                if root_written {
                    return None;
                }
            }
        }
        compact_sorted_write_targets(&mut frame);
        Some(frame)
    }

    fn is_inline_static_local_segment(segment: &DescriptorPathSegment) -> bool {
        matches!(
            segment,
            DescriptorPathSegment::Field(_)
                | DescriptorPathSegment::Case(_)
                | DescriptorPathSegment::FixedIndex(_)
                | DescriptorPathSegment::FixedRange { .. }
        )
    }

    fn is_inline_local_query(
        &self,
        machine: &DescriptorMachine,
        query: &DescriptorContentsQuery,
    ) -> bool {
        let Some(place) = machine.unique_place(query.root) else {
            return false;
        };
        let Some(&root_type) = machine.place_types.get(&query.root) else {
            return false;
        };
        if query
            .validate_indexed(&self.type_index, root_type)
            .is_none()
        {
            return false;
        }
        let is_local_or_inline_owned = match place.definition {
            DescriptorDefinition::Local => true,
            DescriptorDefinition::Parameter {
                access: StructuralAccess::Owned,
                ..
            }
            | DescriptorDefinition::Arrival {
                access: StructuralAccess::Owned,
            } => query
                .inline_layout_indexed(&self.type_index, root_type)
                .is_some_and(|layout| layout.is_inline()),
            _ => false,
        };
        if !is_local_or_inline_owned {
            return false;
        }
        let prefix = query.observation();
        if !prefix.path.iter().all(Self::is_inline_static_local_segment) {
            return false;
        }
        prefix.path.len() == query.steps.len()
            || (self
                .type_index
                .descriptor_location_type(root_type, &prefix.path)
                .and_then(|sel| self.type_index.find(sel))
                .is_some_and(|declaration| {
                    matches!(declaration.shape, StructuralTypeShape::FixedArray { .. })
                })
                && query
                    .inline_layout_indexed(&self.type_index, root_type)
                    .is_some_and(|layout| layout.tail_start <= prefix.path.len()))
    }

    fn machine_has_only_inline_local_writes(&self, machine: &DescriptorMachine) -> bool {
        machine.unresolved_contents_writes.is_empty()
            && machine.flow.values().all(|step| {
                step.byte_write.is_none()
                    && step.native_borrow.is_none()
                    && step.definitions.iter().all(|definition| {
                        let Some(place) = machine.unique_place(definition.root) else {
                            return false;
                        };
                        if !definition
                            .path
                            .iter()
                            .all(Self::is_inline_static_local_segment)
                        {
                            return false;
                        }
                        let location_valid = definition.path.is_empty()
                            || machine
                                .place_types
                                .get(&definition.root)
                                .is_some_and(|&ty| {
                                    self.type_index
                                        .descriptor_location_type(ty, &definition.path)
                                        .is_some()
                                });
                        if !location_valid {
                            return false;
                        }
                        match place.definition {
                            DescriptorDefinition::Local => true,
                            DescriptorDefinition::Parameter {
                                access: StructuralAccess::Owned,
                                ..
                            }
                            | DescriptorDefinition::Arrival {
                                access: StructuralAccess::Owned,
                            } => self
                                .inline_layout(
                                    machine,
                                    &DescriptorContentsQuery::from_location(definition),
                                )
                                .is_some_and(|layout| layout.is_inline()),
                            _ => false,
                        }
                    })
            })
            && machine.payload_invalidations.values().all(|queries| {
                queries.iter().all(|query_opt| {
                    query_opt
                        .as_ref()
                        .is_some_and(|query| self.is_inline_local_query(machine, query))
                })
            })
            && machine.contents_transfers.values().all(|transfers| {
                transfers.iter().all(|transfer| {
                    self.is_inline_local_query(machine, &transfer.destination)
                        && (!transfer.removes_source
                            || self.is_inline_local_query(machine, &transfer.source))
                })
            })
    }

    fn machine_has_only_whole_local_writes(&self, machine: &DescriptorMachine) -> bool {
        machine.calls.is_empty() && self.machine_has_only_inline_local_writes(machine)
    }

    pub(crate) fn prepare_access_frame(&mut self, identity: MachineId) -> Result<(), &'static str> {
        if !self.has_machine(identity) {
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
            .reachable_keys()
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
        let machine = self
            .machine(identity)
            .ok_or("write frame owner disappeared")?;
        if self.machine_has_only_whole_local_writes(machine) {
            if self.validate_graph_cached(machine).is_none() || self.initial(machine).is_none() {
                return Ok(None);
            }
            return Ok(Some(Vec::new()));
        }
        let prepared = self.prepare_states(identity);
        if prepared.is_none() {
            return Ok(None);
        }
        let positions: Vec<_> = {
            let before = &self
                .snapshots
                .get(&identity)
                .and_then(|cached| cached.ready())
                .ok_or("write frame has no prepared storage flow")?
                .before;
            let machine = self
                .machine(identity)
                .ok_or("write frame owner disappeared")?;
            let has_unresolved = !machine.unresolved_contents_writes.is_empty();
            let has_calls = !machine.calls.is_empty();
            let has_invalidations = !machine.payload_invalidations.is_empty();
            let has_transfers = !machine.contents_transfers.is_empty();
            before
                .reachable_keys()
                .copied()
                .filter(|position| {
                    if (has_unresolved && machine.unresolved_contents_writes.contains(position))
                        || (has_calls && machine.calls.contains_key(position))
                        || (has_invalidations
                            && machine.payload_invalidations.contains_key(position))
                        || (has_transfers && machine.contents_transfers.contains_key(position))
                    {
                        return true;
                    }
                    machine.flow.get(position).is_some_and(|step| {
                        !step.definitions.is_empty() || step.byte_write.is_some()
                    })
                })
                .collect()
        };
        if positions.is_empty() {
            return Ok(Some(Vec::new()));
        }
        let machine = self
            .machine(identity)
            .ok_or("write frame owner disappeared")?;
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
                            let Some(captured) = states.get_reachable(&observed.at) else {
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
        if !self.has_machine(identity) {
            return Err("write-frame dependency owner disappeared");
        }
        let positions: Vec<_> = self
            .snapshots
            .get(&identity)
            .and_then(|cached| cached.ready())
            .map(|prepared| &prepared.before)
            .ok_or("write-frame dependency has no prepared storage flow")?
            .reachable_keys()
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
            let Some(_) = states.get_reachable(&position) else {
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
                            let Some(frame) = self
                                .cached_write_frame(worker)
                                .and_then(|writes| writes.as_ref().as_ref())
                            else {
                                return Ok(RawDirectWriteFrameDependency::opaque());
                            };
                            if !frame.is_empty() {
                                let Some(worker_meta) = self.callee_write_frame_meta(worker) else {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                };
                                if !self.worker_frame_only_parameter_storage(&worker_meta, frame) {
                                    return Ok(RawDirectWriteFrameDependency::opaque());
                                }
                            } else if !self.has_machine(worker) {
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
                    .cached_write_frame(callee_id)
                    .and_then(|writes| writes.as_ref().as_ref())
                else {
                    return Ok(RawDirectWriteFrameDependency::opaque());
                };
                if frame.is_empty() {
                    if !self.has_machine(callee_id) {
                        return Err("write-frame dependency sibling call has no callee");
                    }
                    continue;
                }
                let callee_meta = self
                    .callee_write_frame_meta(callee_id)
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
                    let Some((parameter, _, formal_type)) = callee_meta.parameter(written.root)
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
                            machine,
                            formal_type,
                            call,
                            parameter,
                            written,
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

    #[test]
    fn direct_storage_write_frame_matches_infer_write_frame_and_falls_back() {
        use crate::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
        use semantic_vocabulary::{BlockId, OperationId, StructuralTypeId};
        use terminal_psi::{
            StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
            TerminalIdentityIndex,
        };

        let plain_record_id = StructuralTypeId::new(1).unwrap();
        let ref_type_id = StructuralTypeId::new(2).unwrap();
        let view_type_id = StructuralTypeId::new(3).unwrap();
        let make_decl = |id, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id,
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let types = [
            make_decl(
                plain_record_id,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                ref_type_id,
                StructuralTypeShape::Reference {
                    referent: plain_record_id,
                    access: StructuralAccess::MutableBorrow,
                },
            ),
            make_decl(
                view_type_id,
                StructuralTypeShape::ElementView {
                    element: plain_record_id,
                    access: Some(StructuralAccess::MutableBorrow),
                },
            ),
        ];

        let make_machine =
            |id, places: Vec<DescriptorPlace>, place_types: Vec<(PlaceId, StructuralTypeId)>| {
                let entry = (BlockId::new(1).unwrap(), 0);
                let mut place_type_map = crate::descriptors::descriptor_results::FlatIdMap::new();
                for (place, structural_type) in place_types {
                    place_type_map.insert(place, structural_type);
                }
                DescriptorMachine {
                    id,
                    returns: None,
                    places,
                    place_types: place_type_map,
                    entry,
                    flow: Default::default(),
                    case_constructors: Default::default(),
                    zeroed_case_roots: Default::default(),
                    case_successors: Default::default(),
                    originations: Default::default(),
                    projections: Default::default(),
                    contents_queries: Default::default(),
                    contents_transfers: Default::default(),
                    payload_producers: Default::default(),
                    payload_entry_predicates: None,
                    unsigned_index_literals: Vec::new(),
                    payload_scalar_definitions: Default::default(),
                    payload_scalar_postconditions: Default::default(),
                    payload_scalar_parameters:
                        crate::descriptors::descriptor_results::FlatIdMap::new(),
                    scalar_payload_reads: Default::default(),
                    payload_edge_predicates: Default::default(),
                    payload_scalar_bindings: Default::default(),
                    scalar_payload_writes: Default::default(),
                    payload_invalidations: Default::default(),
                    private_storage: Default::default(),
                    unresolved_contents_writes: Default::default(),
                    indexed_call_storage: Default::default(),
                    storage_derivations: Default::default(),
                    calls: Default::default(),
                    normal_exits: vec![entry],
                }
            };
        let make_step = |targets: &[DescriptorPosition], definitions: Vec<DescriptorLocation>| {
            DescriptorFlowStep {
                definitions,
                successors: targets
                    .iter()
                    .copied()
                    .map(|target| DescriptorFlowEdge {
                        borrowed_header_ends: std::sync::Arc::from([]),
                        target,
                        edge: None,
                        effects: Vec::new(),
                        definitions: Vec::new(),
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    })
                    .collect(),
                ..Default::default()
            }
        };

        let local_place = PlaceId::new(1).unwrap();
        let param_place = PlaceId::new(2).unwrap();
        let callee_param = PlaceId::new(3).unwrap();
        let callee_id = MachineId::new(1).unwrap();
        let local_only_id = MachineId::new(2).unwrap();
        let param_write_id = MachineId::new(3).unwrap();
        let forward_local_id = MachineId::new(4).unwrap();
        let forward_param_id = MachineId::new(5).unwrap();
        let case_fallback_id = MachineId::new(6).unwrap();
        let ref_fallback_id = MachineId::new(7).unwrap();
        let view_fallback_id = MachineId::new(8).unwrap();

        let mut callee = make_machine(
            callee_id,
            vec![DescriptorPlace {
                producer: None,
                place: callee_param,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    structural_type: plain_record_id,
                    access: StructuralAccess::MutableBorrow,
                },
            }],
            vec![(callee_param, plain_record_id)],
        );
        callee.flow.insert(
            callee.entry,
            make_step(&[], vec![DescriptorLocation::whole(callee_param)]),
        );

        let mut local_only = make_machine(
            local_only_id,
            vec![DescriptorPlace {
                producer: None,
                place: local_place,
                definition: DescriptorDefinition::Local,
            }],
            vec![(local_place, plain_record_id)],
        );
        local_only.flow.insert(
            local_only.entry,
            make_step(&[], vec![DescriptorLocation::whole(local_place)]),
        );

        let mut param_write = make_machine(
            param_write_id,
            vec![DescriptorPlace {
                producer: None,
                place: param_place,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    structural_type: plain_record_id,
                    access: StructuralAccess::MutableBorrow,
                },
            }],
            vec![(param_place, plain_record_id)],
        );
        param_write.flow.insert(
            param_write.entry,
            make_step(&[], vec![DescriptorLocation::whole(param_place)]),
        );

        let make_forward = |id, place, definition| {
            let mut machine = make_machine(
                id,
                vec![DescriptorPlace {
                    producer: None,
                    place,
                    definition,
                }],
                vec![(place, plain_record_id)],
            );
            machine
                .flow
                .insert(machine.entry, make_step(&[], Vec::new()));
            machine
                .insert_call(
                    machine.entry,
                    DescriptorInvocation {
                        native_address_arguments: Vec::new(),
                        scalar_arguments: Vec::new(),
                        owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                        target: DescriptorInvocationTarget::Machine(callee_id),
                        arguments: vec![Some(DescriptorLocation::whole(place))],
                        argument_contents: vec![Some(DescriptorContentsQuery::from_location(
                            &DescriptorLocation::whole(place),
                        ))],
                        result: None,
                    },
                )
                .unwrap();
            machine
        };
        let forward_local =
            make_forward(forward_local_id, local_place, DescriptorDefinition::Local);
        let forward_param = make_forward(
            forward_param_id,
            param_place,
            DescriptorDefinition::Parameter {
                position: 0,
                structural_type: plain_record_id,
                access: StructuralAccess::MutableBorrow,
            },
        );

        let mut case_fallback = make_machine(
            case_fallback_id,
            vec![DescriptorPlace {
                producer: None,
                place: param_place,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    structural_type: plain_record_id,
                    access: StructuralAccess::MutableBorrow,
                },
            }],
            vec![(param_place, plain_record_id)],
        );
        let second_pos = (case_fallback.entry.0, 1);
        case_fallback.normal_exits = vec![second_pos];
        case_fallback
            .flow
            .insert(case_fallback.entry, make_step(&[second_pos], Vec::new()));
        case_fallback.flow.insert(
            second_pos,
            make_step(&[], vec![DescriptorLocation::whole(param_place)]),
        );
        case_fallback
            .case_successors
            .insert(case_fallback.entry, Vec::new());

        let mut ref_fallback = make_machine(
            ref_fallback_id,
            vec![DescriptorPlace {
                producer: None,
                place: param_place,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    structural_type: ref_type_id,
                    access: StructuralAccess::MutableBorrow,
                },
            }],
            vec![(param_place, ref_type_id)],
        );
        ref_fallback.flow.insert(
            ref_fallback.entry,
            make_step(&[], vec![DescriptorLocation::whole(param_place)]),
        );

        let mut view_fallback = make_machine(
            view_fallback_id,
            vec![DescriptorPlace {
                producer: None,
                place: param_place,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    structural_type: view_type_id,
                    access: StructuralAccess::MutableBorrow,
                },
            }],
            vec![(param_place, view_type_id)],
        );
        view_fallback.flow.insert(
            view_fallback.entry,
            make_step(&[], vec![DescriptorLocation::whole(param_place)]),
        );

        let graph = [
            callee,
            local_only,
            param_write,
            forward_local,
            forward_param,
            case_fallback,
            ref_fallback,
            view_fallback,
        ];
        let mut dataflow = DescriptorDataflow::new(&types, &graph);
        dataflow.prepare_precise_write_frame(callee_id).unwrap();

        for (machine_index, expected) in [
            (1, Some(Vec::new())),
            (
                2,
                Some(vec![StorageWriteTarget::Storage(
                    DescriptorLocation::whole(param_place),
                )]),
            ),
            (3, Some(Vec::new())),
            (
                4,
                Some(vec![StorageWriteTarget::Storage(
                    DescriptorLocation::whole(param_place),
                )]),
            ),
        ] {
            let machine = &graph[machine_index];
            let fast = dataflow.try_direct_storage_write_frame(machine, usize::MAX, 0);
            let full = dataflow.infer_write_frame(machine.id).unwrap();
            assert_eq!(
                fast, expected,
                "direct fast path mismatch for {:?}",
                machine.id
            );
            assert_eq!(
                fast, full,
                "direct vs full parity mismatch for {:?}",
                machine.id
            );
        }

        for fallback_index in [5, 6, 7] {
            let machine = &graph[fallback_index];
            assert_eq!(
                dataflow.try_direct_storage_write_frame(machine, usize::MAX, 0),
                None,
                "expected fallback for {:?}",
                machine.id
            );
        }
    }

    #[test]
    fn widened_direct_storage_write_frame_matches_full_inference_across_descriptors_and_unknown_contents()
     {
        use crate::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
        use semantic_vocabulary::{BlockId, StructuralFieldId, StructuralTypeId};
        use terminal_psi::{
            BindingRelevance, ByteSequenceCarrier, StructuralFieldDeclaration, StructuralFieldType,
            StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
            TerminalIdentityIndex,
        };

        let plain_record_id = StructuralTypeId::new(1).unwrap();
        let bytes_type_id = StructuralTypeId::new(2).unwrap();
        let view_type_id = StructuralTypeId::new(3).unwrap();
        let ref_type_id = StructuralTypeId::new(4).unwrap();
        let wrapper_record_id = StructuralTypeId::new(5).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();
        let make_decl = |id, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id,
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let buffer = StructuralTypeId::new(6).unwrap();
        let types = [
            make_decl(
                plain_record_id,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                bytes_type_id,
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }),
            ),
            make_decl(
                view_type_id,
                StructuralTypeShape::ElementView {
                    element: plain_record_id,
                    access: Some(StructuralAccess::MutableBorrow),
                },
            ),
            make_decl(
                ref_type_id,
                StructuralTypeShape::Reference {
                    referent: plain_record_id,
                    access: StructuralAccess::MutableBorrow,
                },
            ),
            make_decl(
                wrapper_record_id,
                StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: field_id,
                        identity: TerminalIdentityIndex(7),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(bytes_type_id),
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                buffer,
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                    capacity: 16,
                }),
            ),
        ];

        let make_machine =
            |id, places: Vec<DescriptorPlace>, place_types: Vec<(PlaceId, StructuralTypeId)>| {
                let entry = (BlockId::new(1).unwrap(), 0);
                let mut place_type_map = crate::descriptors::descriptor_results::FlatIdMap::new();
                for (place, structural_type) in place_types {
                    place_type_map.insert(place, structural_type);
                }
                DescriptorMachine {
                    id,
                    returns: None,
                    places,
                    place_types: place_type_map,
                    entry,
                    flow: Default::default(),
                    case_constructors: Default::default(),
                    zeroed_case_roots: Default::default(),
                    case_successors: Default::default(),
                    originations: Default::default(),
                    projections: Default::default(),
                    contents_queries: Default::default(),
                    contents_transfers: Default::default(),
                    payload_producers: Default::default(),
                    payload_entry_predicates: None,
                    unsigned_index_literals: Vec::new(),
                    payload_scalar_definitions: Default::default(),
                    payload_scalar_postconditions: Default::default(),
                    payload_scalar_parameters:
                        crate::descriptors::descriptor_results::FlatIdMap::new(),
                    scalar_payload_reads: Default::default(),
                    payload_edge_predicates: Default::default(),
                    payload_scalar_bindings: Default::default(),
                    scalar_payload_writes: Default::default(),
                    payload_invalidations: Default::default(),
                    private_storage: Default::default(),
                    unresolved_contents_writes: Default::default(),
                    indexed_call_storage: Default::default(),
                    storage_derivations: Default::default(),
                    calls: Default::default(),
                    normal_exits: vec![entry],
                }
            };
        let make_step = |definitions: Vec<DescriptorLocation>| DescriptorFlowStep {
            definitions,
            successors: Vec::<DescriptorFlowEdge>::new(),
            ..Default::default()
        };

        let place = PlaceId::new(1).unwrap();

        // 1. Whole owned ByteSequence parameter definition produces no caller-visible write.
        let mut owned_bytes_param = make_machine(
            MachineId::new(1).unwrap(),
            vec![DescriptorPlace {
                producer: None,
                place,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    structural_type: bytes_type_id,
                    access: StructuralAccess::Owned,
                },
            }],
            vec![(place, bytes_type_id)],
        );
        owned_bytes_param.flow.insert(
            owned_bytes_param.entry,
            make_step(vec![DescriptorLocation::whole(place)]),
        );

        // 2. MutableBorrow record writing a ByteSequence field resolves directly to that field.
        let field_loc = DescriptorLocation {
            root: place,
            path: vec![DescriptorPathSegment::Field(field_id)],
        };
        let mut mut_record_desc_field = make_machine(
            MachineId::new(2).unwrap(),
            vec![DescriptorPlace {
                producer: None,
                place,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    structural_type: wrapper_record_id,
                    access: StructuralAccess::MutableBorrow,
                },
            }],
            vec![(place, wrapper_record_id)],
        );
        mut_record_desc_field.flow.insert(
            mut_record_desc_field.entry,
            make_step(vec![field_loc.clone()]),
        );

        // 3. Negative: UnknownContents packet paths must fail closed to full inference.
        let unknown_contents_loc = DescriptorLocation {
            root: place,
            path: vec![
                DescriptorPathSegment::Field(field_id),
                DescriptorPathSegment::UnknownContents,
            ],
        };
        let mut local_unknown_contents = make_machine(
            MachineId::new(3).unwrap(),
            vec![DescriptorPlace {
                producer: None,
                place,
                definition: DescriptorDefinition::Local,
            }],
            vec![(place, wrapper_record_id)],
        );
        local_unknown_contents.flow.insert(
            local_unknown_contents.entry,
            make_step(vec![unknown_contents_loc.clone()]),
        );

        // 4. Whole owned Arrival of ElementView produces no caller-visible write.
        let mut owned_view_arrival = make_machine(
            MachineId::new(4).unwrap(),
            vec![DescriptorPlace {
                producer: None,
                place,
                definition: DescriptorDefinition::Arrival {
                    access: StructuralAccess::Owned,
                },
            }],
            vec![(place, view_type_id)],
        );
        owned_view_arrival.flow.insert(
            owned_view_arrival.entry,
            make_step(vec![DescriptorLocation::whole(place)]),
        );

        // 5. Negative: borrowed arrival must fail closed to full inference.
        let mut borrowed_arrival = make_machine(
            MachineId::new(5).unwrap(),
            vec![DescriptorPlace {
                producer: None,
                place,
                definition: DescriptorDefinition::Arrival {
                    access: StructuralAccess::MutableBorrow,
                },
            }],
            vec![(place, plain_record_id)],
        );
        borrowed_arrival.flow.insert(
            borrowed_arrival.entry,
            make_step(vec![DescriptorLocation::whole(place)]),
        );

        // 6. Whole owned Reference parameter definition produces no caller-visible write.
        let mut owned_ref_param = make_machine(
            MachineId::new(6).unwrap(),
            vec![DescriptorPlace {
                producer: None,
                place,
                definition: DescriptorDefinition::Parameter {
                    position: 0,
                    structural_type: ref_type_id,
                    access: StructuralAccess::Owned,
                },
            }],
            vec![(place, ref_type_id)],
        );
        owned_ref_param.flow.insert(
            owned_ref_param.entry,
            make_step(vec![DescriptorLocation::whole(place)]),
        );

        let local = PlaceId::new(2).unwrap();
        let byte_store = |ordinal, target, incoming_type, access| {
            let mut body = make_machine(
                MachineId::new(ordinal).unwrap(),
                vec![
                    DescriptorPlace {
                        producer: None,
                        place,
                        definition: DescriptorDefinition::Parameter {
                            position: 0,
                            structural_type: incoming_type,
                            access,
                        },
                    },
                    DescriptorPlace {
                        producer: None,
                        place: local,
                        definition: DescriptorDefinition::Local,
                    },
                ],
                vec![(place, incoming_type), (local, buffer)],
            );
            let mut step = make_step(Vec::new());
            step.byte_write = Some(DescriptorContentsQuery::from_location(
                &DescriptorLocation::whole(target),
            ));
            body.flow.insert(body.entry, step);
            body.payload_invalidations.insert(body.entry, vec![None]);
            body
        };
        let graph = [
            owned_bytes_param,
            mut_record_desc_field,
            local_unknown_contents,
            owned_view_arrival,
            borrowed_arrival,
            owned_ref_param,
            byte_store(7, local, bytes_type_id, StructuralAccess::SharedBorrow),
            byte_store(8, place, buffer, StructuralAccess::MutableBorrow),
            byte_store(9, place, bytes_type_id, StructuralAccess::SharedBorrow),
        ];
        let mut dataflow = DescriptorDataflow::new(&types, &graph);

        for (index, expected) in [
            (0, Some(Vec::new())),
            (1, Some(vec![StorageWriteTarget::Storage(field_loc)])),
            (3, Some(Vec::new())),
            (5, Some(Vec::new())),
            (6, Some(Vec::new())),
        ] {
            let machine = &graph[index];
            let fast = dataflow.try_direct_storage_write_frame(machine, usize::MAX, 0);
            let full = dataflow.infer_write_frame(machine.id).unwrap();
            assert_eq!(fast, expected, "direct mismatch for {:?}", machine.id);
            assert_eq!(
                fast, full,
                "direct vs full parity mismatch for {:?}",
                machine.id
            );
        }
        assert_eq!(
            dataflow.infer_write_frame(graph[7].id).unwrap(),
            Some(vec![StorageWriteTarget::Storage(
                DescriptorLocation::whole(place)
            )])
        );
        for fallback_index in [2, 4, 7, 8] {
            assert_eq!(
                dataflow.try_direct_storage_write_frame(&graph[fallback_index], usize::MAX, 0),
                None,
                "expected fallback for {:?}",
                graph[fallback_index].id
            );
        }
    }

    #[test]
    fn opaque_callee_mutable_view_param_respects_access_view_argument_contents() {
        use crate::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
        use semantic_vocabulary::{BlockId, OperationId, StructuralTypeId};
        use terminal_psi::{
            StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
            TerminalIdentityIndex,
        };

        let plain_record_id = StructuralTypeId::new(1).unwrap();
        let view_type_id = StructuralTypeId::new(2).unwrap();
        let borrowing_opaque_id = StructuralTypeId::new(3).unwrap();
        let opaque_view_type_id = StructuralTypeId::new(4).unwrap();
        let make_decl = |id, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id,
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let types = [
            make_decl(
                plain_record_id,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                view_type_id,
                StructuralTypeShape::ElementView {
                    element: plain_record_id,
                    access: Some(StructuralAccess::MutableBorrow),
                },
            ),
            make_decl(
                borrowing_opaque_id,
                StructuralTypeShape::BorrowingOpaque {
                    lifetime_count: std::num::NonZeroU32::new(1).unwrap(),
                },
            ),
            make_decl(
                opaque_view_type_id,
                StructuralTypeShape::ElementView {
                    element: borrowing_opaque_id,
                    access: Some(StructuralAccess::MutableBorrow),
                },
            ),
        ];

        let make_machine =
            |id, places: Vec<DescriptorPlace>, place_types: Vec<(PlaceId, StructuralTypeId)>| {
                let entry = (BlockId::new(1).unwrap(), 0);
                let mut place_type_map = crate::descriptors::descriptor_results::FlatIdMap::new();
                for (place, structural_type) in place_types {
                    place_type_map.insert(place, structural_type);
                }
                let mut private_storage =
                    crate::descriptors::descriptor_results::PrivateStorage::default();
                private_storage.typed_memory = true;
                private_storage.no_native_write_reach = true;
                DescriptorMachine {
                    id,
                    returns: None,
                    places,
                    place_types: place_type_map,
                    entry,
                    flow: Default::default(),
                    case_constructors: Default::default(),
                    zeroed_case_roots: Default::default(),
                    case_successors: Default::default(),
                    originations: Default::default(),
                    projections: Default::default(),
                    contents_queries: Default::default(),
                    contents_transfers: Default::default(),
                    payload_producers: Default::default(),
                    payload_entry_predicates: None,
                    unsigned_index_literals: Vec::new(),
                    payload_scalar_definitions: Default::default(),
                    payload_scalar_postconditions: Default::default(),
                    payload_scalar_parameters:
                        crate::descriptors::descriptor_results::FlatIdMap::new(),
                    scalar_payload_reads: Default::default(),
                    payload_edge_predicates: Default::default(),
                    payload_scalar_bindings: Default::default(),
                    scalar_payload_writes: Default::default(),
                    payload_invalidations: Default::default(),
                    private_storage,
                    unresolved_contents_writes: Default::default(),
                    indexed_call_storage: Default::default(),
                    storage_derivations: Default::default(),
                    calls: Default::default(),
                    normal_exits: vec![entry],
                }
            };
        let make_step = |targets: &[DescriptorPosition]| DescriptorFlowStep {
            definitions: Vec::new(),
            successors: targets
                .iter()
                .copied()
                .map(|target| DescriptorFlowEdge {
                    borrowed_header_ends: std::sync::Arc::from([]),
                    target,
                    edge: None,
                    effects: Vec::new(),
                    definitions: Vec::new(),
                    parameters: Vec::new(),
                    bindings: Vec::new(),
                })
                .collect(),
            ..Default::default()
        };

        let view_place = PlaceId::new(1).unwrap();
        let opaque_callee_id = MachineId::new(1).unwrap();
        let caller_with_view_id = MachineId::new(2).unwrap();
        let caller_without_contents_id = MachineId::new(3).unwrap();
        let opaque_shape_callee_id = MachineId::new(4).unwrap();
        let caller_opaque_with_view_id = MachineId::new(5).unwrap();
        let caller_opaque_without_contents_id = MachineId::new(6).unwrap();

        let make_opaque_callee = |id, param_type| {
            let mut callee = make_machine(
                id,
                vec![DescriptorPlace {
                    producer: None,
                    place: view_place,
                    definition: DescriptorDefinition::Parameter {
                        position: 0,
                        structural_type: param_type,
                        access: StructuralAccess::MutableBorrow,
                    },
                }],
                vec![(view_place, param_type)],
            );
            callee.flow.insert(callee.entry, make_step(&[]));
            callee
                .insert_call(
                    callee.entry,
                    DescriptorInvocation {
                        native_address_arguments: Vec::new(),
                        scalar_arguments: Vec::new(),
                        owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                        target: DescriptorInvocationTarget::Provider {
                            results: Vec::new(),
                            effects: Vec::new(),
                            invalidates_contents: true,
                            write_effect: ProviderWriteEffect::Opaque,
                        },
                        arguments: Vec::new(),
                        argument_contents: Vec::new(),
                        result: None,
                    },
                )
                .unwrap();
            callee
        };

        let opaque_callee = make_opaque_callee(opaque_callee_id, view_type_id);
        let opaque_shape_callee = make_opaque_callee(opaque_shape_callee_id, opaque_view_type_id);

        let make_caller = |id, callee_id, param_type, include_contents: bool| {
            let mut caller = make_machine(
                id,
                vec![DescriptorPlace {
                    producer: None,
                    place: view_place,
                    definition: DescriptorDefinition::Parameter {
                        position: 0,
                        structural_type: param_type,
                        access: StructuralAccess::SharedBorrow,
                    },
                }],
                vec![(view_place, param_type)],
            );
            let call_pos = (caller.entry.0, 1);
            caller.normal_exits = vec![call_pos];
            caller.flow.insert(caller.entry, make_step(&[call_pos]));
            caller.flow.insert(call_pos, make_step(&[]));
            caller.originations.insert(
                caller.entry,
                vec![(
                    DescriptorLocation::whole(view_place),
                    DescriptorCallOrigin::Argument {
                        source: view_place,
                        projection: Projection::new(&[]).into_resident_extent_view(),
                    },
                )],
            );
            caller
                .insert_call(
                    call_pos,
                    DescriptorInvocation {
                        native_address_arguments: Vec::new(),
                        scalar_arguments: Vec::new(),
                        owner: DescriptorInvocationOwner::Operation(OperationId::new(2).unwrap()),
                        target: DescriptorInvocationTarget::Machine(callee_id),
                        arguments: vec![Some(DescriptorLocation::whole(view_place))],
                        argument_contents: vec![include_contents.then(|| {
                            DescriptorContentsQuery::from_location(&DescriptorLocation::whole(
                                view_place,
                            ))
                        })],
                        result: None,
                    },
                )
                .unwrap();
            caller
        };

        let caller_with_view =
            make_caller(caller_with_view_id, opaque_callee_id, view_type_id, true);
        let caller_without_contents = make_caller(
            caller_without_contents_id,
            opaque_callee_id,
            view_type_id,
            false,
        );
        let caller_opaque_with_view = make_caller(
            caller_opaque_with_view_id,
            opaque_shape_callee_id,
            opaque_view_type_id,
            true,
        );
        let caller_opaque_without_contents = make_caller(
            caller_opaque_without_contents_id,
            opaque_shape_callee_id,
            opaque_view_type_id,
            false,
        );
        let graph = [
            opaque_callee,
            caller_with_view,
            caller_without_contents,
            opaque_shape_callee,
            caller_opaque_with_view,
            caller_opaque_without_contents,
        ];
        let mut dataflow = DescriptorDataflow::new(&types, &graph);
        dataflow.prepare_write_frame(opaque_callee_id).unwrap();
        dataflow
            .prepare_write_frame(opaque_shape_callee_id)
            .unwrap();
        assert!(
            dataflow
                .cached_write_frame(opaque_callee_id)
                .is_some_and(|frame| frame.is_none())
        );
        assert!(
            dataflow
                .cached_write_frame(opaque_shape_callee_id)
                .is_some_and(|frame| frame.is_none())
        );

        let call_pos = (graph[1].entry.0, 1);
        let call_step = graph[1].flow.get(&call_pos).unwrap();
        assert!(!dataflow.row_forces_opaque_write_frame(&graph[1], call_pos, call_step));
        assert_eq!(
            dataflow
                .write_targets(caller_with_view_id, call_pos)
                .unwrap(),
            Some(Vec::new())
        );

        // Plain-owned ElementView parameters resolve through the view write ceiling even
        // when `argument_contents` is omitted: element writes resolve to external resident
        // memory and the mutable view slot itself stays in the write target list.
        let view_without_contents_step = graph[2].flow.get(&call_pos).unwrap();
        assert!(!dataflow.row_forces_opaque_write_frame(
            &graph[2],
            call_pos,
            view_without_contents_step
        ));
        assert_eq!(
            dataflow
                .write_targets(caller_without_contents_id, call_pos)
                .unwrap(),
            Some(vec![StorageWriteTarget::Storage(
                DescriptorLocation::whole(view_place),
            )])
        );

        // Opaque non-plain mutable borrow parameters still require `argument_contents` to
        // prove access-view provenance and fail closed when omitted.
        let opaque_with_view_step = graph[4].flow.get(&call_pos).unwrap();
        assert!(!dataflow.row_forces_opaque_write_frame(
            &graph[4],
            call_pos,
            opaque_with_view_step
        ));
        assert_eq!(
            dataflow
                .write_targets(caller_opaque_with_view_id, call_pos)
                .unwrap(),
            Some(Vec::new())
        );

        let opaque_without_contents_step = graph[5].flow.get(&call_pos).unwrap();
        assert!(dataflow.row_forces_opaque_write_frame(
            &graph[5],
            call_pos,
            opaque_without_contents_step
        ));
        assert_eq!(
            dataflow
                .write_targets(caller_opaque_without_contents_id, call_pos)
                .unwrap(),
            None
        );
    }

    #[test]
    fn owned_record_with_shared_byte_view_stays_write_free_while_mutable_byte_view_fails_closed() {
        use crate::descriptor_lifetimes::{DescriptorFlowEdge, DescriptorFlowStep};
        use semantic_vocabulary::{
            BlockId, OperationId, PlaceId, StructuralFieldId, StructuralTypeId,
        };
        use terminal_psi::{
            BindingRelevance, ByteSequenceCarrier, StructuralAccess, StructuralFieldDeclaration,
            StructuralFieldType, StructuralMultiplicity, StructuralRecordStorage,
            StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
        };

        let shared_bytes_id = StructuralTypeId::new(1).unwrap();
        let mutable_bytes_id = StructuralTypeId::new(2).unwrap();
        let readonly_record_id = StructuralTypeId::new(3).unwrap();
        let writable_record_id = StructuralTypeId::new(4).unwrap();

        let make_decl =
            |id: StructuralTypeId, has_erased_lifetimes: bool, shape: StructuralTypeShape| {
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    id,
                    identity: TerminalIdentityIndex::ABSENT,
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Affine,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes,
                    nominal_cleanup: None,
                    shape,
                    scalar_restriction: None,
                    requires: Vec::new(),
                }
            };
        let make_field =
            |field_index: u32, structural_type: StructuralTypeId| StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: StructuralFieldId::new(u64::from(field_index)).unwrap(),
                identity: TerminalIdentityIndex(field_index),
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Structural(structural_type),
                storage: None,
            };

        let types = [
            make_decl(
                shared_bytes_id,
                false,
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }),
            ),
            make_decl(
                mutable_bytes_id,
                false,
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
            ),
            make_decl(
                readonly_record_id,
                true,
                StructuralTypeShape::Record {
                    fields: vec![make_field(1, shared_bytes_id)],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                writable_record_id,
                true,
                StructuralTypeShape::Record {
                    fields: vec![make_field(2, mutable_bytes_id)],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];

        let make_machine =
            |id, places: Vec<DescriptorPlace>, place_types: Vec<(PlaceId, StructuralTypeId)>| {
                let entry = (BlockId::new(1).unwrap(), 0);
                let mut place_type_map = crate::descriptors::descriptor_results::FlatIdMap::new();
                for (place, structural_type) in place_types {
                    place_type_map.insert(place, structural_type);
                }
                let mut private_storage =
                    crate::descriptors::descriptor_results::PrivateStorage::default();
                private_storage.typed_memory = true;
                private_storage.no_native_write_reach = true;
                DescriptorMachine {
                    id,
                    returns: None,
                    places,
                    place_types: place_type_map,
                    entry,
                    flow: Default::default(),
                    case_constructors: Default::default(),
                    zeroed_case_roots: Default::default(),
                    case_successors: Default::default(),
                    originations: Default::default(),
                    projections: Default::default(),
                    contents_queries: Default::default(),
                    contents_transfers: Default::default(),
                    payload_producers: Default::default(),
                    payload_entry_predicates: None,
                    unsigned_index_literals: Vec::new(),
                    payload_scalar_definitions: Default::default(),
                    payload_scalar_postconditions: Default::default(),
                    payload_scalar_parameters:
                        crate::descriptors::descriptor_results::FlatIdMap::new(),
                    scalar_payload_reads: Default::default(),
                    payload_edge_predicates: Default::default(),
                    payload_scalar_bindings: Default::default(),
                    scalar_payload_writes: Default::default(),
                    payload_invalidations: Default::default(),
                    private_storage,
                    unresolved_contents_writes: Default::default(),
                    indexed_call_storage: Default::default(),
                    storage_derivations: Default::default(),
                    calls: Default::default(),
                    normal_exits: vec![entry],
                }
            };
        let make_step = |targets: &[DescriptorPosition]| DescriptorFlowStep {
            definitions: Vec::new(),
            successors: targets
                .iter()
                .copied()
                .map(|target| DescriptorFlowEdge {
                    borrowed_header_ends: std::sync::Arc::from([]),
                    target,
                    edge: None,
                    effects: Vec::new(),
                    definitions: Vec::new(),
                    parameters: Vec::new(),
                    bindings: Vec::new(),
                })
                .collect(),
            ..Default::default()
        };

        let argument_place = PlaceId::new(1).unwrap();
        let readonly_callee_id = MachineId::new(1).unwrap();
        let readonly_caller_id = MachineId::new(2).unwrap();
        let writable_callee_id = MachineId::new(3).unwrap();
        let writable_caller_id = MachineId::new(4).unwrap();

        let make_opaque_owned_callee = |id, parameter_type| {
            let mut callee = make_machine(
                id,
                vec![DescriptorPlace {
                    producer: None,
                    place: argument_place,
                    definition: DescriptorDefinition::Parameter {
                        position: 0,
                        structural_type: parameter_type,
                        access: StructuralAccess::Owned,
                    },
                }],
                vec![(argument_place, parameter_type)],
            );
            callee.flow.insert(callee.entry, make_step(&[]));
            callee
                .insert_call(
                    callee.entry,
                    DescriptorInvocation {
                        native_address_arguments: Vec::new(),
                        scalar_arguments: Vec::new(),
                        owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
                        target: DescriptorInvocationTarget::Provider {
                            results: Vec::new(),
                            effects: Vec::new(),
                            invalidates_contents: true,
                            write_effect: ProviderWriteEffect::Opaque,
                        },
                        arguments: Vec::new(),
                        argument_contents: Vec::new(),
                        result: None,
                    },
                )
                .unwrap();
            callee
        };

        let make_caller = |id, callee_id, parameter_type| {
            let mut caller = make_machine(
                id,
                vec![DescriptorPlace {
                    producer: None,
                    place: argument_place,
                    definition: DescriptorDefinition::Parameter {
                        position: 0,
                        structural_type: parameter_type,
                        access: StructuralAccess::Owned,
                    },
                }],
                vec![(argument_place, parameter_type)],
            );
            let call_position = (caller.entry.0, 1);
            caller.normal_exits = vec![call_position];
            caller
                .flow
                .insert(caller.entry, make_step(&[call_position]));
            caller.flow.insert(call_position, make_step(&[]));
            caller
                .insert_call(
                    call_position,
                    DescriptorInvocation {
                        native_address_arguments: Vec::new(),
                        scalar_arguments: Vec::new(),
                        owner: DescriptorInvocationOwner::Operation(OperationId::new(2).unwrap()),
                        target: DescriptorInvocationTarget::Machine(callee_id),
                        arguments: vec![Some(DescriptorLocation::whole(argument_place))],
                        argument_contents: vec![None],
                        result: None,
                    },
                )
                .unwrap();
            caller
        };

        let graph = [
            make_opaque_owned_callee(readonly_callee_id, readonly_record_id),
            make_caller(readonly_caller_id, readonly_callee_id, readonly_record_id),
            make_opaque_owned_callee(writable_callee_id, writable_record_id),
            make_caller(writable_caller_id, writable_callee_id, writable_record_id),
        ];
        let mut dataflow = DescriptorDataflow::new(&types, &graph);
        dataflow.prepare_write_frame(readonly_callee_id).unwrap();
        dataflow.prepare_write_frame(writable_callee_id).unwrap();

        let call_position = (graph[1].entry.0, 1);
        let readonly_call_step = graph[1].flow.get(&call_position).unwrap();
        assert!(!dataflow.row_forces_opaque_write_frame(
            &graph[1],
            call_position,
            readonly_call_step
        ));
        assert_eq!(
            dataflow
                .write_targets(readonly_caller_id, call_position)
                .unwrap(),
            Some(Vec::new())
        );

        let writable_call_step = graph[3].flow.get(&call_position).unwrap();
        assert!(dataflow.row_forces_opaque_write_frame(
            &graph[3],
            call_position,
            writable_call_step
        ));
        assert_eq!(
            dataflow
                .write_targets(writable_caller_id, call_position)
                .unwrap(),
            None
        );
    }
}
