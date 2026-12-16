use crate::boundary::results::TerminalExecutionResult;
use crate::boundary::structural_inputs::byte_arrays::storage::{ArrayStorage, ArrayStorageHome};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::execution::{CleanupContinuation, SuspendedCallResult, TerminalExecution};
use crate::engine::terminators::block_bindings::BlockBindings;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use std::ops::Range;
use terminal_psi::{ReferenceOriginProjection, StructuralPathSegment};

#[derive(Clone, PartialEq, Eq)]
enum Region {
    Subtree(StructuralRuntimePlace),
    Projection {
        root: StructuralRuntimePlace,
        path: Vec<ReferenceOriginProjection>,
    },
    Elements {
        collection: StructuralRuntimePlace,
        window: Range<usize>,
        path: Vec<ReferenceOriginProjection>,
    },
}

impl Region {
    fn root(&self) -> &StructuralRuntimePlace {
        match self {
            Self::Subtree(root) | Self::Projection { root, .. } => root,
            Self::Elements { collection, .. } => collection,
        }
    }

    fn may_retain_field_parent(&self, parent: &StructuralRuntimePlace) -> bool {
        let root = self.root();
        root.opaque_identity == parent.opaque_identity
            && (root.path.starts_with(&parent.path) || self.selected_suffix(parent).is_some())
    }

    fn selected_suffix<'region>(
        &'region self,
        place: &StructuralRuntimePlace,
    ) -> Option<&'region [ReferenceOriginProjection]> {
        let root = self.root();
        if place.opaque_identity != root.opaque_identity {
            return None;
        }
        let mut storage = place.path.strip_prefix(root.path.as_slice())?;
        let path = match self {
            Self::Subtree(_) => return Some(&[]),
            Self::Projection { path, .. } => path,
            Self::Elements { window, path, .. } => {
                let (StructuralPathSegment::FixedIndex(index), suffix) = storage.split_first()?
                else {
                    return None;
                };
                if !usize::try_from(*index).is_ok_and(|index| window.contains(&index)) {
                    return None;
                }
                storage = suffix;
                path
            }
        };
        let mut projection = path.as_slice();
        loop {
            let Some((selected, remaining)) = projection.split_first() else {
                return Some(&[]);
            };
            let Some((actual, suffix)) = storage.split_first() else {
                return Some(projection);
            };
            let matches = match selected {
                ReferenceOriginProjection::Exact(selected) => selected == actual,
                ReferenceOriginProjection::Element => {
                    matches!(actual, StructuralPathSegment::FixedIndex(_))
                }
            };
            if !matches {
                return None;
            }
            projection = remaining;
            storage = suffix;
        }
    }
}

#[derive(Default)]
pub(crate) struct RetainedStorage {
    regions: Vec<Region>,
    frame_arrays: Vec<(usize, semantic_vocabulary::PlaceId)>,
}

impl RetainedStorage {
    pub(crate) fn frame_array(&mut self, depth: usize, place: semantic_vocabulary::PlaceId) {
        if !self.frame_arrays.contains(&(depth, place)) {
            self.frame_arrays.push((depth, place));
        }
    }

    pub(crate) fn primitive_home(
        &mut self,
        home: crate::storage::primitive_storage::PrimitiveStorageHome,
    ) {
        let (depth, place, _) = home.scalar_array_frame();
        self.frame_array(depth, place);
    }

    pub(crate) fn array_storage(&mut self, array: &ArrayStorage) {
        if let ArrayStorageHome::Frame { depth, place, .. } = array.home {
            self.frame_array(depth, place);
        }
        self.place(array.referent.clone());
    }

    pub(crate) fn primitive_endpoint(&mut self, endpoint: &PrimitiveStorageEndpoint) {
        use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
        match endpoint {
            PrimitiveStorageEndpoint::RepresentationByte(byte) => byte.view.retain_storage(self),
            PrimitiveStorageEndpoint::Projection { fragments, .. } => {
                for fragment in fragments {
                    self.primitive_endpoint(&fragment.storage.endpoint);
                }
            }
            PrimitiveStorageEndpoint::Scalar(home)
            | PrimitiveStorageEndpoint::CaseTagByte { home, .. } => self.place(home.clone()),
            PrimitiveStorageEndpoint::ScalarField(field) => self.place(field.parent.clone()),
            PrimitiveStorageEndpoint::OwnedArrayElement { home, .. } => self.primitive_home(*home),
            PrimitiveStorageEndpoint::ArrayElement { array, .. } => self.array_storage(array),
            _ => {}
        }
    }

    pub(crate) fn byte_binding(&mut self, binding: &ByteSequenceBinding) {
        use crate::storage::byte_sequences::binding::ByteSequenceBinding;
        match binding {
            ByteSequenceBinding::MutableArray { array, .. } => self.array_storage(array),
            ByteSequenceBinding::Representation(view) => view.retain_storage(self),
            ByteSequenceBinding::Immutable(bytes) => {
                if let Some(original) = bytes.original_array() {
                    self.array_storage(&original.array);
                }
            }
            _ => {}
        }
    }

    fn insert(&mut self, region: Region) {
        if !self.regions.contains(&region) {
            self.regions.push(region);
        }
    }

    pub(crate) fn value(&mut self, value: &TerminalStructuralValue) {
        self.place(StructuralRuntimePlace::from(value));
    }

    fn place(&mut self, place: StructuralRuntimePlace) {
        self.insert(Region::Subtree(place));
    }

    pub(crate) fn projection(
        &mut self,
        value: &TerminalStructuralValue,
        path: &[ReferenceOriginProjection],
    ) {
        if path.is_empty() {
            self.value(value);
        } else {
            self.insert(Region::Projection {
                root: StructuralRuntimePlace::from(value),
                path: path.to_vec(),
            });
        }
    }

    pub(crate) fn elements(
        &mut self,
        collection: &TerminalStructuralValue,
        window: Range<usize>,
        path: &[ReferenceOriginProjection],
    ) {
        self.insert(Region::Elements {
            collection: StructuralRuntimePlace::from(collection),
            window,
            path: path.to_vec(),
        });
    }

    pub(crate) fn aggregate_backing(
        &mut self,
        backing: &crate::storage::reference::AggregateBacking,
    ) {
        self.value(&backing.value);
        if let Some(home) = &backing.collection_home {
            self.primitive_home(home.storage);
        }
        if let Some(loan) = &backing.array_loan {
            loan.retain_storage(self);
        }
        if let Some(region) = &backing.byte_region {
            self.primitive_endpoint(&region.endpoint);
        }
    }

    pub(crate) fn reference(&mut self, reference: &crate::storage::reference::ReferenceReferent) {
        self.value(&reference.view);
        if let Some(loan) = &reference.primitive_loan {
            self.primitive_endpoint(&loan.storage.endpoint);
        }
        if let Some(region) = &reference.byte_region {
            self.primitive_endpoint(&region.endpoint);
        }
        if let Some(binding) = &reference.byte_owner {
            self.byte_binding(binding);
        }
        if let Some(view) = &reference.collection_loan {
            view.retain_storage(self);
        }
    }

    fn continuation(&mut self, continuation: &CleanupContinuation) {
        match continuation {
            CleanupContinuation::Return(returned) => {
                if let TerminalExecutionResult::Structural(value) = &returned.value {
                    self.value(&value.value);
                }
                if let Some(binding) = &returned.byte_sequence {
                    self.byte_binding(binding);
                }
                if let Some(view) = &returned.element_view {
                    view.retain_storage(self);
                }
            }
            CleanupContinuation::Successor { bindings, .. } => bindings.retain_storage(self),
        }
    }

    pub(crate) fn retained_identities(&self) -> crate::SortedIdSet<u64> {
        self.regions
            .iter()
            .map(|region| region.root().opaque_identity)
            .collect()
    }

    fn reference_is_retained(&self, place: &StructuralRuntimePlace) -> bool {
        self.regions
            .iter()
            .any(|region| region.selected_suffix(place).is_some_and(<[_]>::is_empty))
    }

    fn view_is_retained(&self, place: &StructuralRuntimePlace) -> bool {
        self.regions.iter().any(|region| {
            region.selected_suffix(place).is_some_and(|suffix| {
                suffix.is_empty()
                    || matches!(
                        suffix.first(),
                        Some(
                            ReferenceOriginProjection::Element
                                | ReferenceOriginProjection::Exact(
                                    StructuralPathSegment::FixedIndex(_)
                                )
                        )
                    )
            })
        })
    }
}

impl TerminalExecution<'_> {
    fn descriptor_cells_exist(&self, root: &StructuralRuntimePlace) -> bool {
        (!self.reference_referents.is_empty()
            && super::cells(&self.reference_referents, root)
                .next()
                .is_some())
            || (!self.structural_element_view_fields.is_empty()
                && super::cells(&self.structural_element_view_fields, root)
                    .next()
                    .is_some())
            || self.contains_resident_cells(root)
    }

    pub(crate) fn contains_resident_cells(&self, root: &StructuralRuntimePlace) -> bool {
        (self.structural_primitive_storage.may_have_residents()
            && super::cells(&self.structural_primitive_storage, root).any(|(_, cell)| {
                matches!(
                    cell,
                    crate::storage::scalar_storage::ScalarCell::Resident { .. }
                )
            }))
            || (self.structural_scalar_fields.may_have_residents()
                && super::cells(&self.structural_scalar_fields, root).any(|(_, cell)| {
                    matches!(
                        cell,
                        crate::storage::scalar_storage::ScalarCell::Resident { .. }
                    )
                }))
            || (!self.structural_byte_storage.is_empty()
                && super::cells(&self.structural_byte_storage, root)
                    .any(|(_, array)| array.has_residents()))
    }

    pub(crate) fn queue_retired_descriptor_home(&mut self, root: StructuralRuntimePlace) {
        if self.descriptor_cells_exist(&root) && !self.retired_descriptor_homes.contains(&root) {
            self.retired_descriptor_homes.push(root);
            self.retired_storage_dirty = true;
        }
    }

    pub(crate) fn collect_retired_descriptor_storage(
        &mut self,
        continuation: Option<&CleanupContinuation>,
    ) {
        self.collect_retired_storage(continuation, None);
    }

    pub(crate) fn collect_retired_successor_storage(&mut self, bindings: &BlockBindings) {
        self.collect_retired_storage(None, Some(bindings));
    }

    pub(crate) fn trace_retained_storage(
        &self,
        continuation: Option<&CleanupContinuation>,
        bindings: Option<&BlockBindings>,
    ) -> RetainedStorage {
        macro_rules! retain_frame {
            ($retained:expr, $frame:expr) => {{
                for value in $frame
                    .structural_values
                    .values()
                    .chain($frame.linear_homes.values())
                {
                    $retained.value(value);
                }
                for (place, backing) in &$frame.aggregate_argument_backings {
                    if $frame.structural_values.contains_key(place) {
                        $retained.aggregate_backing(backing);
                    }
                }
                for occurrence in $frame.access_view_occurrences.values() {
                    $retained.place(occurrence.referent.clone());
                }
                for (place, view) in &$frame.element_view_values {
                    if $frame.structural_values.contains_key(place) {
                        view.retain_storage(&mut $retained);
                    }
                }
                for (place, loan) in &$frame.primitive_loan_values {
                    if $frame.structural_values.contains_key(place) {
                        $retained.primitive_endpoint(&loan.storage.endpoint);
                    }
                }
                for (place, binding) in &$frame.byte_sequence_values {
                    if $frame.structural_values.contains_key(place) {
                        $retained.byte_binding(binding);
                    }
                }
            }};
        }
        let mut retained = RetainedStorage::default();
        self.owned_activations.retain_storage(&mut retained);
        if let Some(control) = &self.owned_step {
            control.retain_storage(&mut retained);
        }
        retain_frame!(retained, self);
        for original in &self.private_entry_ram {
            retained.value(&original.allocation);
        }
        for (_, _, value) in &self.borrowed_entry_storage {
            retained.value(value);
        }
        if let Some(binding) = &self.returned_byte_sequence {
            retained.byte_binding(binding);
        }
        if let Some(view) = &self.returned_element_view {
            view.retain_storage(&mut retained);
        }
        for frame in self.call_stack.values() {
            retain_frame!(retained, frame);
            match &frame.result {
                SuspendedCallResult::Structural {
                    expected_reference_backings,
                    ..
                } => {
                    for backing in expected_reference_backings.iter().flatten() {
                        backing.retain_storage(&mut retained);
                    }
                }
                SuspendedCallResult::OwnedCleanups { continuation, .. } => {
                    retained.continuation(continuation);
                }
                _ => {}
            }
        }
        if let Some(continuation) = continuation {
            retained.continuation(continuation);
        }
        if let Some(bindings) = bindings {
            bindings.retain_storage(&mut retained);
        }
        if let Some(TerminalExecutionResult::Structural(value)) = &self.result {
            retained.value(&value.value);
            if let Some(home) = &value.observation_home {
                retained.place(home.clone());
            }
        }

        let mut cursor = 0;
        while let Some(region) = retained.regions.get(cursor).cloned() {
            cursor += 1;
            if !self.reference_referents.is_empty() {
                for (carrier, reference) in super::cells(&self.reference_referents, region.root()) {
                    if region.selected_suffix(carrier).is_some_and(<[_]>::is_empty) {
                        retained.reference(reference);
                    }
                }
            }
            if !self.structural_byte_sequence_fields.is_empty() {
                let field_namespace = <StructuralRuntimePlace as super::StorageKey>::identity_start(
                    region.root().opaque_identity,
                );
                for (field, binding) in
                    super::cells(&self.structural_byte_sequence_fields, &field_namespace)
                {
                    if region.may_retain_field_parent(&field.parent) {
                        retained.byte_binding(binding);
                    }
                }
            }
            if !self.structural_byte_descriptors.is_empty() {
                for (carrier, binding) in
                    super::cells(&self.structural_byte_descriptors, region.root())
                {
                    if region.selected_suffix(carrier).is_some_and(<[_]>::is_empty) {
                        retained.byte_binding(binding);
                    }
                }
            }
            if !self.structural_element_view_fields.is_empty() {
                for (carrier, view) in
                    super::cells(&self.structural_element_view_fields, region.root())
                {
                    if let Some(suffix) = region.selected_suffix(carrier) {
                        view.retain_projection_storage(&mut retained, suffix);
                    }
                }
            }
            if !self.provider_storage.descriptors.is_empty() {
                for (_, binding) in super::cells(&self.provider_storage.descriptors, region.root())
                {
                    if binding.resident != arena::Handle::default()
                        && let crate::storage_providers::ResidentStorageSlot::PlainElements {
                            elements,
                            ..
                        } = self.provider_storage.residents.get(binding.resident)
                    {
                        for position in 0..elements.len() {
                            if let Some(element) = elements.element(position) {
                                retained.value(element);
                            }
                        }
                    }
                }
            }
        }
        retained
    }

    fn collect_retired_storage(
        &mut self,
        continuation: Option<&CleanupContinuation>,
        bindings: Option<&BlockBindings>,
    ) {
        fn matching_keys<K: super::StorageKey, V>(
            map: &impl std::borrow::Borrow<std::collections::BTreeMap<K, V>>,
            root: &StructuralRuntimePlace,
            mut pred: impl FnMut(&K, &V) -> bool,
        ) -> Vec<K> {
            super::cells(map, root)
                .filter(|(k, v)| pred(k, v))
                .map(|(key, _)| key.clone())
                .collect()
        }
        let has_retired_arrays = self.scalar_array_values.has_retired()
            || self
                .call_stack
                .values()
                .any(|frame| frame.scalar_array_values.has_retired());
        if self.retired_descriptor_homes.is_empty() && !has_retired_arrays {
            self.retired_storage_dirty = false;
            return;
        }
        self.retired_descriptor_homes = std::mem::take(&mut self.retired_descriptor_homes)
            .into_iter()
            .filter(|root| self.descriptor_cells_exist(root))
            .collect();
        if self.retired_descriptor_homes.is_empty() && !has_retired_arrays {
            self.retired_storage_dirty = false;
            return;
        }
        let retained = self.trace_retained_storage(continuation, bindings);
        if has_retired_arrays {
            let current_depth = self.call_stack.current();
            if self.scalar_array_values.has_retired() {
                self.scalar_array_values.collect_retired(|place| {
                    retained.frame_arrays.contains(&(current_depth, place))
                });
            }
            for (depth, frame) in self.call_stack.stored_mut() {
                if frame.scalar_array_values.has_retired() {
                    frame
                        .scalar_array_values
                        .collect_retired(|place| retained.frame_arrays.contains(&(depth, place)));
                }
            }
        }
        let candidates = std::mem::take(&mut self.retired_descriptor_homes);
        let retained_identities = (!candidates.is_empty()).then(|| retained.retained_identities());
        for root in candidates {
            if !self.reference_referents.is_empty() {
                for carrier in matching_keys(&self.reference_referents, &root, |carrier, _| {
                    !retained.reference_is_retained(carrier)
                }) {
                    self.reference_referents.remove(&carrier);
                }
            }
            if !self.structural_element_view_fields.is_empty() {
                for carrier in
                    matching_keys(&self.structural_element_view_fields, &root, |carrier, _| {
                        !retained.view_is_retained(carrier)
                    })
                {
                    self.structural_element_view_fields.remove(&carrier);
                }
            }
            // A materialized resident referent owns its cells even
            // though it has no local place. Keep the occurrence while
            // any carrier, reborrow or continuation reaches its identity.
            if !retained_identities
                .as_ref()
                .is_some_and(|ids| ids.contains(&root.opaque_identity))
            {
                let is_resident = |cell: &crate::storage::scalar_storage::ScalarCell| {
                    matches!(
                        cell,
                        crate::storage::scalar_storage::ScalarCell::Resident { .. }
                    )
                };
                if self.structural_primitive_storage.may_have_residents() {
                    for home in
                        matching_keys(&self.structural_primitive_storage, &root, |_, cell| {
                            is_resident(cell)
                        })
                    {
                        self.structural_primitive_storage.remove(&home);
                    }
                }
                if self.structural_scalar_fields.may_have_residents() {
                    for home in matching_keys(&self.structural_scalar_fields, &root, |_, cell| {
                        is_resident(cell)
                    }) {
                        self.structural_scalar_fields.remove(&home);
                    }
                }
                if !self.structural_byte_storage.is_empty() {
                    for home in matching_keys(&self.structural_byte_storage, &root, |_, array| {
                        array.has_residents()
                    }) {
                        self.structural_byte_storage.remove(&home);
                    }
                }
            }
            if self.descriptor_cells_exist(&root) {
                self.retired_descriptor_homes.push(root);
            }
        }
        self.retired_storage_dirty = false;
    }
}
