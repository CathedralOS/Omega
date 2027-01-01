// Byte-layout element views (`RepresentationView`) that encode and decode scalar leaves in little-endian order over byte arrays, immutable bytes, provider allocations, or typed element views.

use super::{ElementView, ElementViewBacking};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorage;
use crate::boundary::values::{
    StructuralRuntimePlace, TerminalScalarValue, TerminalStructuralValue,
};
use crate::engine::custody::resolve_single_structural_argument;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::{ByteSequenceView, binding::ByteSequenceBinding};
use semantic_vocabulary::{
    ClosedScalarType, IeeeFloatFormat, IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarType,
    StructuralTypeId,
};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralPathSegment, StructuralTypeShape,
};
use terminal_semantics::{RepresentationElementLayout, RepresentationScalarLeaf, ScalarViewValue};

type DecodedLeaf<'a> =
    Result<(&'a [StructuralPathSegment], TerminalScalarValue), TerminalInterpretError>;

pub(crate) struct RepresentationView {
    storage: ByteStorage,
    start: usize, // Byte offset within `storage`; `length` and `ElementView::window` count elements, not bytes.
    pub(crate) length: usize, // Element count reachable from `start` at stride `layout.size`.
    layout: RepresentationElementLayout,
}

impl RepresentationView {
    pub(crate) fn from_immutable_bytes(
        bytes: ByteSequenceView,
        layout: RepresentationElementLayout,
    ) -> Result<Self, TerminalInterpretError> {
        let stride = usize::try_from(layout.size).map_err(|_| malformed())?;
        let byte_len = bytes.bytes().len();
        if stride == 0 || !byte_len.is_multiple_of(stride) {
            return Err(malformed());
        }
        Ok(Self {
            storage: ByteStorage::Immutable(bytes),
            start: 0,
            length: byte_len / stride,
            layout,
        })
    }
}

enum ByteStorage {
    Empty,
    Array {
        storage: ArrayStorage,
        offset: usize,
    },
    Provider {
        allocation: arena::Handle<crate::storage_providers::ProviderStorageSlot>,
        offset: usize,
        length: usize,
    },
    Immutable(ByteSequenceView),
    Typed {
        source: ElementView,
        layout: RepresentationElementLayout,
    },
}

impl RepresentationView {
    /// The `u8` elements of a byte view's whole window, over its
    /// original array or its immutable bytes. A byte view whose
    /// storage is an owner or a field has no such window here.
    pub(crate) fn of_byte_binding(
        binding: &ByteSequenceBinding,
        length: usize,
        layout: RepresentationElementLayout,
    ) -> Result<Self, TerminalInterpretError> {
        if !is_single_unsigned_byte_layout(&layout) {
            return Err(malformed());
        }
        let storage = match binding {
            ByteSequenceBinding::MutableArray { array, offset, .. } => ByteStorage::Array {
                storage: array.clone(),
                offset: usize::try_from(*offset).map_err(|_| malformed())?,
            },
            ByteSequenceBinding::Immutable(bytes) => {
                if length > bytes.len() {
                    return Err(malformed());
                }
                ByteStorage::Immutable(bytes.clone())
            }
            ByteSequenceBinding::Representation(_)
            | ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableOwner { .. } => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "fixed-array reference to a byte view of an owner or a field",
                ));
            }
        };
        Ok(Self {
            storage,
            start: 0,
            length,
            layout,
        })
    }

    /// The storage of one byte element, for a view of single-byte
    /// elements over an array or immutable bytes.
    pub(crate) fn byte_endpoint(
        &self,
        element: usize,
    ) -> Result<
        (
            crate::storage::primitive_storage::PrimitiveStorageEndpoint,
            ScalarType,
        ),
        TerminalInterpretError,
    > {
        if !is_single_unsigned_byte_layout(&self.layout) {
            return Err(malformed());
        }
        let [leaf] = self.layout.leaves.as_slice() else {
            return Err(malformed());
        };
        if element >= self.length {
            return Err(malformed());
        }
        let index = self.start.checked_add(element).ok_or(malformed())?;
        let endpoint = match &self.storage {
            ByteStorage::Array { storage, offset } => {
                crate::storage::primitive_storage::PrimitiveStorageEndpoint::ArrayElement {
                    array: storage.clone(),
                    index: offset.checked_add(index).ok_or(malformed())?,
                }
            }
            ByteStorage::Immutable(bytes) => {
                crate::storage::primitive_storage::PrimitiveStorageEndpoint::ViewByte {
                    bytes: bytes.clone(),
                    index,
                }
            }
            ByteStorage::Typed { .. } | ByteStorage::Empty | ByteStorage::Provider { .. } => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "byte element storage of a typed representation view",
                ));
            }
        };
        Ok((endpoint, leaf.scalar_type))
    }

    /// The storage of one byte element within `view`, supporting arrays,
    /// immutable bytes, provider bytes, and read-only typed representation
    /// views.
    pub(crate) fn element_byte_endpoint(
        &self,
        view: &ElementView,
        element: usize,
        writing: bool,
    ) -> Result<
        (
            crate::storage::primitive_storage::PrimitiveStorageEndpoint,
            ScalarType,
        ),
        TerminalInterpretError,
    > {
        if !is_single_unsigned_byte_layout(&self.layout) {
            return Err(malformed());
        }
        let [leaf] = self.layout.leaves.as_slice() else {
            return Err(malformed());
        };
        if element >= self.length {
            return Err(malformed());
        }
        let index = self.start.checked_add(element).ok_or(malformed())?;
        let endpoint = match &self.storage {
            ByteStorage::Array { .. } | ByteStorage::Immutable(_) => {
                return self.byte_endpoint(element);
            }
            ByteStorage::Provider { offset, length, .. } => {
                provider_byte_slice_bounds(*offset, *length, index, 1)?;
                let view_index = element.checked_sub(view.window.start).ok_or(malformed())?;
                if view_index >= view.len() {
                    return Err(malformed());
                }
                if writing && view.access() != StructuralAccess::MutableBorrow {
                    return Err(malformed());
                }
                crate::storage::primitive_storage::PrimitiveStorageEndpoint::RepresentationByte(
                    crate::storage::primitive_storage::RepresentationByte {
                        view: std::sync::Arc::new(view.clone()),
                        index: view_index,
                    },
                )
            }
            ByteStorage::Typed { .. } if !writing => {
                let view_index = element.checked_sub(view.window.start).ok_or(malformed())?;
                if view_index >= view.len() {
                    return Err(malformed());
                }
                crate::storage::primitive_storage::PrimitiveStorageEndpoint::RepresentationByte(
                    crate::storage::primitive_storage::RepresentationByte {
                        view: std::sync::Arc::new(view.clone()),
                        index: view_index,
                    },
                )
            }
            ByteStorage::Typed { .. } | ByteStorage::Empty => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "byte element storage of a typed representation view",
                ));
            }
        };
        Ok((endpoint, leaf.scalar_type))
    }

    pub(crate) fn empty(layout: RepresentationElementLayout) -> Self {
        Self {
            storage: ByteStorage::Empty,
            start: 0,
            length: 0,
            layout,
        }
    }

    pub(crate) fn of_provider_bytes(
        allocation: arena::Handle<crate::storage_providers::ProviderStorageSlot>,
        offset: usize,
        byte_length: usize,
        layout: RepresentationElementLayout,
    ) -> Result<Self, TerminalInterpretError> {
        let stride = usize::try_from(layout.size).map_err(|_| malformed())?;
        if stride == 0 || !byte_length.is_multiple_of(stride) {
            return Err(malformed());
        }
        Ok(Self {
            storage: ByteStorage::Provider {
                allocation,
                offset,
                length: byte_length,
            },
            start: 0,
            length: byte_length / stride,
            layout,
        })
    }

    fn element_byte_offset(&self, element: usize, stride: usize) -> Option<usize> {
        self.start.checked_add(element.checked_mul(stride)?)
    }

    pub(crate) fn provider_byte_window(
        &self,
        view_window: std::ops::Range<usize>,
    ) -> Result<
        Option<(
            arena::Handle<crate::storage_providers::ProviderStorageSlot>,
            usize,
            usize,
        )>,
        TerminalInterpretError,
    > {
        match &self.storage {
            ByteStorage::Provider {
                allocation,
                offset,
                length,
            } => {
                let stride = usize::try_from(self.layout.size).map_err(|_| malformed())?;
                if stride == 0
                    || view_window.start > view_window.end
                    || view_window.end > self.length
                {
                    return Err(malformed());
                }
                let rel_start = self
                    .element_byte_offset(view_window.start, stride)
                    .ok_or(malformed())?;
                let rel_end = self
                    .element_byte_offset(view_window.end, stride)
                    .ok_or(malformed())?;
                if rel_end > *length || offset.checked_add(rel_end).is_none() {
                    return Err(malformed());
                }
                Ok(Some((
                    *allocation,
                    offset.checked_add(rel_start).ok_or(malformed())?,
                    rel_end - rel_start,
                )))
            }
            ByteStorage::Empty
            | ByteStorage::Array { .. }
            | ByteStorage::Immutable(_)
            | ByteStorage::Typed { .. } => Ok(None),
        }
    }

    pub(crate) fn retain_storage(
        &self,
        retained: &mut crate::storage::structural_storage::StorageLoans,
    ) {
        match &self.storage {
            ByteStorage::Array { storage, .. } => retained.array_storage(storage),
            ByteStorage::Typed { source, .. } => source.retain_storage(retained),
            ByteStorage::Empty | ByteStorage::Provider { .. } | ByteStorage::Immutable(_) => {}
        }
    }

    pub(crate) fn retained_bytes(&self) -> Option<&ByteSequenceView> {
        match &self.storage {
            ByteStorage::Immutable(view) => Some(view),
            ByteStorage::Empty | ByteStorage::Provider { .. } | ByteStorage::Array { .. } => None,
            ByteStorage::Typed { source, .. } => source.retained_bytes(),
        }
    }

    fn scalar_position<'a>(
        &'a self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        expected: ScalarType,
        closed_expected: ClosedScalarType,
    ) -> Result<(usize, &'a RepresentationScalarLeaf), TerminalInterpretError> {
        let mut matching = self
            .layout
            .leaves
            .iter()
            .filter(|leaf| leaf.scalar_type == expected && leaf.path == path);
        // Require a unique matching leaf so ambiguous layouts fail closed.
        let (Some(leaf), None) = (matching.next(), matching.next()) else {
            return Err(malformed());
        };
        Ok((
            self.leaf_position(view, index, leaf, closed_expected)?,
            leaf,
        ))
    }

    fn view_element_offset(
        &self,
        view: &ElementView,
        index: usize,
        stride: usize,
    ) -> Result<usize, TerminalInterpretError> {
        let element = view
            .window
            .start
            .checked_add(index)
            .filter(|element| *element < view.window.end && *element < self.length)
            .ok_or(malformed())?;
        self.element_byte_offset(element, stride).ok_or(malformed())
    }

    fn leaf_position(
        &self,
        view: &ElementView,
        index: usize,
        leaf: &RepresentationScalarLeaf,
        closed_expected: ClosedScalarType,
    ) -> Result<usize, TerminalInterpretError> {
        let stride = usize::try_from(self.layout.size).map_err(|_| malformed())?;
        let offset = usize::try_from(leaf.offset).map_err(|_| malformed())?;
        let width = scalar_width(closed_expected)?;
        if !offset.checked_add(width).is_some_and(|end| end <= stride) {
            return Err(malformed());
        }
        self.view_element_offset(view, index, stride)?
            .checked_add(offset)
            .ok_or(malformed())
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn representation_view(
        &mut self,
        source: &StructuralArgument,
        collection: StructuralTypeId,
        element: StructuralTypeId,
        start: usize,
        end: usize,
    ) -> Result<RepresentationView, TerminalInterpretError> {
        let types = self.structural_types();
        let extent = terminal_semantics::representation_byte_extent(types, collection)
            .and_then(|extent| usize::try_from(extent).ok())
            .ok_or(malformed())?;
        let layout =
            terminal_semantics::representation_element_layout(types, element).ok_or(malformed())?;
        let stride = usize::try_from(layout.size).map_err(|_| malformed())?;
        if start > end || end > extent || stride == 0 || !(end - start).is_multiple_of(stride) {
            return Err(malformed());
        }
        let storage = if matches!(
            self.structural_types()
                .get(&collection)
                .map(|row| &row.shape),
            Some(StructuralTypeShape::ByteSequence(_))
        ) {
            if !source.path.is_empty() {
                return Err(malformed());
            }
            let value = self.structural_value(source.place)?;
            if !value.qualifications.is_empty()
                || self.byte_sequence_length(source.place)? != extent as u64
            {
                return Err(malformed());
            }
            match self.byte_sequence_values.require(&source.place)? {
                binding @ ByteSequenceBinding::MutableArray { array, offset, .. } => {
                    binding.validate_mutable_referent(self, value)?;
                    ByteStorage::Array {
                        storage: array.clone(),
                        offset: usize::try_from(*offset).map_err(|_| malformed())?,
                    }
                }
                ByteSequenceBinding::Immutable(bytes)
                    if source.access == StructuralAccess::SharedBorrow =>
                {
                    ByteStorage::Immutable(bytes.clone())
                }
                ByteSequenceBinding::Representation(view)
                    if crate::storage::reference::access_covers(view.access(), source.access) =>
                {
                    let ElementViewBacking::Representation(rep) = &view.backing else {
                        return Err(malformed());
                    };
                    if let Some((allocation, offset, available_length)) =
                        rep.provider_byte_window(view.window.clone())?
                    {
                        checked_provider_window_storage(allocation, offset, available_length, end)?
                    } else if view.len() == 0 && end == 0 {
                        ByteStorage::Empty
                    } else {
                        return Err(malformed());
                    }
                }
                ByteSequenceBinding::Immutable(_)
                | ByteSequenceBinding::Representation(_)
                | ByteSequenceBinding::MutableField { .. }
                | ByteSequenceBinding::MutableOwner { .. } => return Err(malformed()),
            }
        } else {
            let mut cursor = self.local_structural_identities.cursor();
            let (root, home) = self.array_storage_root_staged(
                source.place,
                &mut cursor,
                &mut crate::storage::runtime_rows::DensePlaceRows::new_local(
                    self.local_account.as_ref(),
                ),
            )?;
            let values = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                self.local_account.as_ref(),
                [(source.place, root)],
            )?;
            let referent =
                resolve_single_structural_argument(&self.structural_types(), &values, source)?;
            if referent.structural_type != collection || !referent.qualifications.is_empty() {
                return Err(malformed());
            }
            let storage = ArrayStorage {
                referent: StructuralRuntimePlace::from(&referent),
                home,
            };
            if self.stored_byte_array_length(&storage)? != extent {
                return Err(malformed());
            }
            self.local_structural_identities.commit_cursor(cursor);
            ByteStorage::Array { storage, offset: 0 }
        };
        Ok(RepresentationView {
            storage,
            start,
            length: (end - start) / stride,
            layout,
        })
    }

    pub(crate) fn read_representation_element(
        &self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        expected: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        if !crate::storage::reference::access_covers(view.access(), StructuralAccess::SharedBorrow)
        {
            return Err(malformed());
        }
        let ElementViewBacking::Representation(representation) = &view.backing else {
            return Err(malformed());
        };
        let closed = self.closed_scalar(expected)?;
        let (position, _) = representation.scalar_position(view, index, path, expected, closed)?;
        self.decode_representation_leaf(representation, position, expected, closed)
    }

    // The view already retains a validated layout. Walk it in storage order
    // instead of resolving each path from the beginning for a whole copy.
    pub(crate) fn representation_element_leaves<'a>(
        &'a self,
        view: &'a ElementView,
        index: usize,
    ) -> Result<impl Iterator<Item = DecodedLeaf<'a>> + 'a, TerminalInterpretError> {
        let ElementViewBacking::Representation(representation) = &view.backing else {
            return Err(malformed());
        };
        if !crate::storage::reference::access_covers(view.access(), StructuralAccess::SharedBorrow)
            || index >= view.len()
        {
            return Err(malformed());
        }
        Ok(representation.layout.leaves.iter().map(move |leaf| {
            let closed = self.closed_scalar(leaf.scalar_type)?;
            let position = representation.leaf_position(view, index, leaf, closed)?;
            let scalar = self.decode_representation_leaf(
                representation,
                position,
                leaf.scalar_type,
                closed,
            )?;
            if scalar.scalar_type() != leaf.scalar_type
                || !super::terminal_scalar_belongs_to_type(&scalar)
            {
                return Err(malformed());
            }
            Ok((leaf.path.as_slice(), scalar))
        }))
    }

    fn decode_representation_leaf(
        &self,
        representation: &RepresentationView,
        position: usize,
        expected: ScalarType,
        closed: ClosedScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        // Assemble leaf bytes in little-endian order before interpreting them as the target scalar type.
        let width = scalar_width(closed)?;
        let mut bits = 0_u64;
        match &representation.storage {
            ByteStorage::Provider {
                allocation,
                offset,
                length,
            } => {
                let slice_bounds = provider_byte_slice_bounds(*offset, *length, position, width)?;
                let provider_bytes = self
                    .provider_storage
                    .allocations
                    .get(*allocation)
                    .bytes()
                    .ok_or(malformed())?;
                let bytes = provider_bytes
                    .read()
                    .map_err(TerminalInterpretError::ResidentStorage)?;
                let slice = bytes.get(slice_bounds).ok_or(malformed())?;
                for (byte_index, &byte) in slice.iter().enumerate() {
                    bits |= u64::from(byte) << (byte_index * 8);
                }
            }
            ByteStorage::Immutable(bytes) => {
                for byte_index in 0..width {
                    let byte = bytes
                        .get(position.checked_add(byte_index).ok_or(malformed())?)
                        .copied()
                        .ok_or(malformed())?;
                    bits |= u64::from(byte) << (byte_index * 8);
                }
            }
            ByteStorage::Empty | ByteStorage::Array { .. } | ByteStorage::Typed { .. } => {
                for byte_index in 0..width {
                    let index = position.checked_add(byte_index).ok_or(malformed())?;
                    let byte = self.representation_storage_byte(&representation.storage, index)?;
                    bits |= u64::from(byte) << (byte_index * 8);
                }
            }
        }
        decode_scalar(expected, closed, bits)
    }

    fn representation_storage_byte(
        &self,
        storage: &ByteStorage,
        index: usize,
    ) -> Result<u8, TerminalInterpretError> {
        match storage {
            ByteStorage::Empty => Err(malformed()),
            ByteStorage::Provider {
                allocation,
                offset,
                length,
            } => {
                if index >= *length {
                    return Err(malformed());
                }
                let provider_bytes = self
                    .provider_storage
                    .allocations
                    .get(*allocation)
                    .bytes()
                    .ok_or(malformed())?;
                let bytes = provider_bytes
                    .read()
                    .map_err(TerminalInterpretError::ResidentStorage)?;
                bytes
                    .get(offset.checked_add(index).ok_or(malformed())?)
                    .copied()
                    .ok_or(malformed())
            }
            ByteStorage::Array { storage, offset } => {
                self.stored_byte_array_read(storage, offset.checked_add(index).ok_or(malformed())?)
            }
            ByteStorage::Immutable(bytes) => bytes.get(index).copied().ok_or(malformed()),
            ByteStorage::Typed { source, layout } => {
                // Project a byte index back to its owning source element and scalar leaf, then extract the single requested byte.
                let stride = usize::try_from(layout.size).map_err(|_| malformed())?;
                if stride == 0 {
                    return Err(malformed());
                }
                let element = index / stride;
                let offset = index % stride;
                let leaf = representation_scalar_leaf(layout, offset, |scalar| {
                    self.closed_scalar(scalar)
                })?;
                let scalar =
                    self.read_element_view_scalar(source, element, &leaf.path, leaf.scalar_type)?;
                let shift = offset - usize::try_from(leaf.offset).map_err(|_| malformed())?;
                let scalar_type = self.closed_scalar(scalar.scalar_type())?;
                Ok((encode_scalar(scalar, scalar_type)? >> (shift * 8)) as u8)
            }
        }
    }

    pub(crate) fn representation_view_from_byte_region(
        &self,
        region: &crate::storage::reference::ReferenceByteRegion,
        access: StructuralAccess,
        layout: RepresentationElementLayout,
    ) -> Result<RepresentationView, TerminalInterpretError> {
        let stride = usize::try_from(layout.size).map_err(|_| malformed())?;
        if stride == 0 || !region.byte_length.is_multiple_of(stride) {
            return Err(malformed());
        }
        let storage = match &region.endpoint {
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::RepresentationByte(
                byte,
            ) => {
                if !access.admits_referent(byte.view.access()) {
                    return Err(malformed());
                }
                let end = byte
                    .index
                    .checked_add(region.byte_length)
                    .ok_or(malformed())?;
                if end > byte.view.len() {
                    return Err(malformed());
                }
                let ElementViewBacking::Representation(representation) = &byte.view.backing else {
                    return Err(malformed());
                };
                if !is_single_unsigned_byte_layout(&representation.layout) {
                    return Err(malformed());
                }
                let window_start = byte
                    .view
                    .window
                    .start
                    .checked_add(byte.index)
                    .ok_or(malformed())?;
                let window_end = byte.view.window.start.checked_add(end).ok_or(malformed())?;
                match &representation.storage {
                    ByteStorage::Provider { .. } => {
                        let (allocation, abs_offset, byte_len) = representation
                            .provider_byte_window(window_start..window_end)?
                            .ok_or(malformed())?;
                        ByteStorage::Provider {
                            allocation,
                            offset: abs_offset,
                            length: byte_len,
                        }
                    }
                    ByteStorage::Array { storage, offset } => {
                        let abs_offset = offset
                            .checked_add(representation.start)
                            .and_then(|start| start.checked_add(window_start))
                            .ok_or(malformed())?;
                        let end_offset = abs_offset
                            .checked_add(region.byte_length)
                            .ok_or(malformed())?;
                        if end_offset > self.stored_byte_array_length(storage)? {
                            return Err(malformed());
                        }
                        ByteStorage::Array {
                            storage: storage.clone(),
                            offset: abs_offset,
                        }
                    }
                    ByteStorage::Immutable(bytes) => {
                        if access != StructuralAccess::SharedBorrow {
                            return Err(malformed());
                        }
                        let rel_start = representation
                            .start
                            .checked_add(window_start)
                            .ok_or(malformed())?;
                        let rel_end = representation
                            .start
                            .checked_add(window_end)
                            .ok_or(malformed())?;
                        ByteStorage::Immutable(
                            bytes.subslice(rel_start, rel_end).ok_or(malformed())?,
                        )
                    }
                    ByteStorage::Empty if region.byte_length == 0 => ByteStorage::Empty,
                    ByteStorage::Empty | ByteStorage::Typed { .. } => return Err(malformed()),
                }
            }
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::ArrayElement {
                array,
                index,
            } => {
                let end_offset = index.checked_add(region.byte_length).ok_or(malformed())?;
                if end_offset > self.stored_byte_array_length(array)? {
                    return Err(malformed());
                }
                ByteStorage::Array {
                    storage: array.clone(),
                    offset: *index,
                }
            }
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::ViewByte {
                bytes,
                index,
            } => {
                if access != StructuralAccess::SharedBorrow {
                    return Err(malformed());
                }
                let end = index.checked_add(region.byte_length).ok_or(malformed())?;
                ByteStorage::Immutable(bytes.subslice(*index, end).ok_or(malformed())?)
            }
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::CaseTagByte { .. }
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::Projection { .. }
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::Scalar(_)
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(_)
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::OwnedArrayElement {
                ..
            } => return Err(malformed()),
        };
        Ok(RepresentationView {
            storage,
            start: 0,
            length: region.byte_length / stride,
            layout,
        })
    }

    pub(crate) fn whole_representation_view(
        &self,
        source: ElementView,
        source_layout: RepresentationElementLayout,
        target_layout: RepresentationElementLayout,
    ) -> Result<RepresentationView, TerminalInterpretError> {
        if source.access() != StructuralAccess::SharedBorrow
            || source_layout.size == 0
            || target_layout.size == 0
            || !source_layout.size.is_multiple_of(target_layout.size)
        {
            return Err(malformed());
        }
        let ratio =
            usize::try_from(source_layout.size / target_layout.size).map_err(|_| malformed())?;
        let length = source.len().checked_mul(ratio).ok_or(malformed())?;
        Ok(RepresentationView {
            storage: ByteStorage::Typed {
                source: source.detached_descriptor(),
                layout: source_layout,
            },
            start: 0,
            length,
            layout: target_layout,
        })
    }

    pub(crate) fn write_representation_element(
        &mut self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        scalar: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        if view.access != StructuralAccess::MutableBorrow {
            return Err(malformed());
        }
        let ElementViewBacking::Representation(representation) = &view.backing else {
            return Err(malformed());
        };
        let closed = self.closed_scalar(scalar.scalar_type())?;
        let (position, _) =
            representation.scalar_position(view, index, path, scalar.scalar_type(), closed)?;
        // Assemble leaf bytes in little-endian order before interpreting them as the target scalar type.
        let width = scalar_width(closed)?;
        match &representation.storage {
            ByteStorage::Provider {
                allocation,
                offset,
                length,
            } => {
                let slice_bounds = provider_byte_slice_bounds(*offset, *length, position, width)?;
                let bits = encode_scalar(scalar, closed)?;
                let provider_bytes = self
                    .provider_storage
                    .allocations
                    .get_mut(*allocation)
                    .bytes_mut()
                    .ok_or(malformed())?;
                let mut guard = provider_bytes
                    .write()
                    .map_err(TerminalInterpretError::ResidentStorage)?;
                let target = guard.get_mut(slice_bounds).ok_or(malformed())?;
                for (byte_index, slot) in target.iter_mut().enumerate() {
                    *slot = (bits >> (byte_index * 8)) as u8;
                }
                Ok(())
            }
            ByteStorage::Array { storage, offset } => {
                let position = offset.checked_add(position).ok_or(malformed())?;
                let extent = self.stored_byte_array_length(storage)?;
                if !position.checked_add(width).is_some_and(|end| end <= extent) {
                    return Err(malformed());
                }
                let bits = encode_scalar(scalar, closed)?;
                for byte_index in 0..width {
                    self.stored_byte_array_write(
                        storage,
                        position + byte_index,
                        (bits >> (byte_index * 8)) as u8,
                    )?;
                }
                Ok(())
            }
            ByteStorage::Empty | ByteStorage::Immutable(_) | ByteStorage::Typed { .. } => {
                Err(malformed())
            }
        }
    }

    pub(crate) fn write_representation_structural_value(
        &mut self,
        view: &ElementView,
        index: usize,
        prefix: &[StructuralPathSegment],
        source_place: semantic_vocabulary::PlaceId,
    ) -> Result<(), TerminalInterpretError> {
        if view.access != StructuralAccess::MutableBorrow || index >= view.len() {
            return Err(malformed());
        }
        let ElementViewBacking::Representation(representation) = &view.backing else {
            return Err(malformed());
        };
        let leaves: Vec<(
            Vec<StructuralPathSegment>,
            Vec<StructuralPathSegment>,
            ScalarType,
        )> = representation
            .layout
            .leaves
            .iter()
            .filter_map(|leaf| {
                leaf.path
                    .strip_prefix(prefix)
                    .map(|relative| (leaf.path.clone(), relative.to_vec(), leaf.scalar_type))
            })
            .collect();
        if leaves.is_empty() {
            return Err(malformed());
        }
        for (leaf_path, relative_path, scalar_type) in leaves {
            let scalar = self.read_primitive_place(source_place, &relative_path, scalar_type)?;
            self.write_representation_element(view, index, &leaf_path, scalar)?;
        }
        Ok(())
    }

    pub(crate) fn write_representation_byte(
        &mut self,
        view: &ElementView,
        index: usize,
        byte: u8,
    ) -> Result<(), TerminalInterpretError> {
        if view.access != StructuralAccess::MutableBorrow {
            return Err(malformed());
        }
        let ElementViewBacking::Representation(representation) = &view.backing else {
            return Err(malformed());
        };
        if !is_single_unsigned_byte_layout(&representation.layout) {
            return Err(malformed());
        }
        let position = representation.view_element_offset(view, index, 1)?;
        match &representation.storage {
            ByteStorage::Provider {
                allocation,
                offset,
                length,
            } => {
                let slice_bounds = provider_byte_slice_bounds(*offset, *length, position, 1)?;
                let provider_bytes = self
                    .provider_storage
                    .allocations
                    .get_mut(*allocation)
                    .bytes_mut()
                    .ok_or(malformed())?;
                let mut guard = provider_bytes
                    .write()
                    .map_err(TerminalInterpretError::ResidentStorage)?;
                let target = guard.get_mut(slice_bounds).ok_or(malformed())?;
                target[0] = byte;
                Ok(())
            }
            ByteStorage::Array { storage, offset } => {
                let position = offset.checked_add(position).ok_or(malformed())?;
                let extent = self.stored_byte_array_length(storage)?;
                if position >= extent {
                    return Err(malformed());
                }
                self.stored_byte_array_write(storage, position, byte)
            }
            ByteStorage::Empty | ByteStorage::Immutable(_) | ByteStorage::Typed { .. } => {
                Err(malformed())
            }
        }
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn read_representation_byte(
        &self,
        view: &ElementView,
        index: usize,
    ) -> Result<u8, TerminalInterpretError> {
        // A byte slice can borrow an array recast over aggregate storage.
        // Let the element reader resolve the original layout and window in
        // both cases. A byte within a wider element is not a byte element.
        match &view.backing {
            ElementViewBacking::SharedAggregate(_) => {}
            ElementViewBacking::Representation(representation)
                if is_single_unsigned_byte_layout(&representation.layout) =>
            {
                if !crate::storage::reference::access_covers(
                    view.access(),
                    StructuralAccess::SharedBorrow,
                ) {
                    return Err(malformed());
                }
                let position = representation.view_element_offset(view, index, 1)?;
                return match &representation.storage {
                    ByteStorage::Provider {
                        allocation,
                        offset,
                        length,
                    } => {
                        let slice_bounds =
                            provider_byte_slice_bounds(*offset, *length, position, 1)?;
                        let provider_bytes = self
                            .provider_storage
                            .allocations
                            .get(*allocation)
                            .bytes()
                            .ok_or(malformed())?;
                        let guard = provider_bytes
                            .read()
                            .map_err(TerminalInterpretError::ResidentStorage)?;
                        guard
                            .get(slice_bounds)
                            .and_then(|slice| slice.first().copied())
                            .ok_or(malformed())
                    }
                    ByteStorage::Immutable(bytes) => {
                        bytes.get(position).copied().ok_or(malformed())
                    }
                    ByteStorage::Empty | ByteStorage::Array { .. } | ByteStorage::Typed { .. } => {
                        self.representation_storage_byte(&representation.storage, position)
                    }
                };
            }
            ElementViewBacking::Structural { .. }
            | ElementViewBacking::ImmutableSequence(_)
            | ElementViewBacking::ProviderElements(_)
            | ElementViewBacking::Typed(_)
            | ElementViewBacking::Representation(_) => return Err(malformed()),
        }
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?;
        let TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(value),
            ..
        } = self.read_element_view_scalar(view, index, &[], ScalarType::Integer(byte))?
        else {
            return Err(malformed());
        };
        u8::try_from(value).map_err(|_| malformed())
    }
}

impl ElementView {
    /// Resolve a range of actual byte elements into the provider allocation.
    /// Byte offsets cannot be applied to a view of wider elements.
    pub(crate) fn provider_byte_range(
        &self,
        index: usize,
        length: usize,
    ) -> Result<
        Option<(
            arena::Handle<crate::storage_providers::ProviderStorageSlot>,
            std::ops::Range<usize>,
        )>,
        TerminalInterpretError,
    > {
        let ElementViewBacking::Representation(view) = &self.backing else {
            return Ok(None);
        };
        if !is_single_unsigned_byte_layout(&view.layout) {
            return Ok(None);
        }
        let Some((allocation, offset, available)) = self.provider_byte_window()? else {
            return Ok(None);
        };
        let range = provider_byte_slice_bounds(offset, available, index, length)?;
        Ok(Some((allocation, range)))
    }
}

impl RepresentationView {
    pub(crate) fn element_byte_region(
        &self,
        element_index: usize,
        descriptor: TerminalStructuralValue,
        access: StructuralAccess,
        source: PlaceId,
    ) -> Result<Option<crate::storage::reference::ReferenceByteRegion>, TerminalInterpretError>
    {
        if element_index >= self.length {
            return Err(malformed());
        }
        let stride = usize::try_from(self.layout.size).map_err(|_| malformed())?;
        if stride == 0 {
            return Ok(None);
        }
        let byte_offset = self
            .start
            .checked_add(element_index.checked_mul(stride).ok_or(malformed())?)
            .ok_or(malformed())?;
        let ByteStorage::Provider {
            allocation,
            offset,
            length,
        } = &self.storage
        else {
            return Ok(None);
        };
        let slice_bounds = provider_byte_slice_bounds(*offset, *length, byte_offset, stride)?;
        let u8_layout = single_unsigned_byte_layout()?;
        let rep = RepresentationView::of_provider_bytes(
            *allocation,
            slice_bounds.start,
            stride,
            u8_layout,
        )?;
        let byte_view = ElementView::representation(rep, descriptor, access, source);
        Ok(Some(crate::storage::reference::ReferenceByteRegion {
            endpoint:
                crate::storage::primitive_storage::PrimitiveStorageEndpoint::RepresentationByte(
                    crate::storage::primitive_storage::RepresentationByte {
                        view: std::sync::Arc::new(byte_view),
                        index: 0,
                    },
                ),
            byte_length: stride,
        }))
    }
}

pub(crate) fn single_unsigned_byte_layout()
-> Result<RepresentationElementLayout, TerminalInterpretError> {
    Ok(RepresentationElementLayout {
        size: 1,
        alignment: 1,
        leaves: vec![RepresentationScalarLeaf {
            path: Vec::new(),
            offset: 0,
            scalar_type: ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?,
            ),
        }],
    })
}

fn is_single_unsigned_byte_layout(layout: &RepresentationElementLayout) -> bool {
    let [leaf] = layout.leaves.as_slice() else {
        return false;
    };
    layout.size == 1
        && leaf.offset == 0
        && leaf.path.is_empty()
        && matches!(
            leaf.scalar_type,
            ScalarType::Integer(integer)
                if integer.sign() == IntegerSign::Unsigned
                    && integer.bits() == Some(8)
                    && !integer.is_address()
        )
}

fn checked_provider_window_storage(
    allocation: arena::Handle<crate::storage_providers::ProviderStorageSlot>,
    offset: usize,
    available_length: usize,
    requested_end: usize,
) -> Result<ByteStorage, TerminalInterpretError> {
    if requested_end > available_length || offset.checked_add(requested_end).is_none() {
        return Err(malformed());
    }
    Ok(ByteStorage::Provider {
        allocation,
        offset,
        length: requested_end,
    })
}

fn provider_byte_slice_bounds(
    offset: usize,
    length: usize,
    position: usize,
    width: usize,
) -> Result<std::ops::Range<usize>, TerminalInterpretError> {
    if !position.checked_add(width).is_some_and(|end| end <= length) {
        return Err(malformed());
    }
    let abs = offset.checked_add(position).ok_or(malformed())?;
    let abs_end = abs.checked_add(width).ok_or(malformed())?;
    Ok(abs..abs_end)
}

fn representation_scalar_leaf(
    layout: &RepresentationElementLayout,
    offset: usize,
    mut close: impl FnMut(ScalarType) -> Result<ClosedScalarType, TerminalInterpretError>,
) -> Result<&RepresentationScalarLeaf, TerminalInterpretError> {
    for leaf in &layout.leaves {
        let closed = close(leaf.scalar_type)?;
        // An unavailable descriptor is an error. A retained sibling
        // whose codec is unsupported here is not the requested leaf.
        let (Ok(start), Ok(width)) = (usize::try_from(leaf.offset), scalar_width(closed)) else {
            continue;
        };
        if offset >= start && offset - start < width {
            return Ok(leaf);
        }
    }
    Err(malformed())
}

fn scalar_width(scalar: ClosedScalarType) -> Result<usize, TerminalInterpretError> {
    match scalar {
        ClosedScalarType::Integer(integer)
            if !integer.is_address() && matches!(integer.bits(), 8 | 16 | 32 | 64) =>
        {
            Ok(usize::from(integer.bits() / 8))
        }
        ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Ok(4),
        ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Ok(8),
        ClosedScalarType::UnsizedBoolean
        | ClosedScalarType::BooleanBits(_)
        | ClosedScalarType::Integer(_)
        | ClosedScalarType::Callable(_) => Err(malformed()),
    }
}
fn bit_carrier(scalar: ClosedScalarType) -> Result<ScalarType, TerminalInterpretError> {
    let bits = u16::try_from(scalar_width(scalar)? * 8).map_err(|_| malformed())?;
    Ok(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, bits).map_err(|_| malformed())?,
    ))
}

fn decode_scalar(
    scalar: ScalarType,
    closed_scalar: ClosedScalarType,
    bits: u64,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    let viewed = terminal_semantics::scalar_reference_view_value(
        bit_carrier(closed_scalar)?,
        scalar,
        ScalarViewValue::Integer(IntegerValue::Unsigned(u128::from(bits))),
    )
    .ok_or(malformed())?;
    match (scalar, viewed) {
        (ScalarType::Integer(scalar_type), ScalarViewValue::Integer(value)) => {
            Ok(TerminalScalarValue::Integer { scalar_type, value })
        }
        (ScalarType::IeeeFloat(_), ScalarViewValue::IeeeFloat(value)) => {
            Ok(TerminalScalarValue::IeeeFloat(value))
        }
        _ => Err(malformed()),
    }
}

fn encode_scalar(
    scalar: TerminalScalarValue,
    closed_scalar: ClosedScalarType,
) -> Result<u64, TerminalInterpretError> {
    let value = match scalar {
        TerminalScalarValue::Integer { value, .. } => ScalarViewValue::Integer(value),
        TerminalScalarValue::IeeeFloat(value) => ScalarViewValue::IeeeFloat(value),
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => return Err(malformed()),
    };
    let viewed = terminal_semantics::scalar_reference_view_value(
        scalar.scalar_type(),
        bit_carrier(closed_scalar)?,
        value,
    )
    .ok_or(malformed())?;
    let ScalarViewValue::Integer(IntegerValue::Unsigned(bits)) = viewed else {
        return Err(malformed());
    };
    u64::try_from(bits).map_err(|_| malformed())
}
#[cfg(test)]
mod closed_geometry_tests {
    use super::*;
    use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        StructuralTypeDeclaration, TerminalIdentityTableBuilder, TerminalModule,
    };

    fn word_layout() -> RepresentationElementLayout {
        RepresentationElementLayout {
            size: 4,
            alignment: 1,
            leaves: vec![RepresentationScalarLeaf {
                path: Vec::new(),
                offset: 0,
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                ),
            }],
        }
    }

    #[test]
    fn mutable_byte_view_reborrows_the_run_window_without_upgrading_shared_access() {
        use crate::storage_providers::{ProviderStorageSlot, backing::ProviderBytes};
        use std::sync::Arc;
        use terminal_psi::{ByteSequenceCarrier, StructuralMultiplicity};
        use terminal_semantics::{CollectionBacking, CollectionExtent, CollectionStorage};

        let mut program = crate::engine::calls::frames::tests::empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        let slice = StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: slice,
                identity: Default::default(),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let place = PlaceId::new(1).unwrap();
        let home = TerminalStructuralValue::minted(17, slice, Vec::new());
        execution
            .structural_values
            .insert(place, home.clone())
            .unwrap();
        let allocation =
            execution
                .provider_storage
                .allocations
                .insert(ProviderStorageSlot::CoreBacking {
                    bytes: ProviderBytes::Owned((0..11).collect()),
                });
        let layout = RepresentationElementLayout {
            size: 1,
            alignment: 1,
            leaves: vec![RepresentationScalarLeaf {
                path: Vec::new(),
                offset: 0,
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                ),
            }],
        };
        // Run::as_mut_slice publishes a byte descriptor over provider storage.
        let representation =
            RepresentationView::of_provider_bytes(allocation, 7, 4, layout).unwrap();
        let view = ElementView::representation(
            representation,
            home.clone(),
            StructuralAccess::MutableBorrow,
            PlaceId::new(2).unwrap(),
        );
        let shared = view
            .subslice(0, 4, StructuralAccess::SharedBorrow)
            .unwrap()
            .with_descriptor_home(home);
        let mut establish = |view| {
            execution
                .byte_sequence_values
                .insert(place, ByteSequenceBinding::Representation(Arc::new(view)))
                .unwrap();
            execution.establish_byte_array_binding(
                &StructuralArgument::whole(place, StructuralAccess::MutableBorrow),
                &TerminalStructuralValue::minted(18, slice, Vec::new()),
                &CollectionBacking {
                    storage: CollectionStorage::Borrowed,
                    extent: CollectionExtent::StoredLength,
                },
                &mut None,
            )
        };
        let (descriptor, binding) = establish(view).unwrap();
        let ByteSequenceBinding::Representation(reborrow) = binding else {
            panic!("mutable reborrow must retain provider storage");
        };
        assert!(reborrow.matches_descriptor_home(&descriptor));
        assert_eq!(reborrow.access(), StructuralAccess::MutableBorrow);
        assert_eq!(
            reborrow.provider_byte_window().unwrap(),
            Some((allocation, 7, 4))
        );
        assert!(establish(shared).is_err());
        let window = reborrow
            .subslice(1, 4, StructuralAccess::MutableBorrow)
            .unwrap()
            .subslice(1, 2, StructuralAccess::MutableBorrow)
            .unwrap();
        assert_eq!(execution.read_representation_byte(&window, 0).unwrap(), 9);
        assert!(execution.read_representation_byte(&window, 1).is_err());
        assert!(execution.write_representation_byte(&window, 1, 42).is_err());
        execution.write_representation_byte(&window, 0, 42).unwrap();
        assert_eq!(
            execution.read_representation_byte(&reborrow, 2).unwrap(),
            42
        );
        assert_eq!(execution.read_representation_byte(&reborrow, 0).unwrap(), 7);
    }

    #[test]
    fn provider_window_scales_only_element_indices() {
        let allocation = arena::Handle::from_arena_index(9);
        let layout = word_layout();
        let scalar = layout.leaves[0].scalar_type;
        let mut view = RepresentationView::of_provider_bytes(allocation, 20, 24, layout).unwrap();
        // Three four-byte elements, starting two bytes into the backing window.
        view.start = 2;
        view.length = 3;
        assert_eq!(
            view.provider_byte_window(3..3).unwrap(),
            Some((allocation, 34, 0))
        );
        assert!(view.provider_byte_window(0..4).is_err());

        let access = StructuralAccess::SharedBorrow;
        let descriptor = crate::boundary::values::TerminalStructuralValue::minted(
            17,
            StructuralTypeId::new(1).unwrap(),
            Vec::new(),
        );
        let elements = ElementView::representation(
            view,
            descriptor,
            access,
            semantic_vocabulary::PlaceId::new(1).unwrap(),
        );
        let window = elements.subslice(1, 3, access).unwrap();
        let ElementViewBacking::Representation(rep) = &window.backing else {
            unreachable!();
        };
        let closed = ClosedScalarType::Integer(
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        );
        let (position, _) = rep
            .scalar_position(&window, 0, &[], scalar, closed)
            .unwrap();
        assert_eq!(position, 6);
        assert_eq!(
            window.provider_byte_window().unwrap(),
            Some((allocation, 20 + position, 8))
        );
    }

    #[test]
    fn provider_window_rejects_invalid_extents() {
        let allocation = arena::Handle::from_arena_index(9);
        let mut view =
            RepresentationView::of_provider_bytes(allocation, usize::MAX - 4, 8, word_layout())
                .unwrap();
        assert_eq!(
            view.provider_byte_window(0..1).unwrap(),
            Some((allocation, usize::MAX - 4, 4))
        );
        assert!(view.provider_byte_window(0..2).is_err());
        view.storage = ByteStorage::Provider {
            allocation,
            offset: 0,
            length: 8,
        };
        let reversed = std::ops::Range { start: 2, end: 1 };
        assert!(view.provider_byte_window(reversed).is_err());
        view.start = 1;
        assert!(view.provider_byte_window(0..2).is_err());
        view.storage = ByteStorage::Provider {
            allocation,
            offset: 0,
            length: usize::MAX,
        };
        view.start = usize::MAX - 3;
        assert!(view.provider_byte_window(0..1).is_err());
        view.start = 0;
        view.length = usize::MAX;
        assert!(view.provider_byte_window(0..usize::MAX).is_err());
    }

    #[test]
    fn sibling_selection_keeps_real_layouts_and_unserved_codecs_distinct() {
        let wide = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let root = StructuralTypeId::new(1).unwrap();
        let mut identities = TerminalIdentityTableBuilder::default();
        let record = identities.intern("record");
        let fields = [wide, byte]
            .into_iter()
            .enumerate()
            .map(|(index, scalar)| StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: StructuralFieldId::new(index as u64 + 1).unwrap(),
                identity: identities.intern(if index == 0 { "wide" } else { "byte" }),
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Scalar(scalar),
                storage: None,
            })
            .collect();
        let unserved_identity = identities.intern("unserved-wide");
        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: root,
                identity: record,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields,
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        let unserved = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: StructuralTypeId::new(2).unwrap(),
                identity: unserved_identity,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(unserved),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
        let layout = terminal_semantics::representation_element_layout(
            closed.module().types.structural_types.iter(),
            root,
        )
        .expect("real packed u32/u8 record has a representation layout");
        assert_eq!(layout.leaves[0].scalar_type, wide);
        assert_eq!(layout.leaves[1].scalar_type, byte);
        let offset = usize::try_from(layout.leaves[1].offset).unwrap();
        let close = |scalar| {
            closed.closed_types().scalar(scalar).map_err(|cause| {
                TerminalInterpretError::ScalarDescriptorNotRetained {
                    scalar_type: scalar,
                    cause,
                }
            })
        };
        assert_eq!(
            representation_scalar_leaf(&layout, offset, close)
                .unwrap()
                .scalar_type,
            byte
        );
        // The current layout producer excludes wider codecs. Preserve
        // the private search's previous behavior for retained but
        // unserved leaves without claiming a wider storage layout.
        let mut unserved_layout = layout.clone();
        unserved_layout.leaves[0].scalar_type = unserved;
        assert_eq!(
            representation_scalar_leaf(&unserved_layout, offset, close)
                .unwrap()
                .scalar_type,
            byte,
        );
        assert!(representation_scalar_leaf(&unserved_layout, 0, close).is_err());
        let mut missing = layout;
        missing.leaves[0].scalar_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 13).unwrap());
        assert!(
            matches!(
                representation_scalar_leaf(&missing, offset, close),
                Err(TerminalInterpretError::ScalarDescriptorNotRetained { .. })
            ),
            "an unavailable sibling descriptor is not ignored"
        );
    }

    #[test]
    fn provider_byte_slice_bounds_rejects_end_overflow_and_out_of_range() {
        assert_eq!(
            provider_byte_slice_bounds(usize::MAX - 4, 8, 0, 4).unwrap(),
            (usize::MAX - 4)..usize::MAX
        );
        assert!(provider_byte_slice_bounds(usize::MAX - 2, 8, 0, 4).is_err());
        assert!(provider_byte_slice_bounds(usize::MAX - 4, 8, 4, 4).is_err());
        assert!(provider_byte_slice_bounds(0, 4, 2, 4).is_err());
        assert!(provider_byte_slice_bounds(usize::MAX, 8, 1, 1).is_err());
    }

    #[test]
    fn provider_window_storage_and_byte_bindings_reject_out_of_bounds_and_non_u8_layouts() {
        let allocation = arena::Handle::from_arena_index(3);
        assert!(matches!(
            checked_provider_window_storage(allocation, 16, 8, 8),
            Ok(ByteStorage::Provider {
                offset: 16,
                length: 8,
                ..
            })
        ));
        assert!(checked_provider_window_storage(allocation, 16, 8, 9).is_err());
        assert!(checked_provider_window_storage(allocation, usize::MAX - 2, 8, 4).is_err());

        let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let i8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap());
        let u8_layout = RepresentationElementLayout {
            size: 1,
            alignment: 1,
            leaves: vec![RepresentationScalarLeaf {
                path: Vec::new(),
                offset: 0,
                scalar_type: u8_scalar,
            }],
        };
        let i8_layout = RepresentationElementLayout {
            size: 1,
            alignment: 1,
            leaves: vec![RepresentationScalarLeaf {
                path: Vec::new(),
                offset: 0,
                scalar_type: i8_scalar,
            }],
        };
        let bytes = ByteSequenceView::new(
            crate::storage::byte_sequences::storage::ByteSequenceStorage::from_values(
                3,
                [1_u8, 2, 3].into_iter().map(Ok),
                None,
            )
            .unwrap(),
        );
        let binding = ByteSequenceBinding::Immutable(bytes);

        let valid = RepresentationView::of_byte_binding(&binding, 3, u8_layout.clone()).unwrap();
        assert_eq!(valid.byte_endpoint(2).unwrap().1, u8_scalar);
        assert!(RepresentationView::of_byte_binding(&binding, 4, u8_layout).is_err());
        assert!(RepresentationView::of_byte_binding(&binding, 3, i8_layout.clone()).is_err());

        let invalid_signed_view = RepresentationView {
            storage: ByteStorage::Immutable(ByteSequenceView::new(
                crate::storage::byte_sequences::storage::ByteSequenceStorage::from_values(
                    2,
                    [1_u8, 2].into_iter().map(Ok),
                    None,
                )
                .unwrap(),
            )),
            start: 0,
            length: 2,
            layout: i8_layout,
        };
        assert!(invalid_signed_view.byte_endpoint(0).is_err());
    }

    #[test]
    fn scalar_position_rejects_ambiguous_duplicate_leaves_and_read_rejects_write_only_view() {
        let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let closed_u8 = ClosedScalarType::Integer(
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
        );
        let duplicate_layout = RepresentationElementLayout {
            size: 2,
            alignment: 1,
            leaves: vec![
                RepresentationScalarLeaf {
                    path: Vec::new(),
                    offset: 0,
                    scalar_type: u8_scalar,
                },
                RepresentationScalarLeaf {
                    path: Vec::new(),
                    offset: 1,
                    scalar_type: u8_scalar,
                },
            ],
        };
        let rep = RepresentationView {
            storage: ByteStorage::Immutable(ByteSequenceView::new(
                crate::storage::byte_sequences::storage::ByteSequenceStorage::from_values(
                    2,
                    [7_u8, 8].into_iter().map(Ok),
                    None,
                )
                .unwrap(),
            )),
            start: 0,
            length: 1,
            layout: duplicate_layout,
        };
        let descriptor = crate::boundary::values::TerminalStructuralValue::minted(
            1,
            StructuralTypeId::new(1).unwrap(),
            Vec::new(),
        );
        let shared = ElementView::representation(
            rep,
            descriptor.clone(),
            StructuralAccess::SharedBorrow,
            semantic_vocabulary::PlaceId::new(1).unwrap(),
        );
        let ElementViewBacking::Representation(rep_ref) = &shared.backing else {
            unreachable!();
        };
        assert!(
            rep_ref
                .scalar_position(&shared, 0, &[], u8_scalar, closed_u8)
                .is_err()
        );

        let write_only = ElementView::representation(
            RepresentationView {
                storage: ByteStorage::Immutable(ByteSequenceView::new(
                    crate::storage::byte_sequences::storage::ByteSequenceStorage::from_values(
                        1,
                        [9_u8].into_iter().map(Ok),
                        None,
                    )
                    .unwrap(),
                )),
                start: 0,
                length: 1,
                layout: RepresentationElementLayout {
                    size: 1,
                    alignment: 1,
                    leaves: vec![RepresentationScalarLeaf {
                        path: Vec::new(),
                        offset: 0,
                        scalar_type: u8_scalar,
                    }],
                },
            },
            descriptor,
            StructuralAccess::WriteOnlyBorrow,
            semantic_vocabulary::PlaceId::new(1).unwrap(),
        );
        let execution = TerminalExecution::start_with_program(
            crate::engine::calls::frames::tests::empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        assert!(
            execution
                .read_representation_element(&write_only, 0, &[], u8_scalar)
                .is_err()
        );
    }

    #[test]
    fn representation_view_from_byte_region_projects_provider_subrange_and_checks_access() {
        use crate::storage::primitive_storage::{PrimitiveStorageEndpoint, RepresentationByte};
        use crate::storage::reference::ReferenceByteRegion;
        use crate::storage_providers::{ProviderStorageSlot, backing::ProviderBytes};
        use std::sync::Arc;

        let mut execution = TerminalExecution::start_with_program(
            crate::engine::calls::frames::tests::empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let initial: Vec<u8> = (0u8..16).collect();
        let allocation =
            execution
                .provider_storage
                .allocations
                .insert(ProviderStorageSlot::CoreBacking {
                    bytes: ProviderBytes::Owned(initial),
                });
        let descriptor =
            TerminalStructuralValue::minted(1, StructuralTypeId::new(1).unwrap(), vec![]);
        let place = PlaceId::new(1).unwrap();
        let base_rep = RepresentationView::of_provider_bytes(
            allocation,
            0,
            16,
            single_unsigned_byte_layout().unwrap(),
        )
        .unwrap();
        let mutable_base = Arc::new(ElementView::representation(
            base_rep,
            descriptor.clone(),
            StructuralAccess::MutableBorrow,
            place,
        ));
        let region = ReferenceByteRegion {
            endpoint: PrimitiveStorageEndpoint::RepresentationByte(RepresentationByte {
                view: mutable_base.clone(),
                index: 4,
            }),
            byte_length: 8,
        };
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let word_rep = execution
            .representation_view_from_byte_region(
                &region,
                StructuralAccess::MutableBorrow,
                word_layout(),
            )
            .unwrap();
        assert_eq!(word_rep.length, 2);
        let word_view = ElementView::representation(
            word_rep,
            descriptor.clone(),
            StructuralAccess::MutableBorrow,
            place,
        );
        let first = execution
            .read_representation_element(&word_view, 0, &[], u32_scalar)
            .unwrap();
        assert_eq!(
            first,
            TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                value: IntegerValue::Unsigned(u128::from(u32::from_le_bytes([4, 5, 6, 7]))),
            }
        );
        execution
            .write_representation_element(
                &word_view,
                1,
                &[],
                TerminalScalarValue::Integer {
                    scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                    value: IntegerValue::Unsigned(0xA1B2_C3D4),
                },
            )
            .unwrap();
        assert_eq!(
            execution
                .read_representation_byte(&mutable_base, 8)
                .unwrap(),
            0xD4
        );
        assert_eq!(
            execution
                .read_representation_byte(&mutable_base, 9)
                .unwrap(),
            0xC3
        );
        assert_eq!(
            execution
                .read_representation_byte(&mutable_base, 10)
                .unwrap(),
            0xB2
        );
        assert_eq!(
            execution
                .read_representation_byte(&mutable_base, 11)
                .unwrap(),
            0xA1
        );

        // Shared backing must reject mutable access escalation, and out-of-bounds spans must fail.
        let shared_base = Arc::new(
            mutable_base
                .subslice(0, 16, StructuralAccess::SharedBorrow)
                .unwrap(),
        );
        let shared_region = ReferenceByteRegion {
            endpoint: PrimitiveStorageEndpoint::RepresentationByte(RepresentationByte {
                view: shared_base,
                index: 4,
            }),
            byte_length: 8,
        };
        assert!(
            execution
                .representation_view_from_byte_region(
                    &shared_region,
                    StructuralAccess::MutableBorrow,
                    word_layout(),
                )
                .is_err()
        );
        assert!(
            execution
                .representation_view_from_byte_region(
                    &shared_region,
                    StructuralAccess::SharedBorrow,
                    word_layout(),
                )
                .is_ok()
        );
        let oob_region = ReferenceByteRegion {
            endpoint: PrimitiveStorageEndpoint::RepresentationByte(RepresentationByte {
                view: mutable_base,
                index: 12,
            }),
            byte_length: 8,
        };
        assert!(
            execution
                .representation_view_from_byte_region(
                    &oob_region,
                    StructuralAccess::SharedBorrow,
                    word_layout(),
                )
                .is_err()
        );
    }

    #[test]
    fn element_byte_endpoint_handles_windowed_provider_and_readonly_typed_views() {
        use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
        use crate::storage_providers::{ProviderStorageSlot, backing::ProviderBytes};

        let mut execution = TerminalExecution::start_with_program(
            crate::engine::calls::frames::tests::empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let initial: Vec<u8> = (10u8..26).collect();
        let allocation =
            execution
                .provider_storage
                .allocations
                .insert(ProviderStorageSlot::CoreBacking {
                    bytes: ProviderBytes::Owned(initial),
                });
        let descriptor =
            TerminalStructuralValue::minted(1, StructuralTypeId::new(1).unwrap(), vec![]);
        let place = PlaceId::new(1).unwrap();
        let base_rep = RepresentationView::of_provider_bytes(
            allocation,
            2,
            12,
            single_unsigned_byte_layout().unwrap(),
        )
        .unwrap();
        let mutable_view = ElementView::representation(
            base_rep,
            descriptor.clone(),
            StructuralAccess::MutableBorrow,
            place,
        );
        let windowed_mutable = mutable_view
            .subslice(3, 8, StructuralAccess::MutableBorrow)
            .unwrap();
        let (storage, scalar, shared) = windowed_mutable
            .scalar_storage(&execution, &[StructuralPathSegment::FixedIndex(2)], false)
            .unwrap();
        assert_eq!(scalar, u8_scalar);
        assert!(shared);
        let PrimitiveStorageEndpoint::RepresentationByte(byte) = storage.endpoint else {
            panic!("expected RepresentationByte endpoint for provider representation view");
        };
        assert_eq!(byte.index, 2);
        // Provider offset 2 + window start 3 + element index 2 = initial[7] = 17.
        assert_eq!(
            execution
                .read_representation_byte(&byte.view, byte.index)
                .unwrap(),
            17
        );

        let (write_storage, _, write_shared) = windowed_mutable
            .scalar_storage(&execution, &[StructuralPathSegment::FixedIndex(2)], true)
            .unwrap();
        assert!(!write_shared);
        let PrimitiveStorageEndpoint::RepresentationByte(write_byte) = write_storage.endpoint
        else {
            panic!("expected RepresentationByte endpoint for mutable provider view");
        };
        execution
            .write_representation_byte(&write_byte.view, write_byte.index, 0xAB)
            .unwrap();
        assert_eq!(
            execution
                .read_representation_byte(&byte.view, byte.index)
                .unwrap(),
            0xAB
        );

        let windowed_shared = mutable_view
            .subslice(3, 8, StructuralAccess::SharedBorrow)
            .unwrap();
        assert!(
            windowed_shared
                .scalar_storage(&execution, &[StructuralPathSegment::FixedIndex(2)], true)
                .is_err()
        );

        // Read-only typed byte view projects each byte through RepresentationByte and rejects writes.
        let word_rep =
            RepresentationView::of_provider_bytes(allocation, 0, 8, word_layout()).unwrap();
        let word_view = ElementView::representation(
            word_rep,
            descriptor.clone(),
            StructuralAccess::SharedBorrow,
            place,
        );
        let typed_rep = RepresentationView {
            storage: ByteStorage::Typed {
                source: word_view,
                layout: word_layout(),
            },
            start: 0,
            length: 8,
            layout: single_unsigned_byte_layout().unwrap(),
        };
        let typed_view = ElementView::representation(
            typed_rep,
            descriptor,
            StructuralAccess::SharedBorrow,
            place,
        )
        .subslice(4, 8, StructuralAccess::SharedBorrow)
        .unwrap();
        let (typed_storage, typed_scalar, typed_shared) = typed_view
            .scalar_storage(&execution, &[StructuralPathSegment::FixedIndex(1)], false)
            .unwrap();
        assert_eq!(typed_scalar, u8_scalar);
        assert!(typed_shared);
        let PrimitiveStorageEndpoint::RepresentationByte(typed_byte) = typed_storage.endpoint
        else {
            panic!("expected RepresentationByte endpoint for read-only typed view");
        };
        assert_eq!(typed_byte.index, 1);
        // Word 1 starts at initial[4]; byte index 1 within subslice 4..8 is initial[5] = 15.
        assert_eq!(
            execution
                .read_representation_byte(&typed_byte.view, typed_byte.index)
                .unwrap(),
            15
        );
        assert!(
            typed_view
                .scalar_storage(&execution, &[StructuralPathSegment::FixedIndex(1)], true)
                .is_err()
        );
    }
}
