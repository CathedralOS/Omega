#![deny(clippy::wildcard_enum_match_arm)]
// Fixed byte-array entry binding and byte-view loan resolution.
//
// We treat fixed-length arrays of non-address unsigned 8-bit integers (and
// `BoundedView` byte-sequence carriers) as byte-array storage:
// - `bind_byte_arrays` installs host-supplied entry byte arrays into
//   `structural_byte_storage` (and, for top-level `BoundedView` borrows, into
//   `byte_sequence_values`) atomically after validating all rows.
// - `establish_byte_array_binding` and `prepare_array_view_argument_staged`
//   resolve array storage across stack frames (`ArrayStorageHome::Frame`),
//   runtime storage (`ArrayStorageHome::Runtime`), and component loans,
//   producing either an immutable snapshot carrying its `OriginalByteArrayWindow`
//   or a `ByteSequenceBinding::MutableArray` window.
//
// Backing storage mechanics (local contiguous bytes vs. resident-promoted
// `ScalarCell` arrays) live in `storage`.

pub(crate) mod storage;

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::custody::resolve_single_structural_argument;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::ByteSequenceView;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::element_views::{CollectionStorage, ElementView};
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::ScalarType;
use semantic_vocabulary::StructuralTypeId;
use storage::{ArrayStorage, ArrayStorageHome};
use terminal_psi::StructuralAccess;
use terminal_psi::StructuralArgument;
use terminal_psi::StructuralParameterDeclaration;
use terminal_psi::StructuralPathSegment;
use terminal_psi::StructuralTypeDeclaration;
use terminal_psi::StructuralTypeShape;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalStructuralByteArrayValue {
    pub argument_index: u32,
    pub path: Vec<StructuralPathSegment>, // Only `Field` and `FixedIndex` segments are accepted at entry.
    pub bytes: Vec<u8>,                   // Must match the exact declared byte-array length.
}

// Only `BoundedView` carriers and fixed arrays of non-address unsigned 8-bit
// integers qualify as byte arrays; signed or address-width elements are excluded.
pub(crate) fn byte_array_length(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    array: StructuralTypeId,
) -> Option<u64> {
    if let StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedView {
        capacity,
        ..
    }) = types.get(&array)?.shape
    {
        return Some(capacity);
    }
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = types.get(&array)?.shape
    else {
        return None;
    };
    let StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(element)) =
        types.get(&element)?.shape
    else {
        return None;
    };
    (!element.is_address()
        && element.sign() == semantic_vocabulary::IntegerSign::Unsigned
        && element.bits() == Some(8))
    .then_some(length)
}

pub(crate) fn array_path_type(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    terminal_semantics::runtime_structural_path_tip(types, structural_type, path)
        .map(|declaration| declaration.id)
}

impl TerminalExecution<'_> {
    fn check_byte_view_handback(
        &self,
        value: &TerminalStructuralValue,
        argument: &StructuralArgument,
        parameter: &StructuralParameterDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        if !value.projected_qualifications.is_empty() {
            return Err(malformed());
        }
        let domains = self.program.catalogs.types.structural_domains.iter();
        let original = terminal_semantics::byte_qualification_predicates_in(
            domains.clone(),
            value.structural_type,
            &value.qualifications,
        )
        .ok_or(malformed())?;
        let required = terminal_semantics::byte_parameter_predicates_in(domains, parameter)
            .ok_or(malformed())?;
        if !original.implies(required)
            || (argument.access == StructuralAccess::MutableBorrow && !required.implies(original))
        {
            return Err(malformed());
        }
        Ok(())
    }

    pub(crate) fn bind_byte_arrays(
        &mut self,
        arguments: &[TerminalStructuralByteArrayValue],
    ) -> Result<(), TerminalInterpretError> {
        if arguments.is_empty() {
            return Ok(());
        }
        let machine = self.program.machine(self.current_machine)?;
        let structural_types = self.structural_types();
        let mut storage = RuntimeRows::new(self.account.as_ref());
        let mut descriptors =
            crate::storage::runtime_rows::DensePlaceRows::new_local(self.local_account.as_ref());
        for argument in arguments {
            if !argument.path.iter().all(|segment| {
                matches!(
                    segment,
                    StructuralPathSegment::Field(_) | StructuralPathSegment::FixedIndex(_)
                )
            }) {
                return Err(malformed());
            }
            let parameter = machine
                .structural_parameters
                .get(argument.argument_index as usize)
                .ok_or(malformed())?;
            if !matches!(
                parameter.access,
                StructuralAccess::Owned | terminal_psi::borrowed_access_pair_pattern!()
            ) || !matches!(
                parameter.multiplicity,
                terminal_psi::nonlinear_multiplicity_pair_pattern!()
            ) || !parameter.qualifications.is_empty()
                || !parameter.projected_qualifications.is_empty()
                || crate::engine::custody::place_is_claimed(&self.live_claims, parameter.place)
            {
                return Err(malformed());
            }
            let root = self.structural_value(parameter.place)?;
            if !root.qualifications.is_empty() || root.structural_type != parameter.structural_type
            {
                return Err(malformed());
            }
            let array_type =
                array_path_type(&structural_types, root.structural_type, &argument.path)
                    .ok_or(malformed())?;
            let length = byte_array_length(&structural_types, array_type).ok_or(malformed())?;
            if argument.bytes.len() as u128 != u128::from(length) {
                return Err(malformed());
            }
            let mut array = StructuralRuntimePlace::from(root);
            array.path.extend_from_slice(&argument.path);
            let bytes = ByteSequenceView::new(ByteSequenceStorage::copy(
                &argument.bytes,
                self.account.as_ref(),
            )?);
            if argument.path.is_empty()
                && matches!(
                    structural_types.get(&array_type).map(|row| &row.shape),
                    Some(StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                    ))
                )
                && matches!(
                    parameter.access,
                    terminal_psi::reading_borrow_pair_pattern!()
                )
            {
                let binding = if parameter.access == StructuralAccess::MutableBorrow {
                    ByteSequenceBinding::MutableArray {
                        array: array.clone().into(),
                        array_type,
                        offset: 0,
                        length,
                        referent: root.clone(),
                        descriptor_home: None,
                    }
                } else {
                    ByteSequenceBinding::Immutable(bytes.clone().with_descriptor_home(root.clone()))
                };
                if self.byte_sequence_values.contains_key(&parameter.place)
                    || descriptors.insert(parameter.place, binding)?.is_some()
                {
                    return Err(malformed());
                }
            }
            if self.structural_byte_storage.contains_key(&array)
                || storage
                    .insert(
                        array,
                        storage::StructuralByteArrayStorage::new(
                            array_type,
                            bytes,
                            self.account.as_ref(),
                        ),
                    )?
                    .is_some()
            {
                return Err(malformed());
            }
        }
        self.structural_byte_storage.validate_append(&storage)?;
        self.byte_sequence_values.validate_append(&descriptors)?;
        self.structural_byte_storage.append(&mut storage)?;
        self.byte_sequence_values.append(&mut descriptors)?;
        Ok(())
    }

    pub(crate) fn array_storage_root_staged(
        &self,
        place: semantic_vocabulary::PlaceId,
        identity_cursor: &mut Option<u64>,
        local_array_roots: &mut crate::storage::runtime_rows::DensePlaceRows<
            TerminalStructuralValue,
        >,
    ) -> Result<(TerminalStructuralValue, ArrayStorageHome), TerminalInterpretError> {
        let root = if let Some(array) = self.scalar_array_values.get(&place) {
            if self.structural_values.contains_key(&place) {
                return Err(malformed());
            }
            let root = match local_array_roots.get(&place) {
                Some(root) => root.clone(),
                None => {
                    let mut root = TerminalStructuralValue::minted(
                        self.local_structural_identities
                            .allocate_staged(identity_cursor)?,
                        array.structural_type,
                        array.qualifications.clone(),
                    );
                    root.projected_qualifications = array.projected_qualifications.clone();
                    local_array_roots.insert(place, root.clone())?;
                    root
                }
            };
            (
                root,
                ArrayStorageHome::Frame {
                    depth: self.call_stack.current(),
                    place,
                    structural_type: array.structural_type,
                },
            )
        } else if let Some(home) = self.loaned_byte_array_frame(place) {
            (self.structural_value(place)?.clone(), home)
        } else {
            (
                self.structural_value(place)?.clone(),
                ArrayStorageHome::Runtime,
            )
        };
        Ok(root)
    }

    fn byte_array_storage_staged(
        &self,
        source: &StructuralArgument,
        backing: CollectionStorage,
        identity_cursor: &mut Option<u64>,
        local_array_roots: &mut crate::storage::runtime_rows::DensePlaceRows<
            TerminalStructuralValue,
        >,
    ) -> Result<(TerminalStructuralValue, ArrayStorage), TerminalInterpretError> {
        let CollectionStorage {
            collection: selected,
            home,
            ..
        } = backing;
        let referent = match selected {
            Some(selected) => selected,
            None => {
                let (root, _) = self.array_storage_root_staged(
                    source.place,
                    identity_cursor,
                    local_array_roots,
                )?;
                let values = crate::storage::runtime_rows::DensePlaceRows::from_rows(
                    self.account.as_ref(),
                    [(source.place, root)],
                )?;
                resolve_single_structural_argument(&self.structural_types(), &values, source)?
            }
        };
        let mut storage_referent = StructuralRuntimePlace::from(&referent);
        let home = match home {
            Some(home) => {
                let (depth, place, structural_type) = home.storage.scalar_array_frame();
                storage_referent.path = home.path;
                ArrayStorageHome::Frame {
                    depth,
                    place,
                    structural_type,
                }
            }
            None => ArrayStorageHome::Runtime,
        };
        Ok((
            referent,
            ArrayStorage {
                referent: storage_referent,
                home,
            },
        ))
    }

    fn loaned_byte_array_frame(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<ArrayStorageHome> {
        let loan = self.element_view_values.get(&place)?;
        let types = self.structural_types();
        let (depth, frame_place, structural_type) = loan.complete_scalar_array_frame(&types)?;
        let array = self.frame_array(depth, frame_place)?;
        if array.structural_type != structural_type
            || !loan.matches_descriptor_home(self.structural_values.get(&place)?)
            || types.scalar_array_leaf_shape(structural_type)?.1
                != u64::try_from(array.len()).ok()?
        {
            return None;
        }
        Some(ArrayStorageHome::Frame {
            depth,
            place: frame_place,
            structural_type,
        })
    }

    fn byte_region_sequence_binding(
        &self,
        region: &crate::storage::reference::ReferenceByteRegion,
        offset: usize,
        length: usize,
        access: StructuralAccess,
        presentation: &TerminalStructuralValue,
        source_place: semantic_vocabulary::PlaceId,
    ) -> Result<ByteSequenceBinding, TerminalInterpretError> {
        let end = offset.checked_add(length).ok_or(malformed())?;
        if end > region.byte_length {
            return Err(malformed());
        }
        match &region.endpoint {
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::RepresentationByte(
                byte,
            ) => {
                let start = byte.index.checked_add(offset).ok_or(malformed())?;
                let stop = start.checked_add(length).ok_or(malformed())?;
                let view = byte
                    .view
                    .subslice(start, stop, access)
                    .ok_or(malformed())?
                    .with_descriptor_home(presentation.clone());
                Ok(ByteSequenceBinding::Representation(std::sync::Arc::new(
                    view,
                )))
            }
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::ArrayElement {
                array,
                index,
            } => {
                let start = index.checked_add(offset).ok_or(malformed())?;
                let shifted = crate::storage::reference::ReferenceByteRegion {
                    endpoint:
                        crate::storage::primitive_storage::PrimitiveStorageEndpoint::ArrayElement {
                            array: array.clone(),
                            index: start,
                        },
                    byte_length: length,
                };
                let layout =
                    crate::storage::element_views::representation::single_unsigned_byte_layout()?;
                let representation =
                    self.representation_view_from_byte_region(&shifted, access, layout)?;
                let view = ElementView::representation(
                    representation,
                    presentation.clone(),
                    access,
                    source_place,
                );
                Ok(ByteSequenceBinding::Representation(std::sync::Arc::new(
                    view,
                )))
            }
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::ViewByte {
                bytes,
                index,
            } => {
                if access != StructuralAccess::SharedBorrow {
                    return Err(malformed());
                }
                let start = index.checked_add(offset).ok_or(malformed())?;
                let stop = start.checked_add(length).ok_or(malformed())?;
                let sub = bytes
                    .subslice(start, stop)
                    .ok_or(malformed())?
                    .with_descriptor_home(presentation.clone());
                Ok(ByteSequenceBinding::Immutable(sub))
            }
            crate::storage::primitive_storage::PrimitiveStorageEndpoint::CaseTagByte { .. }
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::Projection { .. }
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::Scalar(_)
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(_)
            | crate::storage::primitive_storage::PrimitiveStorageEndpoint::OwnedArrayElement {
                ..
            } => Err(malformed()),
        }
    }

    pub(crate) fn establish_byte_array_binding(
        &self,
        source: &StructuralArgument,
        presentation: &TerminalStructuralValue,
        collection: &terminal_semantics::CollectionBacking,
        identity_cursor: &mut Option<u64>,
    ) -> Result<(TerminalStructuralValue, ByteSequenceBinding), TerminalInterpretError> {
        if !matches!(source.access, terminal_psi::reading_borrow_pair_pattern!()) {
            return Err(malformed().in_reference_formation("byte view source access"));
        }
        if collection.storage == terminal_semantics::CollectionStorage::Borrowed {
            let value = self
                .resolve_live_projection(source.place, &source.path, source.access)
                .map_err(|error| error.in_reference_formation("byte view borrowed source"))?;
            let binding = self
                .byte_descriptor_binding(source, &value)
                .map_err(|error| error.in_reference_formation("byte view source binding"))?;
            let length = self
                .byte_descriptor_length(&binding, &value)
                .map_err(|error| error.in_reference_formation("byte view source length"))?;
            if (source.access == StructuralAccess::MutableBorrow
                && !value.qualifications.is_empty())
                || match collection.extent {
                    terminal_semantics::CollectionExtent::Fixed(capacity) => length != capacity,
                    terminal_semantics::CollectionExtent::StoredLength => false,
                    terminal_semantics::CollectionExtent::Parameter { .. }
                    | terminal_semantics::CollectionExtent::Application(_)
                    | terminal_semantics::CollectionExtent::LiveLength { .. } => true,
                }
            {
                return Err(
                    malformed().in_reference_formation("byte view source qualifications or extent")
                );
            }
            let mut binding = self
                .reborrow_byte_sequence_binding(&binding, &value, source.access)
                .map_err(|error| error.in_reference_formation("byte view reborrow"))?;
            if source.access == StructuralAccess::SharedBorrow {
                return Ok((
                    presentation.clone(),
                    binding.with_descriptor_home(presentation.clone()),
                ));
            }
            let mut value = value;
            value.structural_type = presentation.structural_type;
            match &mut binding {
                ByteSequenceBinding::MutableArray {
                    referent,
                    descriptor_home,
                    ..
                } => {
                    if descriptor_home.is_some() {
                        *descriptor_home = Some(value.clone());
                        referent.structural_type = presentation.structural_type;
                    } else {
                        *referent = value.clone();
                    }
                    binding
                        .validate_mutable_referent(self, &value)
                        .map_err(|error| {
                            error.in_reference_formation("byte view representation")
                        })?;
                }
                ByteSequenceBinding::Immutable(bytes) => {
                    *bytes = bytes.clone().with_descriptor_home(value.clone());
                }
                ByteSequenceBinding::Representation(_)
                | ByteSequenceBinding::MutableOwner {
                    descriptor_home: Some(_),
                    ..
                } => {
                    binding = binding.with_descriptor_home(value.clone());
                    binding
                        .validate_mutable_referent(self, &value)
                        .map_err(|error| {
                            error.in_reference_formation("byte view representation")
                        })?;
                }
                ByteSequenceBinding::MutableField { .. }
                | ByteSequenceBinding::MutableOwner { .. } => {
                    return Err(malformed());
                }
            }
            return Ok((value, binding));
        }
        if source.access == StructuralAccess::SharedBorrow
            && matches!(
                collection.extent,
                terminal_semantics::CollectionExtent::LiveLength { .. }
            )
        {
            let (_, bytes) = self.bounded_owner_snapshot(source)?;
            let bytes = bytes.with_descriptor_home(presentation.clone());
            return Ok((presentation.clone(), ByteSequenceBinding::Immutable(bytes)));
        }
        let backing = self.element_collection_storage(source)?;
        if let Some(region) = backing.byte_region {
            let selected = backing.collection.ok_or_else(|| {
                malformed().in_reference_formation("byte view byte-region backing")
            })?;
            let length = byte_array_length(&self.structural_types(), selected.structural_type)
                .ok_or_else(|| {
                    malformed().in_reference_formation("byte view byte-region array type")
                })?;
            if (source.access == StructuralAccess::MutableBorrow
                && !selected.qualifications.is_empty())
                || collection.extent != terminal_semantics::CollectionExtent::Fixed(length)
                || region.byte_length as u128 != u128::from(length)
            {
                return Err(malformed()
                    .in_reference_formation("byte view byte-region qualifications or extent"));
            }
            let length = usize::try_from(length).map_err(|_| malformed())?;
            let binding = self
                .byte_region_sequence_binding(
                    &region,
                    0,
                    length,
                    source.access,
                    presentation,
                    source.place,
                )
                .map_err(|error| error.in_reference_formation("byte view byte-region binding"))?;
            return Ok((presentation.clone(), binding));
        }
        if let Some(tip @ crate::storage::reference::AggregateViewTip::Aggregate { view, .. }) =
            backing.view
        {
            let length = byte_array_length(&self.structural_types(), view.structural_type)
                .ok_or_else(|| {
                    malformed().in_reference_formation("aggregate byte-array presentation")
                })?;
            if source.access != StructuralAccess::SharedBorrow
                || collection.extent != terminal_semantics::CollectionExtent::Fixed(length)
                || view.byte_length != length
            {
                return Err(malformed().in_reference_formation("aggregate byte-array loan"));
            }
            let array = ElementView::shared_aggregate_array(
                backing.collection.ok_or(malformed())?,
                tip,
                backing.home,
                usize::try_from(length).map_err(|_| malformed())?,
                source.place,
            )
            .with_descriptor_home(presentation.clone());
            return Ok((
                presentation.clone(),
                ByteSequenceBinding::Representation(std::sync::Arc::new(array)),
            ));
        }
        let (mut referent, array) = self
            .byte_array_storage_staged(
                source,
                backing,
                identity_cursor,
                &mut crate::storage::runtime_rows::DensePlaceRows::new_local(
                    self.local_account.as_ref(),
                ),
            )
            .map_err(|error| error.in_reference_formation("byte view backing storage"))?;
        let array_type = referent.structural_type;
        let length = byte_array_length(&self.structural_types(), array_type)
            .ok_or_else(|| malformed().in_reference_formation("byte view backing array type"))?;
        if (source.access == StructuralAccess::MutableBorrow && !referent.qualifications.is_empty())
            || collection.extent != terminal_semantics::CollectionExtent::Fixed(length)
            || self
                .stored_byte_array_length(&array)
                .map_err(|error| error.in_reference_formation("byte view backing array length"))?
                as u128
                != u128::from(length)
        {
            return Err(
                malformed().in_reference_formation("byte view backing qualifications or extent")
            );
        }
        if source.access == StructuralAccess::SharedBorrow {
            let length = usize::try_from(length).map_err(|_| malformed())?;
            let bytes = self
                .stored_byte_array_snapshot(&array, 0, length)?
                .with_original_array(crate::storage::byte_sequences::OriginalByteArrayWindow {
                    array,
                    array_type,
                    offset: 0,
                    length,
                })
                .with_descriptor_home(presentation.clone());
            return Ok((presentation.clone(), ByteSequenceBinding::Immutable(bytes)));
        }
        referent.structural_type = presentation.structural_type;
        let binding = ByteSequenceBinding::MutableArray {
            array,
            array_type,
            offset: 0,
            length,
            referent: referent.clone(),
            descriptor_home: None,
        };
        binding
            .validate_mutable_referent(self, &referent)
            .map_err(|error| error.in_reference_formation("byte view installed array binding"))?;
        Ok((referent, binding))
    }

    pub(crate) fn prepare_array_view_argument_staged(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        identity_cursor: &mut Option<u64>,
        local_array_roots: &mut crate::storage::runtime_rows::DensePlaceRows<
            TerminalStructuralValue,
        >,
    ) -> Result<Option<(TerminalStructuralValue, ByteSequenceBinding)>, TerminalInterpretError>
    {
        if !matches!(
            parameter.access,
            terminal_psi::reading_borrow_pair_pattern!()
        ) || !self
            .structural_types()
            .get(&parameter.structural_type)
            .is_some_and(|declaration| declaration.shape.is_borrowed_byte_carrier())
        {
            return Ok(None);
        }
        if argument.access != parameter.access
            || crate::engine::custody::place_is_claimed(&self.live_claims, argument.place)
        {
            return Err(malformed());
        }
        if let Some(presented) = self.prepare_fixed_array_argument_staged(
            parameter,
            argument,
            identity_cursor,
            local_array_roots,
        )? {
            return Ok(Some(presented));
        }
        if !terminal_semantics::view_descriptor_parameter(parameter, self.structural_types()) {
            return Err(malformed());
        }
        if !argument.path.is_empty() {
            return Ok(None);
        }
        let Some(
            binding
            @ (ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::MutableArray { .. }),
        ) = self.byte_sequence_values.get(&argument.place)
        else {
            return Ok(None);
        };
        let value = self.structural_value(argument.place)?;
        let immutable = matches!(binding, ByteSequenceBinding::Immutable(_));
        if immutable && parameter.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        self.check_byte_view_handback(value, argument, parameter)?;
        let borrowed = self.reborrow_byte_sequence_binding(binding, value, parameter.access)?;
        if value.structural_type == parameter.structural_type {
            if immutable {
                return Ok(Some((value.clone(), borrowed)));
            }
            let mut presented = value.clone();
            if let ByteSequenceBinding::MutableArray {
                referent,
                descriptor_home: Some(_),
                ..
            } = binding
            {
                presented.opaque_identity = referent.opaque_identity;
                presented.path.clone_from(&referent.path);
            }
            let borrowed = borrowed.with_descriptor_home(presented.clone());
            return Ok(Some((presented, borrowed)));
        }

        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let source = machine
            .structural_parameters
            .iter()
            .find(|source| source.place == argument.place)
            .or_else(|| {
                body.find_block_structural_parameter(|source| source.place == argument.place)
            })
            .ok_or(malformed())?;
        let types = self.structural_types();
        if source.structural_type != value.structural_type || source.access != binding.access() {
            return Err(malformed());
        }
        use terminal_psi::ByteSequenceCarrier::{BorrowedView, BoundedView};
        if immutable {
            if !matches!(
                types.declaration(&source.structural_type)?.shape,
                StructuralTypeShape::ByteSequence(BoundedView { .. })
            ) || !matches!(
                types.declaration(&parameter.structural_type)?.shape,
                StructuralTypeShape::ByteSequence(BorrowedView { .. })
            ) {
                return Err(malformed());
            }
        } else if parameter.access != StructuralAccess::SharedBorrow
            || ![source.structural_type, parameter.structural_type]
                .iter()
                .all(|id| {
                    types.get(id).is_some_and(|decl| {
                        matches!(
                            decl.shape,
                            StructuralTypeShape::ByteSequence(BoundedView { .. })
                        )
                    })
                })
        {
            return Err(malformed());
        }
        let window =
            terminal_semantics::fixed_byte_array_window(types, source, argument, parameter)
                .ok_or(malformed())?;
        let ByteSequenceBinding::Immutable(bytes) = borrowed else {
            return Err(malformed());
        };
        if !window.backing_path.is_empty()
            || window.offset != 0
            || bytes.len() as u128 != u128::from(window.length)
            || (!immutable && !value.projected_qualifications.is_empty())
        {
            return Err(malformed());
        }
        let mut presented = value.clone();
        presented.structural_type = parameter.structural_type;
        presented.qualifications = parameter.qualifications.to_vec();
        let borrowed =
            ByteSequenceBinding::Immutable(bytes.with_descriptor_home(presented.clone()));
        Ok(Some((presented, borrowed)))
    }

    /// A fixed array supplies temporary descriptor storage for this call.
    /// Authenticate the actual backing before classifying resident views;
    /// neither this descriptor nor its parameter owns the array.
    fn prepare_fixed_array_argument_staged(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        identity_cursor: &mut Option<u64>,
        local_array_roots: &mut crate::storage::runtime_rows::DensePlaceRows<
            TerminalStructuralValue,
        >,
    ) -> Result<Option<(TerminalStructuralValue, ByteSequenceBinding)>, TerminalInterpretError>
    {
        let root_type = self.live_structural_type(argument.place)?;
        let backing_path = match argument.path.split_last() {
            Some((StructuralPathSegment::FixedRange { .. }, backing)) => backing,
            _ => &argument.path,
        };
        let Some(array_type) = array_path_type(&self.structural_types(), root_type, backing_path)
        else {
            return Ok(None);
        };
        let Some(length) = byte_array_length(&self.structural_types(), array_type) else {
            return Ok(None);
        };
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        if let Some((operation, _)) = body.producing_operation(machine, argument.place)
            && operation.result.structural().is_some_and(|result| {
                !matches!(
                    result.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                ) || !result.claims.is_empty()
            })
        {
            return Err(malformed());
        }
        let source = body
            .structural_argument_source(machine, argument.place, 0)
            .ok_or(malformed())?;
        if source.structural_type != root_type {
            return Err(malformed());
        }
        let window = terminal_semantics::fixed_byte_array_loan(
            self.structural_types(),
            self.program.catalogs.types.structural_domains.iter(),
            &source,
            argument,
            parameter,
        )
        .ok_or(malformed())?;
        let backing_argument = StructuralArgument {
            place: argument.place,
            path: (window.backing_path.to_vec()).into(),
            access: argument.access,
        };
        let backing = self.element_collection_storage(&backing_argument)?;
        if let Some(region) = backing.byte_region {
            let mut referent = backing.collection.ok_or(malformed())?;
            if region.byte_length as u128 != u128::from(length) {
                return Err(malformed());
            }
            let start = usize::try_from(window.offset).map_err(|_| malformed())?;
            let slice_length = usize::try_from(window.length).map_err(|_| malformed())?;
            referent.structural_type = parameter.structural_type;
            referent.qualifications = parameter.qualifications.to_vec();
            if let Some(segment @ StructuralPathSegment::FixedRange { .. }) = argument.path.last() {
                referent.path.push(segment.clone());
            }
            let binding = self.byte_region_sequence_binding(
                &region,
                start,
                slice_length,
                parameter.access,
                &referent,
                argument.place,
            )?;
            if parameter.access == StructuralAccess::MutableBorrow {
                binding.validate_mutable_referent(self, &referent)?;
            }
            return Ok(Some((referent, binding)));
        }
        let (mut referent, array) = self.byte_array_storage_staged(
            &backing_argument,
            backing,
            identity_cursor,
            local_array_roots,
        )?;
        if self.stored_byte_array_length(&array)? as u128 != u128::from(length) {
            return Err(malformed());
        }
        referent.structural_type = parameter.structural_type;
        referent.qualifications = parameter.qualifications.to_vec();
        if let Some(segment @ StructuralPathSegment::FixedRange { .. }) = argument.path.last() {
            referent.path.push(segment.clone());
        }
        if parameter.access == StructuralAccess::SharedBorrow {
            let start = usize::try_from(window.offset).map_err(|_| malformed())?;
            let end = usize::try_from(
                window
                    .offset
                    .checked_add(window.length)
                    .ok_or(malformed())?,
            )
            .map_err(|_| malformed())?;
            let descriptor = self
                .stored_byte_array_snapshot(&array, start, end)?
                .with_original_array(crate::storage::byte_sequences::OriginalByteArrayWindow {
                    array: array.clone(),
                    array_type,
                    offset: start,
                    length: end - start,
                })
                .with_descriptor_home(referent.clone());
            return Ok(Some((referent, ByteSequenceBinding::Immutable(descriptor))));
        }
        Ok(Some((
            referent.clone(),
            ByteSequenceBinding::MutableArray {
                array,
                array_type,
                offset: window.offset,
                length: window.length,
                referent,
                descriptor_home: None,
            },
        )))
    }
}
