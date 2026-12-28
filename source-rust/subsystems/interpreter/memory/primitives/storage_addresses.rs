// Resolves storage locations to canonical `ScalarStorageAddress` identities, encodes them into injective non-zero odd `u64` tokens, and computes observed location alignments.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorageHome;
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
};
use crate::engine::execution::TerminalExecution;
use crate::engine::execution::frame_field_mut;
use crate::storage::primitive_storage::{PrimitiveStorageEndpoint, scalar_field_projection};
use semantic_vocabulary::{IntegerValue, ScalarType};
use terminal_psi::{Operation, StructuralArgument, StructuralPathSegment};
use terminal_semantics::reference_storage_size;

fn exhausted() -> TerminalInterpretError {
    TerminalInterpretError::StructuralIdentityExhausted
}

pub(crate) enum LocationEndpoint {
    Primitive(PrimitiveStorageEndpoint),
    Frame(crate::storage::element_views::ElementViewHome),
}

type Coordinate = (u64, u64);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ScalarStorageAddressKey {
    Scalar(StructuralRuntimePlace),
    Field(StructuralScalarRuntimeField),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct ScalarStorageAddress {
    namespace: u64, // Per-instance exposure namespace; keeps identical paths in separate instances distinct.
    root: u64,      // Opaque structural identity of the owning allocation root.
    path: Vec<Coordinate>, // `(kind, id)` steps: 0=index, 1=field, 2=case, 3=member scalar field, 4=case payload scalar field.
}

/// An interval in one original packed array, in the issuing instance's coordinates.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ByteAddressRange<'a> {
    namespace: u64,
    root: u64,
    path: &'a [Coordinate],
    start: u64,
    end: u64,
}

impl ByteAddressRange<'_> {
    pub(crate) fn overlaps(&self, other: &Self) -> bool {
        self.namespace == other.namespace
            && self.root == other.root
            && self.path == other.path
            && self.start < other.end
            && other.start < self.end
    }
}

impl ScalarStorageAddress {
    pub(crate) fn byte_range(
        &self,
        offset: usize,
        count: usize,
    ) -> Result<ByteAddressRange<'_>, TerminalInterpretError> {
        let Some(((0, first), path)) = self.path.split_last() else {
            return Err(malformed());
        };
        let start = first
            .checked_add(u64::try_from(offset).map_err(|_| exhausted())?)
            .ok_or_else(exhausted)?;
        let end = start
            .checked_add(u64::try_from(count).map_err(|_| exhausted())?)
            .ok_or_else(exhausted)?;
        Ok(ByteAddressRange {
            namespace: self.namespace,
            root: self.root,
            path,
            start,
            end,
        })
    }

    fn byte_offset(
        &self,
        offset: usize,
    ) -> Result<(Option<u64>, u64, Vec<Coordinate>), TerminalInterpretError> {
        let mut path = self.path.clone();
        let Some((0, first)) = path.last_mut() else {
            return Err(malformed());
        };
        *first = first
            .checked_add(u64::try_from(offset).map_err(|_| exhausted())?)
            .ok_or_else(exhausted)?;
        Ok((Some(self.namespace), self.root, path))
    }
}

// Appends `value + 1` in a self-delimiting Elias-gamma-style bit prefix
// (`width - 1` zero bits followed by the `width`-bit binary value) so variable-
// length coordinate sequences decode unambiguously without collisions.
fn append_code(bits: &mut u64, value: u64) -> Result<(), TerminalInterpretError> {
    let value = value.checked_add(1).ok_or_else(exhausted)?;
    let width = u64::BITS - value.leading_zeros();
    let shift = width
        .checked_mul(2)
        .and_then(|width| width.checked_sub(1))
        .ok_or_else(exhausted)?;
    let scale = 1_u64.checked_shl(shift).ok_or_else(exhausted)?;
    *bits = bits
        .checked_mul(scale)
        .and_then(|bits| bits.checked_add(value))
        .ok_or_else(exhausted)?;
    Ok(())
}

// Packs `(namespace, root, path)` into a single injective `u64` with a trailing
// 1 bit so every valid encoded address is non-zero and odd.
fn encode(namespace: u64, root: u64, path: &[Coordinate]) -> Result<u64, TerminalInterpretError> {
    let mut bits = 1;
    append_code(&mut bits, namespace)?;
    append_code(&mut bits, root)?;
    append_code(
        &mut bits,
        u64::try_from(path.len()).map_err(|_| exhausted())?,
    )?;
    for (kind, coordinate) in path {
        append_code(&mut bits, *kind)?;
        append_code(&mut bits, *coordinate)?;
    }
    bits.checked_mul(2)
        .and_then(|bits| bits.checked_add(1))
        .ok_or_else(exhausted)
}

fn push_path_coordinates(
    path: &[StructuralPathSegment],
    out: &mut Vec<Coordinate>,
) -> Result<(), TerminalInterpretError> {
    for segment in path {
        out.push(match segment {
            StructuralPathSegment::FixedIndex(index) => (0, *index),
            StructuralPathSegment::Field(field) => (1, u64::from(field.0)),
            StructuralPathSegment::Case(case) => (2, case.get()),
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RuntimeIndex { .. }
            | StructuralPathSegment::RepresentationView { .. }
            | StructuralPathSegment::Referent => return Err(malformed()),
        });
    }
    Ok(())
}

fn path_coordinates(
    path: &[StructuralPathSegment],
) -> Result<Vec<Coordinate>, TerminalInterpretError> {
    let mut out = Vec::with_capacity(path.len());
    push_path_coordinates(path, &mut out)?;
    Ok(out)
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_machine_address(
        &mut self,
        operation: &Operation,
        machine: semantic_vocabulary::MachineId,
    ) -> Result<(), TerminalInterpretError> {
        let _ = self.program.machine(machine)?;
        let result = operation.result.scalar().ok_or(malformed())?;
        let ScalarType::Integer(scalar_type) = result.scalar_type else {
            return Err(malformed());
        };
        if !scalar_type.is_address() {
            return Err(malformed());
        }
        let _ = self
            .local_structural_identities
            .exposure_namespace
            .ok_or_else(exhausted)?;
        let address = self
            .guest_address_table
            .alloc_machine(machine)
            .ok_or_else(exhausted)?;
        let value = IntegerValue::Unsigned(u128::from(address));
        if !scalar_type.admits(value) {
            return Err(exhausted());
        }
        self.values.insert(
            result.id,
            TerminalScalarValue::Integer { scalar_type, value },
        )?;
        Ok(())
    }

    pub(crate) fn scalar_storage_address(
        &self,
        key: &ScalarStorageAddressKey,
    ) -> Result<ScalarStorageAddress, TerminalInterpretError> {
        if let Some(original) = self.component_borrowed_addresses.get(key) {
            return Ok(original.clone());
        }
        let (home, final_field) = match key {
            ScalarStorageAddressKey::Scalar(home) => (home, None),
            ScalarStorageAddressKey::Field(field) => {
                let kind = match field.namespace {
                    crate::boundary::values::StructuralFieldNamespace::Member => 3,
                    crate::boundary::values::StructuralFieldNamespace::CasePayload => 4,
                };
                (&field.parent, Some((kind, field.field.get())))
            }
        };
        let mut path = Vec::with_capacity(home.path.len() + usize::from(final_field.is_some()));
        push_path_coordinates(&home.path, &mut path)?;
        if let Some(final_field) = final_field {
            path.push(final_field);
        }
        Ok(ScalarStorageAddress {
            namespace: self
                .local_structural_identities
                .exposure_namespace
                .ok_or_else(exhausted)?,
            root: home.opaque_identity,
            path,
        })
    }

    pub(crate) fn storage_location_endpoint(
        &self,
        source: &StructuralArgument,
        scalar_type: Option<ScalarType>,
    ) -> Result<LocationEndpoint, TerminalInterpretError> {
        let Some(scalar_type) = scalar_type else {
            let selected = self.element_collection_storage(source)?;
            if let Some(crate::storage::reference::AggregateViewTip::Aggregate { view, backing }) =
                selected.view
                && (view.byte_offset != 0
                    || reference_storage_size(self.structural_types(), backing)
                        != Some(view.byte_length))
            {
                return Err(TerminalInterpretError::StructuralArgumentPreparation {
                    stage: "storage address",
                    detail: "an aggregate re-view window has no canonical storage address endpoint"
                        .into(),
                });
            }
            if let Some(home) = selected.home {
                self.owned_array_home(&home.storage)?;
                return Ok(LocationEndpoint::Frame(home));
            }
            let place =
                StructuralRuntimePlace::from(selected.collection.as_ref().ok_or(malformed())?);
            return Ok(LocationEndpoint::Primitive(
                PrimitiveStorageEndpoint::Scalar(place),
            ));
        };
        if let Some((prefix, field_path)) = scalar_field_projection(&source.path) {
            let projection = self.resolve_live_storage_projection(
                source.place,
                prefix,
                terminal_psi::StructuralAccess::SharedBorrow,
            )?;
            let carrier = projection.value;
            let view = projection.view_tip;
            if let Some(view) = view {
                return self
                    .aggregate_view_primitive_access(
                        &carrier,
                        view,
                        field_path,
                        projection.collection_home.as_ref().or_else(|| {
                            self.aggregate_argument_backings
                                .get(&source.place)
                                .and_then(|backing| backing.collection_home.as_ref())
                        }),
                        false,
                    )
                    .map(|(storage, _, _)| LocationEndpoint::Primitive(storage.endpoint));
            }
            if let Some(observed) =
                self.scalar_field_at_carrier(carrier, view, field_path, scalar_type)?
            {
                if let Some(region) = &projection.byte_region {
                    let relative = observed
                        .leaf
                        .path
                        .strip_prefix(observed.carrier.path.as_slice())
                        .ok_or(malformed())?;
                    let (storage, _) =
                        self.captured_byte_region_access(&observed.carrier, region, relative)?;
                    return Ok(LocationEndpoint::Primitive(storage.endpoint));
                }
                return Ok(LocationEndpoint::Primitive(
                    self.reference_byte_region_access(&observed.carrier, &observed.leaf)?
                        .map(|(storage, _)| storage.endpoint)
                        .unwrap_or(PrimitiveStorageEndpoint::ScalarField(observed.cell)),
                ));
            }
        }
        self.primitive_access(source.place, false, &source.path)
            .map(|(storage, _, _)| LocationEndpoint::Primitive(storage.endpoint))
    }

    fn array_storage_identity(
        &mut self,
        depth: usize,
        place: semantic_vocabulary::PlaceId,
    ) -> Result<u64, TerminalInterpretError> {
        let mut cursor = self.local_structural_identities.cursor();
        let identity = self.array_storage_identity_staged(depth, place, &mut cursor)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(identity)
    }

    pub(crate) fn array_storage_identity_staged(
        &mut self,
        depth: usize,
        place: semantic_vocabulary::PlaceId,
        cursor: &mut Option<u64>,
    ) -> Result<u64, TerminalInterpretError> {
        if let Some(identity) = self
            .frame_array(depth, place)
            .ok_or(malformed())?
            .storage_identity
        {
            return Ok(identity);
        }
        let identity = self.local_structural_identities.allocate_staged(cursor)?;
        let arrays = frame_field_mut!(self, depth, scalar_array_values);
        arrays
            .backing_mut(&place)
            .ok_or(malformed())?
            .storage_identity = Some(identity);
        Ok(identity)
    }

    /// Resolve the caller's address before lending an array window across
    /// instances. The receiving component never interprets a caller frame.
    pub(crate) fn lent_array_window_address(
        &mut self,
        window: &crate::storage::byte_sequences::OriginalByteArrayWindow,
    ) -> Result<Option<ScalarStorageAddress>, TerminalInterpretError> {
        let end = window
            .offset
            .checked_add(window.length)
            .ok_or(malformed())?;
        if end > self.stored_byte_array_length(&window.array)? {
            return Err(malformed());
        }
        if window.length == 0 {
            return Ok(None);
        }
        let (namespace, root, path) =
            self.endpoint_identity(PrimitiveStorageEndpoint::ArrayElement {
                array: window.array.clone(),
                index: window.offset,
            })?;
        Ok(Some(ScalarStorageAddress {
            namespace: namespace
                .or(self.local_structural_identities.exposure_namespace)
                .ok_or_else(exhausted)?,
            root,
            path,
        }))
    }

    fn endpoint_identity(
        &mut self,
        endpoint: PrimitiveStorageEndpoint,
    ) -> Result<(Option<u64>, u64, Vec<Coordinate>), TerminalInterpretError> {
        let selected = match endpoint {
            PrimitiveStorageEndpoint::RepresentationByte(_) => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "representation byte address requires its original scalar byte placement",
                ));
            }
            PrimitiveStorageEndpoint::Projection {
                fragments, stored, ..
            } => {
                let [first] = fragments.as_slice() else {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "composed scalar observations have no single storage-address endpoint",
                    ));
                };
                let endpoint = first.contiguous_address_endpoint(stored).ok_or(
                    TerminalInterpretError::UnsupportedSemanticVariant(
                        "storage-address exposure requires a contiguous original scalar endpoint",
                    ),
                )?;
                return self.endpoint_identity(endpoint);
            }
            PrimitiveStorageEndpoint::CaseTagByte { home, owner, index } => {
                let layout = crate::storage::provider_storage::value_image::geometry::ImageGeometry::for_execution(self).sum_layout(owner)?;
                if u64::from(index) >= layout.tag.byte_size {
                    return Err(malformed());
                }
                let offset = layout
                    .tag_byte_offset
                    .checked_add(u64::from(index))
                    .ok_or_else(exhausted)?;
                let mut address =
                    self.scalar_storage_address(&ScalarStorageAddressKey::Scalar(home))?;
                if offset != 0 {
                    address.path.push((0, offset));
                }
                return Ok((Some(address.namespace), address.root, address.path));
            }
            PrimitiveStorageEndpoint::Scalar(place) => {
                let address =
                    self.scalar_storage_address(&ScalarStorageAddressKey::Scalar(place))?;
                return Ok((Some(address.namespace), address.root, address.path));
            }
            PrimitiveStorageEndpoint::ScalarField(field) => {
                let address =
                    self.scalar_storage_address(&ScalarStorageAddressKey::Field(field))?;
                return Ok((Some(address.namespace), address.root, address.path));
            }
            PrimitiveStorageEndpoint::OwnedArrayElement { home, index } => {
                let (depth, place, _) = home.scalar_array_frame();
                StructuralRuntimePlace {
                    opaque_identity: self.array_storage_identity(depth, place)?,
                    path: vec![StructuralPathSegment::FixedIndex(
                        u64::try_from(index).map_err(|_| exhausted())?,
                    )],
                }
            }
            PrimitiveStorageEndpoint::ArrayElement { array, index } => {
                let (mut place, index) = match array.home {
                    ArrayStorageHome::Component => {
                        let original = self.component_byte_arrays.require(&array.referent)?;
                        if index >= original.cells.cells().len() {
                            return Err(malformed());
                        }
                        return original
                            .first
                            .as_ref()
                            .ok_or(malformed())?
                            .byte_offset(index);
                    }
                    ArrayStorageHome::Runtime => (array.referent, index),
                    ArrayStorageHome::Frame { depth, place, .. } => {
                        // Nested frame arrays share packed storage, so include the
                        // selected array's base just as direct element access does.
                        let (start, end) = self.frame_byte_array_window(&array)?;
                        let index = start
                            .checked_add(index)
                            .filter(|index| *index < end)
                            .ok_or(malformed())?;
                        (
                            StructuralRuntimePlace {
                                opaque_identity: self.array_storage_identity(depth, place)?,
                                path: Vec::new(),
                            },
                            index,
                        )
                    }
                };
                place.path.push(StructuralPathSegment::FixedIndex(
                    u64::try_from(index).map_err(|_| exhausted())?,
                ));
                place
            }
            PrimitiveStorageEndpoint::ViewByte { bytes, index } => {
                if let Some((original, offset)) = bytes.component_array_address(index) {
                    return original.byte_offset(offset);
                }
                if bytes.original_array().is_some() {
                    let original =
                        crate::storage::primitive_storage::original_scalar_storage_endpoint(
                            self,
                            &PrimitiveStorageEndpoint::ViewByte { bytes, index },
                        )?;
                    return self.endpoint_identity(original);
                }
                let (namespace, index) = bytes
                    .storage_address_coordinate(index)
                    .ok_or_else(exhausted)?;
                return Ok((
                    Some(namespace),
                    0,
                    path_coordinates(&[StructuralPathSegment::FixedIndex(index)])?,
                ));
            }
        };
        Ok((
            None,
            selected.opaque_identity,
            path_coordinates(&selected.path)?,
        ))
    }

    /// Query the selected allocation and its physical byte offset. An exposed
    /// address is an identity token in Psi and carries no alignment bits.
    fn location_alignment(
        &self,
        endpoint: LocationEndpoint,
    ) -> Result<u64, TerminalInterpretError> {
        use crate::boundary::values::StructuralFieldNamespace;
        use crate::storage::provider_storage::value_image::geometry::ImageGeometry;
        use terminal_psi::StructuralPathSegment as Step;
        let missing = || {
            TerminalInterpretError::UnsupportedSemanticVariant(
                "location alignment needs the original selected storage geometry",
            )
        };
        let types = self.structural_types();
        let geometry = ImageGeometry::for_execution(self);
        let alignment = |root, path: &[Step]| {
            let (_, base) = geometry.layout(root)?;
            geometry
                .region(root, path)
                .and_then(|region| region.alignment_at(base))
                .ok_or_else(missing)
        };
        let array_element = |root, ordinal: usize| {
            let path = terminal_semantics::scalar_array_leaf_path(
                types.values(),
                root,
                u64::try_from(ordinal).map_err(|_| malformed())?,
            )
            .ok_or_else(missing)?;
            alignment(root, &path)
        };
        let scalar_location =
            |place: &StructuralRuntimePlace, field: Option<&StructuralScalarRuntimeField>| {
                let allocation = self
                    .owned_allocation_at(place.opaque_identity, &place.path)?
                    .ok_or_else(missing)?
                    .value;
                let mut path = place
                    .path
                    .strip_prefix(allocation.path.as_slice())
                    .ok_or(malformed())?
                    .to_vec();
                if let Some(field) = field {
                    let owner = terminal_semantics::runtime_structural_path_tip(
                        types,
                        allocation.structural_type,
                        &path,
                    )
                    .ok_or_else(missing)?;
                    let fields = match (&owner.shape, field.namespace) {
                        (
                            terminal_psi::record_or_mixed_shape_pattern!(fields),
                            StructuralFieldNamespace::Member,
                        ) => fields,
                        (
                            terminal_psi::sum_or_mixed_shape_pattern!(cases),
                            StructuralFieldNamespace::CasePayload,
                        ) => {
                            let tag = self.require_case(place)?;
                            if tag.structural_type != owner.id {
                                return Err(malformed());
                            }
                            if !matches!(path.last(), Some(Step::Case(case)) if *case == tag.case) {
                                path.push(Step::Case(tag.case));
                            }
                            &terminal_psi::find_structural_case(cases, tag.case)
                                .ok_or(malformed())?
                                .fields
                        }
                        _ => return Err(malformed()),
                    };
                    let leaf =
                        terminal_psi::live_field_by_id(fields, field.field).ok_or(malformed())?;
                    path.push(Step::Field(leaf.identity));
                }
                alignment(allocation.structural_type, &path)
            };
        let endpoint = match endpoint {
            LocationEndpoint::Frame(home) => {
                return alignment(home.storage.scalar_array_frame().2, &home.path);
            }
            LocationEndpoint::Primitive(endpoint) => endpoint,
        };
        match endpoint {
            PrimitiveStorageEndpoint::Scalar(place) => scalar_location(&place, None),
            PrimitiveStorageEndpoint::ScalarField(field) => {
                scalar_location(&field.parent, Some(&field))
            }
            PrimitiveStorageEndpoint::OwnedArrayElement { home, index } => {
                array_element(home.scalar_array_frame().2, index)
            }
            PrimitiveStorageEndpoint::ArrayElement { array, index } => match array.home {
                ArrayStorageHome::Component => Ok(1),
                ArrayStorageHome::Runtime => {
                    let mut place = array.referent;
                    place.path.push(Step::FixedIndex(
                        u64::try_from(index).map_err(|_| malformed())?,
                    ));
                    scalar_location(&place, None)
                }
                ArrayStorageHome::Frame {
                    structural_type, ..
                } => {
                    let (start, end) = self.frame_byte_array_window(&array)?;
                    let ordinal = start
                        .checked_add(index)
                        .filter(|ordinal| *ordinal < end)
                        .ok_or(malformed())?;
                    array_element(structural_type, ordinal)
                }
            },
            PrimitiveStorageEndpoint::CaseTagByte { .. } => Ok(1),
            PrimitiveStorageEndpoint::ViewByte { bytes, index } if index < bytes.len() => Ok(1),
            PrimitiveStorageEndpoint::RepresentationByte(byte) if byte.index < byte.view.len() => {
                Ok(1)
            }
            PrimitiveStorageEndpoint::Projection {
                fragments, stored, ..
            } => {
                let [fragment] = fragments.as_slice() else {
                    return Err(missing());
                };
                self.location_alignment(LocationEndpoint::Primitive(
                    fragment
                        .contiguous_address_endpoint(stored)
                        .ok_or_else(missing)?,
                ))
            }
            PrimitiveStorageEndpoint::ViewByte { .. }
            | PrimitiveStorageEndpoint::RepresentationByte(_) => Err(missing()),
        }
    }

    pub(crate) fn execute_storage_alignment(
        &mut self,
        operation: &Operation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.scalar().ok_or(malformed())?;
        let ScalarType::Integer(integer) = result.scalar_type else {
            return Err(malformed());
        };
        if !terminal_psi::StorageLocationQuery::Alignment.admits_result(result.scalar_type)
            || source.access != terminal_psi::StructuralAccess::SharedBorrow
        {
            return Err(malformed());
        }
        let alignment = self.observed_location_alignment(
            source,
            self.live_structural_type(source.place)?,
            &source.path,
        )?;
        self.values.insert(
            result.id,
            TerminalScalarValue::Integer {
                scalar_type: integer,
                value: IntegerValue::Unsigned(u128::from(alignment)),
            },
        )?;
        Ok(())
    }

    pub(crate) fn observed_location_alignment(
        &self,
        source: &StructuralArgument,
        observed_type: semantic_vocabulary::StructuralTypeId,
        observed_path: &[StructuralPathSegment],
    ) -> Result<u64, TerminalInterpretError> {
        let scalar = terminal_semantics::primitive_read_projection_type(
            self.structural_types(),
            self.live_structural_type(source.place)?,
            &source.path,
        );
        let endpoint = self.storage_location_endpoint(source, scalar)?;
        let geometry =
            crate::storage::provider_storage::value_image::geometry::ImageGeometry::for_execution(
                self,
            );
        let limit = geometry
            .location_alignment_limit(observed_type, observed_path)
            .ok_or(malformed())?;
        Ok(self.location_alignment(endpoint)?.min(limit))
    }

    pub(crate) fn execute_storage_address(
        &mut self,
        operation: &Operation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.scalar().ok_or(malformed())?;
        let ScalarType::Integer(integer) = result.scalar_type else {
            return Err(malformed());
        };
        if !integer.is_address() {
            return Err(malformed());
        }
        let address = self.borrowed_storage_identity(source)?;
        let integer_bits = integer.bits().unwrap_or(64);
        let addr = self.record_exposed_storage_address(address, source, integer_bits)?;
        let value = IntegerValue::Unsigned(u128::from(addr));
        if !integer.admits(value) {
            return Err(exhausted());
        }
        self.values.insert(
            result.id,
            TerminalScalarValue::Integer {
                scalar_type: integer,
                value,
            },
        )?;
        Ok(())
    }

    pub(crate) fn encoded_storage_address(
        &mut self,
        source: &StructuralArgument,
    ) -> Result<u64, TerminalInterpretError> {
        let shared = StructuralArgument {
            place: source.place,
            path: source.path.clone(),
            access: terminal_psi::StructuralAccess::SharedBorrow,
        };
        let address = self.borrowed_storage_identity(&shared)?;
        encode(address.namespace, address.root, &address.path)
    }

    /// Compare loans by the storage they refer to. Only the Omega
    /// operation exposing an integer address needs to encode this path
    /// into a machine word.
    pub(crate) fn borrowed_storage_identity(
        &mut self,
        source: &StructuralArgument,
    ) -> Result<ScalarStorageAddress, TerminalInterpretError> {
        if source.access != terminal_psi::StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let scalar_type = terminal_semantics::primitive_read_projection_type(
            self.structural_types(),
            self.live_structural_type(source.place)?,
            &source.path,
        );
        let endpoint = match self.storage_location_endpoint(source, scalar_type)? {
            LocationEndpoint::Primitive(endpoint) => endpoint,
            LocationEndpoint::Frame(home) => {
                let (depth, place, _) = home.storage.scalar_array_frame();
                PrimitiveStorageEndpoint::Scalar(StructuralRuntimePlace {
                    opaque_identity: self.array_storage_identity(depth, place)?,
                    path: home.path,
                })
            }
        };
        let (namespace, root, path) = self.endpoint_identity(endpoint)?;
        Ok(ScalarStorageAddress {
            namespace: namespace
                .or(self.local_structural_identities.exposure_namespace)
                .ok_or_else(exhausted)?,
            root,
            path,
        })
    }
}

#[cfg(test)]
mod tests;
