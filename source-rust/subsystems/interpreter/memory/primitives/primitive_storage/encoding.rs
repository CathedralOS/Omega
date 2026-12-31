// Encodes and decodes scalars as little-endian bit/byte representations, positions reference storage windows, and projects captured byte regions.

use super::{PrimitiveLoan, PrimitiveStorage, PrimitiveStorageEncoding, PrimitiveStorageEndpoint};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::custody::resolve_structural_path_type;
use crate::engine::execution::TerminalExecution;
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use semantic_vocabulary::{
    IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarType,
};
use terminal_semantics::{reference_storage_byte_width, reference_storage_view_is_compatible};

// Check the remaining capacity without forming a potentially overflowing end.
fn byte_region_fits(offset: usize, length: usize, capacity: usize) -> bool {
    offset <= capacity && length <= capacity - offset
}

#[derive(PartialEq, Eq)]
struct ReferenceByteRegionProjection {
    region: crate::storage::reference::ReferenceByteRegion,
    scalar: Option<(ScalarType, ScalarType)>,
}

impl ReferenceByteRegionProjection {
    // Capturing the same provider element twice creates two fresh byte views.
    // Compare the projected storage, retaining the access and scalar checks.
    fn agrees_with(&self, other: &Self) -> Result<bool, TerminalInterpretError> {
        if self == other {
            return Ok(true);
        }
        let (
            PrimitiveStorageEndpoint::RepresentationByte(left),
            PrimitiveStorageEndpoint::RepresentationByte(right),
        ) = (&self.region.endpoint, &other.region.endpoint)
        else {
            return Ok(false);
        };
        if self.scalar != other.scalar || left.view.access() != right.view.access() {
            return Ok(false);
        }
        let Some(range) = left
            .view
            .provider_byte_range(left.index, self.region.byte_length)?
        else {
            return Ok(false);
        };
        Ok(right
            .view
            .provider_byte_range(right.index, other.region.byte_length)?
            == Some(range))
    }

    fn scalar_storage(self) -> Result<(PrimitiveStorage, ScalarType), TerminalInterpretError> {
        let (logical_scalar, stored_scalar) =
            self.scalar
                .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "captured byte-region projection has no contiguous scalar geometry",
                ))?;
        Ok((
            PrimitiveStorage {
                endpoint: self.region.endpoint,
                encoding: Some(PrimitiveStorageEncoding {
                    source: stored_scalar,
                    view: stored_scalar,
                }),
            },
            logical_scalar,
        ))
    }
}

pub(crate) fn scalar_fits_storage(stored: ScalarType, scalar: &TerminalScalarValue) -> bool {
    reference_storage_view_is_compatible(stored, scalar.scalar_type())
        && encode(stored, scalar.clone()).is_ok()
}

impl TerminalExecution<'_> {
    pub(crate) fn has_reference_byte_region_for(&self, opaque_identity: u64) -> bool {
        self.reference_referents.values().any(|captured| {
            captured.byte_region.is_some() && captured.view.opaque_identity == opaque_identity
        }) || self.aggregate_argument_backings.values().any(|backing| {
            backing.byte_region.is_some() && backing.value.opaque_identity == opaque_identity
        })
    }

    pub(crate) fn reference_byte_region_access_at_path(
        &self,
        backing_view: &crate::boundary::values::TerminalStructuralValue,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<Option<(PrimitiveStorage, ScalarType)>, TerminalInterpretError> {
        if !path.starts_with(&backing_view.path) {
            return Err(malformed());
        }
        let Some(projected) = self.project_reference_byte_region(backing_view, path)? else {
            return Ok(None);
        };
        projected.scalar_storage().map(Some)
    }

    pub(crate) fn reference_byte_region_access(
        &self,
        backing_view: &crate::boundary::values::TerminalStructuralValue,
        view: &crate::boundary::values::TerminalStructuralValue,
    ) -> Result<Option<(PrimitiveStorage, ScalarType)>, TerminalInterpretError> {
        if view.opaque_identity != backing_view.opaque_identity {
            return Err(malformed());
        }
        self.reference_byte_region_access_at_path(backing_view, &view.path)
    }

    pub(crate) fn captured_byte_region_access(
        &self,
        anchor: &crate::boundary::values::TerminalStructuralValue,
        region: &crate::storage::reference::ReferenceByteRegion,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<(PrimitiveStorage, ScalarType), TerminalInterpretError> {
        let mut owned_projected_path;
        let projected_path: &[terminal_psi::StructuralPathSegment] = if path.is_empty() {
            &anchor.path
        } else {
            owned_projected_path = Vec::with_capacity(anchor.path.len() + path.len());
            owned_projected_path.extend_from_slice(&anchor.path);
            owned_projected_path.extend_from_slice(path);
            &owned_projected_path
        };
        self.project_byte_regions(anchor, projected_path, std::iter::once((anchor, region)))?
            .ok_or(malformed())?
            .scalar_storage()
    }

    pub(crate) fn reference_byte_region(
        &self,
        view: &crate::boundary::values::TerminalStructuralValue,
    ) -> Result<Option<crate::storage::reference::ReferenceByteRegion>, TerminalInterpretError>
    {
        Ok(self
            .project_reference_byte_region(view, &view.path)?
            .map(|projected| projected.region))
    }

    pub(crate) fn read_reference_byte_region_bytes(
        &self,
        region: &crate::storage::reference::ReferenceByteRegion,
    ) -> Result<Vec<u8>, TerminalInterpretError> {
        let mut bytes = Vec::with_capacity(region.byte_length);
        match &region.endpoint {
            PrimitiveStorageEndpoint::RepresentationByte(byte) => {
                for offset in 0..region.byte_length {
                    let index = byte.index.checked_add(offset).ok_or(malformed())?;
                    bytes.push(self.read_representation_byte(&byte.view, index)?);
                }
            }
            PrimitiveStorageEndpoint::ViewByte { bytes: view, index } => {
                let end = index.checked_add(region.byte_length).ok_or(malformed())?;
                let slice = view.bytes().get(*index..end).ok_or(malformed())?;
                bytes.extend_from_slice(slice);
            }
            PrimitiveStorageEndpoint::ArrayElement { array, index } => {
                for offset in 0..region.byte_length {
                    let element = index.checked_add(offset).ok_or(malformed())?;
                    bytes.push(self.stored_byte_array_read(array, element)?);
                }
            }
            PrimitiveStorageEndpoint::OwnedArrayElement { .. }
            | PrimitiveStorageEndpoint::Scalar(_)
            | PrimitiveStorageEndpoint::ScalarField(_)
            | PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::Projection { .. } => return Err(malformed()),
        }
        Ok(bytes)
    }

    fn project_reference_byte_region(
        &self,
        view: &crate::boundary::values::TerminalStructuralValue,
        projected_path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<Option<ReferenceByteRegionProjection>, TerminalInterpretError> {
        let references = self
            .reference_referents
            .values()
            .filter_map(|captured| Some((&captured.view, captured.byte_region.as_ref()?)));
        let arguments = self
            .aggregate_argument_backings
            .values()
            .filter_map(|backing| Some((&backing.value, backing.byte_region.as_ref()?)));
        self.project_byte_regions(view, projected_path, references.chain(arguments))
    }

    fn project_byte_regions<'captured>(
        &self,
        view: &crate::boundary::values::TerminalStructuralValue,
        projected_path: &[terminal_psi::StructuralPathSegment],
        captured: impl Iterator<
            Item = (
                &'captured crate::boundary::values::TerminalStructuralValue,
                &'captured crate::storage::reference::ReferenceByteRegion,
            ),
        >,
    ) -> Result<Option<ReferenceByteRegionProjection>, TerminalInterpretError> {
        let structural_types = self.structural_types();
        let mut selected: Option<ReferenceByteRegionProjection> = None;
        for (anchor, region) in captured {
            if view.opaque_identity != anchor.opaque_identity {
                continue;
            }
            let Some(path) = view.path.strip_prefix(anchor.path.as_slice()) else {
                continue;
            };
            if resolve_structural_path_type(&structural_types, anchor.structural_type, path).ok()
                != Some(view.structural_type)
            {
                continue;
            }
            let path = projected_path
                .strip_prefix(anchor.path.as_slice())
                .ok_or(malformed())?;
            let geometry = terminal_semantics::reference_storage_region(
                structural_types,
                anchor.structural_type,
                path,
            )
            .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                "captured byte region has no contiguous geometry",
            ))?;
            let offset = usize::try_from(geometry.byte_offset).map_err(|_| malformed())?;
            let length = usize::try_from(geometry.byte_length).map_err(|_| malformed())?;
            if !byte_region_fits(offset, length, region.byte_length) {
                return Err(malformed());
            }
            let projected = ReferenceByteRegionProjection {
                region: crate::storage::reference::ReferenceByteRegion {
                    endpoint: shifted_byte_region_endpoint(&region.endpoint, offset, length)?,
                    byte_length: length,
                },
                scalar: geometry
                    .scalar
                    .map(|scalar| (scalar.logical_scalar, scalar.stored_scalar)),
            };
            if let Some(previous) = &selected {
                if !previous.agrees_with(&projected)? {
                    return Err(malformed());
                }
            } else {
                selected = Some(projected);
            }
        }
        Ok(selected)
    }

    pub(crate) fn apply_reference_storage_view(
        &self,
        loan: &mut PrimitiveLoan,
        byte_offset: usize,
        stored_scalar: ScalarType,
        logical_scalar: ScalarType,
    ) -> Result<(), TerminalInterpretError> {
        let width = usize::from(reference_storage_byte_width(stored_scalar).ok_or(malformed())?);
        if !reference_storage_view_is_compatible(stored_scalar, logical_scalar) {
            return Err(malformed());
        }
        if let Some(captured) = &mut loan.storage.encoding {
            if byte_offset != 0
                || reference_storage_byte_width(captured.source)
                    != reference_storage_byte_width(stored_scalar)
            {
                return Err(malformed());
            }
            captured.view = stored_scalar;
        } else {
            let source_scalar = match loan.storage.endpoint {
                PrimitiveStorageEndpoint::OwnedArrayElement { .. } if width == 1 => {
                    loan.scalar_type
                }
                PrimitiveStorageEndpoint::Scalar(_) | PrimitiveStorageEndpoint::ScalarField(_) => {
                    loan.scalar_type
                }
                PrimitiveStorageEndpoint::CaseTagByte { .. }
                | PrimitiveStorageEndpoint::RepresentationByte(_)
                | PrimitiveStorageEndpoint::Projection { .. }
                | PrimitiveStorageEndpoint::ArrayElement { .. }
                | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
                | PrimitiveStorageEndpoint::ViewByte { .. } => stored_scalar,
            };
            self.position_reference_storage(loan, byte_offset, width)?;
            loan.storage.encoding = Some(PrimitiveStorageEncoding {
                source: source_scalar,
                view: stored_scalar,
            });
        }
        loan.scalar_type = logical_scalar;
        Ok(())
    }

    pub(crate) fn position_reference_storage(
        &self,
        loan: &mut PrimitiveLoan,
        byte_offset: usize,
        width: usize,
    ) -> Result<(), TerminalInterpretError> {
        let endpoint = match &loan.storage.endpoint {
            PrimitiveStorageEndpoint::Projection { .. } => "Projection",
            PrimitiveStorageEndpoint::ArrayElement { .. } => "ArrayElement",
            PrimitiveStorageEndpoint::OwnedArrayElement { .. } => "OwnedArrayElement",
            PrimitiveStorageEndpoint::RepresentationByte(_) => "RepresentationByte",
            PrimitiveStorageEndpoint::ViewByte { .. } => "ViewByte",
            PrimitiveStorageEndpoint::CaseTagByte { .. } => "CaseTagByte",
            PrimitiveStorageEndpoint::Scalar(_) => "Scalar",
            PrimitiveStorageEndpoint::ScalarField(_) => "ScalarField",
        };
        let scalar = loan.scalar_type;
        let codec = loan.storage.encoding;
        let referent = (
            loan.referent.opaque_identity,
            loan.referent.structural_type,
            loan.referent.path.len(),
        );
        // `phase` and the optionals below record the exact failing check so the
        // outer `map_err` can attach a concrete diagnostic to `ReferenceFormation`.
        let mut phase = "endpoint already has a retained codec";
        let mut available = None;
        let mut span_start = None;
        let mut span_end = None;
        let mut requested_frame = None;
        let mut actual_machine = None;
        let mut actual_type = None;
        let mut fragment_index = None;
        let mut fragment_count = None;
        let mut projection_types = None;
        let mut first_fragment = None;
        let mut first_mismatched_scalar = None;
        let outcome = (|| {
            if loan.storage.encoding.is_some() {
                return Err(malformed());
            }
            match &mut loan.storage.endpoint {
                PrimitiveStorageEndpoint::Projection {
                    fragments,
                    logical,
                    stored,
                } => {
                    projection_types = Some((*logical, *stored));
                    first_fragment = fragments.first().map(|fragment| {
                        (
                            fragment.logical,
                            fragment.stored,
                            fragment.source_bit_offset,
                            fragment.destination_bit_offset,
                            fragment.bit_length,
                            fragment.addressable_cell,
                            fragment.storage.encoding,
                        )
                    });
                    phase = "projection has no stored byte width";
                    let stored_width =
                        usize::from(reference_storage_byte_width(*stored).ok_or(malformed())?);
                    available = Some(stored_width);
                    fragment_count = Some(fragments.len());
                    phase = "projection end overflows";
                    let end = byte_offset.checked_add(width).ok_or(malformed())?;
                    span_end = Some(end);
                    phase = "region exceeds the stored projection";
                    if end > stored_width {
                        return Err(malformed());
                    }
                    phase = "projection bit offset overflows";
                    let selected_start = byte_offset.checked_mul(8).ok_or(malformed())?;
                    phase = "projection bit end overflows";
                    let selected_end = end.checked_mul(8).ok_or(malformed())?;
                    let selected = slice_projection_fragments(
                        fragments,
                        selected_start,
                        selected_end,
                        &mut fragment_index,
                        &mut phase,
                    )?;
                    phase = "projection region has incomplete bit coverage";
                    let expected_bits =
                        u16::try_from(selected_end - selected_start).map_err(|_| malformed())?;
                    if projection_fragment_coverage(&selected) != Some(expected_bits) {
                        return Err(malformed());
                    }
                    *fragments = selected;
                    if expected_bits > 0 {
                        phase = "projection sliced carrier width is invalid";
                        let sliced_scalar = ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, expected_bits)
                                .map_err(|_| malformed())?,
                        );
                        *logical = sliced_scalar;
                        *stored = sliced_scalar;
                    }
                }
                PrimitiveStorageEndpoint::ArrayElement { array, index } => {
                    phase = "array endpoint is not a byte carrier";
                    if loan.scalar_type != byte_type()? {
                        return Err(malformed());
                    }
                    phase = "array start overflows";
                    let start = index.checked_add(byte_offset).ok_or(malformed())?;
                    span_start = Some(start);
                    phase = "array end overflows";
                    let end = start.checked_add(width).ok_or(malformed())?;
                    span_end = Some(end);
                    use crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorageHome;
                    requested_frame = match array.home {
                        ArrayStorageHome::Component | ArrayStorageHome::Runtime => None,
                        ArrayStorageHome::Frame {
                            depth,
                            place,
                            structural_type,
                        } => Some((depth, place, structural_type)),
                    };
                    phase = "array extent is unavailable";
                    let length = self.stored_byte_array_length(array)?;
                    available = Some(length);
                    phase = "region exceeds the captured array";
                    if end > length {
                        return Err(malformed());
                    }
                    *index = start;
                }
                PrimitiveStorageEndpoint::OwnedArrayElement { home, index } => {
                    // A typed one-byte cell can be viewed in place. Only a
                    // byte array grants a region spanning adjacent cells.
                    phase = "owned array view exceeds its typed cell";
                    if loan.scalar_type != byte_type()?
                        && (byte_offset != 0
                            || width != 1
                            || reference_storage_byte_width(loan.scalar_type) != Some(1))
                    {
                        return Err(malformed());
                    }
                    requested_frame = Some((home.depth, home.place, home.structural_type));
                    phase = "owned array start overflows";
                    let start = index.checked_add(byte_offset).ok_or(malformed())?;
                    span_start = Some(start);
                    phase = "owned array end overflows";
                    let end = start.checked_add(width).ok_or(malformed())?;
                    span_end = Some(end);
                    phase = "owned array activation is unavailable";
                    let (machine, arrays) = crate::storage_primitives::frame_fields!(
                        self,
                        home.depth => current_machine, scalar_array_values
                    );
                    let machine = *machine;
                    actual_machine = Some((home.machine, machine));
                    phase = "owned array backing is unavailable";
                    let array = arrays.backing(&home.place).ok_or(malformed())?;
                    actual_type = Some(array.structural_type);
                    available = Some(array.len());
                    if machine != home.machine
                        || array.structural_type != home.structural_type
                        || !array.cells().get(start..end).is_some_and(|bytes| {
                            !bytes.iter().any(|byte| {
                                let observed = byte.scalar_type();
                                let mismatched = observed != loan.scalar_type;
                                if mismatched {
                                    first_mismatched_scalar = Some(observed);
                                }
                                mismatched
                            })
                        })
                    {
                        phase = if machine != home.machine {
                            "owned array machine differs"
                        } else if array.structural_type != home.structural_type {
                            "owned array type differs"
                        } else if first_mismatched_scalar.is_some() {
                            "owned array cell carrier differs"
                        } else {
                            "region exceeds the owned array"
                        };
                        return Err(malformed());
                    }
                    *index = start;
                }
                PrimitiveStorageEndpoint::RepresentationByte(byte) => {
                    phase = "representation endpoint is not a byte carrier";
                    if loan.scalar_type != byte_type()? {
                        return Err(malformed());
                    }
                    phase = "representation start overflows";
                    let start = byte.index.checked_add(byte_offset).ok_or(malformed())?;
                    span_start = Some(start);
                    phase = "region exceeds the representation or its end overflows";
                    if !start.checked_add(width).is_some_and(|end| {
                        span_end = Some(end);
                        let length = byte.view.len();
                        available = Some(length);
                        end <= length
                    }) {
                        return Err(malformed());
                    }
                    byte.index = start;
                }
                PrimitiveStorageEndpoint::ViewByte { bytes, index } => {
                    phase = "view endpoint is not a byte carrier";
                    if loan.scalar_type != byte_type()? {
                        return Err(malformed());
                    }
                    phase = "view start overflows";
                    let start = index.checked_add(byte_offset).ok_or(malformed())?;
                    span_start = Some(start);
                    phase = "view end overflows";
                    let end = start.checked_add(width).ok_or(malformed())?;
                    span_end = Some(end);
                    let length = bytes.len();
                    available = Some(length);
                    phase = "region exceeds the captured view";
                    if end > length {
                        return Err(malformed());
                    }
                    *index = start;
                }
                PrimitiveStorageEndpoint::Scalar(_)
                | PrimitiveStorageEndpoint::ScalarField(_)
                | PrimitiveStorageEndpoint::CaseTagByte { .. } => {
                    phase = "scalar endpoint has no stored byte width";
                    let source_width = usize::from(
                        reference_storage_byte_width(loan.scalar_type).ok_or(malformed())?,
                    );
                    available = Some(source_width);
                    phase = "region exceeds a single scalar cell";
                    if byte_offset != 0 || width > source_width {
                        return Err(malformed());
                    }
                }
            }
            Ok(())
        })();
        outcome.map_err(|error| TerminalInterpretError::ReferenceFormation {
            stage: "position reference storage",
            detail: format!(
                "{phase}; endpoint={endpoint}, byte_offset={byte_offset}, width={width}, scalar={scalar:?}, codec={codec:?}, referent_identity_type_path_length={referent:?}, span_start={span_start:?}, span_end={span_end:?}, available={available:?}, requested_depth_place_type={requested_frame:?}, requested_actual_machine={actual_machine:?}, actual_type={actual_type:?}, current_depth={}, projection_logical_stored={projection_types:?}, fragment_count={fragment_count:?}, fragment_index={fragment_index:?}, first_fragment_logical_stored_offsets_length_addressable_codec={first_fragment:?}, first_mismatched_scalar={first_mismatched_scalar:?}: {error:?}",
                self.call_stack.current()
            )
            .into(),
        })
    }

    pub(crate) fn read_encoded_primitive(
        &self,
        source: PlaceId,
        endpoint: &PrimitiveStorageEndpoint,
        stored_scalar: ScalarType,
        logical_scalar: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        let bits = match endpoint {
            PrimitiveStorageEndpoint::OwnedArrayElement { .. }
                if reference_storage_byte_width(stored_scalar) == Some(1) =>
            {
                let value = self.read_primitive_storage(
                    source,
                    PrimitiveStorage::canonical(endpoint.clone()),
                    stored_scalar,
                    stored_scalar,
                    false,
                )?;
                encode(stored_scalar, value)?
            }
            PrimitiveStorageEndpoint::Scalar(_) | PrimitiveStorageEndpoint::ScalarField(_) => {
                let scalar = self.endpoint_scalar(source, endpoint)?;
                if scalar.scalar_type() == byte_type()? {
                    encode(byte_type()?, scalar)?
                } else {
                    encode(stored_scalar, scalar)?
                }
            }
            PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::RepresentationByte(_)
            | PrimitiveStorageEndpoint::Projection { .. }
            | PrimitiveStorageEndpoint::ArrayElement { .. }
            | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
            | PrimitiveStorageEndpoint::ViewByte { .. } => {
                let width = reference_storage_byte_width(stored_scalar).ok_or(malformed())?;
                let mut bits = 0_u128;
                for byte_index in 0..usize::from(width) {
                    let storage = shifted_byte_endpoint(endpoint, byte_index)?;
                    let byte = self.read_primitive_storage(
                        source,
                        PrimitiveStorage::canonical(storage),
                        byte_type()?,
                        byte_type()?,
                        false,
                    )?;
                    let TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(byte),
                        ..
                    } = byte
                    else {
                        return Err(malformed());
                    };
                    bits |= byte << (byte_index * 8);
                }
                bits
            }
        };
        if !reference_storage_view_is_compatible(stored_scalar, logical_scalar) {
            return Err(malformed());
        }
        decode_observation(stored_scalar, logical_scalar, bits)
    }

    pub(crate) fn prepare_encoded_primitive(
        &self,
        writes: &mut super::PrimitiveStorageWrites,
        destination: PlaceId,
        endpoint: &PrimitiveStorageEndpoint,
        stored_scalar: ScalarType,
        scalar: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        if !reference_storage_view_is_compatible(stored_scalar, scalar.scalar_type()) {
            return Err(malformed());
        }
        let bits = encode(stored_scalar, scalar)?;
        match endpoint {
            PrimitiveStorageEndpoint::OwnedArrayElement { .. }
                if reference_storage_byte_width(stored_scalar) == Some(1) =>
            {
                writes.stage(
                    self,
                    destination,
                    PrimitiveStorage::canonical(endpoint.clone()),
                    stored_scalar,
                    decode_replacement(stored_scalar, stored_scalar, bits)?,
                )
            }
            PrimitiveStorageEndpoint::Scalar(_) | PrimitiveStorageEndpoint::ScalarField(_) => {
                let original = self.endpoint_scalar(destination, endpoint)?;
                let replacement = if original.scalar_type() == byte_type()? {
                    decode(byte_type()?, bits)?
                } else {
                    decode_replacement(stored_scalar, original.scalar_type(), bits)?
                };
                writes.stage(
                    self,
                    destination,
                    PrimitiveStorage::canonical(endpoint.clone()),
                    original.scalar_type(),
                    replacement,
                )
            }
            PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::RepresentationByte(_)
            | PrimitiveStorageEndpoint::Projection { .. }
            | PrimitiveStorageEndpoint::ArrayElement { .. }
            | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
            | PrimitiveStorageEndpoint::ViewByte { .. } => {
                let width = reference_storage_byte_width(stored_scalar).ok_or(malformed())?;
                for byte_index in 0..usize::from(width) {
                    let byte = unsigned_byte_scalar(((bits >> (byte_index * 8)) & 255) as u8)?;
                    writes.stage(
                        self,
                        destination,
                        PrimitiveStorage::canonical(shifted_byte_endpoint(endpoint, byte_index)?),
                        byte_type()?,
                        byte,
                    )?;
                }
                Ok(())
            }
        }
    }

    pub(crate) fn endpoint_scalar(
        &self,
        source: PlaceId,
        endpoint: &PrimitiveStorageEndpoint,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        let value = match endpoint {
            PrimitiveStorageEndpoint::Scalar(place) => self.primitive_cell(place)?,
            PrimitiveStorageEndpoint::ScalarField(field) => self.scalar_field_cell(field)?,
            PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::RepresentationByte(_)
            | PrimitiveStorageEndpoint::Projection { .. }
            | PrimitiveStorageEndpoint::ArrayElement { .. }
            | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
            | PrimitiveStorageEndpoint::ViewByte { .. } => return Err(malformed()),
        }
        .ok_or(
            crate::boundary::errors::TerminalInterpretError::StructuralPrimitiveStorageMissing(
                source,
            ),
        )?
        .read()?;
        if !terminal_scalar_belongs_to_type(&value) {
            return Err(malformed());
        }
        Ok(value)
    }
}

fn slice_projection_fragments(
    fragments: &[super::PrimitiveStorageFragment],
    selected_start: usize,
    selected_end: usize,
    fragment_index: &mut Option<usize>,
    phase: &mut &'static str,
) -> Result<Vec<super::PrimitiveStorageFragment>, TerminalInterpretError> {
    let mut selected = Vec::new();
    for (position, fragment) in fragments.iter().enumerate() {
        *fragment_index = Some(position);
        let start = usize::from(fragment.destination_bit_offset);
        let fragment_end = start + usize::from(fragment.bit_length);
        let first = start.max(selected_start);
        let last = fragment_end.min(selected_end);
        if first >= last {
            continue;
        }
        let mut fragment = fragment.clone();
        *phase = "fragment source bit adjustment overflows";
        fragment.source_bit_offset = fragment
            .source_bit_offset
            .checked_add(u8::try_from(first - start).map_err(|_| malformed())?)
            .ok_or(malformed())?;
        *phase = "fragment destination bit offset is too large";
        fragment.destination_bit_offset =
            u8::try_from(first - selected_start).map_err(|_| malformed())?;
        *phase = "fragment bit length is too large";
        fragment.bit_length = u8::try_from(last - first).map_err(|_| malformed())?;
        selected.push(fragment);
    }
    Ok(selected)
}

fn projection_fragment_coverage(fragments: &[super::PrimitiveStorageFragment]) -> Option<u16> {
    fragments.iter().try_fold(0u16, |covered, fragment| {
        (u16::from(fragment.destination_bit_offset) == covered)
            .then(|| covered.checked_add(u16::from(fragment.bit_length)))
            .flatten()
    })
}

pub(crate) fn shifted_byte_endpoint(
    endpoint: &PrimitiveStorageEndpoint,
    byte_offset: usize,
) -> Result<PrimitiveStorageEndpoint, TerminalInterpretError> {
    shifted_byte_region_endpoint(endpoint, byte_offset, 1)
}

pub(crate) fn shifted_byte_region_endpoint(
    endpoint: &PrimitiveStorageEndpoint,
    byte_offset: usize,
    byte_length: usize,
) -> Result<PrimitiveStorageEndpoint, TerminalInterpretError> {
    match endpoint {
        PrimitiveStorageEndpoint::Projection {
            fragments,
            logical,
            stored,
        } => {
            let width = usize::from(reference_storage_byte_width(*stored).ok_or(malformed())?);
            let end = byte_offset.checked_add(byte_length).ok_or(malformed())?;
            if end > width {
                return Err(malformed());
            }
            let byte_start = byte_offset.checked_mul(8).ok_or(malformed())?;
            let byte_end = end.checked_mul(8).ok_or(malformed())?;
            let (mut fragment_index, mut phase) = (None, "");
            let selected = slice_projection_fragments(
                fragments,
                byte_start,
                byte_end,
                &mut fragment_index,
                &mut phase,
            )?;
            let expected_bits = u16::try_from(byte_end - byte_start).map_err(|_| malformed())?;
            if projection_fragment_coverage(&selected) != Some(expected_bits) {
                return Err(malformed());
            }
            let (sliced_logical, sliced_stored) = if expected_bits == 0 {
                (*logical, *stored)
            } else {
                let carrier = ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, expected_bits)
                        .map_err(|_| malformed())?,
                );
                (carrier, carrier)
            };
            Ok(PrimitiveStorageEndpoint::Projection {
                fragments: selected,
                logical: sliced_logical,
                stored: sliced_stored,
            })
        }
        PrimitiveStorageEndpoint::ArrayElement { array, index } => {
            let start = index.checked_add(byte_offset).ok_or(malformed())?;
            start.checked_add(byte_length).ok_or(malformed())?;
            Ok(PrimitiveStorageEndpoint::ArrayElement {
                array: array.clone(),
                index: start,
            })
        }
        PrimitiveStorageEndpoint::OwnedArrayElement { home, index } => {
            let start = index.checked_add(byte_offset).ok_or(malformed())?;
            start.checked_add(byte_length).ok_or(malformed())?;
            Ok(PrimitiveStorageEndpoint::OwnedArrayElement {
                home: *home,
                index: start,
            })
        }
        PrimitiveStorageEndpoint::RepresentationByte(byte) => {
            let index = byte.index.checked_add(byte_offset).ok_or(malformed())?;
            // A representation endpoint must identify an element even for an empty range.
            if index >= byte.view.len() || !byte_region_fits(index, byte_length, byte.view.len()) {
                return Err(malformed());
            }
            Ok(PrimitiveStorageEndpoint::RepresentationByte(
                super::RepresentationByte {
                    view: byte.view.clone(),
                    index,
                },
            ))
        }
        PrimitiveStorageEndpoint::ViewByte { bytes, index } => {
            let start = index.checked_add(byte_offset).ok_or(malformed())?;
            if !byte_region_fits(start, byte_length, bytes.len()) {
                return Err(malformed());
            }
            Ok(PrimitiveStorageEndpoint::ViewByte {
                bytes: bytes.clone(),
                index: start,
            })
        }
        PrimitiveStorageEndpoint::CaseTagByte { .. } if byte_offset == 0 && byte_length <= 1 => {
            Ok(endpoint.clone())
        }
        PrimitiveStorageEndpoint::Scalar(_) | PrimitiveStorageEndpoint::ScalarField(_)
            if byte_offset == 0 =>
        {
            Ok(endpoint.clone())
        }
        PrimitiveStorageEndpoint::CaseTagByte { .. }
        | PrimitiveStorageEndpoint::Scalar(_)
        | PrimitiveStorageEndpoint::ScalarField(_) => Err(malformed()),
    }
}

pub(crate) fn byte_integer_type() -> Result<IntegerType, TerminalInterpretError> {
    IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())
}
pub(crate) fn byte_type() -> Result<ScalarType, TerminalInterpretError> {
    Ok(ScalarType::Integer(byte_integer_type()?))
}
pub(crate) fn unsigned_byte_scalar(
    value: u8,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    Ok(TerminalScalarValue::Integer {
        scalar_type: byte_integer_type()?,
        value: IntegerValue::Unsigned(u128::from(value)),
    })
}

pub(crate) fn convert_scalar(
    value: TerminalScalarValue,
    target: ScalarType,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    if !terminal_scalar_belongs_to_type(&value) {
        return Err(malformed());
    }
    if value.scalar_type() == target {
        return Ok(value);
    }
    if terminal_semantics::scalar_reference_view_is_total(value.scalar_type(), target) {
        return super::scalar_reference_observation(value, target);
    }
    if let (
        TerminalScalarValue::Integer { scalar_type, value },
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    ) = (&value, target)
        && let Some(pair) = terminal_semantics::ScalarRepresentationViewPair::classify(
            ScalarType::Integer(*scalar_type),
            target,
        )
        && let Some(terminal_semantics::ScalarViewValue::BooleanBits(
            value,
            semantic_vocabulary::BooleanWidth::BYTE,
        )) = pair.view_exact(terminal_semantics::ScalarViewValue::Integer(*value))
    {
        return Ok(TerminalScalarValue::BooleanBits(
            value,
            semantic_vocabulary::BooleanWidth::BYTE,
        ));
    }
    let (TerminalScalarValue::Integer { value, .. }, ScalarType::Integer(integer)) =
        (value, target)
    else {
        return Err(malformed());
    };
    if integer.is_address() {
        return Err(malformed());
    }
    let value = match (integer.sign(), value) {
        (IntegerSign::Signed, IntegerValue::Signed(value)) => IntegerValue::Signed(value),
        (IntegerSign::Unsigned, IntegerValue::Unsigned(value)) => IntegerValue::Unsigned(value),
        (IntegerSign::Signed, IntegerValue::Unsigned(value)) => {
            IntegerValue::Signed(i128::try_from(value).map_err(|_| malformed())?)
        }
        (IntegerSign::Unsigned, IntegerValue::Signed(value)) => {
            IntegerValue::Unsigned(u128::try_from(value).map_err(|_| malformed())?)
        }
    };
    if !integer.admits(value) {
        return Err(malformed());
    }
    Ok(TerminalScalarValue::Integer {
        scalar_type: integer,
        value,
    })
}

/// Bit length of a scalar value carried by the interpreter's u128 bit codec.
/// A fragment can expose some bits without making its scalar byte-addressable.
pub(crate) fn encoded_bit_width(stored: ScalarType) -> Option<u16> {
    match stored {
        ScalarType::Integer(integer) if !integer.is_address() => {
            integer.bits().filter(|bits| *bits <= 128)
        }
        ScalarType::UnsizedBoolean => None,
        ScalarType::BooleanBits(width) => (width.bits() <= 128).then_some(width.bits()),
        ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => {
            reference_storage_byte_width(stored).map(|bytes| u16::from(bytes) * 8)
        }
    }
}

pub(crate) fn encode(
    stored: ScalarType,
    scalar: TerminalScalarValue,
) -> Result<u128, TerminalInterpretError> {
    let scalar = convert_scalar(scalar, stored)?;
    let bit_count = usize::from(encoded_bit_width(stored).ok_or(malformed())?);
    let bits = match scalar {
        TerminalScalarValue::Callable { descriptor, .. } => u128::from(descriptor.get()),
        // Byte storage would drop the address's host provenance.
        TerminalScalarValue::HostAddress { .. } => {
            return Err(crate::boundary::errors::host_address_mixed());
        }
        TerminalScalarValue::UndeterminedNaN(_) => {
            return Err(crate::boundary::errors::undetermined_nan_bits());
        }
        TerminalScalarValue::UnsizedBoolean(_) => return Err(malformed()),
        TerminalScalarValue::BooleanBits(value, _) => u128::from(value),
        TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(value),
            ..
        } => value,
        TerminalScalarValue::Integer {
            value: IntegerValue::Signed(value),
            ..
        } => value as u128,
        TerminalScalarValue::WideInteger { .. } => return Err(malformed()),
        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(bits)) => u128::from(bits),
        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits)) => u128::from(bits),
    };
    let mask = if bit_count == 128 {
        u128::MAX
    } else {
        (1_u128 << bit_count) - 1
    };
    Ok(bits & mask)
}

// A byte may carry a Boolean either as its explicit representation view or
// as the logical type of a byte-sized storage slot.
pub(super) fn decode_observation(
    view: ScalarType,
    logical: ScalarType,
    bits: u128,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    if matches!(
        terminal_semantics::ScalarRepresentationViewPair::classify(view, logical),
        Some(terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { .. })
    ) {
        return decode(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            bits,
        );
    }
    convert_scalar(decode(view, bits)?, logical)
}

// A typed Boolean cell can only retain 0 or 1. Reject a byte replacement
// that would change its bits when the backing scalar is re-encoded.
pub(super) fn decode_replacement(
    stored: ScalarType,
    logical: ScalarType,
    bits: u128,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    if matches!(stored, ScalarType::BooleanBits(_)) && bits > 1 {
        return Err(malformed());
    }
    convert_scalar(decode(stored, bits)?, logical)
}

pub(crate) fn decode(
    stored: ScalarType,
    bits: u128,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    let bit_count = usize::from(encoded_bit_width(stored).ok_or(malformed())?);
    let result = match stored {
        ScalarType::Callable(contract) => TerminalScalarValue::Callable {
            contract,
            descriptor: semantic_vocabulary::MachineDescriptorId::new(
                u64::try_from(bits).map_err(|_| malformed())?,
            )
            .ok_or_else(malformed)?,
        },
        ScalarType::UnsizedBoolean => return Err(malformed()),
        ScalarType::BooleanBits(width) => {
            let storage_bits = usize::from(width.bytes()) * 8;
            if storage_bits < 128 && bits >> storage_bits != 0 {
                return Err(malformed());
            }
            let mask = u128::MAX >> (128 - bit_count);
            TerminalScalarValue::BooleanBits(bits & mask != 0, width)
        }
        ScalarType::Integer(integer) => {
            if bit_count == 0 || (bit_count < 128 && bits >> bit_count != 0) {
                return Err(malformed());
            }
            let value = match integer.sign() {
                IntegerSign::Unsigned => IntegerValue::Unsigned(bits),
                // Sign-extend sub-128-bit integers by setting all bits above `bit_count - 1`.
                IntegerSign::Signed => {
                    let signed = if bit_count == 128 || bits & (1_u128 << (bit_count - 1)) == 0 {
                        bits as i128
                    } else {
                        (bits | !((1_u128 << bit_count) - 1)) as i128
                    };
                    IntegerValue::Signed(signed)
                }
            };
            TerminalScalarValue::Integer {
                scalar_type: integer,
                value,
            }
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => TerminalScalarValue::IeeeFloat(
            IeeeFloatValue::Binary32(u32::try_from(bits).map_err(|_| malformed())?),
        ),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => TerminalScalarValue::IeeeFloat(
            IeeeFloatValue::Binary64(u64::try_from(bits).map_err(|_| malformed())?),
        ),
    };
    terminal_scalar_belongs_to_type(&result)
        .then_some(result)
        .ok_or(malformed())
}

#[cfg(test)]
mod tests {
    use super::{convert_scalar, decode, encode, scalar_fits_storage};
    use crate::boundary::values::TerminalScalarValue;
    use semantic_vocabulary::{
        IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, ScalarType,
    };

    fn integer(sign: IntegerSign, bits: u16) -> IntegerType {
        IntegerType::new(sign, bits).expect("test integer carrier")
    }

    #[test]
    fn packed_signed_and_unsigned_scalars_round_trip_at_their_own_bit_width() {
        for (sign, value) in [
            (IntegerSign::Signed, IntegerValue::Signed(-3)),
            (IntegerSign::Unsigned, IntegerValue::Unsigned(5)),
        ] {
            let integer = integer(sign, 3);
            let scalar = TerminalScalarValue::Integer {
                scalar_type: integer,
                value,
            };
            assert_eq!(
                encode(ScalarType::Integer(integer), scalar.clone()).unwrap(),
                5
            );
            assert_eq!(decode(ScalarType::Integer(integer), 5).unwrap(), scalar);
            assert_eq!(
                terminal_semantics::reference_storage_byte_width(ScalarType::Integer(integer)),
                None
            );
        }
    }

    #[test]
    fn signed_byte_codec_extends_and_rejects_nonfitting_writes() {
        let stored = ScalarType::Integer(integer(IntegerSign::Signed, 8));
        let logical = integer(IntegerSign::Signed, 64);
        let negative = TerminalScalarValue::Integer {
            scalar_type: logical,
            value: IntegerValue::Signed(-128),
        };
        assert_eq!(encode(stored, negative.clone()).expect("signed byte"), 128);
        assert_eq!(
            convert_scalar(
                decode(stored, 128).expect("decode byte"),
                ScalarType::Integer(logical)
            )
            .expect("extend byte"),
            negative
        );
        for value in [-129, 128] {
            assert!(!scalar_fits_storage(
                stored,
                &TerminalScalarValue::Integer {
                    scalar_type: logical,
                    value: IntegerValue::Signed(value)
                }
            ));
        }
        assert!(scalar_fits_storage(
            stored,
            &TerminalScalarValue::Integer {
                scalar_type: logical,
                value: IntegerValue::Signed(127)
            }
        ));
    }

    #[test]
    fn arbitrary_byte_aligned_integer_widths_keep_exact_sign() {
        let stored = ScalarType::Integer(integer(IntegerSign::Signed, 24));
        let decoded = decode(stored, 0x80_0000).expect("signed 24-bit decode");
        assert_eq!(
            decoded,
            TerminalScalarValue::Integer {
                scalar_type: integer(IntegerSign::Signed, 24),
                value: IntegerValue::Signed(-8_388_608)
            }
        );
        let full = ScalarType::Integer(integer(IntegerSign::Signed, 128));
        assert_eq!(
            encode(
                full,
                decode(full, 1_u128 << 127).expect("signed 128-bit decode")
            )
            .expect("signed 128-bit encode"),
            1_u128 << 127
        );
    }

    #[test]
    fn boolean_storage_ignores_padding_and_keeps_the_carrier() {
        for width in 1..=128 {
            let carrier = ScalarType::boolean_storage_type(width).unwrap();
            let high_bit = 1_u128 << (width - 1);
            let value = decode(carrier, high_bit).unwrap();
            assert_eq!(value.scalar_type(), carrier);
            assert_eq!(encode(carrier, value).unwrap(), 1);
            if width % 8 != 0 {
                let padding = decode(carrier, high_bit << 1).unwrap();
                assert_eq!(padding.scalar_type(), carrier);
                assert_eq!(encode(carrier, padding).unwrap(), 0);
            }
        }
    }

    #[test]
    fn boolean_storage_reads_all_bytes_and_assigns_canonical_truth() {
        let boolean = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
        for byte in u8::MIN..=u8::MAX {
            let bits = u128::from(byte);
            let value = decode(boolean, bits).expect("Boolean byte");
            assert_eq!(
                value,
                TerminalScalarValue::BooleanBits(
                    byte != 0,
                    semantic_vocabulary::BooleanWidth::BYTE
                )
            );
            for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
                let view = ScalarType::Integer(integer(sign, 8));
                assert_eq!(
                    super::decode_observation(view, boolean, bits).unwrap(),
                    value
                );
                assert_eq!(encode(view, value.clone()).unwrap(), u128::from(byte != 0));
            }
            assert_eq!(encode(boolean, value).unwrap(), u128::from(byte != 0));
        }
        assert!(decode(boolean, 256).is_err());
        let wide = ScalarType::Integer(integer(IntegerSign::Unsigned, 16));
        assert!(super::decode_observation(wide, boolean, 2).is_err());
    }

    #[test]
    fn boolean_storage_requires_exact_byte_view_writes() {
        let boolean = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
        let byte_type = integer(IntegerSign::Unsigned, 8);
        let codec = super::PrimitiveStorageEncoding {
            source: boolean,
            view: ScalarType::Integer(byte_type),
        };
        assert!(
            codec
                .source_value(
                    TerminalScalarValue::Integer {
                        scalar_type: byte_type,
                        value: IntegerValue::Unsigned(2),
                    },
                    boolean
                )
                .is_err()
        );
        for byte in [0, 1] {
            assert_eq!(
                encode(
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    TerminalScalarValue::Integer {
                        scalar_type: integer(IntegerSign::Unsigned, 8),
                        value: IntegerValue::Unsigned(byte),
                    }
                )
                .expect("canonical Boolean byte"),
                byte
            );
        }
        assert!(
            encode(
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                TerminalScalarValue::Integer {
                    scalar_type: integer(IntegerSign::Unsigned, 8),
                    value: IntegerValue::Unsigned(2),
                }
            )
            .is_err()
        );
    }

    #[test]
    fn ieee_codec_preserves_nan_payload() {
        let float = TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(0xfff8_0000_0000_0123));
        let stored = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        assert_eq!(
            decode(stored, encode(stored, float.clone()).expect("IEEE encode"))
                .expect("IEEE decode"),
            float
        );
    }

    #[test]
    fn encoded_projection_reads_writes_and_shifts_multi_byte_windows() {
        use super::super::{PrimitiveStorageFragment, PrimitiveStorageWrites};
        use super::{
            PrimitiveStorage, PrimitiveStorageEncoding, PrimitiveStorageEndpoint,
            shifted_byte_endpoint, shifted_byte_region_endpoint,
        };
        use crate::boundary::values::StructuralRuntimePlace;
        use crate::engine::calls::frames::tests::empty_program;
        use crate::engine::execution::TerminalExecution;

        let mut execution = TerminalExecution::start_with_program(
            empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let u32_type = integer(IntegerSign::Unsigned, 32);
        let u16_type = integer(IntegerSign::Unsigned, 16);
        let backing_place = StructuralRuntimePlace {
            opaque_identity: 1,
            path: Vec::new(),
        };
        execution
            .structural_primitive_storage
            .insert(
                backing_place.clone(),
                TerminalScalarValue::Integer {
                    scalar_type: u32_type,
                    value: IntegerValue::Unsigned(0x1122_3344),
                },
            )
            .unwrap();
        let full_projection = PrimitiveStorageEndpoint::Projection {
            fragments: vec![PrimitiveStorageFragment {
                storage: PrimitiveStorage::canonical(PrimitiveStorageEndpoint::Scalar(
                    backing_place.clone(),
                )),
                logical: ScalarType::Integer(u32_type),
                stored: ScalarType::Integer(u32_type),
                source_bit_offset: 0,
                destination_bit_offset: 0,
                bit_length: 32,
                addressable_cell: true,
            }],
            logical: ScalarType::Integer(u32_type),
            stored: ScalarType::Integer(u32_type),
        };
        let high_half = shifted_byte_region_endpoint(&full_projection, 2, 2).unwrap();
        assert!(shifted_byte_region_endpoint(&full_projection, 3, 2).is_err());
        assert!(shifted_byte_endpoint(&high_half, 2).is_err());

        let encoded_view = PrimitiveStorage {
            endpoint: high_half,
            encoding: Some(PrimitiveStorageEncoding {
                source: ScalarType::Integer(u16_type),
                view: ScalarType::Integer(u16_type),
            }),
        };
        let place = semantic_vocabulary::PlaceId::new(1).unwrap();
        assert_eq!(
            execution
                .read_primitive_storage(
                    place,
                    encoded_view.clone(),
                    ScalarType::Integer(u16_type),
                    ScalarType::Integer(u16_type),
                    false,
                )
                .unwrap(),
            TerminalScalarValue::Integer {
                scalar_type: u16_type,
                value: IntegerValue::Unsigned(0x1122),
            }
        );

        let mut writes = PrimitiveStorageWrites::default();
        writes
            .stage(
                &execution,
                place,
                encoded_view.clone(),
                ScalarType::Integer(u16_type),
                TerminalScalarValue::Integer {
                    scalar_type: u16_type,
                    value: IntegerValue::Unsigned(0xaabb),
                },
            )
            .unwrap();
        writes.commit(&mut execution).unwrap();

        assert_eq!(
            execution
                .read_primitive_storage(
                    place,
                    PrimitiveStorage::canonical(PrimitiveStorageEndpoint::Scalar(backing_place)),
                    ScalarType::Integer(u32_type),
                    ScalarType::Integer(u32_type),
                    false,
                )
                .unwrap(),
            TerminalScalarValue::Integer {
                scalar_type: u32_type,
                value: IntegerValue::Unsigned(0xaabb_3344),
            }
        );
    }

    #[test]
    fn signed_integer_decode_rejects_out_of_width_high_bits() {
        let i8_type = ScalarType::Integer(integer(IntegerSign::Signed, 8));
        assert_eq!(
            decode(i8_type, 0x80).expect("canonical -128"),
            TerminalScalarValue::Integer {
                scalar_type: integer(IntegerSign::Signed, 8),
                value: IntegerValue::Signed(-128),
            }
        );
        assert!(decode(i8_type, 0x180).is_err());
        assert!(decode(i8_type, u128::MAX).is_err());

        let i3_type = ScalarType::Integer(integer(IntegerSign::Signed, 3));
        assert!(decode(i3_type, 0b1100).is_err());
    }

    #[test]
    fn independent_provider_captures_agree_only_for_the_same_bytes_and_authority() {
        use super::{PrimitiveStorageEndpoint, ReferenceByteRegionProjection, TerminalExecution};
        use crate::boundary::values::TerminalStructuralValue;
        use crate::storage::element_views::ElementView;
        use crate::storage::element_views::representation::{
            RepresentationView, single_unsigned_byte_layout,
        };
        use crate::storage_providers::{ProviderStorageSlot, backing::ProviderBytes};
        use semantic_vocabulary::{PlaceId, StructuralTypeId};
        use terminal_psi::StructuralAccess::{MutableBorrow, SharedBorrow};

        let mut execution = TerminalExecution::start_with_program(
            crate::engine::calls::frames::tests::empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let mut allocate = || {
            execution
                .provider_storage
                .allocations
                .insert(ProviderStorageSlot::CoreBacking {
                    bytes: ProviderBytes::Owned(vec![0; 16]),
                })
        };
        let first = allocate();
        let second = allocate();
        let descriptor =
            TerminalStructuralValue::minted(1, StructuralTypeId::new(1).unwrap(), Vec::new());
        let capture = |allocation, index, access| {
            let source = RepresentationView::of_provider_bytes(
                allocation,
                0,
                16,
                single_unsigned_byte_layout().unwrap(),
            )
            .unwrap();
            let region = source
                .element_byte_region(index, descriptor.clone(), access, PlaceId::new(1).unwrap())
                .unwrap()
                .unwrap();
            ReferenceByteRegionProjection {
                region,
                scalar: None,
            }
        };
        let original = capture(first, 3, MutableBorrow);
        let mut repeat = capture(first, 3, MutableBorrow);
        assert!(original != repeat);
        assert!(original.agrees_with(&repeat).unwrap());
        assert!(
            !original
                .agrees_with(&capture(second, 3, MutableBorrow))
                .unwrap()
        );
        assert!(
            !original
                .agrees_with(&capture(first, 4, MutableBorrow))
                .unwrap()
        );
        assert!(
            !original
                .agrees_with(&capture(first, 3, SharedBorrow))
                .unwrap()
        );
        repeat.region.byte_length = 2;
        assert!(original.agrees_with(&repeat).is_err());
        repeat.region.byte_length = 1;
        repeat.scalar = Some((
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ));
        assert!(!original.agrees_with(&repeat).unwrap());
        let PrimitiveStorageEndpoint::RepresentationByte(byte) = &original.region.endpoint else {
            panic!("expected a provider byte");
        };
        let larger = ElementView::representation(
            RepresentationView::of_provider_bytes(
                first,
                1,
                7,
                single_unsigned_byte_layout().unwrap(),
            )
            .unwrap(),
            descriptor,
            MutableBorrow,
            PlaceId::new(2).unwrap(),
        );
        assert_eq!(
            byte.view.provider_byte_range(0, 1).unwrap(),
            larger.provider_byte_range(2, 1).unwrap()
        );
    }

    #[test]
    fn shifted_byte_region_endpoint_bounds_view_representation_and_case_tag() {
        use super::{PrimitiveStorageEndpoint, shifted_byte_region_endpoint};
        use crate::boundary::values::TerminalStructuralValue;
        use crate::storage::byte_sequences::ByteSequenceView;
        use crate::storage::byte_sequences::storage::ByteSequenceStorage;
        use crate::storage::element_views::ElementView;
        use semantic_vocabulary::{PlaceId, StructuralTypeId};
        use std::sync::Arc;
        use terminal_psi::StructuralAccess;

        let bytes = ByteSequenceView::new(ByteSequenceStorage::copy(&[1, 2, 3, 4], None).unwrap());
        let view_endpoint = PrimitiveStorageEndpoint::ViewByte { bytes, index: 1 };
        assert!(shifted_byte_region_endpoint(&view_endpoint, 3, 0).is_ok());
        assert!(shifted_byte_region_endpoint(&view_endpoint, 4, 0).is_err());
        assert!(shifted_byte_region_endpoint(&view_endpoint, usize::MAX, 0).is_err());
        assert!(shifted_byte_region_endpoint(&view_endpoint, 1, 2).is_ok());
        assert!(shifted_byte_region_endpoint(&view_endpoint, 1, 3).is_err());
        assert!(shifted_byte_region_endpoint(&view_endpoint, 0, usize::MAX).is_err());

        let element_view = Arc::new(ElementView::structural(
            TerminalStructuralValue::minted(1, StructuralTypeId::new(1).unwrap(), Vec::new()),
            4,
            StructuralAccess::SharedBorrow,
            None,
            PlaceId::new(1).unwrap(),
        ));
        let repr_endpoint =
            PrimitiveStorageEndpoint::RepresentationByte(super::super::RepresentationByte {
                view: element_view,
                index: 1,
            });
        assert!(shifted_byte_region_endpoint(&repr_endpoint, 2, 0).is_ok());
        assert!(shifted_byte_region_endpoint(&repr_endpoint, 3, 0).is_err());
        assert!(shifted_byte_region_endpoint(&repr_endpoint, 1, 2).is_ok());
        assert!(shifted_byte_region_endpoint(&repr_endpoint, 1, 3).is_err());
        assert!(shifted_byte_region_endpoint(&repr_endpoint, 0, usize::MAX).is_err());

        let tag_endpoint = PrimitiveStorageEndpoint::CaseTagByte {
            home: crate::boundary::values::StructuralRuntimePlace {
                opaque_identity: 1,
                path: Vec::new(),
            },
            owner: StructuralTypeId::new(1).unwrap(),
            index: 0,
        };
        assert!(shifted_byte_region_endpoint(&tag_endpoint, 0, 1).is_ok());
        assert!(shifted_byte_region_endpoint(&tag_endpoint, 0, 2).is_err());
    }
}
