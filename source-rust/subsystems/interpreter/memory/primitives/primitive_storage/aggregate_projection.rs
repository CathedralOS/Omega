// Gathers and scatters bit-sliced scalar projections spanning one or more backing `PrimitiveStorageFragment`s.

use super::*;
use crate::storage::reference::backing_scalar_path;
use terminal_semantics::reference_storage_byte_width;

fn mask(bits: u8) -> Result<u128, TerminalInterpretError> {
    if bits == 0 || bits > 128 {
        return Err(malformed());
    }
    Ok(u128::MAX >> (128 - usize::from(bits)))
}

fn projection_bits(
    fragments: &[PrimitiveStorageFragment],
    mut read: impl FnMut(
        &PrimitiveStorageFragment,
    ) -> Result<TerminalScalarValue, TerminalInterpretError>,
) -> Result<u128, TerminalInterpretError> {
    let mut bits = 0_u128;
    for fragment in fragments {
        let source_shift = usize::from(fragment.source_bit_offset);
        let destination_shift = usize::from(fragment.destination_bit_offset);
        let length = usize::from(fragment.bit_length);
        if source_shift.checked_add(length).is_none_or(|end| end > 128)
            || destination_shift
                .checked_add(length)
                .is_none_or(|end| end > 128)
        {
            return Err(malformed());
        }
        let source = encoding::encode(fragment.stored, read(fragment)?)?;
        let part = (source >> source_shift) & mask(fragment.bit_length)?;
        bits |= part << destination_shift;
    }
    Ok(bits)
}

impl TerminalExecution<'_> {
    pub(crate) fn aggregate_projection_storage(
        &self,
        referent: &TerminalStructuralValue,
        observed: terminal_semantics::ReferenceStorageProjection,
        byte_length: u64,
        home: Option<&crate::storage::element_views::ElementViewHome>,
        writing: bool,
    ) -> Result<(PrimitiveStorage, ScalarType, bool), TerminalInterpretError> {
        let width = reference_storage_byte_width(observed.stored_scalar).ok_or(malformed())?;
        if u64::from(width) != byte_length {
            return Err(malformed());
        }
        let first = observed.byte_offset.checked_mul(8).ok_or(malformed())?;
        let end = observed
            .byte_offset
            .checked_add(byte_length)
            .and_then(|end| end.checked_mul(8))
            .ok_or(malformed())?;
        let types = self.structural_types();
        let geometry = crate::storage::reference::scalar_storage_fragments(
            &types,
            referent.structural_type,
            observed.byte_offset,
            byte_length,
            &mut |owner, path| {
                let mut home = StructuralRuntimePlace::from(referent);
                home.path.extend_from_slice(path);
                let selected = self.case_at(&home)?;
                (selected.structural_type == owner).then_some(selected.case)
            },
        )
        .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
            "aggregate scalar window contains padding or noncontiguous storage",
        ))?;
        let mut fragments = Vec::with_capacity(geometry.len());
        let mut shared = false;
        for fragment in geometry {
            let (storage, actual, shared_view) = if let Some((owner, index)) = fragment.tag_byte {
                if writing {
                    return Err(malformed());
                }
                let mut home = StructuralRuntimePlace::from(referent);
                home.path.extend_from_slice(&fragment.path);
                (
                    PrimitiveStorage::canonical(PrimitiveStorageEndpoint::CaseTagByte {
                        home,
                        owner,
                        index,
                    }),
                    fragment.scalar.logical_scalar,
                    true,
                )
            } else {
                let canonical =
                    backing_scalar_path(&types, referent.structural_type, &fragment.path)
                        .ok_or(malformed())?;
                self.original_view_primitive_access(
                    referent,
                    home,
                    &canonical,
                    fragment.scalar.logical_scalar,
                    writing,
                )?
            };
            if actual != fragment.scalar.logical_scalar {
                return Err(malformed());
            }
            shared |= shared_view;
            let start = fragment.bit_offset.max(first);
            let fragment_end = fragment
                .bit_offset
                .checked_add(fragment.bit_length)
                .ok_or(malformed())?
                .min(end);
            let source_bit_offset = fragment
                .source_bit_offset
                .checked_add(start - fragment.bit_offset)
                .ok_or(malformed())?;
            let selected_length = fragment_end - start;
            let stored_bits = u64::from(
                encoding::encoded_bit_width(fragment.scalar.stored_scalar).ok_or(malformed())?,
            );
            if selected_length == 0
                || source_bit_offset
                    .checked_add(selected_length)
                    .is_none_or(|end| end > stored_bits)
            {
                return Err(malformed());
            }
            fragments.push(PrimitiveStorageFragment {
                storage,
                logical: fragment.scalar.logical_scalar,
                stored: fragment.scalar.stored_scalar,
                source_bit_offset: u8::try_from(source_bit_offset).map_err(|_| malformed())?,
                destination_bit_offset: u8::try_from(start - first).map_err(|_| malformed())?,
                bit_length: u8::try_from(selected_length).map_err(|_| malformed())?,
                addressable_cell: fragment.addressable_cell,
            });
        }
        Ok((
            PrimitiveStorage::canonical(PrimitiveStorageEndpoint::Projection {
                fragments,
                logical: observed.logical_scalar,
                stored: observed.stored_scalar,
            }),
            observed.logical_scalar,
            shared,
        ))
    }

    pub(crate) fn read_storage_projection(
        &self,
        source: PlaceId,
        fragments: &[PrimitiveStorageFragment],
        stored: ScalarType,
        expected: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        let bits = projection_bits(fragments, |fragment| {
            self.read_primitive_storage(
                source,
                fragment.storage.clone(),
                fragment.logical,
                fragment.logical,
                false,
            )
        })?;
        encoding::decode_observation(stored, expected, bits)
    }
}

impl PrimitiveStorageWrites {
    // Checks already-staged writes in reverse order before falling back to live
    // storage so a projection with multiple fragments hitting the same cell
    // composes its bit updates instead of clobbering earlier fragments.
    fn pending_storage_value(
        &self,
        execution: &TerminalExecution,
        destination: PlaceId,
        storage: &PrimitiveStorage,
        logical: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        if let PrimitiveStorageEndpoint::Projection {
            fragments, stored, ..
        } = &storage.endpoint
        {
            if let Some(codec) = storage.encoding {
                let width = reference_storage_byte_width(codec.source).ok_or(malformed())?;
                let mut bits = 0_u128;
                for byte_index in 0..usize::from(width) {
                    let byte_storage = PrimitiveStorage::canonical(
                        encoding::shifted_byte_endpoint(&storage.endpoint, byte_index)?,
                    );
                    let byte = self.pending_storage_value(
                        execution,
                        destination,
                        &byte_storage,
                        encoding::byte_type()?,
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
                return encoding::decode_observation(codec.view, logical, bits);
            }
            let bits = projection_bits(fragments, |fragment| {
                self.pending_storage_value(
                    execution,
                    destination,
                    &fragment.storage,
                    fragment.logical,
                )
            })?;
            return encoding::decode_observation(*stored, logical, bits);
        }
        if let Some(write) = self
            .remaining_writes
            .iter()
            .rev()
            .chain(self.first_write.iter())
            .find(|write| write.endpoint == storage.endpoint)
        {
            return if let Some(codec) = storage.encoding {
                let bits = encoding::encode(codec.source, write.value.clone())?;
                encoding::decode_observation(codec.view, logical, bits)
            } else {
                encoding::convert_scalar(write.value.clone(), logical)
            };
        }
        execution.read_primitive_storage(destination, storage.clone(), logical, logical, false)
    }

    pub(crate) fn stage_projection(
        &mut self,
        execution: &TerminalExecution,
        destination: PlaceId,
        fragments: &[PrimitiveStorageFragment],
        stored: ScalarType,
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        let bits = encoding::encode(stored, value)?;
        for fragment in fragments {
            let stored_bits = encoding::encoded_bit_width(fragment.stored).ok_or(malformed())?;
            let source_shift = usize::from(fragment.source_bit_offset);
            let destination_shift = usize::from(fragment.destination_bit_offset);
            let length = usize::from(fragment.bit_length);
            if source_shift
                .checked_add(length)
                .is_none_or(|end| end > usize::from(stored_bits))
                || destination_shift
                    .checked_add(length)
                    .is_none_or(|end| end > 128)
            {
                return Err(malformed());
            }
            let selected_mask = mask(fragment.bit_length)? << source_shift;
            // Skip the read-modify-write when this fragment overwrites every
            // bit of the backing cell.
            let old_bits = if fragment.source_bit_offset == 0
                && u16::from(fragment.bit_length) == stored_bits
            {
                0
            } else {
                encoding::encode(
                    fragment.stored,
                    self.pending_storage_value(
                        execution,
                        destination,
                        &fragment.storage,
                        fragment.logical,
                    )?,
                )?
            };
            let replacement = (old_bits & !selected_mask)
                | (((bits >> destination_shift) & mask(fragment.bit_length)?) << source_shift);
            let replacement =
                encoding::decode_replacement(fragment.stored, fragment.logical, replacement)?;
            self.stage(
                execution,
                destination,
                fragment.storage.clone(),
                fragment.logical,
                replacement,
            )?;
        }
        Ok(())
    }
}
