// Decodes a scalar record from a byte array during `StructuralLeafCopy` only after footprint, field ranges, and record requirements all pass.

use super::{
    OperationFlow, StructuralPathSegment, StructuralRuntimePlace, StructuralScalarRuntimeField,
    TerminalExecution, TerminalInterpretError, TerminalStructuralValue, malformed,
};
use crate::boundary::structural_inputs::byte_arrays::storage::{
    StructuralByteArrayStorage, checked_frame_byte_slice,
};
use crate::storage::primitive_storage::encoding::decode;
use crate::storage::scalar_storage::ScalarStorageRows;
use terminal_semantics::scalar_qualifications::field_qualifications;
use terminal_semantics::structural::decoded_record::{
    DecodedRecordError, check_decoded_record_requirements,
};
use terminal_semantics::{byte_carrier_scalar_layout, reference_storage_byte_width};

impl TerminalExecution<'_> {
    pub(super) fn byte_carrier_leaf_copy(
        &mut self,
        leaf: &TerminalStructuralValue,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let Some((StructuralPathSegment::FixedIndex(index), parent_path)) = leaf.path.split_last()
        else {
            return Err(malformed());
        };
        if !result.is_unrestricted_plain()
            || !result.additional_input_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
        {
            return Err(malformed());
        }
        let declaration = self.structural_declaration(result.structural_type)?;
        let fields = declaration.shape.record_fields().ok_or_else(malformed)?;
        let array = StructuralRuntimePlace {
            opaque_identity: leaf.opaque_identity,
            path: parent_path.to_vec(),
        };
        let byte_length = self
            .runtime_byte_array_length(&array)?
            .ok_or_else(malformed)?;
        let layout = byte_carrier_scalar_layout(self.structural_types(), result.structural_type)
            .ok_or(malformed())?;
        if !layout.fits_at(*index, u64::try_from(byte_length).map_err(|_| malformed())?) {
            return Err(TerminalInterpretError::StructuralContentsResultInvalid {
                reason: "the byte array does not contain the complete record footprint",
            });
        }
        let record_start = usize::try_from(*index).map_err(|_| malformed())?;
        let record_size = usize::try_from(layout.size).map_err(|_| malformed())?;
        let record_end = record_start
            .checked_add(record_size)
            .ok_or_else(malformed)?;
        let storage = self.structural_byte_storage.get(&array);
        if fields.len() != layout.leaves.len() {
            return Err(malformed());
        }
        let mut fields_to_publish = Vec::with_capacity(fields.len());
        for (declared, member) in fields.iter().zip(&layout.leaves) {
            if declared.id != member.field {
                return Err(malformed());
            }
            if !field_qualifications(&self.program.catalogs, declared.id).is_empty() {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "raw bytes do not establish a declared scalar field domain",
                ));
            }
            let byte_width =
                reference_storage_byte_width(member.scalar_type).ok_or_else(malformed)?;
            let value = read_record_field(
                storage,
                record_start..record_end,
                member.offset,
                usize::from(byte_width),
            )?;
            let scalar = decode(member.scalar_type, value)?;
            if !scalar.satisfies_field(&declared.field_type) {
                return Err(TerminalInterpretError::StructuralContentsResultInvalid {
                    reason: "a decoded scalar is outside the field's declared type",
                });
            }
            fields_to_publish.push((member.field, scalar));
        }
        check_decoded_record_requirements(
            &declaration.requires,
            &mut fields_to_publish,
            |(id, _)| *id,
            |(_, scalar)| scalar.literal(),
        )
        .map_err(|error| match error {
            DecodedRecordError::Violated => {
                TerminalInterpretError::StructuralContentsResultInvalid {
                    reason: error.reason(),
                }
            }
            DecodedRecordError::Unsupported(reason) => {
                TerminalInterpretError::UnsupportedSemanticVariant(reason)
            }
        })?;
        // Stage the new identity and scalar cells before mutating execution tables so
        // any allocation or storage-budget failure leaves the destination untouched.
        let mut cursor = self.local_structural_identities.cursor();
        let copied = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            Vec::new(),
        );
        let parent = StructuralRuntimePlace::from(&copied);
        let mut cells = ScalarStorageRows::new(self.account.as_ref());
        for (field, scalar) in fields_to_publish {
            cells.insert(
                StructuralScalarRuntimeField::member(parent.clone(), field),
                scalar,
            )?;
        }
        cells.bind_overlay_subtree(self, &copied)?;
        let mut result_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, copied)],
        )?;
        self.structural_scalar_fields.validate_append(&cells)?;
        self.structural_values.validate_append(&result_row)?;
        self.structural_scalar_fields.append(&mut cells)?;
        self.structural_values.append(&mut result_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(OperationFlow::Advance)
    }
}

// A field must fit the record even when its backing array extends further.
// Read only field bytes so padding and unrelated resident cells stay unobserved.
fn read_record_field(
    storage: Option<&StructuralByteArrayStorage>,
    record: std::ops::Range<usize>,
    field_offset: u64,
    byte_width: usize,
) -> Result<u128, TerminalInterpretError> {
    let width = checked_decode_scalar_byte_width(byte_width)?;
    let start = usize::try_from(field_offset).map_err(|_| malformed())?;
    let end = start.checked_add(width).ok_or_else(malformed)?;
    let range = checked_frame_byte_slice(record.start, record.end, start, end)?;
    let Some(storage) = storage else {
        return Ok(0);
    };
    let mut bytes = [0u8; size_of::<u128>()];
    for (destination, index) in bytes.iter_mut().zip(range) {
        *destination = storage.read(index)?;
    }
    Ok(u128::from_le_bytes(bytes))
}

fn checked_decode_scalar_byte_width(size: usize) -> Result<usize, TerminalInterpretError> {
    if size == 0 || size > std::mem::size_of::<u128>() {
        return Err(malformed());
    }
    Ok(size)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn record_fields_stay_in_their_window_even_with_extra_backing_bytes() {
        use crate::storage::byte_sequences::ByteSequenceView;
        use crate::storage::byte_sequences::storage::ByteSequenceStorage;
        use semantic_vocabulary::StructuralTypeId;

        let bytes = ByteSequenceStorage::copy(&[91, 92, 93, 52, 18, 94], None).unwrap();
        let storage = StructuralByteArrayStorage::new(
            StructuralTypeId::new(1).unwrap(),
            ByteSequenceView::new(bytes),
            None,
        );
        assert_eq!(read_record_field(Some(&storage), 2..5, 1, 2), Ok(0x1234));
        assert_eq!(read_record_field(None, 2..5, 1, 2), Ok(0));
        for backing in [Some(&storage), None] {
            assert!(read_record_field(backing, 2..5, 2, 2).is_err());
            assert!(read_record_field(backing, 2..5, u64::MAX, 1).is_err());
        }
    }

    #[test]
    fn decode_scalar_byte_width_rejects_zero_and_oversized_widths() {
        assert_eq!(checked_decode_scalar_byte_width(1), Ok(1));
        assert_eq!(checked_decode_scalar_byte_width(16), Ok(16));
        assert!(matches!(
            checked_decode_scalar_byte_width(0),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            checked_decode_scalar_byte_width(17),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }
}
