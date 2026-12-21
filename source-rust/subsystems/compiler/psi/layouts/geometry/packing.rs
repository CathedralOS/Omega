// Offset and extent packing for conventional records, tagged sums, and zero-sentinel two-case sums.

use crate::{
    AggregateGeometryError, ConventionalSumGeometry, StorageGeometry, SumDiscriminantEncoding,
};

pub fn conventional_sum_geometry(
    tag: StorageGeometry,
    common_fields: impl IntoIterator<Item = StorageGeometry>,
    cases: impl IntoIterator<Item = impl IntoIterator<Item = StorageGeometry>>,
) -> Result<ConventionalSumGeometry, AggregateGeometryError> {
    // Flatten all case fields into one contiguous buffer plus per-case end indices
    // so we can determine `payload_alignment` in one pass without nested `Vec`s.
    let cases_iter = cases.into_iter();
    let mut all_fields = Vec::new();
    let mut case_ends = Vec::with_capacity(cases_iter.size_hint().0);
    let mut payload_alignment = 1;
    for case_fields in cases_iter {
        for field in case_fields {
            valid_alignment(field.byte_alignment)?;
            payload_alignment = payload_alignment.max(field.byte_alignment);
            all_fields.push(field);
        }
        case_ends.push(all_fields.len());
    }
    if case_ends.is_empty() {
        return Err(AggregateGeometryError::EmptyCaseSet);
    }
    valid_alignment(tag.byte_alignment)?;
    let (common_field_offsets, common) = pack_fields_at(common_fields, tag.byte_size)?;
    let payload_byte_offset = align_up(common.byte_size, payload_alignment)?;
    let mut max_end_offset = common.byte_size;
    let mut case_field_offsets = Vec::with_capacity(case_ends.len());
    let mut case_start = 0;
    for case_end in case_ends {
        let (offsets, geometry) = pack_fields_at(
            all_fields[case_start..case_end].iter().copied(),
            payload_byte_offset,
        )?;
        max_end_offset = max_end_offset.max(geometry.byte_size);
        case_field_offsets.push(offsets);
        case_start = case_end;
    }
    let byte_alignment = tag
        .byte_alignment
        .max(common.byte_alignment)
        .max(payload_alignment);
    Ok(ConventionalSumGeometry {
        tag_byte_offset: 0,
        tag,
        storage: StorageGeometry {
            byte_size: align_up(max_end_offset, byte_alignment)?,
            byte_alignment,
        },
        common_field_offsets,
        payload_byte_offset,
        case_field_offsets,
        case_tag_values: None,
        discriminant: SumDiscriminantEncoding::Tagged,
    })
}

/// Compact two-case sum geometry where payload-free case 0 is encoded as zero
/// in the storage of case 1's single provably nonzero scalar payload.
pub fn zero_sentinel_sum_geometry(
    payload: StorageGeometry,
) -> Result<ConventionalSumGeometry, AggregateGeometryError> {
    let storage = StorageGeometry {
        byte_size: align_up(payload.byte_size, payload.byte_alignment)?,
        byte_alignment: payload.byte_alignment,
    };
    Ok(ConventionalSumGeometry {
        tag_byte_offset: 0,
        tag: payload,
        storage,
        common_field_offsets: Vec::new(),
        payload_byte_offset: 0,
        case_field_offsets: vec![Vec::new(), vec![0]],
        case_tag_values: None,
        discriminant: SumDiscriminantEncoding::ZeroSentinel,
    })
}

fn pack_fields_at(
    fields: impl IntoIterator<Item = StorageGeometry>,
    base: u64,
) -> Result<(Vec<u64>, StorageGeometry), AggregateGeometryError> {
    let fields = fields.into_iter();
    let mut current_end_offset = base;
    let mut alignment = 1;
    let mut offsets = Vec::with_capacity(fields.size_hint().0);
    for field in fields {
        current_end_offset = align_up(current_end_offset, field.byte_alignment)?;
        offsets.push(current_end_offset);
        current_end_offset = current_end_offset
            .checked_add(field.byte_size)
            .ok_or(AggregateGeometryError::SizeOverflow)?;
        alignment = alignment.max(field.byte_alignment);
    }
    Ok((
        offsets,
        StorageGeometry {
            byte_size: align_up(current_end_offset, alignment)?,
            byte_alignment: alignment,
        },
    ))
}

/// Default records place each complete field at its alignment and round
/// the final extent to the largest field alignment.
pub fn conventional_record_geometry(
    fields: impl IntoIterator<Item = StorageGeometry>,
) -> Result<(Vec<u64>, StorageGeometry), AggregateGeometryError> {
    pack_fields_at(fields, 0)
}

fn valid_alignment(alignment: u64) -> Result<(), AggregateGeometryError> {
    if !alignment.is_power_of_two() {
        Err(AggregateGeometryError::ZeroAlignment)
    } else {
        Ok(())
    }
}

fn align_up(value: u64, alignment: u64) -> Result<u64, AggregateGeometryError> {
    valid_alignment(alignment)?;
    let mask = alignment - 1;
    value
        .checked_add(mask)
        .map(|rounded| rounded & !mask)
        .ok_or(AggregateGeometryError::SizeOverflow)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packing_rejects_zero_and_non_power_of_two_alignments() {
        let valid = StorageGeometry {
            byte_size: 4,
            byte_alignment: 4,
        };
        for bad_align in [0u64, 3u64, 6u64] {
            let bad = StorageGeometry {
                byte_size: 4,
                byte_alignment: bad_align,
            };
            assert_eq!(
                conventional_record_geometry([valid, bad]),
                Err(AggregateGeometryError::ZeroAlignment)
            );
            assert_eq!(
                conventional_sum_geometry(bad, [], [[valid]]),
                Err(AggregateGeometryError::ZeroAlignment)
            );
            assert_eq!(
                conventional_sum_geometry(valid, [bad], [[valid]]),
                Err(AggregateGeometryError::ZeroAlignment)
            );
            assert_eq!(
                conventional_sum_geometry(valid, [], [[bad]]),
                Err(AggregateGeometryError::ZeroAlignment)
            );
            assert_eq!(
                zero_sentinel_sum_geometry(bad),
                Err(AggregateGeometryError::ZeroAlignment)
            );
        }
    }
}
