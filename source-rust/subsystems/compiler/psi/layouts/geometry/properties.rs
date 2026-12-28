// Precomputed layout property bit flags (`TYF_NO_PADDING`, `TYF_ALL_BITS_VALID`, `TYF_HAS_BORROWED_STORAGE`) and `LayoutSummary` combinators for O(1) byte-view and recast checks.

use crate::packing::{conventional_sum_geometry, zero_sentinel_sum_geometry};
use crate::{AggregateGeometryError, ConventionalSumGeometry, StorageGeometry};

/// Every byte in `[0..byte_size)` is covered by initialized semantic payload
/// (zero interior or trailing alignment padding).
pub const TYF_NO_PADDING: u32 = 1 << 0;

/// Every bit pattern in `[0..byte_size)` denotes a valid semantic value
/// (e.g. unconstrained integers or packed aggregates of all-bits-valid fields;
/// false for `bool`, tagged sums with unused discriminant values, references,
/// or domain-constrained types).
pub const TYF_ALL_BITS_VALID: u32 = 1 << 1;

/// At least one reachable component carries borrowed storage (a reference,
/// borrowed/bounded byte view, element view, erased lifetime, type parameter,
/// or borrowing opaque).
pub const TYF_HAS_BORROWED_STORAGE: u32 = 1 << 2;

const ALL_KNOWN_BITS: u32 = TYF_NO_PADDING | TYF_ALL_BITS_VALID | TYF_HAS_BORROWED_STORAGE;

/// Precomputed bitmask of storage-level byte-view, recast, and borrowed-storage properties.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LayoutPropertyFlags(u32);

impl record_storage::Record for LayoutPropertyFlags {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.0, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let bits = u32::read(input)?;
        if bits & !ALL_KNOWN_BITS != 0 {
            return Err(input.error("layout property flags contain unknown bits"));
        }
        Ok(Self(bits))
    }
}

impl LayoutPropertyFlags {
    pub const EMPTY: Self = Self(0);
    pub const NO_PADDING: Self = Self(TYF_NO_PADDING);
    pub const ALL_BITS_VALID: Self = Self(TYF_ALL_BITS_VALID);
    pub const HAS_BORROWED_STORAGE: Self = Self(TYF_HAS_BORROWED_STORAGE);
    pub const BYTE_VIEW_SAFE: Self = Self(TYF_NO_PADDING | TYF_ALL_BITS_VALID);

    #[inline]
    pub const fn from_bits(bits: u32) -> Self {
        Self(bits & ALL_KNOWN_BITS)
    }

    #[inline]
    pub const fn bits(self) -> u32 {
        self.0
    }

    #[inline]
    pub const fn has_no_padding(self) -> bool {
        (self.0 & TYF_NO_PADDING) != 0
    }

    #[inline]
    pub const fn all_bits_valid(self) -> bool {
        (self.0 & TYF_ALL_BITS_VALID) != 0
    }

    #[inline]
    pub const fn has_borrowed_storage(self) -> bool {
        (self.0 & TYF_HAS_BORROWED_STORAGE) != 0
    }

    /// True when a value of this layout can be viewed as raw bytes in O(1)
    /// without exposing uninitialized padding bytes or borrowed descriptors.
    #[inline]
    pub const fn can_view_as_bytes(self) -> bool {
        (self.0 & (TYF_NO_PADDING | TYF_HAS_BORROWED_STORAGE)) == TYF_NO_PADDING
    }

    /// True when arbitrary raw bytes of matching size/alignment can be safely
    /// recast into this layout in O(1) (no padding, all bit patterns valid,
    /// and no borrowed storage).
    #[inline]
    pub const fn can_recast_from_bytes(self) -> bool {
        (self.0 & ALL_KNOWN_BITS) == (TYF_NO_PADDING | TYF_ALL_BITS_VALID)
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
}

/// Compact layout summary pairing storage geometry with precomputed
/// [`LayoutPropertyFlags`] so recast and byte-view checks execute in O(1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct LayoutSummary {
    pub geometry: StorageGeometry,
    pub properties: LayoutPropertyFlags,
}

impl LayoutSummary {
    #[inline]
    pub const fn new(geometry: StorageGeometry, properties: LayoutPropertyFlags) -> Self {
        Self {
            geometry,
            properties,
        }
    }

    /// Builds a layout summary for a scalar/primitive carrier. Primitives have
    /// no internal padding; `all_bits_valid` is true for unconstrained integers
    /// and false for `bool`, pointers/references, or domain-restricted carriers.
    #[inline]
    pub const fn primitive(geometry: StorageGeometry, all_bits_valid: bool) -> Self {
        let bits = if all_bits_valid {
            TYF_NO_PADDING | TYF_ALL_BITS_VALID
        } else {
            TYF_NO_PADDING
        };
        Self {
            geometry,
            properties: LayoutPropertyFlags::from_bits(bits),
        }
    }

    /// Packs record fields in declaration order and precomputes `TYF_NO_PADDING`
    /// and `TYF_ALL_BITS_VALID` in a single pass.
    pub fn record(fields: &[LayoutSummary]) -> Result<(Vec<u64>, Self), AggregateGeometryError> {
        let mut current_end_offset = 0u64;
        let mut byte_alignment = 1u64;
        let mut covered_bytes = 0u64;
        let mut all_fields_no_padding = true;
        let mut all_fields_all_bits_valid = true;
        let mut any_field_borrowed = false;
        let mut offsets = Vec::with_capacity(fields.len());

        for field in fields {
            let align = field.geometry.byte_alignment;
            if align == 0 || !align.is_power_of_two() {
                return Err(AggregateGeometryError::ZeroAlignment);
            }
            current_end_offset = align_up(current_end_offset, align)?;
            offsets.push(current_end_offset);
            current_end_offset = current_end_offset
                .checked_add(field.geometry.byte_size)
                .ok_or(AggregateGeometryError::SizeOverflow)?;
            covered_bytes = covered_bytes
                .checked_add(field.geometry.byte_size)
                .ok_or(AggregateGeometryError::SizeOverflow)?;
            byte_alignment = byte_alignment.max(align);
            all_fields_no_padding &= field.properties.has_no_padding();
            all_fields_all_bits_valid &= field.properties.all_bits_valid();
            any_field_borrowed |= field.properties.has_borrowed_storage();
        }

        let byte_size = align_up(current_end_offset, byte_alignment)?;
        let no_padding = all_fields_no_padding && covered_bytes == byte_size;
        let all_bits_valid = no_padding && all_fields_all_bits_valid && !any_field_borrowed;
        let bits = (u32::from(no_padding) * TYF_NO_PADDING)
            | (u32::from(all_bits_valid) * TYF_ALL_BITS_VALID)
            | (u32::from(any_field_borrowed) * TYF_HAS_BORROWED_STORAGE);

        Ok((
            offsets,
            Self {
                geometry: StorageGeometry {
                    byte_size,
                    byte_alignment,
                },
                properties: LayoutPropertyFlags::from_bits(bits),
            },
        ))
    }

    /// Computes a fixed-extent array layout `[Element; count]` and precomputes
    /// `TYF_NO_PADDING` and `TYF_ALL_BITS_VALID`.
    pub fn fixed_array(element: LayoutSummary, count: u64) -> Result<Self, AggregateGeometryError> {
        let align = element.geometry.byte_alignment;
        if align == 0 || !align.is_power_of_two() {
            return Err(AggregateGeometryError::ZeroAlignment);
        }
        let stride = align_up(element.geometry.byte_size, align)?;
        let byte_size = stride
            .checked_mul(count)
            .ok_or(AggregateGeometryError::SizeOverflow)?;
        // A zero-length array occupies 0 bytes, so it holds no borrowed storage,
        // no padding, and no invalid bit patterns regardless of `element`.
        let has_borrowed = count > 0 && element.properties.has_borrowed_storage();
        let no_padding = count == 0
            || (stride == element.geometry.byte_size && element.properties.has_no_padding());
        let all_bits_valid =
            count == 0 || (no_padding && element.properties.all_bits_valid() && !has_borrowed);
        let bits = (u32::from(no_padding) * TYF_NO_PADDING)
            | (u32::from(all_bits_valid) * TYF_ALL_BITS_VALID)
            | (u32::from(has_borrowed) * TYF_HAS_BORROWED_STORAGE);
        Ok(Self {
            geometry: StorageGeometry {
                byte_size,
                byte_alignment: align,
            },
            properties: LayoutPropertyFlags::from_bits(bits),
        })
    }

    /// Computes a conventional tagged sum layout and precomputes `TYF_NO_PADDING`
    /// and `TYF_ALL_BITS_VALID`.
    ///
    /// A tagged sum has `TYF_NO_PADDING` only when every case covers the entire
    /// `storage.byte_size` without gaps, and `TYF_ALL_BITS_VALID` only when
    /// `tag_covers_all_bit_patterns` is true and every common and case field is
    /// also all-bits-valid.
    pub fn conventional_sum(
        tag: StorageGeometry,
        tag_covers_all_bit_patterns: bool,
        common: &[LayoutSummary],
        cases: &[&[LayoutSummary]],
    ) -> Result<(ConventionalSumGeometry, Self), AggregateGeometryError> {
        let sum = conventional_sum_geometry(
            tag,
            common.iter().map(|field| field.geometry),
            cases
                .iter()
                .map(|case_fields| case_fields.iter().map(|field| field.geometry)),
        )?;
        let common_bytes: u64 = common.iter().try_fold(0u64, |total_bytes, field| {
            total_bytes
                .checked_add(field.geometry.byte_size)
                .ok_or(AggregateGeometryError::SizeOverflow)
        })?;
        let common_no_padding = common.iter().all(|field| field.properties.has_no_padding());
        let common_all_bits = common.iter().all(|field| field.properties.all_bits_valid());
        let mut any_borrowed = common
            .iter()
            .any(|field| field.properties.has_borrowed_storage());

        let mut all_cases_no_padding = common_no_padding;
        let mut all_cases_all_bits = common_all_bits && tag_covers_all_bit_patterns;
        for case_fields in cases {
            any_borrowed |= case_fields
                .iter()
                .any(|field| field.properties.has_borrowed_storage());
            let case_bytes: u64 = case_fields.iter().try_fold(0u64, |total_bytes, field| {
                total_bytes
                    .checked_add(field.geometry.byte_size)
                    .ok_or(AggregateGeometryError::SizeOverflow)
            })?;
            let total_covered = tag
                .byte_size
                .checked_add(common_bytes)
                .and_then(|value| value.checked_add(case_bytes))
                .ok_or(AggregateGeometryError::SizeOverflow)?;
            let case_no_padding = total_covered == sum.storage.byte_size
                && case_fields
                    .iter()
                    .all(|field| field.properties.has_no_padding());
            let case_all_bits = case_no_padding
                && case_fields
                    .iter()
                    .all(|field| field.properties.all_bits_valid());
            all_cases_no_padding &= case_no_padding;
            all_cases_all_bits &= case_all_bits;
        }

        let all_cases_all_bits = all_cases_all_bits && !any_borrowed;
        let bits = (u32::from(all_cases_no_padding) * TYF_NO_PADDING)
            | (u32::from(all_cases_all_bits) * TYF_ALL_BITS_VALID)
            | (u32::from(any_borrowed) * TYF_HAS_BORROWED_STORAGE);
        Ok((
            sum.clone(),
            Self {
                geometry: sum.storage,
                properties: LayoutPropertyFlags::from_bits(bits),
            },
        ))
    }

    /// Computes a zero-sentinel two-case sum layout and precomputes its property bits.
    ///
    /// Because all-zero bytes encode case 0 and any non-zero pattern encodes case 1,
    /// `TYF_ALL_BITS_VALID` holds whenever the underlying payload carrier is
    /// padding-free and all-bits-valid.
    pub fn zero_sentinel_sum(
        payload: LayoutSummary,
    ) -> Result<(ConventionalSumGeometry, Self), AggregateGeometryError> {
        let sum = zero_sentinel_sum_geometry(payload.geometry)?;
        let has_borrowed = payload.properties.has_borrowed_storage();
        let no_padding = sum.storage.byte_size == payload.geometry.byte_size
            && payload.properties.has_no_padding();
        let all_bits_valid = no_padding && payload.properties.all_bits_valid() && !has_borrowed;
        let bits = (u32::from(no_padding) * TYF_NO_PADDING)
            | (u32::from(all_bits_valid) * TYF_ALL_BITS_VALID)
            | (u32::from(has_borrowed) * TYF_HAS_BORROWED_STORAGE);
        Ok((
            sum.clone(),
            Self {
                geometry: sum.storage,
                properties: LayoutPropertyFlags::from_bits(bits),
            },
        ))
    }
}

fn align_up(value: u64, alignment: u64) -> Result<u64, AggregateGeometryError> {
    if alignment == 0 || !alignment.is_power_of_two() {
        return Err(AggregateGeometryError::ZeroAlignment);
    }
    let remainder = value % alignment;
    if remainder == 0 {
        Ok(value)
    } else {
        value
            .checked_add(alignment - remainder)
            .ok_or(AggregateGeometryError::SizeOverflow)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const U8: LayoutSummary = LayoutSummary::primitive(
        StorageGeometry {
            byte_size: 1,
            byte_alignment: 1,
        },
        true,
    );
    const U32: LayoutSummary = LayoutSummary::primitive(
        StorageGeometry {
            byte_size: 4,
            byte_alignment: 4,
        },
        true,
    );
    const BOOL: LayoutSummary = LayoutSummary::primitive(
        StorageGeometry {
            byte_size: 1,
            byte_alignment: 1,
        },
        false,
    );

    #[test]
    fn packed_and_padded_records_precompute_no_padding_and_all_bits_valid() {
        let (offsets, packed) = LayoutSummary::record(&[U32, U32]).expect("packed record");
        assert_eq!(offsets, vec![0, 4]);
        assert_eq!(packed.geometry.byte_size, 8);
        assert!(packed.properties.has_no_padding());
        assert!(packed.properties.all_bits_valid());
        assert!(packed.properties.can_view_as_bytes());
        assert!(packed.properties.can_recast_from_bytes());

        // Interior padding between u8 and u32 clears both TYF_NO_PADDING and TYF_ALL_BITS_VALID.
        let (offsets, padded) = LayoutSummary::record(&[U8, U32]).expect("padded record");
        assert_eq!(offsets, vec![0, 4]);
        assert_eq!(padded.geometry.byte_size, 8);
        assert!(!padded.properties.has_no_padding());
        assert!(!padded.properties.all_bits_valid());
        assert!(!padded.properties.can_view_as_bytes());
        assert!(!padded.properties.can_recast_from_bytes());

        // Trailing padding (u32 followed by u8) also clears TYF_NO_PADDING.
        let (_, trailing) = LayoutSummary::record(&[U32, U8]).expect("trailing padded record");
        assert_eq!(trailing.geometry.byte_size, 8);
        assert!(!trailing.properties.has_no_padding());
        assert!(!trailing.properties.all_bits_valid());

        // Packed record containing bool has no padding (byte-viewable) but is NOT all-bits-valid.
        let (_, with_bool) = LayoutSummary::record(&[U8, BOOL]).expect("packed bool record");
        assert_eq!(with_bool.geometry.byte_size, 2);
        assert!(with_bool.properties.has_no_padding());
        assert!(!with_bool.properties.all_bits_valid());
        assert!(with_bool.properties.can_view_as_bytes());
        assert!(!with_bool.properties.can_recast_from_bytes());
    }

    #[test]
    fn fixed_array_and_sum_layouts_precompute_property_bits() {
        let array_u32 = LayoutSummary::fixed_array(U32, 4).expect("array u32");
        assert_eq!(array_u32.geometry.byte_size, 16);
        assert!(array_u32.properties.can_recast_from_bytes());

        let array_bool = LayoutSummary::fixed_array(BOOL, 4).expect("array bool");
        assert!(array_bool.properties.can_view_as_bytes());
        assert!(!array_bool.properties.can_recast_from_bytes());

        let empty_array = LayoutSummary::fixed_array(BOOL, 0).expect("empty array");
        assert_eq!(empty_array.geometry.byte_size, 0);
        assert!(empty_array.properties.can_recast_from_bytes());

        // Tagged sum with 2 cases in a 1-byte tag does not cover all 256 tag bit patterns.
        let tag_u8 = StorageGeometry {
            byte_size: 1,
            byte_alignment: 1,
        };
        let (_, sum_narrow_tag) =
            LayoutSummary::conventional_sum(tag_u8, false, &[], &[&[U8], &[U8]])
                .expect("uniform tagged sum");
        assert!(sum_narrow_tag.properties.has_no_padding());
        assert!(!sum_narrow_tag.properties.all_bits_valid());

        // Tagged sum with unequal case sizes has trailing padding in the smaller case.
        let (_, sum_unequal) = LayoutSummary::conventional_sum(tag_u8, false, &[], &[&[], &[U32]])
            .expect("unequal tagged sum");
        assert!(!sum_unequal.properties.has_no_padding());
        assert!(!sum_unequal.properties.all_bits_valid());

        // Zero-sentinel sum over u32 has no padding and all bit patterns are valid.
        let (_, zero_sent) = LayoutSummary::zero_sentinel_sum(U32).expect("zero sentinel u32");
        assert!(zero_sent.properties.can_recast_from_bytes());

        // Borrowed-storage propagation: any record, non-empty array, or sum containing
        // borrowed storage sets TYF_HAS_BORROWED_STORAGE and blocks byte-view/recast.
        let borrowed_pointer = LayoutSummary::new(
            StorageGeometry {
                byte_size: 8,
                byte_alignment: 8,
            },
            LayoutPropertyFlags::NO_PADDING.union(LayoutPropertyFlags::HAS_BORROWED_STORAGE),
        );
        let (_, rec_borrowed) =
            LayoutSummary::record(&[U32, U32, borrowed_pointer]).expect("borrowed record");
        assert!(rec_borrowed.properties.has_borrowed_storage());
        assert!(!rec_borrowed.properties.can_view_as_bytes());
        assert!(!rec_borrowed.properties.can_recast_from_bytes());

        let arr_borrowed = LayoutSummary::fixed_array(borrowed_pointer, 2).expect("borrowed array");
        assert!(arr_borrowed.properties.has_borrowed_storage());
        assert!(!arr_borrowed.properties.can_view_as_bytes());

        // Empty array of borrowed elements carries zero borrowed storage.
        let empty_borrowed =
            LayoutSummary::fixed_array(borrowed_pointer, 0).expect("empty borrowed");
        assert!(!empty_borrowed.properties.has_borrowed_storage());
        assert!(empty_borrowed.properties.can_recast_from_bytes());
    }

    #[test]
    fn layout_property_flags_record_rejects_unknown_bits_and_non_power_of_two_sum_align() {
        use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};

        let valid = LayoutPropertyFlags::BYTE_VIEW_SAFE;
        let mut writer = RecordWriter::new(RecordLimits::default());
        valid.write(&mut writer).unwrap();
        let bytes = writer.finish();
        let mut reader = RecordReader::<()>::new(&bytes, RecordLimits::default()).unwrap();
        assert_eq!(LayoutPropertyFlags::read(&mut reader).unwrap(), valid);
        reader.finish().unwrap();

        let mut bad_writer = RecordWriter::new(RecordLimits::default());
        (1u32 << 16).write(&mut bad_writer).unwrap();
        let bad_bytes = bad_writer.finish();
        let mut bad_reader = RecordReader::<()>::new(&bad_bytes, RecordLimits::default()).unwrap();
        assert!(LayoutPropertyFlags::read(&mut bad_reader).is_err());

        let bad_field = LayoutSummary::primitive(
            StorageGeometry {
                byte_size: 4,
                byte_alignment: 3,
            },
            true,
        );
        assert_eq!(
            LayoutSummary::zero_sentinel_sum(bad_field),
            Err(AggregateGeometryError::ZeroAlignment)
        );
        assert_eq!(
            LayoutSummary::conventional_sum(
                StorageGeometry {
                    byte_size: 1,
                    byte_alignment: 1,
                },
                false,
                &[],
                &[&[bad_field]],
            ),
            Err(AggregateGeometryError::ZeroAlignment)
        );
    }
}
