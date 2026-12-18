// Authored tagged-sum layout validation (alignment, bounds, per-case overlap, and tag uniqueness) and projection to `ConventionalSumGeometry`.

use crate::{ConventionalSumGeometry, StorageGeometry, SumDiscriminantEncoding};

#[derive(Clone, Copy, Debug, PartialEq, Eq, record_storage::Record)]
pub struct FieldRegion {
    pub offset: u64,
    pub geometry: StorageGeometry,
}

#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
pub struct CaseLayout {
    pub tag: u64,
    pub payload: Vec<FieldRegion>,
}

#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
pub struct TaggedSumLayout {
    pub storage: StorageGeometry,
    pub tag: FieldRegion,
    pub common: Vec<FieldRegion>,
    pub cases: Vec<CaseLayout>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaggedLayoutError {
    MissingCases,
    InvalidExtent,
    InvalidAlignment,
    OutOfBounds,
    OverlappingFields,
    InvalidTagWidth,
    UnrepresentableTag,
    DuplicateTag,
}

impl TaggedLayoutError {
    pub fn message(self) -> &'static str {
        match self {
            Self::MissingCases => "tagged layout has no represented cases",
            Self::InvalidExtent => {
                "layout size and alignment do not describe aligned fixed storage"
            }
            Self::InvalidAlignment => "layout placement violates its alignment",
            Self::OutOfBounds => "layout placement extends past the fixed storage size",
            Self::OverlappingFields => "simultaneously live layout placements overlap",
            Self::InvalidTagWidth => "layout tag has no supported unsigned integer carrier",
            Self::UnrepresentableTag => "layout case value exceeds the tag width",
            Self::DuplicateTag => "layout cases share a tag value",
        }
    }
}

impl TaggedSumLayout {
    /// The tag and common fields are live in every case; other fields are
    /// compared only within the case that owns them.
    pub fn validate(&self) -> Result<(), TaggedLayoutError> {
        if self.cases.is_empty() {
            return Err(TaggedLayoutError::MissingCases);
        }
        if !self.storage.byte_alignment.is_power_of_two()
            || !self
                .storage
                .byte_size
                .is_multiple_of(self.storage.byte_alignment)
        {
            return Err(TaggedLayoutError::InvalidExtent);
        }
        let tag_bytes = self.tag.geometry.byte_size;
        if !(1..=8).contains(&tag_bytes) {
            return Err(TaggedLayoutError::InvalidTagWidth);
        }
        let max_payload_count = self
            .cases
            .iter()
            .map(|case| case.payload.len())
            .max()
            .unwrap_or(0);
        // Place the tag and common fields once at `shared[..shared_count]`, then
        // truncate back to `shared_count` for each case so payloads only check
        // overlap against the tag, common fields, and their own sibling fields.
        let mut shared = Vec::with_capacity(self.common.len() + 1 + max_payload_count);
        for field in std::iter::once(&self.tag).chain(&self.common) {
            self.place(*field, &mut shared)?;
        }
        let check_linear = self.cases.len() <= 16;
        let shared_count = shared.len();
        let mut previous_tag: Option<u64> = None;
        let mut tags_strictly_ascending = true;
        let mut duplicate_tag_seen = false;
        for (case_index, case) in self.cases.iter().enumerate() {
            if tag_bytes < 8 && case.tag >= 1 << (8 * tag_bytes) {
                return Err(TaggedLayoutError::UnrepresentableTag);
            }
            if tags_strictly_ascending {
                if let Some(prior_tag) = previous_tag {
                    if case.tag == prior_tag {
                        if check_linear {
                            return Err(TaggedLayoutError::DuplicateTag);
                        }
                        duplicate_tag_seen = true;
                    } else if case.tag < prior_tag {
                        tags_strictly_ascending = false;
                        if check_linear
                            && self.cases[..case_index]
                                .iter()
                                .any(|prior| prior.tag == case.tag)
                        {
                            return Err(TaggedLayoutError::DuplicateTag);
                        }
                    }
                }
                previous_tag = Some(case.tag);
            } else if check_linear
                && self.cases[..case_index]
                    .iter()
                    .any(|prior| prior.tag == case.tag)
            {
                return Err(TaggedLayoutError::DuplicateTag);
            }
            shared.truncate(shared_count);
            for field in &case.payload {
                self.place(*field, &mut shared)?;
            }
        }
        if duplicate_tag_seen {
            return Err(TaggedLayoutError::DuplicateTag);
        }
        if !tags_strictly_ascending && !check_linear {
            let mut tags: Vec<u64> = self.cases.iter().map(|case| case.tag).collect();
            tags.sort_unstable();
            if tags.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(TaggedLayoutError::DuplicateTag);
            }
        }
        Ok(())
    }

    /// Project the validated plan into the common geometry read by sum consumers.
    pub fn sum_geometry(&self) -> ConventionalSumGeometry {
        ConventionalSumGeometry {
            tag_byte_offset: self.tag.offset,
            tag: self.tag.geometry,
            storage: self.storage,
            common_field_offsets: self.common.iter().map(|field| field.offset).collect(),
            payload_byte_offset: self
                .cases
                .iter()
                .flat_map(|case| &case.payload)
                .map(|field| field.offset)
                .min()
                .unwrap_or(0),
            case_field_offsets: self
                .cases
                .iter()
                .map(|case| case.payload.iter().map(|field| field.offset).collect())
                .collect(),
            discriminant: SumDiscriminantEncoding::Tagged,
            case_tag_values: Some(self.cases.iter().map(|case| case.tag).collect()),
        }
    }

    fn place(
        &self,
        field: FieldRegion,
        live: &mut Vec<(u64, u64)>,
    ) -> Result<(), TaggedLayoutError> {
        let align = field.geometry.byte_alignment;
        if !align.is_power_of_two()
            || align > self.storage.byte_alignment
            || !field.offset.is_multiple_of(align)
        {
            return Err(TaggedLayoutError::InvalidAlignment);
        }
        let end = field
            .offset
            .checked_add(field.geometry.byte_size)
            .filter(|end| *end <= self.storage.byte_size)
            .ok_or(TaggedLayoutError::OutOfBounds)?;
        if end != field.offset {
            if live
                .iter()
                .any(|&(start, stop)| start < end && field.offset < stop)
            {
                return Err(TaggedLayoutError::OverlappingFields);
            }
            live.push((field.offset, end));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn byte(offset: u64) -> FieldRegion {
        FieldRegion {
            offset,
            geometry: StorageGeometry {
                byte_size: 1,
                byte_alignment: 1,
            },
        }
    }

    fn reading() -> TaggedSumLayout {
        TaggedSumLayout {
            storage: StorageGeometry {
                byte_size: 2,
                byte_alignment: 1,
            },
            tag: byte(0),
            common: vec![],
            cases: vec![
                CaseLayout {
                    tag: 7,
                    payload: vec![byte(1)],
                },
                CaseLayout {
                    tag: 42,
                    payload: vec![byte(1)],
                },
            ],
        }
    }

    #[test]
    fn payloads_share_bytes_only_across_exclusive_cases() {
        let mut layout = reading();
        assert_eq!(layout.validate(), Ok(()));
        layout.cases[1].payload.push(byte(1));
        assert_eq!(layout.validate(), Err(TaggedLayoutError::OverlappingFields));
        layout.cases[1].payload.pop();
        layout.common.push(byte(1));
        assert_eq!(layout.validate(), Err(TaggedLayoutError::OverlappingFields));
        layout.common.clear();
        layout.cases[1].payload[0] = byte(0);
        assert_eq!(layout.validate(), Err(TaggedLayoutError::OverlappingFields));
    }

    #[test]
    fn reading_and_writing_tags_preserves_the_shared_payload_byte() {
        use crate::{ByteOrder, TagImageError};
        let geometry = reading().sum_geometry();
        let mut image = [0, 255];
        for (ordinal, expected) in [(0, [7, 255]), (1, [42, 255])] {
            geometry
                .write_tag(&mut image, ByteOrder::LittleEndian, ordinal)
                .unwrap();
            assert_eq!(image, expected);
            assert_eq!(
                geometry.read_tag(&image, ByteOrder::LittleEndian),
                Ok(ordinal)
            );
        }
        assert_eq!(
            geometry.read_tag(&[1, 255], ByteOrder::LittleEndian),
            Err(TagImageError::UnknownCase)
        );
        let mut moved = reading();
        moved.storage.byte_size = 4;
        moved.tag.offset = 2;
        moved.tag.geometry.byte_size = 2;
        moved.cases[0].tag = 0x0123;
        moved.validate().unwrap();
        let geometry = moved.sum_geometry();
        for (order, expected) in [
            (ByteOrder::LittleEndian, [0x23, 0x01]),
            (ByteOrder::BigEndian, [0x01, 0x23]),
        ] {
            let mut image = [17, 255, 0, 0];
            geometry.write_tag(&mut image, order, 0).unwrap();
            assert_eq!(image, [17, 255, expected[0], expected[1]]);
            assert_eq!(geometry.read_tag(&image, order), Ok(0));
            assert_eq!(
                geometry.read_tag(&image[..3], order),
                Err(TagImageError::InvalidPlacement)
            );
        }
    }

    #[test]
    fn case_values_fit_the_shared_tag_and_are_distinct() {
        let mut layout = reading();
        let geometry = layout.sum_geometry();
        assert_eq!(geometry.tag_for_case(0), Some(7));
        assert_eq!(geometry.tag_for_case(1), Some(42));
        assert_eq!(geometry.case_for_tag(42), Some(1));
        assert_eq!(geometry.case_for_tag(1), None);
        layout.cases[1].tag = 7;
        assert_eq!(layout.validate(), Err(TaggedLayoutError::DuplicateTag));
        layout.cases[1].tag = 256;
        assert_eq!(
            layout.validate(),
            Err(TaggedLayoutError::UnrepresentableTag)
        );
        layout.cases[1].tag = 255;
        assert_eq!(layout.validate(), Ok(()));
        layout.cases[1].payload[0] = byte(u64::MAX);
        assert_eq!(layout.validate(), Err(TaggedLayoutError::OutOfBounds));
    }

    #[test]
    fn large_tagged_sum_validates_ascending_and_unsorted_tags() {
        let mut layout = TaggedSumLayout {
            storage: StorageGeometry {
                byte_size: 2,
                byte_alignment: 1,
            },
            tag: byte(0),
            common: vec![],
            cases: (0u64..24)
                .map(|tag| CaseLayout {
                    tag: tag * 3,
                    payload: vec![byte(1)],
                })
                .collect(),
        };
        assert_eq!(layout.validate(), Ok(()));

        layout.cases.reverse();
        assert_eq!(layout.validate(), Ok(()));

        layout.cases[20].tag = layout.cases[3].tag;
        assert_eq!(layout.validate(), Err(TaggedLayoutError::DuplicateTag));
    }
}
