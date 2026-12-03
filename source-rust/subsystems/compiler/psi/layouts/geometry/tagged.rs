//! Resolve the simultaneously live byte ranges of an authored sum.
//! Cases arrive in semantic declaration order. Their wire tags need not follow it.
use crate::StorageGeometry;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlacedField {
    pub offset: u64,
    pub geometry: StorageGeometry,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlacedCase {
    pub tag: u64,
    pub payload: Vec<PlacedField>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaggedSumPlacement {
    pub storage: StorageGeometry,
    pub tag: PlacedField,
    pub common: Vec<PlacedField>,
    pub cases: Vec<PlacedCase>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlacementError {
    MissingCases,
    InvalidExtent,
    InvalidAlignment,
    OutOfBounds,
    OverlappingFields,
    InvalidTagWidth,
    UnrepresentableTag,
    DuplicateTag,
}

impl PlacementError {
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

impl TaggedSumPlacement {
    /// The tag and common fields are live in every case; other fields are
    /// compared only within the case that owns them.
    pub fn validate(&self) -> Result<(), PlacementError> {
        if self.cases.is_empty() {
            return Err(PlacementError::MissingCases);
        }
        if !self.storage.byte_alignment.is_power_of_two()
            || !self
                .storage
                .byte_size
                .is_multiple_of(self.storage.byte_alignment)
        {
            return Err(PlacementError::InvalidExtent);
        }
        let tag_bytes = self.tag.geometry.byte_size;
        if !(1..=8).contains(&tag_bytes) {
            return Err(PlacementError::InvalidTagWidth);
        }
        let mut shared = Vec::with_capacity(self.common.len() + 1);
        for field in std::iter::once(&self.tag).chain(&self.common) {
            self.place(*field, &mut shared)?;
        }
        let mut tags = std::collections::BTreeSet::new();
        let shared_count = shared.len();
        for case in &self.cases {
            if tag_bytes < 8 && case.tag >= 1 << (8 * tag_bytes) {
                return Err(PlacementError::UnrepresentableTag);
            }
            if !tags.insert(case.tag) {
                return Err(PlacementError::DuplicateTag);
            }
            shared.truncate(shared_count);
            for field in &case.payload {
                self.place(*field, &mut shared)?;
            }
        }
        Ok(())
    }

    fn place(&self, field: PlacedField, live: &mut Vec<(u64, u64)>) -> Result<(), PlacementError> {
        let align = field.geometry.byte_alignment;
        if !align.is_power_of_two()
            || align > self.storage.byte_alignment
            || !field.offset.is_multiple_of(align)
        {
            return Err(PlacementError::InvalidAlignment);
        }
        let end = field
            .offset
            .checked_add(field.geometry.byte_size)
            .filter(|end| *end <= self.storage.byte_size)
            .ok_or(PlacementError::OutOfBounds)?;
        if end != field.offset {
            if live
                .iter()
                .any(|&(start, stop)| start < end && field.offset < stop)
            {
                return Err(PlacementError::OverlappingFields);
            }
            live.push((field.offset, end));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn byte(offset: u64) -> PlacedField {
        PlacedField {
            offset,
            geometry: StorageGeometry {
                byte_size: 1,
                byte_alignment: 1,
            },
        }
    }

    fn reading() -> TaggedSumPlacement {
        TaggedSumPlacement {
            storage: StorageGeometry {
                byte_size: 2,
                byte_alignment: 1,
            },
            tag: byte(0),
            common: vec![],
            cases: vec![
                PlacedCase {
                    tag: 7,
                    payload: vec![byte(1)],
                },
                PlacedCase {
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
        assert_eq!(layout.validate(), Err(PlacementError::OverlappingFields));
        layout.cases[1].payload.pop();
        layout.common.push(byte(1));
        assert_eq!(layout.validate(), Err(PlacementError::OverlappingFields));
        layout.common.clear();
        layout.cases[1].payload[0] = byte(0);
        assert_eq!(layout.validate(), Err(PlacementError::OverlappingFields));
    }

    #[test]
    fn case_values_fit_the_shared_tag_and_are_distinct() {
        let mut layout = reading();
        layout.cases[1].tag = 7;
        assert_eq!(layout.validate(), Err(PlacementError::DuplicateTag));
        layout.cases[1].tag = 256;
        assert_eq!(layout.validate(), Err(PlacementError::UnrepresentableTag));
        layout.cases[1].tag = 255;
        assert_eq!(layout.validate(), Ok(()));
        layout.cases[1].payload[0] = byte(u64::MAX);
        assert_eq!(layout.validate(), Err(PlacementError::OutOfBounds));
    }
}
