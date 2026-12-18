// Core storage geometry types (`StorageGeometry`, `ConventionalSumGeometry`) and endian-aware tag image read/write helpers.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct StorageGeometry {
    pub byte_size: u64,
    pub byte_alignment: u64, // Must be nonzero; power-of-two when validated by packing/layout checks.
}

/// How a conventional sum encodes its active case discriminant in storage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SumDiscriminantEncoding {
    /// Separate integer tag field stored at `tag_byte_offset` with geometry `tag`.
    Tagged,
    /// Two-case compact encoding: payload-free case 0 is encoded as all-zero bytes
    /// of case 1's single nonzero integer payload stored at offset 0.
    ZeroSentinel,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConventionalSumGeometry {
    pub tag_byte_offset: u64,
    pub tag: StorageGeometry,
    pub storage: StorageGeometry,
    pub common_field_offsets: Vec<u64>,
    pub payload_byte_offset: u64,
    pub case_field_offsets: Vec<Vec<u64>>,
    pub discriminant: SumDiscriminantEncoding,
    /// An authored tag for each semantic case in declaration order.
    /// Conventional tagged representations use the ordinal directly.
    pub case_tag_values: Option<Vec<u64>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AggregateGeometryError {
    EmptyCaseSet,
    ZeroAlignment,
    SizeOverflow,
}

impl ConventionalSumGeometry {
    pub fn tag_for_case(&self, ordinal: usize) -> Option<u64> {
        if self.discriminant != SumDiscriminantEncoding::Tagged
            || ordinal >= self.case_field_offsets.len()
        {
            return None;
        }
        match &self.case_tag_values {
            Some(tags) => tags.get(ordinal).copied(),
            None => u64::try_from(ordinal).ok(),
        }
    }

    pub fn case_for_tag(&self, value: u64) -> Option<usize> {
        if self.discriminant != SumDiscriminantEncoding::Tagged {
            return None;
        }
        match &self.case_tag_values {
            Some(tags) => tags.iter().position(|tag| *tag == value),
            None => usize::try_from(value)
                .ok()
                .filter(|ordinal| *ordinal < self.case_field_offsets.len()),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TagImageError {
    InvalidPlacement,
    UnknownCase,
}

impl ConventionalSumGeometry {
    fn tag_range(&self) -> Result<std::ops::Range<usize>, TagImageError> {
        let offset =
            usize::try_from(self.tag_byte_offset).map_err(|_| TagImageError::InvalidPlacement)?;
        let width =
            usize::try_from(self.tag.byte_size).map_err(|_| TagImageError::InvalidPlacement)?;
        if !(1..=8).contains(&width) {
            return Err(TagImageError::InvalidPlacement);
        }
        let end = offset
            .checked_add(width)
            .ok_or(TagImageError::InvalidPlacement)?;
        Ok(offset..end)
    }

    pub fn read_tag(&self, image: &[u8], order: crate::ByteOrder) -> Result<usize, TagImageError> {
        let bytes = image
            .get(self.tag_range()?)
            .ok_or(TagImageError::InvalidPlacement)?;
        let mut word = [0u8; 8];
        // Narrow tags (1..=8 bytes) are zero-extended into an 8-byte buffer:
        // low-indexed bytes for little-endian, high-indexed bytes for big-endian.
        let tag = match order {
            crate::ByteOrder::LittleEndian => {
                word[..bytes.len()].copy_from_slice(bytes);
                u64::from_le_bytes(word)
            }
            crate::ByteOrder::BigEndian => {
                word[8 - bytes.len()..].copy_from_slice(bytes);
                u64::from_be_bytes(word)
            }
        };
        self.case_for_tag(tag).ok_or(TagImageError::UnknownCase)
    }

    pub fn write_tag(
        &self,
        image: &mut [u8],
        order: crate::ByteOrder,
        ordinal: usize,
    ) -> Result<(), TagImageError> {
        let bytes = image
            .get_mut(self.tag_range()?)
            .ok_or(TagImageError::InvalidPlacement)?;
        let tag = self
            .tag_for_case(ordinal)
            .ok_or(TagImageError::UnknownCase)?;
        let width = bytes.len();
        if width < 8 && tag >= 1 << (8 * width) {
            return Err(TagImageError::InvalidPlacement);
        }
        match order {
            crate::ByteOrder::LittleEndian => bytes.copy_from_slice(&tag.to_le_bytes()[..width]),
            crate::ByteOrder::BigEndian => bytes.copy_from_slice(&tag.to_be_bytes()[8 - width..]),
        }
        Ok(())
    }
}
