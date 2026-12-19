// Source-authored record geometry and bit-fragment transfer recipes, including
// big-endian physical byte decomposition and source-bit tiling validation.

use crate::ScalarType;
use arena::{Arena, HandleSpan};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct AuthoredBitFragment {
    pub container_byte_offset: u64, // Byte offset of the transfer container within the enclosing record.
    pub container_width_bits: u64, // Non-zero multiple of 8; big-endian reversal reflects bytes within this width.
    pub destination_lsb: u64,      // Bit offset inside the logical transfer container.
    pub source_lsb: u64,           // Bit offset inside the declared scalar value.
    pub width: u64,                // Non-zero bit count transferred by this fragment.
}

impl AuthoredBitFragment {
    fn destination_bytes(&self) -> Option<(u64, u64)> {
        let end = self.destination_lsb.checked_add(self.width)?;
        (self.width != 0
            && self.container_width_bits.is_multiple_of(8)
            && end <= self.container_width_bits)
            .then(|| (self.destination_lsb / 8, (end - 1) / 8))
    }

    fn physical_byte(&self, logical: u64, little_endian: bool) -> Option<u64> {
        let index = if little_endian {
            logical
        } else {
            (self.container_width_bits / 8).checked_sub(logical.checked_add(1)?)?
        };
        self.container_byte_offset.checked_add(index)
    }

    /// Big-endian containers reverse byte order while retaining bit order within
    /// each byte. Two partial end bytes and their interior cover any fragment.
    pub fn destination_intervals(
        &self,
        little_endian: bool,
    ) -> Option<impl Iterator<Item = (u128, u128)>> {
        let (first, last) = self.destination_bytes()?;
        let first_byte = u128::from(self.physical_byte(first, little_endian)?) * 8;
        let last_byte = u128::from(self.physical_byte(last, little_endian)?) * 8;
        let start = first_byte + u128::from(self.destination_lsb % 8);
        let ranges = if little_endian || first == last {
            [Some((start, start + u128::from(self.width))), None, None]
        } else {
            // In big-endian layout `last_byte` sits at a lower physical address
            // than `first_byte`, so we emit intervals in ascending physical bit
            // order: the partial high byte, any full interior bytes, then the
            // partial low byte.
            let last_width = (self.destination_lsb + self.width - 1) % 8 + 1;
            [
                Some((last_byte, last_byte + u128::from(last_width))),
                (last_byte + 8 < first_byte).then_some((last_byte + 8, first_byte)),
                Some((start, first_byte + 8)),
            ]
        };
        Some(ranges.into_iter().flatten())
    }

    /// Installation gives physical consumers one-byte containers for a
    /// big-endian transfer, retaining each corresponding logical source bit.
    pub fn physical_byte_fragments(&self) -> Option<impl Iterator<Item = Self>> {
        let (first, last) = self.destination_bytes()?;
        // A fragment of a Psi scalar cannot exceed its largest declared width.
        u16::try_from(self.width).ok()?;
        self.physical_byte(first, false)?;
        let end = self.destination_lsb.checked_add(self.width)?;
        self.source_lsb.checked_add(self.width)?;
        let fragment = *self;
        Some((first..=last).map(move |byte| {
            let start = fragment.destination_lsb.max(byte * 8);
            let width = end.min(byte.saturating_mul(8).saturating_add(8)) - start;
            Self {
                container_byte_offset: fragment.container_byte_offset
                    + (fragment.container_width_bits / 8 - 1 - byte),
                container_width_bits: 8,
                destination_lsb: start % 8,
                source_lsb: fragment.source_lsb + (start - fragment.destination_lsb),
                width,
            }
        }))
    }
}

#[derive(Debug, Clone, record_storage::Record)]
pub struct AuthoredBitFragments {
    storage: Arena<AuthoredBitFragment>,
    fragments: HandleSpan<AuthoredBitFragment>, // Kept sorted by `AuthoredBitFragment`'s `Ord` for canonical equality/hashing.
}

impl AuthoredBitFragments {
    pub fn new(fragments: impl IntoIterator<Item = AuthoredBitFragment>) -> Self {
        let mut rows: Vec<_> = fragments.into_iter().collect();
        rows.sort_unstable();
        let mut storage = Arena::new();
        let fragments = storage.insert_many(rows);
        Self { storage, fragments }
    }

    pub fn fragments(&self) -> &[AuthoredBitFragment] {
        self.storage.span_or_empty(self.fragments)
    }

    /// Each bit of the declared scalar is supplied once. Neighbors may share a container.
    pub fn validate(&self, source_width: u64, record_size: u64) -> Result<(), &'static str> {
        let fragments = self.fragments();
        if fragments.is_empty() {
            return Err("fragmented field requires a complete recipe");
        }
        let mut ordered_cursor = 0u64;
        let mut already_tiled_in_order = true;
        for fragment in fragments {
            if fragment.container_width_bits == 0
                || !fragment.container_width_bits.is_multiple_of(8)
                || fragment.width == 0
                || fragment
                    .container_byte_offset
                    .checked_add(fragment.container_width_bits / 8)
                    .is_none_or(|end| end > record_size)
                || fragment
                    .destination_lsb
                    .checked_add(fragment.width)
                    .is_none_or(|end| end > fragment.container_width_bits)
            {
                return Err("fragmented field has an invalid transfer container or destination");
            }
            let end = fragment
                .source_lsb
                .checked_add(fragment.width)
                .ok_or("fragment source range overflows")?;
            if end > source_width {
                return Err("fragment source range exceeds its declaration representation");
            }
            if already_tiled_in_order && fragment.source_lsb == ordered_cursor {
                ordered_cursor = end;
            } else {
                already_tiled_in_order = false;
            }
        }
        if already_tiled_in_order {
            if ordered_cursor != source_width {
                return Err("fragment source ranges do not tile the declaration representation");
            }
            return Ok(());
        }
        // Fragments are stored sorted by destination container order, so
        // non-monotonic source ranges fall back to sorting `(source_lsb, end)`
        // intervals to check for gaps or overlaps.
        let mut source_intervals = Vec::with_capacity(fragments.len());
        for fragment in fragments {
            source_intervals.push((fragment.source_lsb, fragment.source_lsb + fragment.width));
        }
        source_intervals.sort_unstable();
        let mut cursor = 0;
        for (start, end) in source_intervals {
            if start != cursor {
                return Err("fragment source ranges have a gap or overlap");
            }
            cursor = end;
        }
        if cursor != source_width {
            return Err("fragment source ranges do not tile the declaration representation");
        }
        Ok(())
    }

    pub fn byte_envelope(&self) -> Option<(u64, u64)> {
        let mut start = u64::MAX;
        let mut end = 0;
        for fragment in self.fragments() {
            if fragment.container_width_bits == 0
                || !fragment.container_width_bits.is_multiple_of(8)
            {
                return None;
            }
            start = start.min(fragment.container_byte_offset);
            end = end.max(
                fragment
                    .container_byte_offset
                    .checked_add(fragment.container_width_bits / 8)?,
            );
        }
        Some((start, end.checked_sub(start)?))
    }
}

// Structural equality, ordering, and hashing compare the canonical fragment
// slice directly so arena allocation details never leak into record identity.
impl PartialEq for AuthoredBitFragments {
    fn eq(&self, other: &Self) -> bool {
        self.fragments() == other.fragments()
    }
}
impl Eq for AuthoredBitFragments {}
impl PartialOrd for AuthoredBitFragments {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for AuthoredBitFragments {
    fn cmp(&self, other: &Self) -> Ordering {
        self.fragments().cmp(other.fragments())
    }
}
impl Hash for AuthoredBitFragments {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.fragments().hash(state);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct AuthoredRecordStorage {
    pub byte_size: u64,
    pub byte_alignment: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AuthoredFieldStorage {
    Scalar {
        byte_offset: u64,
        stored_scalar: Option<ScalarType>,
    },
    Repeated {
        byte_offset: u64,
        element_stride: u64,
    },
    Direct {
        byte_offset: u64,
    },
    Fragmented(AuthoredBitFragments),
}

impl AuthoredFieldStorage {
    /// Public fields and private slots may occupy disjoint bits of the same byte.
    pub fn occupied_bits(
        &self,
        byte_size: u64,
        little_endian: bool,
    ) -> Result<Vec<(u128, u128)>, &'static str> {
        if let AuthoredFieldStorage::Fragmented(recipe) = self {
            let mut occupied = Vec::with_capacity(recipe.fragments().len());
            for fragment in recipe.fragments() {
                occupied.extend(
                    fragment
                        .destination_intervals(little_endian)
                        .ok_or("fragment extends past its transfer container")?,
                );
            }
            return Ok(occupied);
        }
        let start = u128::from(
            self.byte_offset()
                .ok_or("contiguous field has no byte offset")?,
        ) * 8;
        Ok((byte_size != 0)
            .then_some((start, start + u128::from(byte_size) * 8))
            .into_iter()
            .collect())
    }

    pub fn for_target_byte_order(&self, little_endian: bool) -> Option<Self> {
        if let Self::Fragmented(recipe) = self
            && !little_endian
        {
            let mut physical = Vec::with_capacity(recipe.fragments().len());
            for fragment in recipe.fragments() {
                physical.extend(fragment.physical_byte_fragments()?);
            }
            return Some(Self::Fragmented(AuthoredBitFragments::new(physical)));
        }
        Some(self.clone())
    }

    pub const fn byte_offset(&self) -> Option<u64> {
        match self {
            Self::Scalar { byte_offset, .. }
            | Self::Repeated { byte_offset, .. }
            | Self::Direct { byte_offset } => Some(*byte_offset),
            Self::Fragmented(_) => None,
        }
    }

    pub const fn stored_scalar(&self) -> Option<ScalarType> {
        match self {
            Self::Scalar { stored_scalar, .. } => *stored_scalar,
            Self::Repeated { .. } | Self::Direct { .. } | Self::Fragmented(_) => None,
        }
    }

    pub const fn element_stride(&self) -> Option<u64> {
        match self {
            Self::Repeated { element_stride, .. } => Some(*element_stride),
            Self::Scalar { .. } | Self::Direct { .. } | Self::Fragmented(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{AuthoredBitFragment, AuthoredBitFragments, AuthoredFieldStorage};

    #[test]
    fn a_fragment_occupies_the_physical_bytes_of_its_transfer_container() {
        let low = AuthoredBitFragment {
            container_byte_offset: 10,
            container_width_bits: 16,
            destination_lsb: 0,
            source_lsb: 0,
            width: 8,
        };
        assert_eq!(
            low.destination_intervals(true).unwrap().collect::<Vec<_>>(),
            [(80, 88)]
        );
        assert_eq!(
            low.destination_intervals(false)
                .unwrap()
                .collect::<Vec<_>>(),
            [(88, 96)]
        );

        let split = AuthoredBitFragment {
            container_width_bits: 32,
            destination_lsb: 4,
            width: 17,
            ..low
        };
        assert_eq!(
            split
                .destination_intervals(false)
                .unwrap()
                .collect::<Vec<_>>(),
            [(88, 93), (96, 104), (108, 112)]
        );
        let source = AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new([split]));
        let AuthoredFieldStorage::Fragmented(installed) =
            source.for_target_byte_order(false).unwrap()
        else {
            unreachable!()
        };
        assert_eq!(
            installed
                .fragments()
                .iter()
                .map(|part| (
                    part.container_byte_offset,
                    part.destination_lsb,
                    part.source_lsb,
                    part.width
                ))
                .collect::<Vec<_>>(),
            [(11, 0, 12, 5), (12, 0, 4, 8), (13, 4, 0, 4)]
        );
        assert_eq!(source.for_target_byte_order(true), Some(source.clone()));
    }
}
