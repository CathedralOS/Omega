use crate::ScalarType;
use arena::{Arena, HandleSpan};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct AuthoredBitFragment {
    pub container_byte_offset: u64,
    pub container_width_bits: u64,
    pub destination_lsb: u64,
    pub source_lsb: u64,
    pub width: u64,
}

impl AuthoredBitFragment {
    pub fn destination_interval(&self) -> (u128, u128) {
        let start = u128::from(self.container_byte_offset) * 8 + u128::from(self.destination_lsb);
        (start, start + u128::from(self.width))
    }
}

#[derive(Debug, Clone, record_storage::Record)]
pub struct AuthoredBitFragments {
    storage: Arena<AuthoredBitFragment>,
    fragments: HandleSpan<AuthoredBitFragment>,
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
        if self.fragments().is_empty() {
            return Err("fragmented field requires a complete recipe");
        }
        let mut source_intervals = Vec::with_capacity(self.fragments().len());
        for fragment in self.fragments() {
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
            source_intervals.push((fragment.source_lsb, end));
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
            _ => None,
        }
    }

    pub const fn element_stride(&self) -> Option<u64> {
        match self {
            Self::Repeated { element_stride, .. } => Some(*element_stride),
            _ => None,
        }
    }
}
