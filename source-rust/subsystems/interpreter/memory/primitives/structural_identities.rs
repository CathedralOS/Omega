// Allocates unique per-instance opaque structural identities while skipping statically reserved and host-supplied IDs, and mints global exposure namespaces.

use std::sync::atomic::Ordering;
use terminal_psi::StructuralPlaceDeclaration;

use super::sorted_id_tables::SortedIdSet;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;

const INLINE_RESERVED_WORDS: usize = 8;
const INLINE_RESERVED_LIMIT: u64 = (INLINE_RESERVED_WORDS as u64) * 64;

pub(crate) struct ReservedStructuralIdentities {
    low_reserved: [u64; INLINE_RESERVED_WORDS],
    high_reserved: SortedIdSet<u64>,
}

impl ReservedStructuralIdentities {
    pub(crate) fn from_places<'a>(
        structural_places: impl IntoIterator<Item = &'a StructuralPlaceDeclaration>,
    ) -> Self {
        let mut low_reserved = [0u64; INLINE_RESERVED_WORDS];
        let mut high_values = Vec::new();
        for place in structural_places {
            let identity = place.id.get();
            if identity < INLINE_RESERVED_LIMIT {
                let word_index = (identity >> 6) as usize;
                low_reserved[word_index] |= 1u64 << (identity & 63);
            } else {
                high_values.push(identity);
            }
        }
        let high_reserved = if high_values.is_empty() {
            SortedIdSet::new()
        } else {
            high_values.into_iter().collect()
        };
        Self {
            low_reserved,
            high_reserved,
        }
    }
}

pub(crate) struct LocalStructuralIdentities {
    low_reserved: [u64; INLINE_RESERVED_WORDS], // Inline bitset for static place IDs and host identities in `0..512`.
    high_reserved: SortedIdSet<u64>,            // Overflow reserved identities `>= 512`.
    next: Option<u64>, // Next candidate ID; becomes `None` after `u64::MAX` is allocated.
    pub(crate) exposure_namespace: Option<u64>, // Unique per-instance namespace for exposed storage addresses.
}

impl LocalStructuralIdentities {
    pub(crate) fn from_reserved(
        reserved: &ReservedStructuralIdentities,
        supplied_identities: impl IntoIterator<Item = u64>,
    ) -> Self {
        let mut low_reserved = reserved.low_reserved;
        let mut high_reserved = reserved.high_reserved.clone();
        for identity in supplied_identities {
            if identity < INLINE_RESERVED_LIMIT {
                let word_index = (identity >> 6) as usize;
                low_reserved[word_index] |= 1u64 << (identity & 63);
            } else {
                high_reserved.insert(identity);
            }
        }
        Self {
            low_reserved,
            high_reserved,
            next: Some(0),
            exposure_namespace: new_exposure_namespace(),
        }
    }

    pub(crate) fn new<'a>(
        structural_places: impl IntoIterator<Item = &'a StructuralPlaceDeclaration>,
        supplied_identities: impl IntoIterator<Item = u64>,
    ) -> Self {
        let mut low_reserved = [0u64; INLINE_RESERVED_WORDS];
        let mut high_values = Vec::new();
        for identity in structural_places
            .into_iter()
            .map(|place| place.id.get())
            .chain(supplied_identities)
        {
            if identity < INLINE_RESERVED_LIMIT {
                let word_index = (identity >> 6) as usize;
                low_reserved[word_index] |= 1u64 << (identity & 63);
            } else {
                high_values.push(identity);
            }
        }
        let high_reserved = if high_values.is_empty() {
            SortedIdSet::new()
        } else {
            high_values.into_iter().collect()
        };
        Self {
            low_reserved,
            high_reserved,
            next: Some(0),
            exposure_namespace: new_exposure_namespace(),
        }
    }

    #[inline]
    fn is_reserved(&self, identity: u64) -> bool {
        if identity < INLINE_RESERVED_LIMIT {
            let word_index = (identity >> 6) as usize;
            (self.low_reserved[word_index] & (1u64 << (identity & 63))) != 0
        } else {
            self.high_reserved.contains(&identity)
        }
    }

    #[inline]
    fn insert_reserved(&mut self, identity: u64) -> bool {
        if identity < INLINE_RESERVED_LIMIT {
            let word_index = (identity >> 6) as usize;
            let bit = 1u64 << (identity & 63);
            let was_unset = (self.low_reserved[word_index] & bit) == 0;
            self.low_reserved[word_index] |= bit;
            was_unset
        } else {
            self.high_reserved.insert(identity)
        }
    }

    /// Projected issuer tokens enter before any guest storage allocation.
    /// The existing set already contains every static and supplied root.
    pub(crate) fn reserve_projected_host_at_entry(
        &mut self,
        value: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        if self.next != Some(0) {
            return Err(malformed());
        }
        if !self.insert_reserved(value.opaque_identity) {
            return Err(TerminalInterpretError::StructuralArgumentAliasing(
                value.opaque_identity,
            ));
        }
        Ok(())
    }

    pub(crate) fn allocate(&mut self) -> Result<u64, TerminalInterpretError> {
        let mut cursor = self.next;
        let result = self.allocate_staged(&mut cursor);
        self.next = cursor;
        result
    }

    pub(crate) fn owns_allocated(&self, identity: u64) -> bool {
        !self.next.is_some_and(|next| identity >= next) && !self.is_reserved(identity)
    }

    #[inline(always)]
    pub(crate) fn cursor(&self) -> Option<u64> {
        self.next
    }

    pub(crate) fn allocate_staged(
        &self,
        cursor: &mut Option<u64>,
    ) -> Result<u64, TerminalInterpretError> {
        loop {
            let identity = cursor.ok_or(TerminalInterpretError::StructuralIdentityExhausted)?;
            if identity < INLINE_RESERVED_LIMIT {
                let word_index = (identity >> 6) as usize;
                let bit_offset = (identity & 63) as u32;
                let available = (!self.low_reserved[word_index]) >> bit_offset;
                if available != 0 {
                    let allocated = identity + u64::from(available.trailing_zeros());
                    *cursor = allocated.checked_add(1);
                    return Ok(allocated);
                }
                *cursor = Some(((word_index as u64) + 1) << 6);
                continue;
            }
            *cursor = identity.checked_add(1);
            if !self.high_reserved.contains(&identity) {
                return Ok(identity);
            }
        }
    }

    pub(crate) fn commit_cursor(&mut self, cursor: Option<u64>) {
        self.next = cursor;
    }

    pub(crate) fn reserve_host_at_cursor(
        &mut self,
        value: &TerminalStructuralValue,
        cursor: Option<u64>,
    ) -> Result<(), TerminalInterpretError> {
        if match (self.next, cursor) {
            (Some(current), Some(staged)) => staged < current,
            (None, Some(_)) => true,
            _ => false,
        } {
            return Err(malformed());
        }
        let identity = value.opaque_identity;
        if !cursor.is_some_and(|next| identity >= next) && !self.is_reserved(identity) {
            return Err(TerminalInterpretError::StructuralArgumentAliasing(identity));
        }
        self.insert_reserved(identity);
        Ok(())
    }
}

pub(crate) fn new_exposure_namespace() -> Option<u64> {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
        next.checked_add(1)
    })
    .ok()
}

#[test]
fn entry_identities_reserve_places_arguments_and_referents() {
    use semantic_vocabulary::{PlaceId, StructuralPlaceKind};

    let places = [StructuralPlaceDeclaration {
        id: PlaceId::new(3).unwrap(),
        kind: StructuralPlaceKind::Parameter { position: 0 },
    }];
    let arguments = [5, 0];
    let referents = [1, 5, 3];
    let mut identities =
        LocalStructuralIdentities::new(&places, arguments.into_iter().chain(referents));
    assert_eq!(identities.allocate(), Ok(2));
    assert_eq!(identities.allocate(), Ok(4));
    assert_eq!(identities.allocate(), Ok(6));
    for reserved in [0, 1, 3, 5] {
        assert!(!identities.owns_allocated(reserved));
    }
    assert!(identities.owns_allocated(2));

    let mut empty = LocalStructuralIdentities::new([], []);
    assert_eq!(empty.allocate(), Ok(0));
}
