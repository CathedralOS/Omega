// Allocates unique per-instance opaque structural identities while skipping statically reserved and host-supplied IDs, and mints global exposure namespaces.

use std::sync::atomic::Ordering;
use terminal_psi::StructuralPlaceDeclaration;

use super::sorted_id_tables::SortedIdSet;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;

pub(crate) struct LocalStructuralIdentities {
    reserved: SortedIdSet<u64>, // Static place IDs and host-supplied identities that `allocate` must skip.
    next: Option<u64>,          // Next candidate ID; becomes `None` after `u64::MAX` is allocated.
    pub(crate) exposure_namespace: Option<u64>, // Unique per-instance namespace for exposed storage addresses.
}

impl LocalStructuralIdentities {
    pub(crate) fn new<'a>(
        structural_places: impl IntoIterator<Item = &'a StructuralPlaceDeclaration>,
        supplied_identities: impl IntoIterator<Item = u64>,
    ) -> Self {
        Self {
            reserved: structural_places
                .into_iter()
                .map(|place| place.id.get())
                .chain(supplied_identities)
                .collect(),
            next: Some(0),
            exposure_namespace: new_exposure_namespace(),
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
        if !self.reserved.insert(value.opaque_identity) {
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
        self.next.is_none_or(|next| identity < next) && !self.reserved.contains(&identity)
    }

    pub(crate) fn cursor(&self) -> Option<u64> {
        self.next
    }

    pub(crate) fn allocate_staged(
        &self,
        cursor: &mut Option<u64>,
    ) -> Result<u64, TerminalInterpretError> {
        loop {
            let identity = cursor.ok_or(TerminalInterpretError::StructuralIdentityExhausted)?;
            *cursor = identity.checked_add(1);
            if !self.reserved.contains(&identity) {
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
        if cursor.is_none_or(|next| identity < next) && !self.reserved.contains(&identity) {
            return Err(TerminalInterpretError::StructuralArgumentAliasing(identity));
        }
        self.reserved.insert(identity);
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
