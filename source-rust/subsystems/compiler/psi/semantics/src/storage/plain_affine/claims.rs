// Tracks logical claim custody in lockstep with the plain_affine ownership
// walk to publish or verify claim transfers, completion receipts, and return bindings.

use super::Error;
use semantic_vocabulary::{
    BlockId, ClaimId, EdgeId, InvocationSite, OperationId, PlaceId, StructuralTypeId,
};
use std::sync::Arc;
use terminal_psi::TerminalAccessorKind as Kind;
use terminal_psi::{
    ClaimTransfer, CompletionReceipt, EntryClaim, MachineContract, Operation, OperationKind as Op,
    RecordFieldValue, StructuralAccess, StructuralArgument, StructuralPathSegment as Path,
    StructuralResultClaimBinding as Binding, StructuralTypeDeclaration,
    TerminalAffineCleanupAction, TerminalMachine, Terminator,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimLocation {
    pub identity: ClaimId,
    pub place: PlaceId,
    pub path: Vec<Path>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct LiveClaimSlot {
    place_slot: u32,
    claim_slot: u32,
}

// Slots come from the declared claim and place rosters, never from the largest
// supplied identity. Live `(place_slot, claim_slot)` pairs are kept in one flat
// sorted table so cloning a claim frontier copies a single contiguous buffer.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct ClaimsState {
    claim_ids: Arc<[ClaimId]>, // Sorted unique declared ClaimIds for this machine; defines dense claim slots.
    place_ids: Arc<[PlaceId]>, // Sorted unique declared PlaceIds for this machine; defines dense place slots.
    claims: Vec<Option<Arc<ClaimLocation>>>, // Indexed by claim slot; `Some` iff that claim is currently live in local storage.
    place_claims: Vec<LiveClaimSlot>, // Sorted `(place_slot, claim_slot)` pairs mirroring live entries in `claims`.
    /// Array fields vacated at a runtime index. Their claims retired with the
    /// take; the store that closes the vacancy re-issues them.
    windows: Vec<(PlaceId, Vec<Path>)>,
}

fn sort_dedup_if_needed<T: Ord>(items: &mut Vec<T>) {
    if items.len() > 1 && !items.windows(2).all(|pair| pair[0] < pair[1]) {
        items.sort_unstable();
        items.dedup();
    }
}

impl ClaimsState {
    fn new(machine: &TerminalMachine, mut claim_ids: Vec<ClaimId>) -> Result<Self, Error> {
        if claim_ids.is_empty() {
            return Ok(Self::default());
        }
        sort_dedup_if_needed(&mut claim_ids);
        let mut place_ids = machine
            .structural_places
            .iter()
            .map(|place| place.id)
            .collect::<Vec<_>>();
        if place_ids.len() > 1 && !place_ids.windows(2).all(|pair| pair[0] < pair[1]) {
            if !place_ids.is_sorted() {
                place_ids.sort_unstable();
            }
            if place_ids.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(Error::malformed("claim storage repeats a declared place"));
            }
        }
        if u32::try_from(claim_ids.len()).is_err() || u32::try_from(place_ids.len()).is_err() {
            return Err(Error::malformed("claim storage roster overflows"));
        }
        Ok(Self {
            claims: vec![None; claim_ids.len()],
            place_claims: Vec::new(),
            claim_ids: claim_ids.into(),
            place_ids: place_ids.into(),
            windows: Vec::new(),
        })
    }
    pub(super) fn live(&self) -> impl Iterator<Item = &ClaimLocation> {
        let slice = if self.place_claims.is_empty() {
            &[][..]
        } else {
            self.claims.as_slice()
        };
        slice.iter().filter_map(Option::as_deref)
    }
    #[inline]
    fn has_any(&self) -> bool {
        !self.place_claims.is_empty() || !self.windows.is_empty()
    }
    #[inline]
    fn find_place_slot(&self, place: PlaceId) -> Option<usize> {
        if let Ok(slot) = usize::try_from(place.get() - 1)
            && self.place_ids.get(slot) == Some(&place)
        {
            return Some(slot);
        }
        self.place_ids.binary_search(&place).ok()
    }
    #[inline]
    fn has_claims_at(&self, place: PlaceId) -> bool {
        if self.place_claims.is_empty() {
            return false;
        }
        self.find_place_slot(place)
            .is_some_and(|position| !self.place_claim_range(position).is_empty())
    }
    #[inline]
    fn has_place(&self, place: PlaceId) -> bool {
        if !self.place_claims.is_empty()
            && self
                .find_place_slot(place)
                .is_some_and(|position| !self.place_claim_range(position).is_empty())
        {
            return true;
        }
        !self.windows.is_empty() && self.windows.iter().any(|(window, _)| *window == place)
    }
    fn place_claim_range(&self, place_slot: usize) -> std::ops::Range<usize> {
        if self.place_claims.is_empty() {
            return 0..0;
        }
        let target_place = place_slot as u32;
        let len = self.place_claims.len();
        let start_index = if len <= 8 {
            let mut claim_index = 0;
            while claim_index < len && self.place_claims[claim_index].place_slot < target_place {
                claim_index += 1;
            }
            claim_index
        } else {
            self.place_claims
                .partition_point(|entry| entry.place_slot < target_place)
        };
        let mut end_index = start_index;
        while end_index < len && self.place_claims[end_index].place_slot == target_place {
            end_index += 1;
        }
        start_index..end_index
    }
    fn at_slot(&self, position: usize) -> impl Iterator<Item = &ClaimLocation> {
        let range = self.place_claim_range(position);
        self.place_claims[range].iter().map(|entry| {
            self.claims[entry.claim_slot as usize]
                .as_deref()
                .expect("place slots name live claims")
        })
    }
    fn at(&self, place: PlaceId) -> impl Iterator<Item = &ClaimLocation> {
        let range = if self.place_claims.is_empty() {
            0..0
        } else {
            self.find_place_slot(place)
                .map(|position| self.place_claim_range(position))
                .unwrap_or(0..0)
        };
        self.place_claims[range].iter().map(|entry| {
            self.claims[entry.claim_slot as usize]
                .as_deref()
                .expect("place slots name live claims")
        })
    }
    pub(super) fn meet(&self, other: &Self) -> Result<Self, Error> {
        if self != other {
            return Err(Error::unsupported(
                "arrivals disagree on their exact logical claim frontier",
            ));
        }
        Ok(self.clone())
    }
    /// The entry claim must still occupy the subject when its wrapper opens.
    pub(super) fn original_content_at(
        &self,
        machine: &TerminalMachine,
        subject: &StructuralArgument,
    ) -> bool {
        let Some(entry) =
            crate::exactly_one::exactly_one(machine.content_entry_claims.iter(), |entry| {
                entry.input.root == subject.place
            })
        else {
            return false;
        };
        entry.input.segments.is_empty()
            && crate::exactly_one::exactly_one(self.at(subject.place), |claim| {
                claim.path == subject.path
            })
            .is_some_and(|claim| claim.identity == entry.claim)
            && machine.entry_claims.iter().any(|binding| {
                binding.claim == entry.claim
                    && binding.input == subject.place
                    && binding.path == subject.path
            })
    }

    fn take_at_slot(
        &mut self,
        position: usize,
        selected: impl Fn(&ClaimLocation) -> bool,
    ) -> Vec<ClaimLocation> {
        let range = self.place_claim_range(position);
        if range.is_empty() {
            return Vec::new();
        }
        let mut moved = Vec::new();
        let mut write_index = range.start;
        for read_index in range.start..range.end {
            let entry = self.place_claims[read_index];
            let claim_slot = entry.claim_slot as usize;
            if selected(
                self.claims[claim_slot]
                    .as_deref()
                    .expect("place slots name live claims"),
            ) {
                let taken = self.claims[claim_slot]
                    .take()
                    .expect("selected claim is live");
                moved.push(Arc::try_unwrap(taken).unwrap_or_else(|shared| (*shared).clone()));
            } else {
                self.place_claims[write_index] = entry;
                write_index += 1;
            }
        }
        if write_index < range.end {
            self.place_claims.drain(write_index..range.end);
        }
        moved
    }

    fn take_at(
        &mut self,
        place: PlaceId,
        selected: impl Fn(&ClaimLocation) -> bool,
    ) -> Vec<ClaimLocation> {
        if self.place_claims.is_empty() {
            return Vec::new();
        }
        let Some(position) = self.find_place_slot(place) else {
            return Vec::new();
        };
        self.take_at_slot(position, selected)
    }
    fn take(&mut self, argument: &StructuralArgument) -> Result<Vec<ClaimLocation>, Error> {
        if argument.access != StructuralAccess::Owned
            || (self.place_claims.is_empty() && self.windows.is_empty())
        {
            return Ok(Vec::new());
        }
        let place_slot = self.find_place_slot(argument.place);
        let has_live_at_place =
            place_slot.is_some_and(|position| !self.place_claim_range(position).is_empty());
        if !has_live_at_place
            && !self
                .windows
                .iter()
                .any(|(window, _)| *window == argument.place)
        {
            return Ok(Vec::new());
        }
        if argument
            .path
            .iter()
            .any(|part| !matches!(part, Path::Field(_) | Path::Case(_) | Path::FixedIndex(_)))
        {
            return Err(Error::unsupported(
                "owned claim transport requires an exact inline path",
            ));
        }
        self.outside_windows(argument.place, &argument.path)?;
        let Some(position) = place_slot else {
            return Ok(Vec::new());
        };
        if self
            .at_slot(position)
            .any(|claim| argument.path.starts_with(&claim.path) && argument.path != claim.path)
        {
            return Err(Error::Violation {
                detail: "a projected move would split an intrinsic logical claim",
                site: None,
            });
        }
        let mut moved = self.take_at_slot(position, |claim| claim.path.starts_with(&argument.path));
        for claim in &mut moved {
            claim.path.drain(..argument.path.len());
        }
        Ok(moved)
    }
    pub(super) fn retire_assembly_disposed(&mut self, place: PlaceId) {
        let _ = self.take_at(place, |claim| claim.path.is_empty());
    }
    /// The vacancy's index is a runtime value, so no element of its array has
    /// a known claim until the same-index store closes it.
    fn outside_windows(&self, place: PlaceId, path: &[Path]) -> Result<(), Error> {
        if self.windows.iter().any(|(window, region)| {
            *window == place && (region.starts_with(path) || path.starts_with(region))
        }) {
            return Err(Error::unsupported(
                "an array with a runtime-indexed vacancy has no exact element claims until the same-index store refills it",
            ));
        }
        Ok(())
    }
    pub(super) fn require_empty_return(&self) -> Result<(), Error> {
        if !self.windows.is_empty() {
            return Err(Error::Violation {
                detail: "a normal return leaves a runtime-indexed vacancy open",
                site: None,
            });
        }
        if !self.place_claims.is_empty() {
            return Err(Error::Violation {
                detail: "a normal return leaves an untransferred logical claim",
                site: None,
            });
        }
        Ok(())
    }
    fn claim_slot(&self, identity: ClaimId) -> Result<usize, Error> {
        if let Ok(slot) = usize::try_from(identity.get() - 1)
            && self.claim_ids.get(slot) == Some(&identity)
        {
            return Ok(slot);
        }
        self.claim_ids
            .binary_search(&identity)
            .map_err(|_| Error::malformed("claim transport names an undeclared identity"))
    }

    pub(super) fn check_resident_claims(
        &self,
        installed: impl Iterator<Item = ClaimId>,
        words: &mut Box<[u64]>,
    ) -> Result<(), Error> {
        let mut installed = installed.peekable();
        if installed.peek().is_none() {
            return Ok(());
        }
        // Slots are dense even when published claim identities are sparse.
        let word_count = self.claim_ids.len().div_ceil(64);
        if words.len() == word_count {
            words.fill(0);
        } else {
            *words = vec![0; word_count].into_boxed_slice();
        }
        let mut local_overlap = false;
        for identity in installed {
            let slot = self.claim_slot(identity)?;
            let word = &mut words[slot / 64];
            let mask = 1u64 << (slot % 64);
            if *word & mask != 0 {
                return Err(Error::malformed(
                    "two resident fields hold the same logical claim",
                ));
            }
            *word |= mask;
            // Duplicate residents take precedence over a local overlap.
            local_overlap |= self.claims[slot].is_some();
        }
        if local_overlap {
            return Err(Error::malformed(
                "a logical claim is live in both resident and local storage",
            ));
        }
        Ok(())
    }

    fn put(&mut self, claim: ClaimLocation) -> Result<(), Error> {
        let slot = self.claim_slot(claim.identity)?;
        if self.claims[slot].is_some() {
            return Err(Error::malformed(
                "claim transport duplicates a live identity",
            ));
        }
        self.outside_windows(claim.place, &claim.path)?;
        let place = self
            .find_place_slot(claim.place)
            .ok_or_else(|| Error::malformed("claim transport names an undeclared place"))?;
        if self
            .at_slot(place)
            .any(|held| held.path.starts_with(&claim.path) || claim.path.starts_with(&held.path))
        {
            return Err(Error::malformed("claim transport overlaps an owned path"));
        }
        let entry = LiveClaimSlot {
            place_slot: place as u32,
            claim_slot: slot as u32,
        };
        if self.place_claims.last().is_some_and(|&last| last < entry) {
            self.place_claims.push(entry);
        } else {
            let insert_index = self
                .place_claims
                .binary_search(&entry)
                .expect_err("an absent claim has no live place slot");
            self.place_claims.insert(insert_index, entry);
        }
        self.claims[slot] = Some(Arc::new(claim));
        Ok(())
    }
    fn under(&self, place: PlaceId) -> Vec<Binding> {
        self.at(place)
            .map(|claim| Binding {
                claim: claim.identity,
                path: claim.path.clone(),
            })
            .collect()
    }
    /// Relocate all claims under `argument` directly into `destination` under
    /// `prefix` without cloning unrelated claims or running per-claim O(K^2)
    /// overlap checks and repeated `Vec::insert` shifts.
    fn relocate_from(
        &mut self,
        argument: &StructuralArgument,
        destination: PlaceId,
        prefix: &[Path],
    ) -> Result<(), Error> {
        if argument.access != StructuralAccess::Owned || !self.has_any() {
            return Ok(());
        }
        let src_slot = self.find_place_slot(argument.place);
        let src_range = src_slot
            .map(|slot| self.place_claim_range(slot))
            .unwrap_or(0..0);
        let has_window = !self.windows.is_empty()
            && self
                .windows
                .iter()
                .any(|(window, _)| *window == argument.place);
        if src_range.is_empty() && !has_window {
            return Ok(());
        }
        if argument
            .path
            .iter()
            .any(|part| !matches!(part, Path::Field(_) | Path::Case(_) | Path::FixedIndex(_)))
        {
            return Err(Error::unsupported(
                "owned claim transport requires an exact inline path",
            ));
        }
        self.outside_windows(argument.place, &argument.path)?;
        let Some(src_slot) = src_slot else {
            return Ok(());
        };
        if src_range.is_empty() {
            return Ok(());
        }
        if argument.place == destination {
            let mut moved =
                self.take_at_slot(src_slot, |claim| claim.path.starts_with(&argument.path));
            for claim in &mut moved {
                claim.path.drain(..argument.path.len());
            }
            for mut claim in moved {
                if !prefix.is_empty() {
                    let mut path = Vec::with_capacity(prefix.len() + claim.path.len());
                    path.extend_from_slice(prefix);
                    path.extend(claim.path);
                    claim.path = path;
                }
                claim.place = destination;
                self.put(claim)?;
            }
            return Ok(());
        }
        let dst_slot = self
            .find_place_slot(destination)
            .ok_or_else(|| Error::malformed("claim transport names an undeclared place"))?;
        // Validate split-claim violation before mutating state.
        if !argument.path.is_empty() {
            for entry in &self.place_claims[src_range.clone()] {
                let claim = self.claims[entry.claim_slot as usize]
                    .as_deref()
                    .expect("place slots name live claims");
                if argument.path.starts_with(&claim.path) && argument.path != claim.path {
                    return Err(Error::Violation {
                        detail: "a projected move would split an intrinsic logical claim",
                        site: None,
                    });
                }
            }
        }
        let dst_range = self.place_claim_range(dst_slot);
        let arg_path_len = argument.path.len();
        let whole_move = arg_path_len == 0;
        let prefix_may_overlap = !dst_range.is_empty()
            && self.place_claims[dst_range.clone()].iter().any(|entry| {
                let held = self.claims[entry.claim_slot as usize]
                    .as_deref()
                    .expect("place slots name live claims");
                held.path.starts_with(prefix) || prefix.starts_with(&held.path)
            });
        // Check destination windows and overlap before any mutation so errors fail closed.
        let mut any_moved = false;
        for entry in &self.place_claims[src_range.clone()] {
            let claim = self.claims[entry.claim_slot as usize]
                .as_deref()
                .expect("place slots name live claims");
            if !whole_move && !claim.path.starts_with(&argument.path) {
                continue;
            }
            any_moved = true;
            if !self.windows.is_empty() {
                if prefix_may_overlap || !prefix.is_empty() || arg_path_len > 0 {
                    let mut new_path =
                        Vec::with_capacity(prefix.len() + (claim.path.len() - arg_path_len));
                    new_path.extend_from_slice(prefix);
                    new_path.extend_from_slice(&claim.path[arg_path_len..]);
                    self.outside_windows(destination, &new_path)?;
                } else {
                    self.outside_windows(destination, &claim.path)?;
                }
            }
            if prefix_may_overlap {
                let suffix = &claim.path[arg_path_len..];
                for dst_entry in &self.place_claims[dst_range.clone()] {
                    let held = self.claims[dst_entry.claim_slot as usize]
                        .as_deref()
                        .expect("place slots name live claims");
                    // Compare (prefix + suffix) vs held.path without allocating.
                    let overlaps = if held.path.len() <= prefix.len() {
                        prefix.starts_with(&held.path)
                    } else if held.path.starts_with(prefix) {
                        let rest = &held.path[prefix.len()..];
                        rest.starts_with(suffix) || suffix.starts_with(rest)
                    } else {
                        false
                    };
                    if overlaps {
                        return Err(Error::malformed("claim transport overlaps an owned path"));
                    }
                }
            }
        }
        if !any_moved {
            return Ok(());
        }
        let dst_place_u32 = dst_slot as u32;
        for entry in &mut self.place_claims[src_range] {
            let claim_slot = entry.claim_slot as usize;
            let matches = {
                let claim = self.claims[claim_slot]
                    .as_deref()
                    .expect("place slots name live claims");
                whole_move || claim.path.starts_with(&argument.path)
            };
            if !matches {
                continue;
            }
            let claim_arc = self.claims[claim_slot]
                .as_mut()
                .expect("selected claim is live");
            let claim = Arc::make_mut(claim_arc);
            claim.place = destination;
            if arg_path_len > 0 {
                claim.path.drain(..arg_path_len);
            }
            if !prefix.is_empty() {
                let mut new_path = Vec::with_capacity(prefix.len() + claim.path.len());
                new_path.extend_from_slice(prefix);
                new_path.append(&mut claim.path);
                claim.path = new_path;
            }
            entry.place_slot = dst_place_u32;
        }
        if self.place_claims.len() > 1 && !self.place_claims.is_sorted() {
            self.place_claims.sort_unstable();
        }
        Ok(())
    }
    /// Collect every claim transferred by `call_arguments` in `ClaimId` order
    /// without cloning unrelated live claims in `self.claims`.
    fn take_call_transfers(
        &mut self,
        call_arguments: &[StructuralArgument],
    ) -> Result<Vec<ClaimTransfer>, Error> {
        // Validate that no two owned arguments cover the same live claim before mutating.
        let mut owned_count = 0usize;
        let mut has_dup_place = false;
        let mut touched_slots: Vec<usize> = Vec::new();
        if call_arguments.len() > 1 {
            for argument in call_arguments {
                if argument.access != StructuralAccess::Owned {
                    continue;
                }
                owned_count += 1;
                if let Some(slot) = self.find_place_slot(argument.place)
                    && !self.place_claim_range(slot).is_empty()
                {
                    if touched_slots.contains(&slot) {
                        has_dup_place = true;
                    } else {
                        touched_slots.push(slot);
                    }
                }
            }
        }
        if has_dup_place && owned_count > 1 {
            for &slot in &touched_slots {
                for entry in &self.place_claims[self.place_claim_range(slot)] {
                    let claim = self.claims[entry.claim_slot as usize]
                        .as_deref()
                        .expect("place slots name live claims");
                    let mut match_count = 0usize;
                    for argument in call_arguments {
                        if argument.access == StructuralAccess::Owned
                            && argument.place == claim.place
                            && claim.path.starts_with(&argument.path)
                        {
                            match_count += 1;
                            if match_count > 1 {
                                return Err(Error::malformed(
                                    "owned call arguments repeat a current claim",
                                ));
                            }
                        }
                    }
                }
            }
        }
        let mut transfers = Vec::new();
        for (ordinal, argument) in call_arguments.iter().enumerate() {
            if argument.access != StructuralAccess::Owned {
                continue;
            }
            for claim in self.take(argument)? {
                transfers.push(ClaimTransfer {
                    claim: claim.identity,
                    argument_index: u32::try_from(ordinal)
                        .map_err(|_| Error::malformed("claim argument ordinal overflows"))?,
                    path: claim.path,
                });
            }
        }
        if transfers.len() > 1 && !transfers.is_sorted_by_key(|row| row.claim) {
            transfers.sort_by_key(|row| row.claim);
        }
        Ok(transfers)
    }
}

#[derive(Clone, Debug)]
struct OperationClaims {
    operation: OperationId,
    bindings: Vec<Binding>,
}

#[derive(Clone, Debug)]
struct ReturnClaims {
    edge: EdgeId,
    bindings: Option<Vec<Binding>>,
}

const SITE_TABLE_INLINE_LIMIT: usize = 16;
const EMPTY_SITE_SLOT: u32 = u32::MAX;

fn encode_site_slot(row_position: usize) -> u32 {
    u32::try_from(row_position)
        .ok()
        .filter(|&slot| slot != EMPTY_SITE_SLOT)
        .expect("site table row index fits in u32 slot")
}

#[inline]
fn invocation_site_hash(site: InvocationSite) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(site)
}

/// Flat inline-16-to-open-addressed table keyed by `InvocationSite`.
#[derive(Clone, Debug)]
pub struct SiteTable<V> {
    rows: Vec<(InvocationSite, V)>,
    slots: Option<Box<[u32]>>,
}

impl<V> Default for SiteTable<V> {
    fn default() -> Self {
        Self {
            rows: Vec::new(),
            slots: None,
        }
    }
}

impl<V> SiteTable<V> {
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn find_row_position(&self, site: InvocationSite) -> Option<usize> {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (invocation_site_hash(site) as usize) & mask;
            loop {
                let slot_value = slots[slot_position];
                if slot_value == EMPTY_SITE_SLOT {
                    return None;
                }
                let row_position = slot_value as usize;
                if self.rows[row_position].0 == site {
                    return Some(row_position);
                }
                slot_position = (slot_position + 1) & mask;
            }
        } else {
            self.rows
                .iter()
                .position(|(candidate, _)| *candidate == site)
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SITE_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (row_position, (candidate, _)) in self.rows.iter().enumerate() {
            let mut slot_position = (invocation_site_hash(*candidate) as usize) & mask;
            while slots[slot_position] != EMPTY_SITE_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = encode_site_slot(row_position);
        }
        self.slots = Some(slots);
    }

    fn index_new_row(&mut self, row_position: usize) {
        if let Some(slots) = &mut self.slots {
            if self.rows.len() * 2 >= slots.len() {
                let next_slot_count = slots.len() * 2;
                self.rebuild_slots(next_slot_count);
                return;
            }
            let mask = slots.len() - 1;
            let mut slot_position =
                (invocation_site_hash(self.rows[row_position].0) as usize) & mask;
            while slots[slot_position] != EMPTY_SITE_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = encode_site_slot(row_position);
        } else if self.rows.len() > SITE_TABLE_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
    }

    pub fn get(&self, site: InvocationSite) -> Option<&V> {
        let row_position = self.find_row_position(site)?;
        Some(&self.rows[row_position].1)
    }

    pub fn insert(&mut self, site: InvocationSite, value: V) {
        if let Some(row_position) = self.find_row_position(site) {
            self.rows[row_position].1 = value;
            return;
        }
        let row_position = self.rows.len();
        self.rows.push((site, value));
        self.index_new_row(row_position);
    }
}

/// Flat inline-16-to-open-addressed set keyed by `InvocationSite`.
#[derive(Clone, Debug, Default)]
struct SiteSet {
    rows: Vec<InvocationSite>,
    slots: Option<Box<[u32]>>,
}

impl SiteSet {
    fn contains(&self, site: InvocationSite) -> bool {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (invocation_site_hash(site) as usize) & mask;
            while slots[slot_position] != EMPTY_SITE_SLOT {
                let row_position = slots[slot_position] as usize;
                if self.rows[row_position] == site {
                    return true;
                }
                slot_position = (slot_position + 1) & mask;
            }
            false
        } else {
            self.rows.contains(&site)
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SITE_SLOT; slot_count].into_boxed_slice();
        let mask = slot_count - 1;
        for (row_position, candidate) in self.rows.iter().enumerate() {
            let mut slot_position = (invocation_site_hash(*candidate) as usize) & mask;
            while slots[slot_position] != EMPTY_SITE_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = encode_site_slot(row_position);
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, site: InvocationSite) {
        if self.contains(site) {
            return;
        }
        let row_position = self.rows.len();
        self.rows.push(site);
        if let Some(slots) = &mut self.slots {
            if self.rows.len() * 2 >= slots.len() {
                let next_slot_count = slots.len() * 2;
                self.rebuild_slots(next_slot_count);
                return;
            }
            let mask = slots.len() - 1;
            let mut slot_position = (invocation_site_hash(site) as usize) & mask;
            while slots[slot_position] != EMPTY_SITE_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = encode_site_slot(row_position);
        } else if self.rows.len() > SITE_TABLE_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct ClaimsPlan {
    pub entry_claims: Vec<EntryClaim>,
    pub block_entry_claims: Vec<EntryClaim>,
    operation_results: Vec<OperationClaims>,
    /// Invocation-site table: claim transfers emitted at each call site.
    pub call_transfers: SiteTable<Vec<ClaimTransfer>>,
    /// Invocation-site table: completion receipts emitted at each boundary call site.
    pub completion_receipts: SiteTable<Vec<CompletionReceipt>>,
    returned_claims: Vec<ReturnClaims>,
    loan_completions: Vec<terminal_psi::LoanCompletion>,
    /// Invocation-site table: the claim each activation release consumes.
    released_claims: SiteTable<ClaimId>,
    /// Invocation-site table: live claim frontier settled at each call site.
    frontiers: SiteTable<Vec<ClaimLocation>>,
    /// Invocation sites in unreachable blocks.
    unreachable: SiteSet,
}
impl ClaimsPlan {
    pub fn call_transfers_at(&self, site: InvocationSite) -> Option<&[ClaimTransfer]> {
        self.call_transfers.get(site).map(Vec::as_slice)
    }
    pub fn record_call_transfers(&mut self, site: InvocationSite, transfers: Vec<ClaimTransfer>) {
        self.call_transfers.insert(site, transfers);
    }
    pub fn completion_receipts_at(&self, site: InvocationSite) -> Option<&[CompletionReceipt]> {
        self.completion_receipts.get(site).map(Vec::as_slice)
    }
    pub fn record_completion_receipts(
        &mut self,
        site: InvocationSite,
        receipts: Vec<CompletionReceipt>,
    ) {
        self.completion_receipts.insert(site, receipts);
    }
    pub fn call_frontier(&self, site: InvocationSite) -> Option<&[ClaimLocation]> {
        self.frontiers.get(site).map(Vec::as_slice)
    }
    pub fn call_is_unreachable(&self, site: InvocationSite) -> bool {
        self.unreachable.contains(site)
    }
    fn record_frontier(&mut self, site: InvocationSite, claims: Vec<ClaimLocation>) {
        self.frontiers.insert(site, claims);
    }
    fn mark_unreachable(&mut self, site: InvocationSite) {
        self.unreachable.insert(site);
    }
    pub fn released_claim_at(&self, site: InvocationSite) -> Option<ClaimId> {
        self.released_claims.get(site).copied()
    }
    fn record_released_claim(&mut self, site: InvocationSite, claim: ClaimId) {
        self.released_claims.insert(site, claim);
    }
    /// Writes the planned claim rows into `machine`. Returns whether a boundary
    /// call's completion receipts changed: of all these rows, only receipts are
    /// read by the borrowed-storage descriptor rows, so a machine that returns
    /// `true` must be passed to `ModuleAnalyses::from_reusable` as mutated.
    pub fn install(&self, machine: &mut TerminalMachine) -> Result<bool, Error> {
        let mut receipts_changed = false;
        machine.contract.entry_claims.clone_from(&self.entry_claims);
        machine.loan_completions.clone_from(&self.loan_completions);
        machine
            .block_entry_claims
            .clone_from(&self.block_entry_claims);
        for block in &mut machine.blocks {
            for operation in &mut block.operations {
                if let terminal_psi::OperationResult::Structural(result) = &mut operation.result {
                    result.claims = self
                        .operation_results
                        .binary_search_by_key(&operation.id, |row| row.operation)
                        .ok()
                        .map(|position| self.operation_results[position].bindings.clone())
                        .unwrap_or_default();
                }
                let site = InvocationSite::Operation(operation.id);
                match &mut operation.kind {
                    Op::CallUnit {
                        claim_transfers, ..
                    }
                    | Op::CallStructuralScalar {
                        claim_transfers, ..
                    }
                    | Op::CallStructural {
                        claim_transfers, ..
                    }
                    | Op::CallStructuralWithScalarArguments {
                        claim_transfers, ..
                    }
                    | Op::CallMachine {
                        claim_transfers, ..
                    } => {
                        *claim_transfers = self
                            .call_transfers_at(site)
                            .map(<[_]>::to_vec)
                            .unwrap_or_default()
                    }
                    Op::ReleaseActivationClaim { claim, .. } => {
                        if let Some(released) = self.released_claim_at(site) {
                            *claim = released;
                        }
                    }
                    Op::BoundaryCall {
                        completion_receipts,
                        ..
                    } => {
                        let planned = self.completion_receipts_at(site).unwrap_or_default();
                        if completion_receipts.as_slice() != planned {
                            *completion_receipts = planned.to_vec();
                            receipts_changed = true;
                        }
                    }
                    _ => {}
                }
            }
            for (edge, actions) in block.terminator.cleanup_rosters_mut() {
                for (ordinal, action) in actions.iter_mut().enumerate() {
                    if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                        let site = InvocationSite::Cleanup {
                            edge,
                            action_ordinal: u32::try_from(ordinal)
                                .map_err(|_| Error::malformed("cleanup claim ordinal overflows"))?,
                        };
                        cleanup.claim_transfers = self
                            .call_transfers_at(site)
                            .map(<[_]>::to_vec)
                            .unwrap_or_default();
                    }
                }
            }
            if let Terminator::InvokeNoNormal {
                edge,
                claim_transfers,
                ..
            } = &mut block.terminator
            {
                *claim_transfers = self
                    .call_transfers_at(InvocationSite::InvokeNoNormal(*edge))
                    .map(<[_]>::to_vec)
                    .unwrap_or_default();
            }
            if let Terminator::ReturnStructural {
                edge,
                returned_claims,
                ..
            } = &mut block.terminator
            {
                *returned_claims = self
                    .returned_claims
                    .binary_search_by_key(edge, |row| row.edge)
                    .ok()
                    .and_then(|position| self.returned_claims[position].bindings.clone())
                    .unwrap_or_default();
            }
        }
        Ok(receipts_changed)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Publish,
    Verify,
}

struct TypeClaims {
    structural_type: StructuralTypeId,
    paths: Option<Vec<Vec<Path>>>,
}
/// Lifetime-free module-wide claim type roster and lazily populated per-type
/// claim path tables, built once per `ModuleAnalyses` and shared across all
/// machines in parallel (and across `ReusableModuleAnalyses` epochs).
pub(crate) struct SharedClaimCatalogue {
    sorted_entries: Box<[(StructuralTypeId, usize)]>, // Strictly sorted `(id, declaration_index)` aligned with `paths_by_slot`.
    paths_by_slot: Box<[std::sync::OnceLock<Result<Box<[Vec<Path>]>, Error>>]>,
    roster: crate::owned_structure::ClaimRoster,
}

impl SharedClaimCatalogue {
    pub(crate) fn new(types: &[StructuralTypeDeclaration]) -> Result<Self, Error> {
        let mut sorted_entries: Vec<(StructuralTypeId, usize)> = types
            .iter()
            .enumerate()
            .map(|(index, row)| (row.id, index))
            .collect();
        if sorted_entries.len() > 1 && !sorted_entries.windows(2).all(|pair| pair[0].0 < pair[1].0)
        {
            if !sorted_entries.is_sorted_by_key(|&(id, _)| id) {
                sorted_entries.sort_unstable_by_key(|&(id, _)| id);
            }
            if sorted_entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(Error::malformed(
                    "claim catalogue repeats a structural type",
                ));
            }
        }
        let paths_by_slot = (0..sorted_entries.len())
            .map(|_| std::sync::OnceLock::new())
            .collect();
        let roster =
            crate::owned_structure::ClaimRoster::prepare(types).map_err(Error::malformed)?;
        Ok(Self {
            sorted_entries: sorted_entries.into_boxed_slice(),
            paths_by_slot,
            roster,
        })
    }

    fn declaration<'types>(
        &self,
        declarations: &'types [StructuralTypeDeclaration],
        identity: StructuralTypeId,
    ) -> Option<&'types StructuralTypeDeclaration> {
        let position = self
            .sorted_entries
            .binary_search_by_key(&identity, |&(id, _)| id)
            .ok()?;
        declarations.get(self.sorted_entries[position].1)
    }

    fn paths(
        &self,
        declarations: &[StructuralTypeDeclaration],
        root: StructuralTypeId,
    ) -> Result<&[Vec<Path>], Error> {
        let position = self
            .sorted_entries
            .binary_search_by_key(&root, |&(id, _)| id)
            .map_err(|_| Error::malformed("claim catalogue names an absent structural type"))?;
        match self.paths_by_slot[position].get_or_init(|| {
            let lookup = |identity| self.declaration(declarations, identity);
            let claim_types = crate::owned_structure::ClaimTypes::prepared(&lookup, &self.roster);
            crate::owned_structure::claim_catalogue(&claim_types, root, usize::MAX)
                .map(Vec::into_boxed_slice)
                .map_err(Error::malformed)
        }) {
            Ok(paths) => Ok(paths.as_ref()),
            Err(error) => Err(error.clone()),
        }
    }

    fn zero_establishes_linear_claim(
        &self,
        declarations: &[StructuralTypeDeclaration],
        root: StructuralTypeId,
    ) -> Result<bool, Error> {
        let lookup = |identity| self.declaration(declarations, identity);
        let claim_types = crate::owned_structure::ClaimTypes::prepared(&lookup, &self.roster);
        crate::owned_structure::zero_establishes_linear_claim(&claim_types, root)
            .map_err(Error::malformed)
    }
}

struct Catalogues<'types> {
    rows: Vec<TypeClaims>,
    types: crate::owned_structure::ClaimTypes<'types>,
}
impl<'types> Catalogues<'types> {
    fn new(types: &'types [StructuralTypeDeclaration]) -> Result<Self, Error> {
        let mut rows = types
            .iter()
            .map(|row| TypeClaims {
                structural_type: row.id,
                paths: None,
            })
            .collect::<Vec<_>>();
        if rows.len() > 1
            && !rows
                .windows(2)
                .all(|pair| pair[0].structural_type < pair[1].structural_type)
        {
            if !rows.is_sorted_by_key(|row| row.structural_type) {
                rows.sort_unstable_by_key(|row| row.structural_type);
            }
            if rows
                .windows(2)
                .any(|pair| pair[0].structural_type == pair[1].structural_type)
            {
                return Err(Error::malformed(
                    "claim catalogue repeats a structural type",
                ));
            }
        }
        Ok(Self {
            rows,
            types: crate::owned_structure::ClaimTypes::new(types).map_err(Error::malformed)?,
        })
    }
    fn paths(&mut self, root: StructuralTypeId) -> Result<&[Vec<Path>], Error> {
        let position = self
            .rows
            .binary_search_by_key(&root, |row| row.structural_type)
            .map_err(|_| Error::malformed("claim catalogue names an absent structural type"))?;
        let paths = &mut self.rows[position].paths;
        if paths.is_none() {
            *paths = Some(
                crate::owned_structure::claim_catalogue(&self.types, root, usize::MAX)
                    .map_err(Error::malformed)?,
            );
        }
        Ok(paths.as_deref().expect("queried claim catalogue retained"))
    }
}

enum CatalogueLedger<'shared, 'types> {
    Shared {
        shared: &'shared SharedClaimCatalogue,
        declarations: &'types [StructuralTypeDeclaration],
    },
    Owned {
        catalogues: Catalogues<'types>,
        declarations: &'types [StructuralTypeDeclaration],
    },
}

impl<'shared, 'types> CatalogueLedger<'shared, 'types> {
    fn paths(&mut self, root: StructuralTypeId) -> Result<&[Vec<Path>], Error> {
        match self {
            Self::Shared {
                shared,
                declarations,
            } => shared.paths(declarations, root),
            Self::Owned { catalogues, .. } => catalogues.paths(root),
        }
    }

    fn zero_establishes_linear_claim(&self, root: StructuralTypeId) -> Result<bool, Error> {
        match self {
            Self::Shared {
                shared,
                declarations,
            } => shared.zero_establishes_linear_claim(declarations, root),
            Self::Owned { catalogues, .. } => {
                crate::owned_structure::zero_establishes_linear_claim(&catalogues.types, root)
                    .map_err(Error::malformed)
            }
        }
    }

    fn declarations(&self) -> &'types [StructuralTypeDeclaration] {
        match self {
            Self::Shared { declarations, .. } => declarations,
            Self::Owned { declarations, .. } => declarations,
        }
    }
}

#[inline]
fn is_disposable_type_parameter(declaration: &StructuralTypeDeclaration) -> bool {
    matches!(
        declaration.shape,
        terminal_psi::StructuralTypeShape::TypeParameter
    ) && declaration.multiplicity != terminal_psi::StructuralMultiplicity::Linear
}
/// The storage an access names: itself, or for a path through a reference,
/// the reference's exact backing when the caller resolved one.
fn backing<'a>(
    place: PlaceId,
    path: &'a [Path],
    window: Option<&'a (PlaceId, Vec<Path>)>,
) -> Option<(PlaceId, &'a [Path])> {
    if path.contains(&Path::Referent) {
        window.map(|(place, path)| (*place, path.as_slice()))
    } else {
        Some((place, path))
    }
}
fn fresh(next: &mut u64) -> Result<ClaimId, Error> {
    let id = ClaimId::new(*next).ok_or_else(|| Error::malformed("claim identity overflows"))?;
    *next = next
        .checked_add(1)
        .ok_or_else(|| Error::malformed("claim identity overflows"))?;
    Ok(id)
}
fn validate_bindings(expected: &[Vec<Path>], supplied: &[Binding]) -> Result<(), Error> {
    validate_binding_paths(expected, supplied, true)
}

/// A known value carries its active case's paths. An incoming unknown value
/// needs a guarded binding for every potentially active claim in its type.
fn validate_binding_paths(
    expected: &[Vec<Path>],
    supplied: &[Binding],
    complete: bool,
) -> Result<(), Error> {
    if supplied.is_empty() {
        return if complete && !expected.is_empty() {
            Err(Error::malformed(
                "claim bindings do not cover the exact guarded type catalogue",
            ))
        } else {
            Ok(())
        };
    }
    if supplied.len() == 1 {
        let valid = (!complete || expected.len() == 1)
            && expected.iter().any(|path| path == &supplied[0].path);
        return if valid {
            Ok(())
        } else {
            Err(Error::malformed(
                "claim bindings do not cover the exact guarded type catalogue",
            ))
        };
    }
    if (complete && supplied.len() != expected.len())
        || supplied
            .windows(2)
            .any(|rows| rows[0].claim >= rows[1].claim)
    {
        return Err(Error::malformed(
            "claim bindings do not cover the exact guarded type catalogue",
        ));
    }
    let mut paths = supplied
        .iter()
        .map(|row| row.path.as_slice())
        .collect::<Vec<_>>();
    if !paths.is_sorted() {
        paths.sort_unstable();
    }
    if paths.windows(2).any(|pair| pair[0] == pair[1])
        || expected
            .iter()
            .filter(|path| paths.binary_search(&path.as_slice()).is_ok())
            .count()
            != paths.len()
    {
        return Err(Error::malformed(
            "claim bindings do not cover the exact guarded type catalogue",
        ));
    }
    Ok(())
}

/// Header claims name parameter custody and possible returned paths, without
/// granting an implementation or saying that every outcome selects each path.
pub fn publish_contract_claims(
    contract: &mut MachineContract,
    types: &[StructuralTypeDeclaration],
) -> Result<(), Error> {
    let mut catalogue = CatalogueLedger::Owned {
        catalogues: Catalogues::new(types)?,
        declarations: types,
    };
    publish_claims(contract, &mut catalogue)
}

/// A stored machine publishes the same owned parameter and result paths as
/// its checked signature. Its caller supplies live claim IDs at those paths.
pub fn publish_callable_claims(
    contracts: &mut [terminal_psi::TerminalCallableContract],
    types: &[StructuralTypeDeclaration],
) -> Result<(), Error> {
    if contracts.is_empty() {
        return Ok(());
    }
    let mut catalogue = CatalogueLedger::Owned {
        catalogues: Catalogues::new(types)?,
        declarations: types,
    };
    for contract in contracts {
        publish_claims(&mut contract.proof, &mut catalogue)?;
        let mut entries = Vec::new();
        for (index, parameter) in contract.structural_parameters.iter().enumerate() {
            if parameter.access == StructuralAccess::Owned {
                let argument_index = u32::try_from(index).map_err(|_| {
                    Error::malformed("callable structural argument index overflows")
                })?;
                for path in catalogue.paths(parameter.structural_type)? {
                    entries.push(terminal_psi::TerminalDynamicClaimPath {
                        root: argument_index,
                        path: path.clone(),
                    });
                }
            }
        }
        contract.entry_claim_paths = entries;
        contract.result_claim_paths = match contract.result.structural() {
            Some(carrier) => catalogue.paths(carrier)?.to_vec(),
            None => Vec::new(),
        };
    }
    Ok(())
}

fn publish_entry_claims(
    structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
    catalogue: &mut CatalogueLedger<'_, '_>,
) -> Result<Vec<EntryClaim>, Error> {
    let mut next = 1;
    let mut entries = Vec::new();
    for formal in structural_parameters {
        if formal.access != StructuralAccess::Owned {
            continue;
        }
        for path in catalogue.paths(formal.structural_type)? {
            entries.push(EntryClaim {
                claim: fresh(&mut next)?,
                input: formal.place,
                path: path.clone(),
            });
        }
    }
    Ok(entries)
}

fn publish_claims(
    contract: &mut MachineContract,
    catalogue: &mut CatalogueLedger<'_, '_>,
) -> Result<(), Error> {
    contract.entry_claims = publish_entry_claims(&contract.structural_parameters, catalogue)?;
    Ok(())
}

/// A normal call can replace the contents of an exclusive argument. Bind the
/// possible new claims to the exact region of the caller that it borrowed.
fn prepare_loan_completions(
    machine: &TerminalMachine,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    catalogue: &mut CatalogueLedger<'_, '_>,
    mode: Mode,
    next: &mut u64,
    published: &[&terminal_psi::LoanCompletion],
) -> Result<Vec<terminal_psi::LoanCompletion>, Error> {
    let mut requests = Vec::new();
    for operation in machine.operations() {
        for argument in terminal_psi::call_structural_arguments(&operation.kind) {
            if argument.access != StructuralAccess::MutableBorrow
                || machine
                    .structural_parameter(argument.place)
                    .is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
            {
                continue;
            }
            let root = machine
                .structural_place_type(argument.place)
                .ok_or(Error::malformed(
                    "exclusive call argument has no storage type",
                ))?;
            if !crate::projection_stays_in_inline_storage(types, root, &argument.path) {
                continue;
            }
            let Some(subject) = crate::runtime_structural_path_tip(types, root, &argument.path)
            else {
                continue;
            };
            let children = catalogue.paths(subject.id)?;
            if children.is_empty() {
                continue;
            }
            let paths = children
                .iter()
                .map(|child| {
                    let mut path = Vec::with_capacity(argument.path.len() + child.len());
                    path.extend_from_slice(&argument.path);
                    path.extend_from_slice(child);
                    path
                })
                .collect::<Vec<_>>();
            requests.push((
                operation.id,
                argument.place,
                argument.path.clone(),
                subject.multiplicity,
                paths,
            ));
        }
    }
    if requests.len() > 1
        && !requests
            .windows(2)
            .all(|pair| (pair[0].0, pair[0].1, &pair[0].2) <= (pair[1].0, pair[1].1, &pair[1].2))
    {
        requests
            .sort_by(|left, right| (left.0, left.1, &left.2).cmp(&(right.0, right.1, &right.2)));
    }
    if mode == Mode::Verify && published.len() != requests.len() {
        return Err(Error::malformed(
            "exclusive call has an inexact loan completion roster",
        ));
    }
    let mut completions = Vec::new();
    for (request_index, (operation, place, path, multiplicity, paths)) in
        requests.into_iter().enumerate()
    {
        let claims = if mode == Mode::Verify {
            let row = published[request_index];
            if row.operation != operation
                || row.place != place
                || row.path != path
                || row.multiplicity != multiplicity
            {
                return Err(Error::malformed(
                    "loan completion differs from the exclusive call argument",
                ));
            }
            validate_bindings(&paths, &row.claims)?;
            row.claims.clone()
        } else {
            paths
                .into_iter()
                .map(|path| {
                    Ok(Binding {
                        claim: fresh(next)?,
                        path,
                    })
                })
                .collect::<Result<Vec<_>, Error>>()?
        };
        completions.push(terminal_psi::LoanCompletion {
            operation,
            place,
            path,
            multiplicity,
            claims,
        });
    }
    Ok(completions)
}

/// The array field a runtime-indexed stable transfer selects from.
#[derive(Clone, Copy)]
pub(super) struct IndexedField {
    /// Length of the resident path through the array field itself.
    pub(super) length: usize,
    pub(super) structural_type: StructuralTypeId,
    pub(super) multiplicity: terminal_psi::StructuralMultiplicity,
}

pub(super) enum FieldCustody<'a> {
    Local {
        resident: &'a StructuralArgument,
        incoming: bool,
        indexed: Option<IndexedField>,
    },
    /// None means the incoming resident supplied the value to this activation.
    /// Some carries the exact local claims previously installed in this slot.
    Resident {
        installed: &'a mut Option<Vec<Binding>>,
        value_type: Option<StructuralTypeId>,
    },
}

pub(super) struct Flow<'shared, 'types> {
    // Reused across operations and blocks, outside the cloned frontier.
    pub(super) resident_claim_words: Box<[u64]>,
    mode: Mode,
    catalogues: CatalogueLedger<'shared, 'types>,
    fresh_results: Vec<OperationClaims>,
    /// Publication: fresh names for each runtime-indexed stable store, by
    /// path relative to its array field.
    indexed_reserved: Vec<(OperationId, Vec<Binding>)>,
    /// Verification: the completion rows of runtime-indexed stable transfers.
    indexed_published: Vec<terminal_psi::LoanCompletion>,
    disposable_type_parameters: Vec<PlaceId>,
    pub plan: ClaimsPlan,
}
const CLAIM_SET_MAX_DENSE_WORDS: usize = 1024;
const CLAIM_SET_SPARSE_INITIAL_SLOTS: usize = 16;

/// O(1) uniqueness set for declared `ClaimId`s: packed `u64` bitset up to
/// 65,536 IDs plus open-addressed overflow for larger sparse IDs.
#[derive(Default)]
struct SeenClaimIds {
    dense_words: Vec<u64>, // Packed bitset for 1-based ClaimIds up to `CLAIM_SET_MAX_DENSE_WORDS * 64`.
    sparse_slots: Vec<u64>, // Open-addressed power-of-two table for larger sparse IDs; 0 means empty.
    sparse_len: usize,      // Count of occupied entries in `sparse_slots`.
}

impl SeenClaimIds {
    fn key_hash(raw_id: u64) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(raw_id) as usize
    }

    fn grow_sparse(&mut self, new_capacity: usize) {
        let mut rebuilt = vec![0u64; new_capacity];
        let mask = new_capacity - 1;
        for &existing in &self.sparse_slots {
            if existing != 0 {
                let mut slot_index = Self::key_hash(existing) & mask;
                while rebuilt[slot_index] != 0 {
                    slot_index = (slot_index + 1) & mask;
                }
                rebuilt[slot_index] = existing;
            }
        }
        self.sparse_slots = rebuilt;
    }

    fn insert(&mut self, id: ClaimId) -> bool {
        let raw_id = id.get();
        let zero_based = raw_id - 1;
        if zero_based < (CLAIM_SET_MAX_DENSE_WORDS as u64) * 64 {
            let word_index = (zero_based >> 6) as usize;
            if word_index >= self.dense_words.len() {
                self.dense_words.resize(word_index + 1, 0);
            }
            let bit_mask = 1u64 << (zero_based & 63);
            if (self.dense_words[word_index] & bit_mask) != 0 {
                return false;
            }
            self.dense_words[word_index] |= bit_mask;
            return true;
        }
        if self.sparse_slots.is_empty() {
            self.sparse_slots = vec![0u64; CLAIM_SET_SPARSE_INITIAL_SLOTS];
        }
        let mask = self.sparse_slots.len() - 1;
        let mut slot_index = Self::key_hash(raw_id) & mask;
        loop {
            let existing = self.sparse_slots[slot_index];
            if existing == raw_id {
                return false;
            }
            if existing == 0 {
                break;
            }
            slot_index = (slot_index + 1) & mask;
        }
        if self.sparse_len.saturating_add(1).saturating_mul(4)
            > self.sparse_slots.len().saturating_mul(3)
        {
            self.grow_sparse(self.sparse_slots.len().saturating_mul(2));
            let mask = self.sparse_slots.len() - 1;
            slot_index = Self::key_hash(raw_id) & mask;
            while self.sparse_slots[slot_index] != 0 {
                slot_index = (slot_index + 1) & mask;
            }
        }
        self.sparse_slots[slot_index] = raw_id;
        self.sparse_len += 1;
        true
    }

    fn extend(&mut self, ids: impl IntoIterator<Item = ClaimId>) {
        for id in ids {
            self.insert(id);
        }
    }
}

impl<'shared, 'types> Flow<'shared, 'types> {
    /// Whether this walk checks claim rows the machine already publishes.
    pub(super) fn verifies(&self) -> bool {
        self.mode == Mode::Verify
    }

    #[cfg(test)]
    pub fn new(
        machine: &TerminalMachine,
        types: &'types [StructuralTypeDeclaration],
        mode: Mode,
        stable_field: impl Fn(&Op) -> Option<(Kind, Option<StructuralTypeId>)>,
    ) -> Result<(Self, ClaimsState), Error> {
        let index = crate::descriptor_lifetimes::StructuralTypeIndex::new(types);
        Self::new_indexed_with_shared(machine, &index, None, mode, stable_field)
    }

    pub(crate) fn new_indexed_with_shared(
        machine: &TerminalMachine,
        types: &crate::descriptor_lifetimes::StructuralTypeIndex<'types>,
        shared_catalogue: Option<&'shared SharedClaimCatalogue>,
        mode: Mode,
        stable_field: impl Fn(&Op) -> Option<(Kind, Option<StructuralTypeId>)>,
    ) -> Result<(Self, ClaimsState), Error> {
        let mut catalogue = match shared_catalogue {
            Some(shared) => CatalogueLedger::Shared {
                shared,
                declarations: types.types(),
            },
            None => CatalogueLedger::Owned {
                catalogues: Catalogues::new(types.types())?,
                declarations: types.types(),
            },
        };
        let entry_claims = if mode == Mode::Publish {
            publish_entry_claims(&machine.contract.structural_parameters, &mut catalogue)?
        } else {
            machine.contract.entry_claims.clone()
        };
        let mut assigned = SeenClaimIds::default();
        let mut next = 1;
        let mut check_id = |id: ClaimId| -> Result<(), Error> {
            if !assigned.insert(id) {
                return Err(Error::malformed("claim declaration repeats an identity"));
            }
            next = next.max(
                id.get()
                    .checked_add(1)
                    .ok_or_else(|| Error::malformed("claim identity overflows"))?,
            );
            Ok(())
        };
        let entry_by_place: Option<arena::FlatFnvMap<u64, Vec<usize>>> = if entry_claims.len() > 8 {
            let mut map: arena::FlatFnvMap<u64, Vec<usize>> =
                arena::FlatFnvMap::with_capacity(entry_claims.len());
            for (row_idx, row) in entry_claims.iter().enumerate() {
                if let Some(bucket) = map.get_mut(row.input.get()) {
                    bucket.push(row_idx);
                } else {
                    map.insert(row.input.get(), vec![row_idx]);
                }
            }
            Some(map)
        } else {
            None
        };
        let mut entry_locations = Vec::new();
        for formal in &machine.contract.structural_parameters {
            let rows: Vec<Binding> = match &entry_by_place {
                Some(map) => map
                    .get(formal.place.get())
                    .map(|indices| {
                        indices
                            .iter()
                            .map(|&row_idx| {
                                let row = &entry_claims[row_idx];
                                Binding {
                                    claim: row.claim,
                                    path: row.path.clone(),
                                }
                            })
                            .collect()
                    })
                    .unwrap_or_default(),
                None => entry_claims
                    .iter()
                    .filter(|row| row.input == formal.place)
                    .map(|row| Binding {
                        claim: row.claim,
                        path: row.path.clone(),
                    })
                    .collect(),
            };
            let expected = if formal.access == StructuralAccess::Owned {
                catalogue.paths(formal.structural_type)?
            } else {
                &[]
            };
            validate_bindings(expected, &rows)?;
            for row in rows {
                check_id(row.claim)?;
                entry_locations.push(ClaimLocation {
                    identity: row.claim,
                    place: formal.place,
                    path: row.path,
                });
            }
        }
        if entry_claims.len() != entry_locations.len() {
            return Err(Error::malformed("entry claim names an absent formal"));
        }
        let block_by_place: Option<arena::FlatFnvMap<u64, Vec<usize>>> =
            if mode != Mode::Publish && machine.block_entry_claims.len() > 8 {
                let mut map: arena::FlatFnvMap<u64, Vec<usize>> =
                    arena::FlatFnvMap::with_capacity(machine.block_entry_claims.len());
                for (row_idx, row) in machine.block_entry_claims.iter().enumerate() {
                    if let Some(bucket) = map.get_mut(row.input.get()) {
                        bucket.push(row_idx);
                    } else {
                        map.insert(row.input.get(), vec![row_idx]);
                    }
                }
                Some(map)
            } else {
                None
            };
        let mut block_claims = Vec::new();
        for block in &machine.blocks {
            for formal in &block.structural_parameters {
                let expected = if formal.access == StructuralAccess::Owned {
                    catalogue.paths(formal.structural_type)?
                } else {
                    &[]
                };
                let rows = if mode == Mode::Publish {
                    expected
                        .iter()
                        .map(|path| {
                            Ok(Binding {
                                claim: fresh(&mut next)?,
                                path: path.clone(),
                            })
                        })
                        .collect::<Result<Vec<_>, Error>>()?
                } else {
                    match &block_by_place {
                        Some(map) => map
                            .get(formal.place.get())
                            .map(|indices| {
                                indices
                                    .iter()
                                    .map(|&row_idx| {
                                        let row = &machine.block_entry_claims[row_idx];
                                        Binding {
                                            claim: row.claim,
                                            path: row.path.clone(),
                                        }
                                    })
                                    .collect()
                            })
                            .unwrap_or_default(),
                        None => machine
                            .block_entry_claims
                            .iter()
                            .filter(|row| row.input == formal.place)
                            .map(|row| Binding {
                                claim: row.claim,
                                path: row.path.clone(),
                            })
                            .collect(),
                    }
                };
                validate_bindings(expected, &rows)?;
                for row in rows {
                    if !assigned.insert(row.claim) {
                        return Err(Error::malformed("block claim repeats an identity"));
                    }
                    block_claims.push(EntryClaim {
                        claim: row.claim,
                        input: formal.place,
                        path: row.path,
                    });
                }
            }
        }
        if mode == Mode::Verify && block_claims.len() != machine.block_entry_claims.len() {
            return Err(Error::malformed("block claim names an absent formal"));
        }
        let mut fresh_results = Vec::new();
        for operation in machine.operations() {
            let Some(result) = operation.result.as_structural() else {
                continue;
            };
            let expected = catalogue.paths(result.structural_type)?;
            let rows = if mode == Mode::Publish {
                expected
                    .iter()
                    .map(|path| {
                        Ok(Binding {
                            claim: fresh(&mut next)?,
                            path: path.clone(),
                        })
                    })
                    .collect::<Result<Vec<_>, Error>>()?
            } else {
                result.claims.clone()
            };
            if matches!(
                operation.kind,
                Op::CallStructural { .. }
                    | Op::CallStructuralWithScalarArguments { .. }
                    | Op::CallMachine { .. }
                    | Op::BoundaryCall { .. }
            ) {
                let transports_result = stable_field(&operation.kind)
                    .is_some_and(|(kind, _)| matches!(kind, Kind::Take | Kind::Swap));
                validate_binding_paths(expected, &rows, !transports_result)?;
            }
            fresh_results.push(OperationClaims {
                operation: operation.id,
                bindings: rows,
            });
        }
        if fresh_results.len() > 1
            && !fresh_results
                .windows(2)
                .all(|pair| pair[0].operation < pair[1].operation)
        {
            if !fresh_results.is_sorted_by_key(|row| row.operation) {
                fresh_results.sort_unstable_by_key(|row| row.operation);
            }
            if fresh_results
                .windows(2)
                .any(|pair| pair[0].operation == pair[1].operation)
            {
                return Err(Error::malformed("claim results repeat an operation"));
            }
        }
        // A runtime-indexed stable write or swap re-issues its whole array
        // field's claims. Publication reserves those names for every such
        // accessor; verification reads the rows the walk must reproduce.
        let mut indexed_reserved = Vec::new();
        let (indexed_published, call_published): (Vec<_>, Vec<_>) =
            if machine.loan_completions.is_empty() {
                (Vec::new(), Vec::new())
            } else {
                let mut stable_ops: arena::FlatFnvMap<u64, ()> = arena::FlatFnvMap::default();
                for operation in machine.operations() {
                    if stable_field(&operation.kind).is_some() {
                        stable_ops.insert(operation.id.get(), ());
                    }
                }
                machine
                    .loan_completions
                    .iter()
                    .partition(|row| stable_ops.contains_key(row.operation.get()))
            };
        if mode == Mode::Publish {
            for operation in machine.operations() {
                let Some((Kind::Write | Kind::Swap, Some(field))) = stable_field(&operation.kind)
                else {
                    continue;
                };
                let rows = catalogue
                    .paths(field)?
                    .iter()
                    .map(|path| {
                        Ok(Binding {
                            claim: fresh(&mut next)?,
                            path: path.clone(),
                        })
                    })
                    .collect::<Result<Vec<_>, Error>>()?;
                if !rows.is_empty() {
                    indexed_reserved.push((operation.id, rows));
                }
            }
        }
        let indexed_published = indexed_published.into_iter().cloned().collect::<Vec<_>>();
        for claim in indexed_published.iter().flat_map(|row| &row.claims) {
            if !assigned.insert(claim.claim) {
                return Err(Error::malformed(
                    "an indexed completion repeats a claim identity",
                ));
            }
        }
        let loan_completions = prepare_loan_completions(
            machine,
            types,
            &mut catalogue,
            mode,
            &mut next,
            &call_published,
        )?;
        if mode == Mode::Verify && !loan_completions.is_empty() {
            // A handback creates caller-local names, even when the callee
            // restores the same tag. Transport operations reuse names and
            // therefore do not declare new identities here.
            for operation in machine.operations() {
                let Some(result) = operation.result.as_structural() else {
                    continue;
                };
                match &operation.kind {
                    Op::CallStructural { .. }
                    | Op::CallStructuralWithScalarArguments { .. }
                    | Op::CallMachine { .. }
                    | Op::BoundaryCall { .. } => {
                        assigned.extend(result.claims.iter().map(|binding| binding.claim));
                    }
                    Op::MoveStructuralField { source, path, .. }
                        if path.contains(&Path::Referent)
                            || machine.signature_structural_parameter(*source).is_some_and(
                                |parameter| parameter.access == StructuralAccess::MutableBorrow,
                            ) =>
                    {
                        assigned.extend(result.claims.iter().map(|binding| binding.claim));
                    }
                    Op::EstablishRecord { .. } | Op::EstablishStructuralCase { .. } => {
                        assigned.extend(
                            result
                                .claims
                                .iter()
                                .filter(|binding| binding.path.is_empty())
                                .map(|binding| binding.claim),
                        );
                    }
                    _ => {}
                }
            }
            if loan_completions
                .iter()
                .flat_map(|row| &row.claims)
                .any(|binding| !assigned.insert(binding.claim))
            {
                return Err(Error::malformed(
                    "loan completion reuses a declared claim identity",
                ));
            }
        }
        let claim_ids: Vec<ClaimId> = entry_claims
            .iter()
            .chain(&block_claims)
            .map(|row| row.claim)
            .chain(
                fresh_results
                    .iter()
                    .flat_map(|row| row.bindings.iter().map(|binding| binding.claim)),
            )
            .chain(
                loan_completions
                    .iter()
                    .chain(&indexed_published)
                    .flat_map(|row| row.claims.iter().map(|binding| binding.claim)),
            )
            .chain(
                indexed_reserved
                    .iter()
                    .flat_map(|(_, rows)| rows.iter().map(|binding| binding.claim)),
            )
            .collect();
        let mut state = ClaimsState::new(machine, claim_ids)?;
        for claim in entry_locations {
            state.put(claim)?;
        }
        let operation_results = fresh_results
            .iter()
            .map(|row| OperationClaims {
                operation: row.operation,
                bindings: Vec::new(),
            })
            .collect();
        let mut returned_claims = machine
            .blocks
            .iter()
            .filter_map(|block| {
                if let Terminator::ReturnStructural { edge, .. } = &block.terminator {
                    Some(ReturnClaims {
                        edge: *edge,
                        bindings: None,
                    })
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        if returned_claims.len() > 1
            && !returned_claims
                .windows(2)
                .all(|pair| pair[0].edge < pair[1].edge)
        {
            if !returned_claims.is_sorted_by_key(|row| row.edge) {
                returned_claims.sort_unstable_by_key(|row| row.edge);
            }
            if returned_claims
                .windows(2)
                .any(|pair| pair[0].edge == pair[1].edge)
            {
                return Err(Error::malformed("claim returns repeat an edge"));
            }
        }
        let mut disposable_type_parameters = Vec::new();
        let is_disposable_param =
            |ty: StructuralTypeId| types.find(ty).is_some_and(is_disposable_type_parameter);
        for formal in &machine.contract.structural_parameters {
            if formal.access == StructuralAccess::Owned
                && is_disposable_param(formal.structural_type)
            {
                disposable_type_parameters.push(formal.place);
            }
        }
        for block in &machine.blocks {
            for formal in &block.structural_parameters {
                if formal.access == StructuralAccess::Owned
                    && is_disposable_param(formal.structural_type)
                {
                    disposable_type_parameters.push(formal.place);
                }
            }
        }
        for operation in machine.operations() {
            if let Some(result) = operation.result.as_structural()
                && is_disposable_param(result.structural_type)
            {
                disposable_type_parameters.push(result.place);
            }
        }
        sort_dedup_if_needed(&mut disposable_type_parameters);
        Ok((
            Self {
                resident_claim_words: Box::default(),
                mode,
                catalogues: catalogue,
                fresh_results,
                indexed_reserved,
                indexed_published,
                disposable_type_parameters,
                plan: ClaimsPlan {
                    loan_completions,
                    entry_claims,
                    block_entry_claims: block_claims,
                    operation_results,
                    returned_claims,
                    ..ClaimsPlan::default()
                },
            },
            state,
        ))
    }
    fn fresh_result(&self, operation: OperationId) -> Option<&[Binding]> {
        self.fresh_results
            .binary_search_by_key(&operation, |row| row.operation)
            .ok()
            .map(|position| self.fresh_results[position].bindings.as_slice())
    }
    fn record_result(&mut self, operation: &Operation, state: &ClaimsState) -> Result<(), Error> {
        if let Some(result) = operation.result.as_structural() {
            if self.mode == Mode::Verify
                && result.claims.is_empty()
                && !state.has_claims_at(result.place)
            {
                return Ok(());
            }
            let bindings = state.under(result.place);
            if self.mode == Mode::Verify && result.claims != bindings {
                return Err(Error::malformed(
                    "operation result claims do not match transported custody",
                ));
            }
            let position = self
                .plan
                .operation_results
                .binary_search_by_key(&operation.id, |row| row.operation)
                .map_err(|_| Error::malformed("claim result names an undeclared operation"))?;
            self.plan.operation_results[position].bindings = bindings;
        }
        Ok(())
    }
    fn relocate(
        state: &mut ClaimsState,
        argument: &StructuralArgument,
        destination: PlaceId,
        prefix: &[Path],
    ) -> Result<(), Error> {
        state.relocate_from(argument, destination, prefix)
    }
    fn snapshot(&mut self, site: InvocationSite, state: &ClaimsState, settled: bool) {
        if settled {
            self.plan
                .record_frontier(site, state.live().cloned().collect::<Vec<_>>());
        }
    }
    /// A sealed stable accessor only transports existing local custody. A
    /// borrowed input introduces its resident claims into this activation
    /// using the same names as an ordinary move out of an exclusive input.
    pub(super) fn placed(
        &mut self,
        state: &mut ClaimsState,
        operation: &Operation,
        kind: terminal_psi::TerminalAccessorKind,
        mut backing: FieldCustody<'_>,
        settled: bool,
    ) -> Result<(), Error> {
        let site = InvocationSite::Operation(operation.id);
        self.snapshot(site, state, settled);
        if let FieldCustody::Local {
            resident,
            incoming: false,
            indexed: Some(field),
        } = &backing
        {
            return self.indexed_placed(state, operation, kind, resident, *field, settled);
        }
        if matches!(kind, Kind::Take | Kind::Swap)
            && let Some(result) = operation.result.as_structural()
        {
            match &mut backing {
                FieldCustody::Local {
                    resident,
                    incoming: false,
                    ..
                } => {
                    if state.at(resident.place).next().is_some() {
                        Self::relocate(state, resident, result.place, &[])?;
                    }
                }
                _ => {
                    let installed = match &mut backing {
                        FieldCustody::Resident { installed, .. } => installed.take(),
                        _ => None,
                    };
                    let bindings = if let Some(bindings) = installed {
                        bindings
                    } else {
                        let bindings = self.fresh_result(operation.id).unwrap_or_default().to_vec();
                        validate_bindings(
                            self.catalogues.paths(result.structural_type)?,
                            &bindings,
                        )?;
                        bindings
                    };
                    for binding in bindings {
                        state.put(ClaimLocation {
                            identity: binding.claim,
                            place: result.place,
                            path: binding.path,
                        })?;
                    }
                }
            }
        } else if matches!(&backing, FieldCustody::Local { resident, .. } if state.at(resident.place).any(|claim| claim.path.starts_with(&resident.path)))
            || matches!(&backing, FieldCustody::Resident {installed, ..} if installed.as_ref().is_some_and(|bindings| !bindings.is_empty()))
        {
            return Err(Error::Violation {
                detail: "stable access would copy or discard a resident logical claim",
                site: None,
            });
        }
        if let FieldCustody::Resident {
            installed,
            value_type: Some(ty),
        } = &mut backing
            && matches!(kind, Kind::Write | Kind::Swap)
            && !self.catalogues.paths(*ty)?.is_empty()
        {
            // A known replacement may inhabit a case with no live claim
            // even though another case of its type carries a guarded claim.
            **installed = Some(Vec::new());
        }
        let mut receipts = Vec::new();
        for (ordinal, replacement) in terminal_psi::call_structural_arguments(&operation.kind)
            .iter()
            .enumerate()
            .skip(1)
        {
            for mut claim in state.take(replacement)? {
                receipts.push(CompletionReceipt {
                    claim: claim.identity,
                    argument_index: u32::try_from(ordinal)
                        .map_err(|_| Error::malformed("stable operand ordinal overflows"))?,
                    path: claim.path.clone(),
                });
                if let FieldCustody::Resident { installed, .. } = &mut backing {
                    installed.get_or_insert_with(Vec::new).push(Binding {
                        claim: claim.identity,
                        path: claim.path,
                    });
                } else if let FieldCustody::Local {
                    resident,
                    incoming: false,
                    ..
                } = &backing
                {
                    let place = resident.place;
                    let path = &resident.path;
                    if path.iter().any(|part| {
                        !matches!(part, Path::Field(_) | Path::Case(_) | Path::FixedIndex(_))
                    }) {
                        return Err(Error::unsupported(
                            "stable claim transport requires an exact inline path",
                        ));
                    }
                    let mut receiving = path.to_vec();
                    receiving.extend(claim.path);
                    claim.path = receiving;
                    claim.place = place;
                    state.put(claim)?;
                }
            }
        }
        if receipts.len() > 1 && !receipts.is_sorted_by_key(|row| row.claim) {
            receipts.sort_by_key(|row| row.claim);
        }
        let Op::BoundaryCall {
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(Error::malformed("stable accessor requires a boundary call"));
        };
        if self.mode == Mode::Verify && completion_receipts != &receipts {
            return Err(Error::malformed(
                "stable completion receipts differ from exact replacement custody",
            ));
        }
        if settled {
            self.plan.record_completion_receipts(site, receipts);
        }
        self.record_result(operation, state)
    }
    /// A runtime index selects an element of a local array field, but claim
    /// paths name only fixed elements, so the checker cannot say which claim
    /// leaves. Take and swap retire every claim of the array field and give
    /// the displaced value fresh names. A take leaves the array without
    /// claims until a store at the same index refills it; that store, and a
    /// swap, re-issue fresh names for the whole field. The availability walk
    /// has already proved that the store fills the vacancy the take opened.
    /// Each transfer publishes the re-issue as a completion of the array
    /// field, which the interpreter applies after the transfer.
    fn indexed_placed(
        &mut self,
        state: &mut ClaimsState,
        operation: &Operation,
        kind: Kind,
        resident: &StructuralArgument,
        field: IndexedField,
        settled: bool,
    ) -> Result<(), Error> {
        let place = resident.place;
        let region = resident.path.get(..field.length).ok_or(Error::malformed(
            "indexed stable transfer lost its array field",
        ))?;
        if region
            .iter()
            .any(|part| !matches!(part, Path::Field(_) | Path::Case(_) | Path::FixedIndex(_)))
        {
            return Err(Error::unsupported(
                "a runtime-indexed stable transfer needs an exact inline array field",
            ));
        }
        let mut expected = self
            .catalogues
            .paths(field.structural_type)?
            .iter()
            .map(|relative| [region, relative].concat())
            .collect::<Vec<_>>();
        if expected.len() > 1 && !expected.is_sorted() {
            expected.sort();
        }
        let open = state
            .windows
            .iter()
            .position(|(window, path)| *window == place && path == region);
        if !expected.is_empty() {
            if field.multiplicity == terminal_psi::StructuralMultiplicity::Affine {
                // An affine completion would schedule the whole field for
                // disposal while one of its elements is absent.
                return Err(Error::unsupported(
                    "a runtime-indexed stable transfer cannot re-issue claims of an affine array",
                ));
            }
            match kind {
                Kind::Take | Kind::Swap => {
                    if open.is_some() {
                        return Err(Error::unsupported(
                            "a runtime-indexed vacancy is already open in this array",
                        ));
                    }
                    if state.at(place).any(|claim| {
                        region.starts_with(&claim.path) && claim.path.len() < region.len()
                    }) {
                        return Err(Error::Violation {
                            detail: "a runtime-indexed transfer would split an intrinsic logical claim",
                            site: None,
                        });
                    }
                    let mut held = state
                        .at(place)
                        .filter(|claim| claim.path.starts_with(region))
                        .map(|claim| claim.path.clone())
                        .collect::<Vec<_>>();
                    if held.len() > 1 && !held.is_sorted() {
                        held.sort();
                    }
                    if held != expected {
                        return Err(Error::unsupported(
                            "a runtime-indexed transfer needs every element of its array to hold its claims",
                        ));
                    }
                    state.take_at(place, |claim| claim.path.starts_with(region));
                    let result = operation.result.as_structural().ok_or(Error::malformed(
                        "stable take or swap has no structural result",
                    ))?;
                    let bindings = self.fresh_result(operation.id).unwrap_or_default().to_vec();
                    validate_bindings(self.catalogues.paths(result.structural_type)?, &bindings)?;
                    for binding in bindings {
                        state.put(ClaimLocation {
                            identity: binding.claim,
                            place: result.place,
                            path: binding.path,
                        })?;
                    }
                }
                Kind::Write => {
                    let Some(open) = open else {
                        return Err(Error::unsupported(
                            "a runtime-indexed store of a claimed element needs the vacancy a take opened at the same index",
                        ));
                    };
                    state.windows.remove(open);
                }
                Kind::Read => {
                    return Err(Error::malformed(
                        "a stable read cannot copy a claimed element",
                    ));
                }
            }
        }
        let mut receipts = Vec::new();
        for (ordinal, replacement) in terminal_psi::call_structural_arguments(&operation.kind)
            .iter()
            .enumerate()
            .skip(1)
        {
            // The replacement joins the array; the re-issue below names it.
            for claim in state.take(replacement)? {
                receipts.push(CompletionReceipt {
                    claim: claim.identity,
                    argument_index: u32::try_from(ordinal)
                        .map_err(|_| Error::malformed("stable operand ordinal overflows"))?,
                    path: claim.path,
                });
            }
        }
        if receipts.len() > 1 && !receipts.is_sorted_by_key(|row| row.claim) {
            receipts.sort_by_key(|row| row.claim);
        }
        let Op::BoundaryCall {
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(Error::malformed("stable accessor requires a boundary call"));
        };
        if self.mode == Mode::Verify && completion_receipts != &receipts {
            return Err(Error::malformed(
                "stable completion receipts differ from exact replacement custody",
            ));
        }
        if !expected.is_empty() {
            let completion = self.indexed_completion(operation.id, kind, place, region, field)?;
            if kind == Kind::Take {
                let entry = (place, region.to_vec());
                if !state.windows.last().is_some_and(|last| !(*last <= entry)) {
                    state.windows.push(entry);
                } else {
                    let insert_index = state.windows.partition_point(|existing| *existing < entry);
                    state.windows.insert(insert_index, entry);
                }
            }
            for binding in &completion.claims {
                state.put(ClaimLocation {
                    identity: binding.claim,
                    place,
                    path: binding.path.clone(),
                })?;
            }
            if settled {
                let rows = &mut self.plan.loan_completions;
                let completion_key = (
                    completion.operation,
                    completion.place,
                    completion.path.as_slice(),
                );
                if rows.last().is_some_and(|last| {
                    (last.operation, last.place, last.path.as_slice()) < completion_key
                }) {
                    rows.push(completion);
                } else if let Err(position) = rows.binary_search_by(|row| {
                    (row.operation, row.place, row.path.as_slice()).cmp(&completion_key)
                }) {
                    rows.insert(position, completion);
                }
            }
        }
        if settled {
            self.plan
                .record_completion_receipts(InvocationSite::Operation(operation.id), receipts);
        }
        self.record_result(operation, state)
    }
    /// The completion row that re-issues an indexed array field's claims:
    /// none after a take, fresh names for every element after a store.
    fn indexed_completion(
        &mut self,
        operation: OperationId,
        kind: Kind,
        place: PlaceId,
        region: &[Path],
        field: IndexedField,
    ) -> Result<terminal_psi::LoanCompletion, Error> {
        let expected = self
            .catalogues
            .paths(field.structural_type)?
            .iter()
            .map(|relative| [region, relative].concat())
            .collect::<Vec<_>>();
        let claims = if self.mode == Mode::Verify {
            let row = crate::exactly_one::exactly_one(self.indexed_published.iter(), |row| {
                row.operation == operation
            })
            .ok_or(Error::malformed(
                "a runtime-indexed stable transfer has no exact array completion",
            ))?;
            if row.place != place || row.path != region || row.multiplicity != field.multiplicity {
                return Err(Error::malformed(
                    "an indexed completion differs from the stable transfer's array field",
                ));
            }
            if kind == Kind::Take {
                if !row.claims.is_empty() {
                    return Err(Error::malformed(
                        "a runtime-indexed take re-issues claims into its vacancy",
                    ));
                }
            } else {
                validate_bindings(&expected, &row.claims)?;
            }
            row.claims.clone()
        } else if kind == Kind::Take {
            Vec::new()
        } else {
            let (_, rows) = self
                .indexed_reserved
                .iter()
                .find(|(reserved, _)| *reserved == operation)
                .ok_or(Error::malformed(
                    "a runtime-indexed stable store has no reserved claim names",
                ))?;
            rows.iter()
                .map(|binding| Binding {
                    claim: binding.claim,
                    path: [region, binding.path.as_slice()].concat(),
                })
                .collect()
        };
        Ok(terminal_psi::LoanCompletion {
            operation,
            place,
            path: region.to_vec(),
            multiplicity: field.multiplicity,
            claims,
        })
    }
    #[cfg(test)]
    pub fn operation(
        &mut self,
        state: &mut ClaimsState,
        operation: &Operation,
        types: &[StructuralTypeDeclaration],
        roots: &[Option<super::Root>],
        window: Option<&(PlaceId, Vec<Path>)>,
        settled: bool,
    ) -> Result<(), Error> {
        let index = crate::descriptor_lifetimes::StructuralTypeIndex::new(types);
        self.operation_with_indices(state, operation, &index, roots, window, settled, |_| None)
    }

    pub fn operation_with_indices(
        &mut self,
        state: &mut ClaimsState,
        operation: &Operation,
        types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
        roots: &[Option<super::Root>],
        window: Option<&(PlaceId, Vec<Path>)>,
        settled: bool,
        mut fixed_index: impl FnMut(semantic_vocabulary::ValueId) -> Option<u64>,
    ) -> Result<(), Error> {
        fn resolve_argument_cow<'arg>(
            argument: &'arg StructuralArgument,
            fixed_index: &mut impl FnMut(semantic_vocabulary::ValueId) -> Option<u64>,
        ) -> std::borrow::Cow<'arg, StructuralArgument> {
            if !argument
                .path
                .iter()
                .any(|part| matches!(part, Path::RuntimeIndex { .. }))
            {
                return std::borrow::Cow::Borrowed(argument);
            }
            let path = argument
                .path
                .iter()
                .map(|part| match part {
                    Path::RuntimeIndex { index, .. } => fixed_index(*index)
                        .map(Path::FixedIndex)
                        .unwrap_or_else(|| part.clone()),
                    other => other.clone(),
                })
                .collect();
            std::borrow::Cow::Owned(StructuralArgument {
                place: argument.place,
                path,
                access: argument.access,
            })
        }
        fn resolve_path_slice(
            path: &[Path],
            fixed_index: &mut impl FnMut(semantic_vocabulary::ValueId) -> Option<u64>,
        ) -> Vec<Path> {
            path.iter()
                .map(|part| match part {
                    Path::RuntimeIndex { index, .. } => fixed_index(*index)
                        .map(Path::FixedIndex)
                        .unwrap_or_else(|| part.clone()),
                    other => other.clone(),
                })
                .collect()
        }
        let root = |place: PlaceId| {
            roots
                .get(super::index(place.get())?)
                .map(Option::as_ref)
                .ok_or_else(|| Error::malformed("claim place is outside the machine"))
        };
        // Storage reached through a reference belongs to the reference's
        // backing (`window`), not to the carrier that spells the access.
        let lent_input = |place: PlaceId| -> Result<bool, Error> {
            Ok(root(place)?.is_some_and(|root| root.parameter && root.exclusive))
        };
        let root_type = |place: PlaceId| {
            roots
                .get(super::index(place.get())?)
                .and_then(Option::as_ref)
                .map(|row| row.structural_type)
                .ok_or_else(|| Error::malformed("claim field has no exact owned carrier"))
        };
        let site = InvocationSite::Operation(operation.id);
        // Releasing an activation claim consumes exactly the one claim its
        // owned descriptor holds (resources/activation_storage.md, "Custody").
        if let Op::ReleaseActivationClaim { source, claim } = &operation.kind {
            let source = resolve_argument_cow(source, &mut fixed_index);
            let taken = state.take(source.as_ref())?;
            let [released] = taken.as_slice() else {
                return Err(Error::malformed(
                    "activation release must consume exactly one claim",
                ));
            };
            if !released.path.is_empty() {
                return Err(Error::malformed(
                    "activation release must consume its descriptor's own claim",
                ));
            }
            if self.mode == Mode::Verify && *claim != released.identity {
                return Err(Error::malformed(
                    "activation release names another claim than the one it consumes",
                ));
            }
            if settled {
                self.plan.record_released_claim(site, released.identity);
            }
            return self.record_result(operation, state);
        }
        // An admitted claim is a fresh debt of the established outcome only
        // (resources/activation_storage.md, "The bounded claim").
        if let Op::EstablishActivationClaim { .. } = &operation.kind {
            if let Some(result) = operation.result.as_structural() {
                for binding in self.fresh_result(operation.id).into_iter().flatten() {
                    state.put(ClaimLocation {
                        identity: binding.claim,
                        place: result.place,
                        path: binding.path.clone(),
                    })?;
                }
            }
            return self.record_result(operation, state);
        }
        let is_call = matches!(
            operation.kind,
            Op::Call { .. }
                | Op::CallUnit { .. }
                | Op::CallStructuralScalar { .. }
                | Op::CallStructural { .. }
                | Op::CallStructuralWithScalarArguments { .. }
                | Op::CallMachine { .. }
                | Op::BoundaryCall { .. }
        );
        if is_call {
            self.snapshot(site, state, settled);
            let mut transfers = Vec::new();
            if state.has_any() {
                let raw_arguments = terminal_psi::call_structural_arguments(&operation.kind);
                if raw_arguments
                    .iter()
                    .any(|arg| arg.access == StructuralAccess::Owned && state.has_place(arg.place))
                {
                    let call_arguments: std::borrow::Cow<'_, [StructuralArgument]> =
                        if raw_arguments.iter().any(|arg| {
                            arg.path
                                .iter()
                                .any(|part| matches!(part, Path::RuntimeIndex { .. }))
                        }) {
                            std::borrow::Cow::Owned(
                                raw_arguments
                                    .iter()
                                    .map(|arg| {
                                        resolve_argument_cow(arg, &mut fixed_index).into_owned()
                                    })
                                    .collect(),
                            )
                        } else {
                            std::borrow::Cow::Borrowed(raw_arguments)
                        };
                    transfers = state.take_call_transfers(&call_arguments)?;
                }
            }
            if matches!(operation.kind, Op::BoundaryCall { .. }) {
                let receipts = transfers
                    .iter()
                    .map(|row| CompletionReceipt {
                        claim: row.claim,
                        argument_index: row.argument_index,
                        path: row.path.clone(),
                    })
                    .collect::<Vec<_>>();
                if self.mode == Mode::Verify {
                    let Op::BoundaryCall {
                        completion_receipts,
                        ..
                    } = &operation.kind
                    else {
                        unreachable!()
                    };
                    if completion_receipts != &receipts {
                        return Err(Error::malformed(
                            "boundary completion receipts differ from exact transferred custody",
                        ));
                    }
                }
                if settled {
                    self.plan.record_completion_receipts(site, receipts);
                }
            } else {
                if self.mode == Mode::Verify && operation.kind.claim_transfers() != transfers {
                    return Err(Error::malformed(
                        "call transfers differ from exact incoming custody",
                    ));
                }
                if settled {
                    self.plan.record_call_transfers(site, transfers);
                }
            }
            let completions = &self.plan.loan_completions;
            let first = if completions.is_empty() {
                0
            } else {
                completions.partition_point(|row| row.operation < operation.id)
            };
            for completion in completions[first..]
                .iter()
                .take_while(|row| row.operation == operation.id)
            {
                // Only the borrowed region changes hands. The ordinary loan and
                // availability judgments still require an intact return.
                state.take(&StructuralArgument {
                    place: completion.place,
                    path: completion.path.clone(),
                    access: StructuralAccess::Owned,
                })?;
                for binding in &completion.claims {
                    state.put(ClaimLocation {
                        identity: binding.claim,
                        place: completion.place,
                        path: binding.path.clone(),
                    })?;
                }
            }
            if let Some(result) = operation.result.as_structural() {
                for binding in self.fresh_result(operation.id).into_iter().flatten() {
                    state.put(ClaimLocation {
                        identity: binding.claim,
                        place: result.place,
                        path: binding.path.clone(),
                    })?;
                }
            }
        } else {
            match &operation.kind {
                Op::DecomposeStructuralValue { subject } => {
                    let selected = crate::runtime_structural_path_tip(
                        types,
                        root_type(subject.place)?,
                        &subject.path,
                    )
                    .ok_or_else(|| Error::malformed("decomposition has no exact claim carrier"))?;
                    // Only the declaration's own wrapper obligation ends here.
                    // Its component claims remain at their original paths.
                    if selected.owns_linear_claim {
                        if state.at(subject.place).any(|claim| {
                            subject.path.starts_with(&claim.path) && claim.path != subject.path
                        }) {
                            return Err(Error::Violation {
                                detail: "decomposition crosses an intact logical claim",
                                site: None,
                            });
                        }
                        let retired =
                            state.take_at(subject.place, |claim| claim.path == subject.path);
                        if retired.len() != 1 {
                            return Err(Error::malformed(
                                "decomposition has no unique intrinsic wrapper claim",
                            ));
                        }
                    }
                }
                Op::MoveStructuralValue { source } | Op::TransformContent { source, .. } => {
                    if let Some(result) = operation.result.as_structural()
                        && state.has_place(source.place)
                    {
                        let source = resolve_argument_cow(source, &mut fixed_index);
                        Self::relocate(state, &source, result.place, &[])?;
                    }
                }
                Op::MoveStructuralField {
                    source,
                    path,
                    field,
                } => {
                    let Some(result) = operation.result.as_structural() else {
                        return self.finish_operation(operation, state, settled);
                    };
                    let carried = !self.catalogues.paths(result.structural_type)?.is_empty();
                    let (source, path) = match backing(*source, path, window) {
                        Some(found) => found,
                        None if carried => {
                            return Err(Error::unsupported(
                                "a claim moved through a reference has no exact backing",
                            ));
                        }
                        None => return self.finish_operation(operation, state, settled),
                    };
                    if lent_input(source)? {
                        // A move through an exclusive input brings the selected
                        // payload into this activation for the first time.
                        let bindings = self.fresh_result(operation.id).unwrap_or_default().to_vec();
                        validate_bindings(
                            self.catalogues.paths(result.structural_type)?,
                            &bindings,
                        )?;
                        for binding in bindings {
                            state.put(ClaimLocation {
                                identity: binding.claim,
                                place: result.place,
                                path: binding.path,
                            })?;
                        }
                        return self.record_result(operation, state);
                    }
                    if state.at(source).next().is_some() {
                        let selected = resolve_path_slice(
                            &super::field_path(types, root_type(source)?, path, *field)?,
                            &mut fixed_index,
                        );
                        Self::relocate(
                            state,
                            &StructuralArgument {
                                place: source,
                                path: selected,
                                access: StructuralAccess::Owned,
                            },
                            result.place,
                            &[],
                        )?;
                    }
                }
                Op::StoreStructuralField {
                    destination,
                    path,
                    field,
                    value,
                    ..
                } => {
                    let carried = state.has_claims_at(value.place);
                    let value = if carried || !state.windows.is_empty() {
                        resolve_argument_cow(value, &mut fixed_index)
                    } else {
                        std::borrow::Cow::Borrowed(value)
                    };
                    let (destination, path) = match backing(*destination, path, window) {
                        Some(found) => found,
                        None if carried => {
                            return Err(Error::unsupported(
                                "a claim stored through a reference has no exact backing",
                            ));
                        }
                        None => return self.finish_operation(operation, state, settled),
                    };
                    if lent_input(destination)? {
                        // The checked store restores the caller's storage. Its
                        // replacement claims leave this activation with it.
                        state.take(&value)?;
                        return Ok(());
                    }
                    if carried {
                        let selected = resolve_path_slice(
                            &super::field_path(types, root_type(destination)?, path, *field)?,
                            &mut fixed_index,
                        );
                        Self::relocate(state, &value, destination, &selected)?;
                    }
                }
                Op::EstablishRecord { fields } | Op::EstablishStructuralCase { fields, .. } => {
                    if let Some(result) = operation.result.as_structural() {
                        let owner = types.find(result.structural_type).ok_or_else(|| {
                            Error::malformed("claim constructor has no declared carrier")
                        })?;
                        let (case, _) = operation
                            .kind
                            .constructor_fields()
                            .expect("matched constructor");
                        let mut members =
                            terminal_psi::structural_initializer_declarations(&owner.shape, case)
                                .ok_or_else(|| {
                                Error::malformed("claim constructor has no field roster")
                            })?;
                        for field in fields {
                            let (namespace, member) = members.next().filter(|(_, member)| member.id == field.field)
                                .ok_or_else(|| Error::malformed("claim constructor field does not belong to its declared carrier"))?;
                            let RecordFieldValue::Structural(argument) = &field.value else {
                                continue;
                            };
                            if !state.has_place(argument.place) {
                                continue;
                            }
                            let mut prefix_buf =
                                [Path::Field(member.identity), Path::Field(member.identity)];
                            let prefix: &[Path] = if let Some(case_id) = namespace {
                                prefix_buf[0] = Path::Case(case_id);
                                &prefix_buf[..2]
                            } else {
                                &prefix_buf[..1]
                            };
                            let argument = resolve_argument_cow(argument, &mut fixed_index);
                            Self::relocate(state, &argument, result.place, prefix)?;
                        }
                        if members.next().is_some() {
                            return Err(Error::malformed(
                                "claim constructor field roster is incomplete",
                            ));
                        }
                        if owner.owns_linear_claim {
                            let row = self
                                .fresh_result(operation.id)
                                .and_then(|rows| rows.iter().find(|row| row.path.is_empty()))
                                .ok_or_else(|| {
                                    Error::malformed(
                                        "logical constructor has no exact intrinsic root binding",
                                    )
                                })?;
                            state.put(ClaimLocation {
                                identity: row.claim,
                                place: result.place,
                                path: Vec::new(),
                            })?;
                        }
                    }
                }
                Op::EstablishStructuralArray { elements } => {
                    if let Some(result) = operation.result.as_structural() {
                        for (index, argument) in elements.iter().enumerate() {
                            if !state.has_place(argument.place) {
                                continue;
                            }
                            let argument = resolve_argument_cow(argument, &mut fixed_index);
                            Self::relocate(
                                state,
                                &argument,
                                result.place,
                                &[Path::FixedIndex(u64::try_from(index).map_err(|_| {
                                    Error::malformed("claim array index overflows")
                                })?)],
                            )?;
                        }
                    }
                }
                Op::EstablishZeroedStructural { .. } => {
                    if let Some(result) = operation.result.as_structural()
                        && self
                            .catalogues
                            .zero_establishes_linear_claim(result.structural_type)?
                    {
                        return Err(Error::Violation {
                            detail: "implicit zero-filled storage establishes no linear claim",
                            site: None,
                        });
                    }
                }
                Op::StructuralLeafCopy { source, path } => {
                    for claim in state.at(*source) {
                        let overlaps = crate::structural_claim_paths_may_overlap(
                            types,
                            root_type(*source)?,
                            &claim.path,
                            path,
                        )
                        .ok_or_else(|| {
                            Error::malformed("claim copy has an invalid storage path")
                        })?;
                        if overlaps {
                            return Err(Error::malformed(
                                "a copy duplicates logical claim custody",
                            ));
                        }
                    }
                }
                _ => {}
            }
        }
        self.finish_operation(operation, state, settled)
    }
    fn finish_operation(
        &mut self,
        operation: &Operation,
        state: &ClaimsState,
        settled: bool,
    ) -> Result<(), Error> {
        if settled {
            self.record_result(operation, state)?;
        }
        Ok(())
    }
    pub(crate) fn select_case(
        &self,
        state: &mut ClaimsState,
        terminator: &Terminator,
        edge: EdgeId,
    ) -> Result<(), Error> {
        let Terminator::StructuralCase {
            source,
            path,
            cases,
            ..
        } = terminator
        else {
            return Ok(());
        };
        let Some(selected) = cases.iter().find(|case| case.edge == edge) else {
            return Ok(());
        };
        state.take_at(*source, |claim| {
            claim.path.starts_with(path)
                && matches!(claim.path.get(path.len()), Some(Path::Case(case)) if *case != selected.case)
        });
        Ok(())
    }
    pub fn successor(
        &mut self,
        state: &mut ClaimsState,
        machine: &TerminalMachine,
        target: BlockId,
        arguments: &[StructuralArgument],
    ) -> Result<(), Error> {
        let block = machine
            .block(&target)
            .ok_or_else(|| Error::malformed("claim successor block is absent"))?;
        let captured = arguments
            .iter()
            .zip(&block.structural_parameters)
            .map(|(argument, formal)| {
                // An owned argument may lend to a borrowed destination. That
                // attenuation preserves its owner's custody at the source.
                if formal.access == StructuralAccess::Owned {
                    state.take(argument)
                } else {
                    Ok(Vec::new())
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        for (formal, claims) in block.structural_parameters.iter().zip(captured) {
            for mut claim in claims {
                let binding = self
                    .plan
                    .block_entry_claims
                    .iter()
                    .find(|binding| binding.input == formal.place && binding.path == claim.path)
                    .ok_or_else(|| {
                        Error::malformed("claim arrival has no exact destination binding")
                    })?;
                claim.identity = binding.claim;
                claim.place = formal.place;
                state.put(claim)?;
            }
        }
        Ok(())
    }
    pub fn terminal(
        &mut self,
        state: &mut ClaimsState,
        terminator: &Terminator,
        settled: bool,
    ) -> Result<(), Error> {
        if let Terminator::InvokeNoNormal {
            edge,
            structural_arguments,
            claim_transfers,
            ..
        } = terminator
        {
            let site = InvocationSite::InvokeNoNormal(*edge);
            self.snapshot(site, state, settled);
            let mut rows = Vec::new();
            for (ordinal, argument) in structural_arguments.iter().enumerate() {
                for claim in state.take(argument)? {
                    rows.push(ClaimTransfer {
                        claim: claim.identity,
                        argument_index: u32::try_from(ordinal)
                            .map_err(|_| Error::malformed("terminal claim ordinal overflows"))?,
                        path: claim.path,
                    });
                }
            }
            if rows.len() > 1 && !rows.is_sorted_by_key(|row| row.claim) {
                rows.sort_by_key(|row| row.claim);
            }
            if self.mode == Mode::Verify && &rows != claim_transfers {
                return Err(Error::malformed(
                    "terminal call claim rows differ from actual custody",
                ));
            }
            if settled {
                self.plan.record_call_transfers(site, rows);
            }
        }
        if let Terminator::ExternalCompletion {
            edge,
            structural_arguments,
            ..
        } = terminator
        {
            self.snapshot(InvocationSite::ExternalCompletion(*edge), state, settled);
            for argument in structural_arguments {
                if !state.take(argument)?.is_empty() {
                    return Err(Error::unsupported(
                        "external completion with owned claims needs its declared custody handoff",
                    ));
                }
            }
        }
        if let Terminator::ReturnStructural {
            edge,
            source,
            returned_claims,
            ..
        } = terminator
        {
            let returned = state
                .take(&StructuralArgument::whole(*source, StructuralAccess::Owned))?
                .into_iter()
                .map(|claim| Binding {
                    claim: claim.identity,
                    path: claim.path,
                })
                .collect::<Vec<_>>();
            if self.mode == Mode::Verify && returned != *returned_claims {
                return Err(Error::malformed(
                    "return claims differ from actual returned custody",
                ));
            }
            if settled {
                let position = self
                    .plan
                    .returned_claims
                    .binary_search_by_key(edge, |row| row.edge)
                    .map_err(|_| Error::malformed("claim return names an undeclared edge"))?;
                self.plan.returned_claims[position].bindings = Some(returned);
            }
        }
        Ok(())
    }
    pub fn cleanup(
        &mut self,
        state: &mut ClaimsState,
        edge: EdgeId,
        actions: &[TerminalAffineCleanupAction],
        settled: bool,
    ) -> Result<(), Error> {
        for (ordinal, action) in actions.iter().enumerate() {
            if let TerminalAffineCleanupAction::DiscardRoot(place) = action {
                if self.disposable_type_parameters.binary_search(place).is_ok() {
                    let _ = state.take_at(*place, |claim| claim.path.is_empty());
                }
                continue;
            }
            if let TerminalAffineCleanupAction::DiscardResidual(discard) = action {
                if terminal_psi::find_structural_type(
                    self.catalogues.declarations(),
                    discard.structural_type,
                )
                .is_some_and(is_disposable_type_parameter)
                {
                    let _ = state.take_at(discard.place, |claim| claim.path == discard.path);
                }
                continue;
            }
            let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action else {
                continue;
            };
            let site = InvocationSite::Cleanup {
                edge,
                action_ordinal: u32::try_from(ordinal)
                    .map_err(|_| Error::malformed("cleanup claim ordinal overflows"))?,
            };
            self.snapshot(site, state, settled);
            let mut transfers = state
                .take(&cleanup.subject)?
                .into_iter()
                .map(|claim| ClaimTransfer {
                    claim: claim.identity,
                    argument_index: 0,
                    path: claim.path,
                })
                .collect::<Vec<_>>();
            if transfers.len() > 1 && !transfers.is_sorted_by_key(|row| row.claim) {
                transfers.sort_by_key(|row| row.claim);
            }
            if self.mode == Mode::Verify && transfers != cleanup.claim_transfers {
                return Err(Error::malformed(
                    "cleanup transfers differ from exact incoming custody",
                ));
            }
            if settled {
                self.plan.record_call_transfers(site, transfers);
            }
        }
        Ok(())
    }
    pub(crate) fn unreachable_block(&mut self, block: &terminal_psi::Block) {
        for operation in &block.operations {
            if let Ok(position) = self
                .fresh_results
                .binary_search_by_key(&operation.id, |row| row.operation)
            {
                self.plan.operation_results[position]
                    .bindings
                    .clone_from(&self.fresh_results[position].bindings);
            }
            if matches!(
                operation.kind,
                Op::Call { .. }
                    | Op::CallUnit { .. }
                    | Op::CallStructuralScalar { .. }
                    | Op::CallStructural { .. }
                    | Op::CallStructuralWithScalarArguments { .. }
                    | Op::CallMachine { .. }
                    | Op::BoundaryCall { .. }
            ) {
                self.plan
                    .mark_unreachable(InvocationSite::Operation(operation.id));
            }
        }
        match &block.terminator {
            Terminator::InvokeNoNormal { edge, .. } => {
                self.plan
                    .mark_unreachable(InvocationSite::InvokeNoNormal(*edge));
            }
            Terminator::ExternalCompletion { edge, .. } => {
                self.plan
                    .mark_unreachable(InvocationSite::ExternalCompletion(*edge));
            }
            _ => {}
        }
        for (edge, actions) in block.terminator.cleanup_rosters() {
            for (ordinal, action) in actions.iter().enumerate() {
                if matches!(action, TerminalAffineCleanupAction::InvokeOwned(_))
                    && let Ok(action_ordinal) = u32::try_from(ordinal)
                {
                    self.plan.mark_unreachable(InvocationSite::Cleanup {
                        edge,
                        action_ordinal,
                    });
                }
            }
        }
    }
    pub fn finish(mut self, machine: &TerminalMachine) -> Result<ClaimsPlan, Error> {
        self.verify_catalogues(machine)?;
        if self
            .indexed_published
            .iter()
            .any(|row| !self.plan.loan_completions.contains(row))
        {
            return Err(Error::malformed(
                "an indexed completion has no runtime-indexed stable transfer",
            ));
        }
        Ok(self.plan)
    }
    fn verify_catalogues(&mut self, machine: &TerminalMachine) -> Result<(), Error> {
        if let Some(result) = machine.result.structural() {
            let paths = self.catalogues.paths(result.structural_type)?;
            let returns = self
                .plan
                .returned_claims
                .iter()
                .filter_map(|row| row.bindings.as_deref());
            if !crate::result_claim_paths_match_returns(paths, returns) {
                return Err(Error::malformed(
                    "normal result claim paths differ from the guarded declared result type",
                ));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod claims_plan_table_tests {
    use super::*;

    #[test]
    fn claims_plan_site_tables_preserve_sorted_lookup_and_overwrite() {
        let mut plan = ClaimsPlan::default();
        let op1 = InvocationSite::Operation(OperationId::new(1).expect("nonzero op"));
        let op5 = InvocationSite::Operation(OperationId::new(5).expect("nonzero op"));
        let op3 = InvocationSite::Operation(OperationId::new(3).expect("nonzero op"));
        let missing = InvocationSite::Operation(OperationId::new(9).expect("nonzero op"));

        let c1 = ClaimId::new(10).expect("nonzero claim");
        let c2 = ClaimId::new(20).expect("nonzero claim");
        let t1 = ClaimTransfer {
            claim: c1,
            argument_index: 0,
            path: Vec::new(),
        };
        let t2 = ClaimTransfer {
            claim: c2,
            argument_index: 1,
            path: Vec::new(),
        };
        plan.record_call_transfers(op1, vec![t1.clone()]);
        plan.record_call_transfers(op5, vec![t2.clone()]);
        plan.record_call_transfers(op3, vec![t1.clone(), t2.clone()]);
        plan.record_call_transfers(op1, vec![t2.clone()]);

        assert_eq!(plan.call_transfers.len(), 3);
        assert_eq!(plan.call_transfers_at(op1), Some(std::slice::from_ref(&t2)));
        assert_eq!(plan.call_transfers_at(op3), Some(&[t1, t2][..]));
        assert_eq!(plan.call_transfers_at(missing), None);

        let r1 = CompletionReceipt {
            claim: c1,
            argument_index: 0,
            path: Vec::new(),
        };
        let r2 = CompletionReceipt {
            claim: c2,
            argument_index: 2,
            path: Vec::new(),
        };
        plan.record_completion_receipts(op5, vec![r1.clone()]);
        plan.record_completion_receipts(op1, vec![r2.clone()]);
        plan.record_completion_receipts(op5, vec![r2.clone()]);

        assert_eq!(plan.completion_receipts.len(), 2);
        assert_eq!(
            plan.completion_receipts_at(op1),
            Some(std::slice::from_ref(&r2))
        );
        assert_eq!(
            plan.completion_receipts_at(op5),
            Some(std::slice::from_ref(&r2))
        );
        assert_eq!(plan.completion_receipts_at(missing), None);
    }

    #[test]
    fn claims_plan_site_tables_promote_past_inline_threshold() {
        let mut plan = ClaimsPlan::default();
        for raw_id in (1u64..=32u64).rev() {
            let site = InvocationSite::Operation(OperationId::new(raw_id).expect("nonzero op"));
            let claim = ClaimId::new(raw_id).expect("nonzero claim");
            plan.record_call_transfers(
                site,
                vec![ClaimTransfer {
                    claim,
                    argument_index: u32::try_from(raw_id).unwrap(),
                    path: Vec::new(),
                }],
            );
            plan.record_frontier(site, Vec::new());
            plan.record_released_claim(site, claim);
            plan.mark_unreachable(site);
        }
        assert!(plan.call_transfers.slots.is_some());
        assert!(plan.frontiers.slots.is_some());
        assert!(plan.released_claims.slots.is_some());
        assert!(plan.unreachable.slots.is_some());
        for raw_id in 1u64..=32u64 {
            let site = InvocationSite::Operation(OperationId::new(raw_id).expect("nonzero op"));
            let rows = plan.call_transfers_at(site).expect("site present");
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0].argument_index, u32::try_from(raw_id).unwrap());
            assert!(plan.call_frontier(site).is_some());
            assert_eq!(
                plan.released_claim_at(site),
                Some(ClaimId::new(raw_id).expect("nonzero claim"))
            );
            assert!(plan.call_is_unreachable(site));
        }
        let absent = InvocationSite::Operation(OperationId::new(99).expect("nonzero op"));
        assert_eq!(plan.call_transfers_at(absent), None);
        assert_eq!(plan.call_frontier(absent), None);
        assert_eq!(plan.released_claim_at(absent), None);
        assert!(!plan.call_is_unreachable(absent));
    }

    #[test]
    fn resident_claims_use_roster_slots_and_reuse_words_after_errors() {
        let claim = |raw| ClaimId::new(raw).unwrap();
        let sparse = claim(u64::MAX);
        let place = PlaceId::new(1).unwrap();
        let mut state = ClaimsState {
            claim_ids: (1..=64).map(claim).chain([claim(256), sparse]).collect(),
            place_ids: Arc::from([place]),
            claims: vec![None; 66],
            ..Default::default()
        };
        let mut words = Box::default();
        let installed = [claim(1), claim(64), claim(256), sparse];
        state
            .check_resident_claims([].into_iter(), &mut words)
            .unwrap();
        assert!(words.is_empty());
        state
            .check_resident_claims(installed.into_iter(), &mut words)
            .unwrap();
        assert_eq!(words.len(), 2);
        let storage = words.as_ptr();
        state
            .put(ClaimLocation {
                identity: sparse,
                place,
                path: Vec::new(),
            })
            .unwrap();
        assert!(matches!(
            state.check_resident_claims(installed.into_iter(), &mut words),
            Err(Error::Malformed {
                detail: "a logical claim is live in both resident and local storage",
                ..
            })
        ));
        assert!(matches!(
            state.check_resident_claims([sparse, claim(256), sparse].into_iter(), &mut words),
            Err(Error::Malformed {
                detail: "two resident fields hold the same logical claim",
                ..
            })
        ));
        assert!(
            state
                .check_resident_claims([claim(65)].into_iter(), &mut words)
                .is_err()
        );
        state.retire_assembly_disposed(place);
        state
            .check_resident_claims(installed.into_iter(), &mut words)
            .unwrap();
        assert_eq!(storage, words.as_ptr());
    }

    #[test]
    fn seen_claim_ids_handles_dense_word_boundaries_and_sparse_overflow() {
        let mut seen = SeenClaimIds::default();
        for raw_id in [1u64, 64, 65, 128, 129, 65_536] {
            let id = ClaimId::new(raw_id).expect("nonzero claim");
            assert!(seen.insert(id));
            assert!(!seen.insert(id));
        }
        for offset in (0u64..32).rev() {
            let id = ClaimId::new(100_000 + offset * 13).expect("nonzero claim");
            assert!(seen.insert(id));
            assert!(!seen.insert(id));
        }
        for offset in 0u64..32 {
            let id = ClaimId::new(100_000 + offset * 13).expect("nonzero claim");
            assert!(!seen.insert(id));
        }
    }
}
