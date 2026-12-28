// Live claim frontier state, meet, transfer, and relocation.

use super::*;

impl ClaimsState {
    pub(super) fn new(
        machine: &TerminalMachine,
        mut claim_ids: Vec<ClaimId>,
    ) -> Result<Self, Error> {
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
    pub(in crate::storage::plain_affine) fn live(
        &self,
    ) -> impl Iterator<Item = &Arc<ClaimLocation>> {
        let slice = if self.place_claims.is_empty() {
            &[][..]
        } else {
            self.claims.as_slice()
        };
        slice.iter().flatten()
    }
    #[inline]
    pub(super) fn has_any(&self) -> bool {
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
    pub(super) fn has_claims_at(&self, place: PlaceId) -> bool {
        if self.place_claims.is_empty() {
            return false;
        }
        self.find_place_slot(place)
            .is_some_and(|position| !self.place_claim_range(position).is_empty())
    }
    #[inline]
    pub(super) fn has_place(&self, place: PlaceId) -> bool {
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
        let place_claim_count = self.place_claims.len();
        let start_index = if place_claim_count <= 8 {
            let mut claim_index = 0;
            while claim_index < place_claim_count
                && self.place_claims[claim_index].place_slot < target_place
            {
                claim_index += 1;
            }
            claim_index
        } else {
            self.place_claims
                .partition_point(|entry| entry.place_slot < target_place)
        };
        let mut end_index = start_index;
        while end_index < place_claim_count
            && self.place_claims[end_index].place_slot == target_place
        {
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
    pub(super) fn at(&self, place: PlaceId) -> impl Iterator<Item = &ClaimLocation> {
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
    pub(in crate::storage::plain_affine) fn clear(&mut self) {
        if !self.claim_ids.is_empty() {
            self.claim_ids = Arc::from([]);
        }
        if !self.place_ids.is_empty() {
            self.place_ids = Arc::from([]);
        }
        self.claims.clear();
        self.place_claims.clear();
        self.windows.clear();
    }

    #[inline]
    pub(in crate::storage::plain_affine) fn is_default_empty(&self) -> bool {
        self.claim_ids.is_empty()
            && self.place_ids.is_empty()
            && self.claims.is_empty()
            && self.place_claims.is_empty()
            && self.windows.is_empty()
    }

    pub(in crate::storage::plain_affine) fn copy_from(&mut self, other: &Self) {
        if other.is_default_empty() {
            self.clear();
            return;
        }
        if !Arc::ptr_eq(&self.claim_ids, &other.claim_ids) {
            self.claim_ids = Arc::clone(&other.claim_ids);
        }
        if !Arc::ptr_eq(&self.place_ids, &other.place_ids) {
            self.place_ids = Arc::clone(&other.place_ids);
        }
        self.claims.clone_from(&other.claims);
        self.place_claims.clone_from(&other.place_claims);
        self.windows.clone_from(&other.windows);
    }

    pub(in crate::storage::plain_affine) fn verify_agrees(
        &self,
        other: &Self,
    ) -> Result<(), Error> {
        if self != other {
            return Err(Error::unsupported(
                "arrivals disagree on their exact logical claim frontier",
            ));
        }
        Ok(())
    }
    /// The entry claim must still occupy the subject when its wrapper opens.
    pub(in crate::storage::plain_affine) fn original_content_at(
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

    pub(super) fn take_at(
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
    pub(super) fn take(
        &mut self,
        argument: &StructuralArgument,
    ) -> Result<Vec<ClaimLocation>, Error> {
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
    pub(in crate::storage::plain_affine) fn retire_assembly_disposed(&mut self, place: PlaceId) {
        let _ = self.take_at(place, |claim| claim.path.is_empty());
    }
    /// The vacancy's index is a runtime value, so no element of its array has
    /// a known claim until the same-index store closes it.
    pub(super) fn outside_windows(&self, place: PlaceId, path: &[Path]) -> Result<(), Error> {
        if self.windows.iter().any(|(window, region)| {
            *window == place && (region.starts_with(path) || path.starts_with(region))
        }) {
            return Err(Error::unsupported(
                "an array with a runtime-indexed vacancy has no exact element claims until the same-index store refills it",
            ));
        }
        Ok(())
    }
    pub(in crate::storage::plain_affine) fn require_empty_return(&self) -> Result<(), Error> {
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

    pub(in crate::storage::plain_affine) fn check_resident_claims(
        &self,
        installed: impl Iterator<Item = ClaimId>,
        words: &mut Arc<[u64]>,
    ) -> Result<(), Error> {
        let mut installed = installed.peekable();
        if installed.peek().is_none() {
            return Ok(());
        }
        // Slots are dense even when published claim identities are sparse.
        let word_count = self.claim_ids.len().div_ceil(64);
        if words.len() == word_count {
            Arc::get_mut(words)
                .expect("resident_claim_words uniquely owned")
                .fill(0);
        } else {
            *words = Arc::from(vec![0; word_count]);
        }
        let words = Arc::get_mut(words).expect("resident_claim_words uniquely owned");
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

    pub(super) fn put(&mut self, claim: ClaimLocation) -> Result<(), Error> {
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
    pub(super) fn under(&self, place: PlaceId) -> Vec<Binding> {
        self.at(place)
            .map(|claim| Binding {
                claim: claim.identity,
                path: Arc::from(claim.path.as_slice()),
            })
            .collect()
    }
    /// Like [`Self::under`], reusing canonical `Arc<[Path]>` slices from the
    /// module's `SharedClaimCatalogue` so published `StructuralResultClaimBinding`
    /// rows share path allocations across the entire module.
    pub(super) fn under_interned(&self, place: PlaceId, catalogue: &[Arc<[Path]>]) -> Vec<Binding> {
        self.at(place)
            .map(|claim| {
                let target = claim.path.as_slice();
                let shared = catalogue
                    .binary_search_by(|candidate| candidate.as_ref().cmp(target))
                    .ok()
                    .map(|index| Arc::clone(&catalogue[index]))
                    .or_else(|| {
                        catalogue
                            .iter()
                            .find(|candidate| candidate.as_ref() == target)
                            .map(Arc::clone)
                    })
                    .unwrap_or_else(|| Arc::from(target));
                Binding {
                    claim: claim.identity,
                    path: shared,
                }
            })
            .collect()
    }
    /// Relocate all claims under `argument` directly into `destination` under
    /// `prefix` without cloning unrelated claims or running per-claim O(K^2)
    /// overlap checks and repeated `Vec::insert` shifts.
    pub(super) fn relocate_from(
        &mut self,
        argument: &StructuralArgument,
        destination: PlaceId,
        prefix: &[Path],
    ) -> Result<(), Error> {
        if argument.access != StructuralAccess::Owned || !self.has_any() {
            return Ok(());
        }
        let source_slot = self.find_place_slot(argument.place);
        let source_range = source_slot
            .map(|slot| self.place_claim_range(slot))
            .unwrap_or(0..0);
        let has_window = !self.windows.is_empty()
            && self
                .windows
                .iter()
                .any(|(window, _)| *window == argument.place);
        if source_range.is_empty() && !has_window {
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
        let Some(source_slot) = source_slot else {
            return Ok(());
        };
        if source_range.is_empty() {
            return Ok(());
        }
        if argument.place == destination {
            let mut moved =
                self.take_at_slot(source_slot, |claim| claim.path.starts_with(&argument.path));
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
        let destination_slot = self
            .find_place_slot(destination)
            .ok_or_else(|| Error::malformed("claim transport names an undeclared place"))?;
        // Validate split-claim violation before mutating state.
        if !argument.path.is_empty() {
            for entry in &self.place_claims[source_range.clone()] {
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
        let destination_range = self.place_claim_range(destination_slot);
        let argument_path_length = argument.path.len();
        let whole_move = argument_path_length == 0;
        let prefix_may_overlap = !destination_range.is_empty()
            && self.place_claims[destination_range.clone()]
                .iter()
                .any(|entry| {
                    let held = self.claims[entry.claim_slot as usize]
                        .as_deref()
                        .expect("place slots name live claims");
                    held.path.starts_with(prefix) || prefix.starts_with(&held.path)
                });
        // Check destination windows and overlap before any mutation so errors fail closed.
        let mut any_moved = false;
        for entry in &self.place_claims[source_range.clone()] {
            let claim = self.claims[entry.claim_slot as usize]
                .as_deref()
                .expect("place slots name live claims");
            if !whole_move && !claim.path.starts_with(&argument.path) {
                continue;
            }
            any_moved = true;
            if !self.windows.is_empty() {
                if prefix_may_overlap || !prefix.is_empty() || argument_path_length > 0 {
                    let mut new_path = Vec::with_capacity(
                        prefix.len() + (claim.path.len() - argument_path_length),
                    );
                    new_path.extend_from_slice(prefix);
                    new_path.extend_from_slice(&claim.path[argument_path_length..]);
                    self.outside_windows(destination, &new_path)?;
                } else {
                    self.outside_windows(destination, &claim.path)?;
                }
            }
            if prefix_may_overlap {
                let suffix = &claim.path[argument_path_length..];
                for destination_entry in &self.place_claims[destination_range.clone()] {
                    let held = self.claims[destination_entry.claim_slot as usize]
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
        let dst_place_u32 = destination_slot as u32;
        for entry in &mut self.place_claims[source_range] {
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
            if argument_path_length > 0 {
                claim.path.drain(..argument_path_length);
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
    pub(super) fn take_call_transfers(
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
