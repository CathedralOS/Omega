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
        let bit_words = claim_ids.len().div_ceil(64);
        Ok(Self {
            claim_ids: claim_ids.into(),
            place_ids: place_ids.into(),
            live_claim_bits: vec![0u64; bit_words].into_boxed_slice(),
            live: Vec::new(),
            windows: Vec::new(),
        })
    }
    pub(in crate::storage::plain_affine) fn live(
        &self,
    ) -> impl Iterator<Item = &Arc<ClaimLocation>> {
        self.live.iter().map(|entry| &entry.location)
    }
    #[inline]
    pub(super) fn has_any(&self) -> bool {
        !self.live.is_empty() || !self.windows.is_empty()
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
        if self.live.is_empty() {
            return false;
        }
        self.find_place_slot(place)
            .is_some_and(|position| !self.place_claim_range(position).is_empty())
    }
    #[inline]
    pub(super) fn has_place(&self, place: PlaceId) -> bool {
        if !self.live.is_empty()
            && self
                .find_place_slot(place)
                .is_some_and(|position| !self.place_claim_range(position).is_empty())
        {
            return true;
        }
        !self.windows.is_empty() && self.windows.iter().any(|(window, _)| *window == place)
    }
    fn place_claim_range(&self, place_slot: usize) -> std::ops::Range<usize> {
        if self.live.is_empty() {
            return 0..0;
        }
        let target_place = place_slot as u32;
        let live_count = self.live.len();
        let start_index = if live_count <= 8 {
            let mut claim_index = 0;
            while claim_index < live_count && self.live[claim_index].place_slot < target_place {
                claim_index += 1;
            }
            claim_index
        } else {
            self.live
                .partition_point(|entry| entry.place_slot < target_place)
        };
        let end_index = start_index
            + self.live[start_index..].partition_point(|entry| entry.place_slot == target_place);
        start_index..end_index
    }
    fn at_slot(&self, position: usize) -> impl Iterator<Item = &ClaimLocation> {
        let range = self.place_claim_range(position);
        self.live[range].iter().map(|entry| entry.location.as_ref())
    }
    pub(super) fn at(&self, place: PlaceId) -> impl Iterator<Item = &ClaimLocation> {
        let range = if self.live.is_empty() {
            0..0
        } else {
            self.find_place_slot(place)
                .map(|position| self.place_claim_range(position))
                .unwrap_or(0..0)
        };
        self.live[range].iter().map(|entry| entry.location.as_ref())
    }
    pub(in crate::storage::plain_affine) fn clear(&mut self) {
        if !self.claim_ids.is_empty() {
            self.claim_ids = Arc::from([]);
        }
        if !self.place_ids.is_empty() {
            self.place_ids = Arc::from([]);
        }
        if !self.live_claim_bits.is_empty() {
            self.live_claim_bits = Box::default();
        }
        self.live.clear();
        self.windows.clear();
    }

    #[inline]
    fn is_claim_live(&self, slot: usize) -> bool {
        self.live_claim_bits
            .get(slot >> 6)
            .is_some_and(|word| (word & (1u64 << (slot & 63))) != 0)
    }

    #[inline]
    fn set_claim_live(&mut self, slot: usize) {
        let word_index = slot >> 6;
        if word_index >= self.live_claim_bits.len() {
            let mut grown = self.live_claim_bits.to_vec();
            grown.resize(word_index + 1, 0);
            self.live_claim_bits = grown.into_boxed_slice();
        }
        self.live_claim_bits[word_index] |= 1u64 << (slot & 63);
    }

    #[inline]
    pub(in crate::storage::plain_affine) fn is_default_empty(&self) -> bool {
        self.claim_ids.is_empty()
            && self.place_ids.is_empty()
            && self.live.is_empty()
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
        if self.live_claim_bits.len() == other.live_claim_bits.len() {
            self.live_claim_bits.copy_from_slice(&other.live_claim_bits);
        } else {
            self.live_claim_bits = other.live_claim_bits.clone();
        }
        self.live.clone_from(&other.live);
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
        let mut match_count = 0usize;
        for entry in &self.live[range.clone()] {
            if selected(&entry.location) {
                match_count += 1;
            }
        }
        if match_count == 0 {
            return Vec::new();
        }
        if match_count == range.len() {
            let mut moved = Vec::with_capacity(match_count);
            for entry in self.live.drain(range) {
                if let Some(word) = self
                    .live_claim_bits
                    .get_mut((entry.claim_slot as usize) >> 6)
                {
                    *word &= !(1u64 << ((entry.claim_slot as usize) & 63));
                }
                moved.push(
                    Arc::try_unwrap(entry.location).unwrap_or_else(|shared| (*shared).clone()),
                );
            }
            return moved;
        }
        let mut moved = Vec::with_capacity(match_count);
        let mut kept = Vec::with_capacity(range.len() - match_count);
        for entry in self.live.drain(range.clone()) {
            if selected(&entry.location) {
                if let Some(word) = self
                    .live_claim_bits
                    .get_mut((entry.claim_slot as usize) >> 6)
                {
                    *word &= !(1u64 << ((entry.claim_slot as usize) & 63));
                }
                moved.push(
                    Arc::try_unwrap(entry.location).unwrap_or_else(|shared| (*shared).clone()),
                );
            } else {
                kept.push(entry);
            }
        }
        let tail_len = self.live.len() - range.start;
        self.live.extend(kept);
        if tail_len > 0 {
            self.live[range.start..].rotate_left(tail_len);
        }
        moved
    }

    pub(super) fn select_case(
        &mut self,
        source: PlaceId,
        path: &[Path],
        selected: semantic_vocabulary::StructuralCaseId,
    ) {
        self.take_at(source, |claim| {
            claim.path.starts_with(path)
                && matches!(claim.path.get(path.len()), Some(Path::Case(case)) if *case != selected)
        });
    }

    pub(super) fn take_at(
        &mut self,
        place: PlaceId,
        selected: impl Fn(&ClaimLocation) -> bool,
    ) -> Vec<ClaimLocation> {
        if self.live.is_empty() {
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
            || (self.live.is_empty() && self.windows.is_empty())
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
        if !self.live.is_empty() {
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
        }
        // Duplicate residents take precedence over a local overlap.
        if self.live.iter().any(|entry| {
            let slot = entry.claim_slot as usize;
            (words[slot / 64] & (1u64 << (slot % 64))) != 0
        }) {
            return Err(Error::malformed(
                "a logical claim is live in both resident and local storage",
            ));
        }
        Ok(())
    }

    pub(super) fn put(&mut self, claim: ClaimLocation) -> Result<(), Error> {
        let slot = self.claim_slot(claim.identity)?;
        let claim_slot = slot as u32;
        if self.is_claim_live(slot) {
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
        let place_slot = place as u32;
        let entry = LiveClaim {
            place_slot,
            claim_slot,
            location: Arc::new(claim),
        };
        if self.live.is_empty() || {
            let last = &self.live[self.live.len() - 1];
            (last.place_slot, last.claim_slot) < (place_slot, claim_slot)
        } {
            self.live.push(entry);
        } else {
            let insert_index = self
                .live
                .binary_search_by_key(&(place_slot, claim_slot), |candidate| {
                    (candidate.place_slot, candidate.claim_slot)
                })
                .expect_err("an absent claim has no live place slot");
            self.live.push(entry);
            self.live[insert_index..].rotate_right(1);
        }
        self.set_claim_live(slot);
        Ok(())
    }
    /// Insert a batch of claims with the exact same duplicate, window, and
    /// prefix-overlap checks as repeated `put`, in O((N + M) log(N + M)) time
    /// (O(N + M) when paths are already lexicographically sorted) instead of O(K^2).
    pub(super) fn put_batch(
        &mut self,
        claims: impl IntoIterator<Item = ClaimLocation>,
    ) -> Result<(), Error> {
        let incoming: Vec<ClaimLocation> = claims.into_iter().collect();
        if incoming.is_empty() {
            return Ok(());
        }
        if incoming.len() == 1 {
            return self.put(incoming.into_iter().next().expect("single incoming claim"));
        }
        let mut batch_bits = vec![0u64; self.claim_ids.len().div_ceil(64)];
        let mut resolved: Vec<(u32, u32)> = Vec::with_capacity(incoming.len());
        let mut same_place = true;
        let mut first_place = u32::MAX;
        for claim in &incoming {
            let slot = self.claim_slot(claim.identity)?;
            if self.is_claim_live(slot) || (batch_bits[slot >> 6] & (1u64 << (slot & 63))) != 0 {
                return Err(Error::malformed(
                    "claim transport duplicates a live identity",
                ));
            }
            batch_bits[slot >> 6] |= 1u64 << (slot & 63);
            self.outside_windows(claim.place, &claim.path)?;
            let place = self
                .find_place_slot(claim.place)
                .ok_or_else(|| Error::malformed("claim transport names an undeclared place"))?;
            let place_slot = place as u32;
            if first_place == u32::MAX {
                first_place = place_slot;
            } else if first_place != place_slot {
                same_place = false;
            }
            resolved.push((place_slot, slot as u32));
        }
        // Two paths share a prefix iff some adjacent pair in sorted order does.
        let check_place_paths = |paths: &mut Vec<&[Path]>| -> Result<(), Error> {
            if paths.len() > 1 {
                if !paths.is_sorted() {
                    paths.sort_unstable();
                }
                if paths.windows(2).any(|pair| pair[1].starts_with(pair[0])) {
                    return Err(Error::malformed("claim transport overlaps an owned path"));
                }
            }
            Ok(())
        };
        if same_place {
            let existing = self.place_claim_range(first_place as usize);
            let mut paths: Vec<&[Path]> = Vec::with_capacity(existing.len() + incoming.len());
            for entry in &self.live[existing] {
                paths.push(entry.location.path.as_slice());
            }
            for claim in &incoming {
                paths.push(claim.path.as_slice());
            }
            check_place_paths(&mut paths)?;
        } else {
            let mut by_place: Vec<(u32, usize)> = resolved
                .iter()
                .enumerate()
                .map(|(idx, &(place_slot, _))| (place_slot, idx))
                .collect();
            by_place.sort_unstable_by_key(|&(place_slot, _)| place_slot);
            let mut paths: Vec<&[Path]> = Vec::new();
            let mut cursor = 0;
            while cursor < by_place.len() {
                let place_slot = by_place[cursor].0;
                let mut end = cursor + 1;
                while end < by_place.len() && by_place[end].0 == place_slot {
                    end += 1;
                }
                let existing = self.place_claim_range(place_slot as usize);
                paths.clear();
                paths.reserve(existing.len() + (end - cursor));
                for entry in &self.live[existing] {
                    paths.push(entry.location.path.as_slice());
                }
                for &(_, idx) in &by_place[cursor..end] {
                    paths.push(incoming[idx].path.as_slice());
                }
                check_place_paths(&mut paths)?;
                cursor = end;
            }
        }
        self.live.reserve(incoming.len());
        for (claim, (place_slot, claim_slot)) in incoming.into_iter().zip(resolved) {
            self.set_claim_live(claim_slot as usize);
            self.live.push(LiveClaim {
                place_slot,
                claim_slot,
                location: Arc::new(claim),
            });
        }
        if self.live.len() > 1
            && !self
                .live
                .is_sorted_by_key(|entry| (entry.place_slot, entry.claim_slot))
        {
            self.live
                .sort_unstable_by_key(|entry| (entry.place_slot, entry.claim_slot));
        }
        Ok(())
    }
    /// Exact zero-allocation verification of published operation result bindings
    /// against live claims at `place`.
    pub(super) fn matches_bindings(&self, place: PlaceId, expected: &[Binding]) -> bool {
        let range = if self.live.is_empty() {
            0..0
        } else {
            self.find_place_slot(place)
                .map(|position| self.place_claim_range(position))
                .unwrap_or(0..0)
        };
        let slice = &self.live[range];
        slice.len() == expected.len()
            && slice.iter().zip(expected).all(|(live, binding)| {
                live.location.identity == binding.claim
                    && live.location.path.as_slice() == binding.path.as_ref()
            })
    }
    /// Returns the first live claim identity under `value` without allocating.
    pub(super) fn first_claim_under(&self, value: &StructuralArgument) -> Option<ClaimId> {
        self.at(value.place).find_map(|claim| {
            claim
                .path
                .starts_with(value.path.as_slice())
                .then_some(claim.identity)
        })
    }

    /// A move can change the place and strip the enclosing field prefix. It
    /// cannot change a claim's identity or its path within that field.
    pub(super) fn matches_entry_projection(
        &self,
        value: &StructuralArgument,
        entries: &[EntryClaim],
        expected: &[Arc<[Path]>],
    ) -> bool {
        let Some(first_identity) = self.first_claim_under(value) else {
            return false;
        };
        let Some(origin) = entries.iter().find(|row| row.claim == first_identity) else {
            return false;
        };
        let origin_input = origin.input;
        self.matches_origin_projection(
            value,
            expected,
            entries
                .iter()
                .filter(move |row| row.input == origin_input)
                .map(|row| (row.claim, row.path.as_ref())),
        )
    }

    /// Verifies that live claims under `value` match an intact projection of
    /// one guarded-catalogue binding slice (from a call result, exclusive-borrow
    /// move, or loan completion), even after relocation or field projection.
    pub(super) fn matches_binding_projection(
        &self,
        value: &StructuralArgument,
        bindings: &[Binding],
        expected: &[Arc<[Path]>],
    ) -> bool {
        self.matches_origin_projection(
            value,
            expected,
            bindings.iter().map(|row| (row.claim, row.path.as_ref())),
        )
    }

    fn matches_origin_projection<'origin>(
        &self,
        value: &StructuralArgument,
        expected: &[Arc<[Path]>],
        origin_rows: impl Iterator<Item = (ClaimId, &'origin [Path])> + Clone,
    ) -> bool {
        let mut live = self.at(value.place).filter_map(|claim| {
            claim
                .path
                .strip_prefix(value.path.as_slice())
                .map(|path| (claim.identity, path))
        });
        let Some((first_identity, first_relative)) = live.next() else {
            return false;
        };
        let Some((_, origin_path)) = origin_rows
            .clone()
            .find(|&(claim, _)| claim == first_identity)
        else {
            return false;
        };
        let Some(prefix) = origin_path.strip_suffix(first_relative) else {
            return false;
        };
        let live_matches_origin = |identity: ClaimId, relative: &[Path]| {
            expected
                .iter()
                .any(|candidate| candidate.as_ref() == relative)
                && origin_rows.clone().any(|(row_claim, row_path)| {
                    row_claim == identity
                        && row_path
                            .strip_prefix(prefix)
                            .is_some_and(|stripped| stripped == relative)
                })
        };
        if !live_matches_origin(first_identity, first_relative) {
            return false;
        }
        let mut live_count = 1usize;
        for (identity, relative) in live {
            if !live_matches_origin(identity, relative) {
                return false;
            }
            live_count += 1;
        }
        let origin_count = origin_rows
            .clone()
            .filter(|&(_, row_path)| row_path.strip_prefix(prefix).is_some())
            .count();
        if live_count != expected.len() || origin_count != expected.len() {
            return false;
        }
        expected.iter().all(|candidate| {
            self.at(value.place).any(|claim| {
                claim
                    .path
                    .strip_prefix(value.path.as_slice())
                    .is_some_and(|relative| relative == candidate.as_ref())
            })
        })
    }

    /// Collects live claim bindings at `place`, reusing canonical `Arc<[Path]>` slices from the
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
                if !prefix.is_empty() {
                    let mut path = Vec::with_capacity(prefix.len() + claim.path.len());
                    path.extend_from_slice(prefix);
                    path.append(&mut claim.path);
                    claim.path = path;
                }
                claim.place = destination;
            }
            self.put_batch(moved)?;
            return Ok(());
        }
        let destination_slot = self
            .find_place_slot(destination)
            .ok_or_else(|| Error::malformed("claim transport names an undeclared place"))?;
        // Validate split-claim violation before mutating state.
        if !argument.path.is_empty() {
            for entry in &self.live[source_range.clone()] {
                let claim = entry.location.as_ref();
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
            && self.live[destination_range.clone()].iter().any(|entry| {
                let held = entry.location.as_ref();
                held.path.starts_with(prefix) || prefix.starts_with(&held.path)
            });
        // Check destination windows and overlap before any mutation so errors fail closed.
        let mut any_moved = false;
        for entry in &self.live[source_range.clone()] {
            let claim = entry.location.as_ref();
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
                for destination_entry in &self.live[destination_range.clone()] {
                    let held = destination_entry.location.as_ref();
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
        for entry in &mut self.live[source_range] {
            let matches = whole_move || entry.location.path.starts_with(&argument.path);
            if !matches {
                continue;
            }
            let claim = Arc::make_mut(&mut entry.location);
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
        if self.live.len() > 1
            && !self
                .live
                .is_sorted_by_key(|entry| (entry.place_slot, entry.claim_slot))
        {
            self.live
                .sort_unstable_by_key(|entry| (entry.place_slot, entry.claim_slot));
        }
        Ok(())
    }
    /// Collect every claim transferred by `call_arguments` in `ClaimId` order
    /// without cloning unrelated live claims.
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
                for entry in &self.live[self.place_claim_range(slot)] {
                    let claim = entry.location.as_ref();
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
                    path: claim.path.into(),
                });
            }
        }
        if transfers.len() > 1 && !transfers.is_sorted_by_key(|row| row.claim) {
            transfers.sort_by_key(|row| row.claim);
        }
        Ok(transfers)
    }
}
