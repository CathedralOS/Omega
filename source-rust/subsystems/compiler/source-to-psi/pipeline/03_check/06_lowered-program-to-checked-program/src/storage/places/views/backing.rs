// Tracks the possible physical `CapturedRegion`s behind a `Lineage` so overlap, containment, and reborrow checks stay sound across joins, dynamic indices, windows, and native addresses.

use super::super::*;
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_results::DescriptorCallOrigin;
use terminal_semantics::plain_affine::IndexSelector;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ViewWindow {
    pub(super) projection: Projection,
    /// A direct subslice of the whole source collection counts its elements.
    /// Offsets from a representation view can have different units.
    pub(super) collection_formation:
        Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct CapturedRegion {
    pub(super) place: Lineage,
    /// A captured window's enclosing place bounds overlap. A write through
    /// the window does not initialize that entire place.
    pub(super) place_is_exact: bool,
    /// An opaque native reference names bytes outside its descriptor home.
    pub(super) native_storage: bool,
    // Keep the complete formation address, rather than only its flattened
    // path. Different capture events are not the same selected reference.
    pub(super) origin: Option<DescriptorCallOrigin>,
    /// Retained subslice window projection from a view payload or narrowed
    /// view loan, used to prove non-overlapping windows on the same base.
    pub(super) window_projection: Option<ViewWindow>,
    /// A later execution of this capture can select a different cell.
    pub(super) index_can_change_on_reentry: bool,
}

impl CapturedRegion {
    pub(super) fn capture_position(
        &self,
    ) -> Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition> {
        self.window_projection
            .as_ref()
            .and_then(|window| window.projection.captured_at)
            .or(match &self.origin {
                Some(DescriptorCallOrigin::Argument { projection, .. }) => projection.captured_at,
                _ => None,
            })
    }

    pub(super) fn runtime_index_captures(
        &self,
    ) -> std::vec::IntoIter<Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition>>
    {
        let captures = match &self.origin {
            Some(DescriptorCallOrigin::Argument { projection, .. }) => projection
                .index_captures()
                .map(|(_, position)| Some(position))
                .collect(),
            _ => Vec::new(),
        };
        captures.into_iter()
    }

    pub(super) fn subslice_window(
        &self,
    ) -> Option<(
        ValueId,
        ValueId,
        Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition>,
    )> {
        let projection = self
            .window_projection
            .as_ref()
            .map(|window| &window.projection)
            .or(match &self.origin {
                Some(DescriptorCallOrigin::Argument { projection, .. }) => Some(projection),
                _ => None,
            })?;
        let (start, end) = projection.window?;
        Some((start, end, projection.captured_at))
    }
}

#[derive(Debug, Clone)]
pub(crate) struct Backing {
    // One address can keep the existing canonical value lookup. Otherwise
    // the block's logical subject stays intact for predecessor substitution.
    pub(in crate::storage::places) place: Lineage,
    regions: Vec<CapturedRegion>, // Non-empty; sorted by `(root, native_storage, segments)` when built via `captured`.
    /// Two raw loans starting at the same SSA address have a known overlap,
    /// even if their result descriptors have different roots and types.
    pub(in crate::storage::places) native_operand: Option<ValueId>,
    subject: Option<(BlockId, Lineage)>, // Set only for single-entry borrowed block inputs or unreplaced leading referents so `current_subject_contains` can short-circuit before entry crossing.
}

/// Reuse the region and both path buffers for direct walks. Only this wrapper
/// can mutate the backing, so it always has one exact, uncaptured region.
#[derive(Default)]
pub(in crate::storage::places) struct DirectBacking(Option<Backing>);

impl DirectBacking {
    pub(in crate::storage::places) fn for_place(&mut self, place: &Lineage) -> &Backing {
        match &mut self.0 {
            Some(backing) => {
                for path in [&mut backing.place, &mut backing.regions[0].place] {
                    path.root = place.root;
                    path.segments.clone_from(&place.segments);
                }
                backing
            }
            slot @ None => slot.insert(Backing::direct(place.clone())),
        }
    }
}

#[derive(Clone, Copy)]
enum CaptureComparison {
    Independent,
    /// Descriptor lifetime checking identified the active parent of this reborrow.
    CheckedReborrow,
}

impl Backing {
    pub(in crate::storage::places) fn single_inline_pair<'l, 'r>(
        &'l self,
        other: &'r Self,
    ) -> Option<(&'l Lineage, &'r Lineage)> {
        let ([left_lineage], [right_lineage]) = (self.regions.as_slice(), other.regions.as_slice())
        else {
            return None;
        };
        if !left_lineage.place_is_exact
            || !right_lineage.place_is_exact
            || left_lineage.place.root != right_lineage.place.root
            || left_lineage.origin != right_lineage.origin
            || left_lineage.place.segments.contains(&Segment::Referent)
            || right_lineage.place.segments.contains(&Segment::Referent)
        {
            return None;
        }
        Some((&left_lineage.place, &right_lineage.place))
    }

    /// Two exact addresses in the same storage can differ at a captured
    /// element index. A later dereference could alias again, so compare
    /// only the element itself and its inline fields.
    pub(in crate::storage::places) fn competing_indices(
        &self,
        other: &Self,
    ) -> Option<(
        terminal_semantics::plain_affine::IndexSelector,
        terminal_semantics::plain_affine::IndexSelector,
    )> {
        let ([left_lineage], [right_lineage]) = (self.regions.as_slice(), other.regions.as_slice())
        else {
            return None;
        };
        if !left_lineage.place_is_exact
            || !right_lineage.place_is_exact
            || left_lineage.native_storage
            || right_lineage.native_storage
            || left_lineage.index_can_change_on_reentry
            || right_lineage.index_can_change_on_reentry
            || left_lineage.place.root != right_lineage.place.root
            || self.native_operand.is_some()
            || other.native_operand.is_some()
        {
            return None;
        }
        let diff_index = left_lineage
            .place
            .segments
            .iter()
            .zip(&right_lineage.place.segments)
            .position(|(left_segment, right_segment)| left_segment != right_segment)?;
        // A reference or a window before the indices may select different
        // bases at the two captures. Inline fields of one root are stable.
        if !left_lineage.place.segments[..diff_index]
            .iter()
            .all(|segment| matches!(segment, Segment::Field(_) | Segment::FixedIndex(_)))
            || !left_lineage.place.segments[diff_index + 1..]
                .iter()
                .chain(&right_lineage.place.segments[diff_index + 1..])
                .all(|segment| matches!(segment, Segment::Field(_)))
        {
            return None;
        }
        Some((
            backing_index_selector(&left_lineage.place.segments[diff_index])?,
            backing_index_selector(&right_lineage.place.segments[diff_index])?,
        ))
    }

    /// Two captured windows from the same base storage whose half-open ranges
    /// can be proved disjoint (`left.end <= right.start || right.end <= left.start`),
    /// along with the captured positions of the two windows.
    pub(in crate::storage::places) fn competing_windows(
        &self,
        other: &Self,
    ) -> Option<(
        (ValueId, ValueId),
        (ValueId, ValueId),
        [Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition>; 2],
    )> {
        let ([left_lineage], [right_lineage]) = (self.regions.as_slice(), other.regions.as_slice())
        else {
            return None;
        };
        if left_lineage.native_storage
            || right_lineage.native_storage
            || left_lineage.index_can_change_on_reentry
            || right_lineage.index_can_change_on_reentry
            || left_lineage.place.root != right_lineage.place.root
            || self.native_operand.is_some()
            || other.native_operand.is_some()
            || left_lineage.place.segments.contains(&Segment::Referent)
            || right_lineage.place.segments.contains(&Segment::Referent)
        {
            return None;
        }
        fn projection_of(
            region: &CapturedRegion,
        ) -> Option<&terminal_semantics::borrowed_storage::Projection> {
            region
                .window_projection
                .as_ref()
                .map(|window| &window.projection)
                .or(match &region.origin {
                    Some(DescriptorCallOrigin::Argument { projection, .. }) => Some(projection),
                    _ => None,
                })
        }
        let left = projection_of(left_lineage)?;
        let right = projection_of(right_lineage)?;
        let (left_range, right_range) = left.competing_windows(right)?;
        Some((
            left_range,
            right_range,
            [left.captured_at, right.captured_at],
        ))
    }

    /// A selected element remains inside the captured array. The array
    /// bounds conflicts without granting a write to the whole array.
    pub(in crate::storage::places) fn into_enclosing_region(mut self) -> Self {
        for region in &mut self.regions {
            region.place_is_exact = false;
        }
        self
    }

    pub(in crate::storage::places) fn with_window_projection(
        mut self,
        projection: terminal_semantics::borrowed_storage::Projection,
    ) -> Self {
        for region in &mut self.regions {
            region.window_projection = Some(ViewWindow {
                projection: projection.clone(),
                collection_formation: None,
            });
        }
        self
    }

    pub(in crate::storage::places) fn narrow_window(
        &mut self,
        start: ValueId,
        end: ValueId,
        position: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        collection: Option<(
            &Lineage,
            terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        )>,
    ) {
        for region in &mut self.regions {
            let collection_formation = collection.and_then(|(source, at)| {
                (region.place_is_exact
                    && source == &region.place
                    && region.window_projection.is_none())
                .then_some(at)
            });
            let base = region
                .window_projection
                .take()
                .map(|window| window.projection)
                .or_else(|| match &region.origin {
                    Some(DescriptorCallOrigin::Argument { projection, .. }) => {
                        Some(projection.clone())
                    }
                    _ => None,
                })
                .unwrap_or_else(|| terminal_semantics::borrowed_storage::Projection::new(&[]));
            region.window_projection = Some(ViewWindow {
                projection: base.with_window(start, end, position),
                collection_formation,
            });
        }
    }

    pub(in crate::storage::places) fn has_runtime_index(&self) -> bool {
        self.regions.iter().any(|region| {
            region
                .place
                .segments
                .iter()
                .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
        })
    }

    /// The incoming places whose payload every captured region of this
    /// backing selects directly, when there is at least one region and each
    /// is such a selection.
    pub(in crate::storage::places) fn captured_arguments(
        &self,
    ) -> Option<Vec<(PlaceId, &terminal_semantics::borrowed_storage::Projection)>> {
        if self.regions.is_empty() {
            return None;
        }
        self.regions
            .iter()
            .map(|region| match &region.origin {
                Some(DescriptorCallOrigin::Argument { source, projection })
                    if !projection.indirect =>
                {
                    Some((*source, projection))
                }
                _ => None,
            })
            .collect()
    }

    pub(in crate::storage::places) fn direct(place: Lineage) -> Self {
        Self {
            place: place.clone(),
            regions: vec![CapturedRegion {
                place,
                place_is_exact: true,
                native_storage: false,
                origin: None,
                window_projection: None,
                index_can_change_on_reentry: false,
            }],
            native_operand: None,
            subject: None,
        }
    }

    pub(in crate::storage::places) fn enclosing_allocation(mut self) -> Self {
        for region in &mut self.regions {
            // The nearest referent boundary begins a distinct allocation.
            // A computed native offset can select another field of that
            // allocation, without reaching the storage holding its descriptor.
            let boundary = region
                .place
                .segments
                .iter()
                .rposition(|step| *step == Segment::Referent)
                .map_or(0, |index| index + 1);
            region.place.segments.truncate(boundary);
            region.place_is_exact = false;
        }
        self
    }

    /// Preserve the address used to form a slice independently of the
    /// allocation that bounds its conflicts. Never infer a scalar extent
    /// for the whole slice from the first element.
    pub(in crate::storage::places) fn capture_native_source(
        mut self,
        place: &Lineage,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Self {
        if let [region] = self.regions.as_mut_slice()
            && region.place_is_exact
            && &region.place == place
            && region.origin.is_none()
            && !region.native_storage
            && region.window_projection.is_none()
        {
            let projection = terminal_semantics::borrowed_storage::Projection::new(path);
            if projection.captured_address_is_prefix_of(&projection) {
                region.origin = Some(DescriptorCallOrigin::Argument {
                    source: place.root,
                    projection,
                });
            }
        }
        self
    }

    /// A native address can have several incoming storage origins. Offset
    /// arithmetic preserves conflicts with that storage without identifying
    /// the resulting byte as an exact field for value or fact lookup.
    pub(in crate::storage::places) fn native_address(
        address: ValueId,
        descriptor: &Lineage,
        sources: Vec<Self>,
        exact: bool,
    ) -> Self {
        let regions = sources
            .into_iter()
            .flat_map(|source| if exact { source } else { source.enclosing_allocation() }.regions)
            .collect::<Vec<_>>();
        if regions.is_empty() {
            let mut referent = descriptor.clone();
            referent.segments.push(Segment::Referent);
            let mut backing = Self::direct(referent);
            backing.regions[0].native_storage = true;
            backing.native_operand = Some(address);
            return backing;
        }
        let mut backing =
            Self::captured(descriptor, regions, None).expect("known native address origins");
        backing.native_operand = Some(address);
        backing
    }

    fn captured(
        subject: &Lineage,
        mut regions: Vec<CapturedRegion>,
        owner: Option<BlockId>,
    ) -> Result<Self, &'static str> {
        if regions.len() > 1
            && !regions.is_sorted_by(|left, right| {
                (left.place.root, left.native_storage, &left.place.segments)
                    <= (
                        right.place.root,
                        right.native_storage,
                        &right.place.segments,
                    )
            })
        {
            regions.sort_by(|left, right| {
                (left.place.root, left.native_storage, &left.place.segments).cmp(&(
                    right.place.root,
                    right.native_storage,
                    &right.place.segments,
                ))
            });
        }
        let first = regions
            .first()
            .ok_or("captured storage has no actual address")?;
        let place = if regions.len() == 1 && first.place_is_exact {
            first.place.clone()
        } else {
            subject.clone()
        };
        Ok(Self {
            place,
            regions,
            native_operand: None,
            subject: owner.map(|owner| (owner, subject.clone())),
        })
    }

    pub(in crate::storage::places) fn covers_native_address_bound(
        &self,
        bound: &DescriptorCallOrigin,
    ) -> bool {
        let DescriptorCallOrigin::Argument { source, projection } = bound else {
            return false;
        };
        self.native_operand.is_some()
            && projection.is_native_enclosing_storage()
            && self.regions.iter().any(|region| {
                matches!(
                    &region.origin,
                    Some(DescriptorCallOrigin::Argument {
                        source: captured_source,
                        projection: captured_projection,
                    }) if captured_source == source
                        && captured_projection.captured_address_is_prefix_of(projection)
                        && projection.captured_address_is_prefix_of(captured_projection)
                )
            })
    }

    /// Combines the possible storage backings of one joined view or reference.
    /// Every alternative stays in the resulting region family for overlap and
    /// conflict checks, without claiming that one address is always chosen.
    pub(in crate::storage::places) fn union(
        subject: &Lineage,
        mut parts: Vec<Self>,
    ) -> Result<Self, &'static str> {
        let Some(first) = parts.first() else {
            return Err("captured storage has no actual address");
        };
        if parts.len() == 1 {
            return Ok(parts.pop().expect("single backing"));
        }
        if parts
            .iter()
            .skip(1)
            .all(|other| first.same_single_region(other))
        {
            return Ok(parts.swap_remove(0));
        }
        let shared_native_operand = first.native_operand.filter(|address| {
            parts
                .iter()
                .all(|part| part.native_operand == Some(*address))
        });
        let total = parts.iter().map(|part| part.regions.len()).sum();
        let mut regions = Vec::with_capacity(total);
        for part in parts {
            regions.extend(part.regions);
        }
        if regions.len() > 1 {
            let order = |left: &CapturedRegion, right: &CapturedRegion| {
                (
                    left.place.root,
                    left.native_storage,
                    &left.place.segments,
                    left.place_is_exact,
                    left.index_can_change_on_reentry,
                    &left.origin,
                )
                    .cmp(&(
                        right.place.root,
                        right.native_storage,
                        &right.place.segments,
                        right.place_is_exact,
                        right.index_can_change_on_reentry,
                        &right.origin,
                    ))
            };
            if !regions.is_sorted_by(|left, right| order(left, right).is_le()) {
                regions.sort_by(order);
            }
            regions.dedup();
        }
        let mut backing = Self::captured(subject, regions, None)?;
        backing.native_operand = shared_native_operand;
        Ok(backing)
    }

    /// Only an inline path retains the block input's own storage permission.
    /// Following a stored reference can reach a different input's referent.
    pub(in crate::storage::places) fn inline_borrowed_input(
        &self,
        actual: &Lineage,
    ) -> Option<BlockId> {
        let (block, subject) = self.subject.as_ref()?;
        (subject == actual && !subject.segments.contains(&Segment::Referent)).then_some(*block)
    }

    /// The same borrowed block input keeps its selected address during this
    /// entry. Crossing that entry or a captured selector retires this shortcut.
    pub(in crate::storage::places) fn current_subject_contains(
        &self,
        other: &Self,
        crossed_entries: &CrossedEntries,
    ) -> bool {
        let (Some((owner, parent)), Some((other_owner, child))) = (&self.subject, &other.subject)
        else {
            return false;
        };
        let parent_rest = parent
            .segments
            .strip_prefix(&[Segment::Referent])
            .unwrap_or(&parent.segments);
        let child_rest = child
            .segments
            .strip_prefix(&[Segment::Referent])
            .unwrap_or(&child.segments);
        owner == other_owner
            && crossed_entries.is_uncrossed(index(owner.get()))
            && parent.root == child.root
            && child.segments.starts_with(&parent.segments)
            && parent_rest
                .iter()
                .chain(child_rest)
                .all(|segment| !matches!(segment, Segment::RuntimeIndex { .. } | Segment::Referent))
    }

    /// Independently observed references must each name one address. A
    /// recurring instruction can select a new element on its next execution.
    pub(in crate::storage::places) fn same_single_region(&self, other: &Self) -> bool {
        match (self.regions.as_slice(), other.regions.as_slice()) {
            ([left], [right]) if left.place_is_exact && right.place_is_exact => {
                left.native_storage == right.native_storage
                    && left.place == right.place
                    && (left
                        .place
                        .segments
                        .iter()
                        .all(|segment| !matches!(segment, Segment::RuntimeIndex { .. }))
                        || (left.origin == right.origin
                            && Self::region_contains(left, right, CaptureComparison::Independent)))
            }
            _ => false,
        }
    }

    pub(in crate::storage::places) fn single_place(&self) -> Option<&Lineage> {
        match self.regions.as_slice() {
            [region] if region.place_is_exact => Some(&region.place),
            _ => None,
        }
    }

    pub(in crate::storage::places) fn supports_whole_storage_walk(&self) -> bool {
        !self.regions.is_empty() && self.regions.iter().all(|region| !region.native_storage)
    }

    pub(in crate::storage::places) fn region_roots(&self) -> impl Iterator<Item = PlaceId> + '_ {
        self.regions.iter().map(|region| region.place.root)
    }

    /// Every possible destination must cover every possible selected place.
    /// A captured runtime selector in a family needs a separate correlation
    /// proof; matching selector IDs alone cannot supply that proof.
    pub(in crate::storage::places) fn definitely_contains(&self, selected: &Self) -> bool {
        self.contains_regions(selected, CaptureComparison::Independent)
    }

    /// Every possible destination in `self` is an exact, index-free prefix of
    /// every possible region in `selected`. A whole-storage write (`Zeroed`,
    /// `Established`, or whole `Moved`) to `self` therefore covers every
    /// element of `selected`, even when `selected` names a dynamic index or
    /// window beneath `self`.
    pub(in crate::storage::places) fn covers_whole_storage(&self, selected: &Self) -> bool {
        if self.definitely_contains(selected) {
            return true;
        }
        !self.regions.is_empty()
            && !selected.regions.is_empty()
            && self.regions.iter().all(|parent| {
                parent.place_is_exact
                    && !parent.native_storage
                    && parent.place.segments.iter().all(|segment| {
                        !matches!(segment, Segment::RuntimeIndex { .. } | Segment::Referent)
                    })
                    && selected.regions.iter().all(|child| {
                        !child.native_storage
                            && child.place.root == parent.place.root
                            && child.place.segments.starts_with(&parent.place.segments)
                    })
            })
    }

    fn contains_regions(&self, selected: &Self, comparison: CaptureComparison) -> bool {
        if self
            .regions
            .iter()
            .chain(&selected.regions)
            .any(|region| !region.place_is_exact)
        {
            return matches!(comparison, CaptureComparison::CheckedReborrow)
                && self.regions.iter().all(|parent| {
                    selected
                        .regions
                        .iter()
                        .all(|child| Self::region_contains(parent, child, comparison))
                });
        }
        let Some(deepest) = self
            .regions
            .iter()
            .max_by_key(|region| region.place.segments.len())
        else {
            return false;
        };
        let families = self.regions.len() > 1 || selected.regions.len() > 1;
        if !self.regions.iter().all(|parent| {
            parent.native_storage == deepest.native_storage
                && parent.place.root == deepest.place.root
                && deepest.place.segments.starts_with(&parent.place.segments)
                && (!families
                    || parent
                        .place
                        .segments
                        .iter()
                        .all(|segment| !matches!(segment, Segment::RuntimeIndex { .. })))
        }) || !selected.regions.iter().all(|child| {
            deepest.native_storage == child.native_storage
                && deepest.place.root == child.place.root
                && child.place.segments.starts_with(&deepest.place.segments)
        }) {
            return false;
        }
        if !deepest
            .place
            .segments
            .iter()
            .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
        {
            return true;
        }
        let ([parent], [child]) = (self.regions.as_slice(), selected.regions.as_slice()) else {
            return false;
        };
        Self::region_contains(parent, child, comparison)
    }

    pub(super) fn regions_slice(&self) -> &[CapturedRegion] {
        &self.regions
    }

    pub(in crate::storage::places) fn to_origin_set(
        &self,
        permission: super::OriginPermission,
    ) -> super::OriginSet {
        let atoms = self
            .regions
            .iter()
            .map(|region| super::OriginAtom::storage_from_region(region, permission))
            .collect();
        super::OriginSet::normalize(atoms)
    }

    /// Check the physical projections after the descriptor flow has proved
    /// which lenders the value can carry. Every lender and every projected
    /// region must occur in that correspondence.
    #[cfg(test)]
    pub(in crate::storage::places) fn projections_from<'a>(
        &self,
        owners: impl Clone + Iterator<Item = &'a Self>,
    ) -> bool {
        let owner_list: Vec<&Self> = owners.collect();
        super::backing_covered_by_owners(
            self,
            &owner_list,
            true,
            |_| Ok::<Option<u64>, ()>(None),
            |_, _, _| Ok(false),
        )
        .unwrap_or(false)
    }

    pub(in crate::storage::places) fn contains_reborrow(&self, child: &Self) -> bool {
        super::backing_covered_by_owners(
            child,
            &[self],
            false,
            |_| Ok::<Option<u64>, ()>(None),
            |_, _, _| Ok(false),
        )
        .unwrap_or(false)
    }

    /// A callee returning an element of a fixed-size array expands to the
    /// complete element family `a[0..N]`, while a windowed view reborrowed
    /// from that element records the enclosing array `a`. Accept a child
    /// region that is a non-empty fixed array whose every element `0..N` is an
    /// exact region of `self`.
    pub(super) fn covers_complete_fixed_array_region<E>(
        &self,
        region: &CapturedRegion,
        fixed_array_length: &mut impl FnMut(&Lineage) -> Result<Option<u64>, E>,
    ) -> Result<bool, E> {
        if self.regions.is_empty()
            || region
                .place
                .segments
                .iter()
                .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
        {
            return Ok(false);
        }
        let Some(length) = fixed_array_length(&region.place)? else {
            return Ok(false);
        };
        let Ok(count) = usize::try_from(length) else {
            return Ok(false);
        };
        if count == 0 || self.regions.len() < count {
            return Ok(false);
        }
        let prefix_len = region.place.segments.len();
        if count <= 64 {
            let mut covered_mask = 0u64;
            for parent in &self.regions {
                if parent.place_is_exact
                    && parent.native_storage == region.native_storage
                    && parent.place.root == region.place.root
                    && parent.place.segments.len() == prefix_len + 1
                    && parent.place.segments[..prefix_len] == region.place.segments[..]
                    && let Segment::FixedIndex(index) = parent.place.segments[prefix_len]
                    && let Ok(slot) = usize::try_from(index)
                    && slot < count
                {
                    covered_mask |= 1u64 << slot;
                }
            }
            let full_mask = if count == 64 {
                u64::MAX
            } else {
                (1u64 << count) - 1
            };
            Ok(covered_mask == full_mask)
        } else {
            let mut covered = vec![false; count];
            for parent in &self.regions {
                if parent.place_is_exact
                    && parent.native_storage == region.native_storage
                    && parent.place.root == region.place.root
                    && parent.place.segments.len() == prefix_len + 1
                    && parent.place.segments[..prefix_len] == region.place.segments[..]
                    && let Segment::FixedIndex(index) = parent.place.segments[prefix_len]
                    && let Ok(slot) = usize::try_from(index)
                    && let Some(seen) = covered.get_mut(slot)
                {
                    *seen = true;
                }
            }
            Ok(covered.into_iter().all(|seen| seen))
        }
    }

    #[cfg(test)]
    pub(in crate::storage::places) fn covers_complete_fixed_array_reborrow<E>(
        &self,
        child: &Self,
        mut fixed_array_length: impl FnMut(&Lineage) -> Result<Option<u64>, E>,
    ) -> Result<bool, E> {
        super::backing_covered_by_owners(
            child,
            &[self],
            false,
            |place| fixed_array_length(place),
            |_, _, _| Ok(false),
        )
    }

    /// Unified inductive atom-level reborrow containment between one parent
    /// region and one child region after descriptor flow has proved lineage.
    pub(super) fn region_covers_reborrow(parent: &CapturedRegion, child: &CapturedRegion) -> bool {
        if Self::region_contains(parent, child, CaptureComparison::CheckedReborrow) {
            return true;
        }
        // A child reborrowing a captured window may narrow or project beneath
        // the same captured argument without claiming exact whole-storage identity.
        if !parent.place_is_exact
            && !child.place_is_exact
            && child.native_storage == parent.native_storage
            && child.place.root == parent.place.root
            && let (
                Some(DescriptorCallOrigin::Argument {
                    source: parent_source,
                    projection: parent_projection,
                }),
                Some(DescriptorCallOrigin::Argument {
                    source: child_source,
                    projection: child_projection,
                }),
            ) = (&parent.origin, &child.origin)
            && parent_source == child_source
            && parent_projection.captured_address_is_prefix_of(child_projection)
        {
            return true;
        }
        // Descriptor analysis widens a dynamically-indexed fixed-array element
        // (`arr[idx]`) into its finite family of fixed-index cells (`arr[0..N]`)
        // across callees and reborrows, and widens an incoming view-element
        // query (`views[idx].field`) to `AnyElement` while a derived view keeps
        // its captured `RuntimeIndex` selector. Apply this inductively per atom
        // whenever at least one segment actually refines `RuntimeIndex` or
        // `AnyElement` (equal segments stay governed by `region_contains` above
        // so capture stability and source checks are never bypassed).
        if parent.place_is_exact
            && parent.native_storage == child.native_storage
            && child.place.root == parent.place.root
            && child.place.segments.len() >= parent.place.segments.len()
        {
            let mut refined = false;
            let all_compatible = parent.place.segments.iter().zip(&child.place.segments).all(
                |(parent_segment, child_segment)| {
                    if parent_segment == child_segment {
                        true
                    } else if matches!(
                        (parent_segment, child_segment),
                        (
                            Segment::RuntimeIndex { .. },
                            Segment::FixedIndex(_) | Segment::AnyElement
                        ) | (
                            Segment::AnyElement,
                            Segment::RuntimeIndex { .. } | Segment::FixedIndex(_)
                        )
                    ) {
                        refined = true;
                        true
                    } else {
                        false
                    }
                },
            );
            if refined && all_compatible {
                return true;
            }
        }
        false
    }

    pub(in crate::storage::places) fn is_access_formation_of(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> bool {
        !self.regions.is_empty()
            && self.regions.iter().all(|region| {
                matches!(
                    &region.origin,
                    Some(DescriptorCallOrigin::AccessFormation {
                        machine: origin_machine,
                        operation: origin_operation,
                        ..
                    }) if *origin_machine == machine && *origin_operation == operation
                )
            })
    }

    pub(in crate::storage::places) fn single_exact_access_formation(
        &self,
    ) -> Option<(MachineId, OperationId, &Lineage)> {
        let [region] = self.regions.as_slice() else {
            return None;
        };
        if !region.native_storage || !region.place_is_exact {
            return None;
        }
        let Some(DescriptorCallOrigin::AccessFormation {
            machine, operation, ..
        }) = &region.origin
        else {
            return None;
        };
        Some((*machine, *operation, &region.place))
    }

    fn region_contains(
        parent: &CapturedRegion,
        child: &CapturedRegion,
        comparison: CaptureComparison,
    ) -> bool {
        if !parent.place_is_exact {
            return matches!(comparison, CaptureComparison::CheckedReborrow)
                && !child.place_is_exact
                && child.native_storage == parent.native_storage
                && child.place == parent.place
                && parent.origin.is_some()
                && parent.origin == child.origin;
        }
        if (!child.place_is_exact && matches!(comparison, CaptureComparison::Independent))
            || child.native_storage != parent.native_storage
            || child.place.root != parent.place.root
            || !child.place.segments.starts_with(&parent.place.segments)
        {
            return false;
        }
        if !parent
            .place
            .segments
            .iter()
            .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
        {
            return true;
        }
        if parent.index_can_change_on_reentry
            && matches!(comparison, CaptureComparison::Independent)
        {
            return false;
        }
        match (&parent.origin, &child.origin) {
            (None, None) => matches!(comparison, CaptureComparison::CheckedReborrow),
            // The lender may name an indexed field directly while a helper
            // returning a view records the same selectors at the call. Only
            // descriptor-proven reborrows can use this correspondence.
            (None, Some(DescriptorCallOrigin::Argument { source, projection })) => {
                matches!(comparison, CaptureComparison::CheckedReborrow)
                    && child.place_is_exact
                    && !child.native_storage
                    && *source == parent.place.root
                    && !child.index_can_change_on_reentry
                    && !projection.indirect
                    && !child.place.segments.contains(&Segment::Referent)
                    && Self::retains_indices(&child.place, projection)
            }
            (
                Some(DescriptorCallOrigin::Argument {
                    source: parent_source,
                    projection: left,
                }),
                Some(DescriptorCallOrigin::Argument {
                    source: child_source,
                    projection: right,
                }),
            ) => {
                parent_source == child_source
                    && Self::retains_indices(&parent.place, left)
                    && left.captured_address_is_prefix_of(right)
            }
            // A returned-reference capture can also be reborrowed directly when
            // its selector is reentry-stable and inline.
            (Some(DescriptorCallOrigin::Argument { source, projection }), None) => {
                // A whole-array view keeps the reference's captured address
                // in its window descriptor. Reusing that exact capture does
                // not evaluate the selector again, even inside a loop.
                let same_capture = parent.place == child.place
                    && child.place_is_exact
                    && projection.captured_at.is_some()
                    && projection.window.is_none()
                    && child.window_projection.as_ref().is_some_and(|window| {
                        window.collection_formation.is_none() && window.projection == *projection
                    });
                matches!(comparison, CaptureComparison::CheckedReborrow)
                    && (!parent.index_can_change_on_reentry || same_capture)
                    && !child.index_can_change_on_reentry
                    && !parent.native_storage
                    && *source == child.place.root
                    && !projection.indirect
                    && !child.place.segments.contains(&Segment::Referent)
                    && Self::retains_indices(&parent.place, projection)
            }
            _ => false,
        }
    }

    /// Resolving a reference up to the first dynamic index leaves its
    /// suffix in the physical place only. Record that suffix when lending
    /// the place so subsequent views compare the actual capture events.
    pub(in crate::storage::places) fn needs_index_capture(&self) -> bool {
        !self.regions.is_empty() && self.regions.iter().all(|region| {
            region.place_is_exact
                && !region.native_storage
                && region.window_projection.is_none()
                && matches!(
                    &region.origin,
                    Some(DescriptorCallOrigin::Argument { projection, .. })
                        if !projection.indirect && !Self::retains_indices(&region.place, projection)
                )
        })
    }

    fn retains_indices(place: &Lineage, projection: &Projection) -> bool {
        let Ok(address) = projection.captured_address_path() else {
            return false;
        };
        // A suffix added after the replay query has no capture account yet.
        // It cannot borrow authority from the prefix's different capture.
        let retained = address
            .iter()
            .filter_map(|step| step.runtime_index().map(|(index, _)| index));
        let physical = place.segments.iter().filter_map(|step| {
            if let Segment::RuntimeIndex { selector } = step {
                Some(*selector)
            } else {
                None
            }
        });
        retained.eq(physical)
    }

    pub(in crate::storage::places) fn strictly_contains(&self, selected: &Self) -> bool {
        self.definitely_contains(selected)
            && self
                .regions
                .iter()
                .map(|region| region.place.segments.len())
                .max()
                < selected
                    .regions
                    .iter()
                    .map(|region| region.place.segments.len())
                    .min()
    }

    pub(in crate::storage::places) fn current_subject_strictly_contains(
        &self,
        selected: &Self,
        crossed: &CrossedEntries,
    ) -> bool {
        self.current_subject_contains(selected, crossed)
            && matches!((&self.subject, &selected.subject), (Some((_, a)), Some((_, b)))
                if a.segments.len() < b.segments.len())
    }

    pub(in crate::storage::places) fn relative_suffix<'s>(
        &'s self,
        selected: &'s Self,
        crossed: &CrossedEntries,
    ) -> Option<&'s [Segment]> {
        if self.current_subject_contains(selected, crossed) {
            let (Some((_, parent)), Some((_, child))) = (&self.subject, &selected.subject) else {
                return None;
            };
            return child.segments.strip_prefix(parent.segments.as_slice());
        }
        if !self.definitely_contains(selected) {
            return None;
        }
        let ([parent], [child]) = (self.regions.as_slice(), selected.regions.as_slice()) else {
            return None;
        };
        child
            .place
            .segments
            .strip_prefix(parent.place.segments.as_slice())
    }

    /// Split window alternatives can share one logical name and different
    /// captured addresses. Keep their reaching equations distinct.
    pub(in crate::storage::places) fn single_window(&self) -> Option<&DescriptorCallOrigin> {
        match self.regions.as_slice() {
            [region] if !region.place_is_exact => region.origin.as_ref(),
            _ => None,
        }
    }

    pub(in crate::storage::places) fn has_alternatives(&self) -> bool {
        self.regions.len() > 1
    }

    /// Possible effect footprints only; this iterator proves no selected identity.
    /// Each address keeps its capture while an earlier storage version is
    /// checked. The joined descriptor may not yet exist at that point.
    pub(in crate::storage::places) fn captured_regions(&self) -> impl Iterator<Item = Self> + '_ {
        self.regions.iter().map(|region| Self {
            place: if region.place_is_exact {
                region.place.clone()
            } else {
                self.place.clone()
            },
            regions: vec![region.clone()],
            native_operand: self.native_operand,
            subject: None,
        })
    }

    /// A window keeps its enclosing collection as an overlap bound. A write
    /// through the captured window can change its elements, but cannot
    /// replace that collection's descriptor or change its extent.
    pub(in crate::storage::places) fn writes_payload_below_extent(
        &self,
        storage: &Storage,
        watched: &Self,
        concerns: Construct,
    ) -> bool {
        let (Some(extent), [window]) = (watched.single_place(), self.regions.as_slice()) else {
            return false;
        };
        let Some((Segment::Extent, parent)) = extent.segments.split_last() else {
            return false;
        };
        let Some(DescriptorCallOrigin::Argument { source, projection }) = &window.origin else {
            return false;
        };
        if window.place_is_exact
            || window.native_storage
            || self.native_operand.is_some()
            || projection.is_within_region_enclosing_storage()
            || projection.is_resident_extent_view()
            || window.place.root != extent.root
            || window.place.segments != parent
        {
            return false;
        }
        let Some(path) =
            projection.window_presentation_input_path(storage.type_index, |(block, index)| {
                storage
                    .block(block)
                    .is_ok_and(|block| (index as usize) < block.operations.len())
            })
        else {
            return false;
        };
        storage
            .stored_at(*source, path, concerns)
            .is_ok_and(|input| input == window.place)
    }

    /// Whether every overlapping pair between `self` and `watched` has `self`
    /// strictly above a `Segment::Referent` in `watched`. Moving or vacating
    /// a reference carrier slot changes that slot, never the remote storage
    /// reached across `Segment::Referent`.
    pub(in crate::storage::places) fn only_carrier_above_referent(
        &self,
        storage: &Storage,
        watched: &Self,
    ) -> bool {
        let mut any_overlap = false;
        for carrier in self.possible_regions() {
            for target in watched.possible_regions() {
                if !crate::places::overlap(&storage.field_overlaps, carrier, target) {
                    continue;
                }
                any_overlap = true;
                if carrier
                    .segments
                    .iter()
                    .any(|step| matches!(step, Segment::RepresentationView { .. }))
                    || carrier.segments.len() >= target.segments.len()
                    || !target.segments[carrier.segments.len()..].contains(&Segment::Referent)
                {
                    return false;
                }
            }
        }
        any_overlap
    }

    pub(in crate::storage::places) fn possible_regions(&self) -> impl Iterator<Item = &Lineage> {
        self.regions.iter().map(|region| &region.place)
    }

    pub(in crate::storage::places) fn all_roots(
        &self,
        mut predicate: impl FnMut(PlaceId) -> bool,
    ) -> bool {
        self.regions
            .iter()
            .all(|region| predicate(region.place.root))
    }
}

impl StorageAddresses for Backing {
    fn native_storage(&self, index: usize) -> bool {
        self.regions[index].native_storage
    }

    fn address_count(&self) -> usize {
        self.regions.len()
    }

    fn address(&self, index: usize) -> &Lineage {
        &self.regions[index].place
    }
}

impl<'a> Storage<'a> {
    /// Retain only ancestors below the same typed borrowed arrival, using
    /// the current copy operand and a complete single original address.
    /// This caps solved depth; it gives no new value or selection identity.
    pub(in crate::storage::places) fn borrowed_transfer_depth(
        &self,
        tables: &MachineTables,
        original: &Lineage,
        backing: &Backing,
        copied: &Lineage,
        destination: &Lineage,
        (block, before): (BlockId, usize),
        concerns: Construct,
    ) -> Checked<usize> {
        let (Some((owner, subject)), [region]) = (&backing.subject, backing.regions.as_slice())
        else {
            return Ok(0);
        };
        let readable =
            terminal_semantics::structural_argument_source(self.lowered, original.root, 0)
                .is_some_and(|parameter| {
                    matches!(
                        parameter.access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    )
                });
        if !region.place_is_exact
            || *owner != block
            || subject != original
            || !readable
            || original == &backing.place
            || !matches!(
                &region.origin,
                Some(DescriptorCallOrigin::Argument { source, projection })
                    if *source == region.place.root && !projection.indirect && projection.window.is_none()
            )
        {
            return Ok(0);
        }
        if !matches!(
            (self.shape(copied, concerns)?, self.shape(destination, concerns)?),
            (Shape::Typed(source), Shape::Typed(result)) if source == result
        ) {
            return Ok(0);
        }
        let Some(prefix) = region
            .place
            .segments
            .strip_suffix(original.segments.as_slice())
        else {
            return Ok(0);
        };
        if !prefix.iter().all(|step| {
            matches!(
                step,
                Segment::Field(_) | Segment::Case(_) | Segment::FixedIndex(_)
            )
        }) {
            return Ok(0);
        }
        let physical_owner = Lineage {
            root: region.place.root,
            segments: prefix.to_vec(),
        };
        let logical_owner = Lineage {
            root: original.root,
            segments: Vec::new(),
        };
        if !matches!(
            (self.shape(&logical_owner, concerns)?, self.shape(&physical_owner, concerns)?),
            (Shape::Typed(logical), Shape::Typed(physical)) if logical == physical
        ) {
            return Ok(0);
        }

        let leaf = self.shape_with(
            original.root,
            &original.segments,
            concerns,
            |shape, step| match step {
                Segment::Field(_) | Segment::Case(_) => Ok(true),
                Segment::FixedIndex(_) | Segment::RuntimeIndex { .. } => {
                    let Shape::Typed(ty) = shape else {
                        return Ok(false);
                    };
                    Ok(matches!(
                        self.declaration(*ty, concerns)?.shape,
                        StructuralTypeShape::FixedArray { .. }
                    ))
                }
                Segment::FixedRange { .. }
                | Segment::Extent
                | Segment::RepresentationView { .. }
                | Segment::Referent
                | Segment::AnyElement
                | Segment::UnknownContents => Ok(false),
            },
        )?;
        if !matches!(leaf, Some(Shape::Scalar(_))) {
            return Ok(0);
        }
        // These selectors are evaluated for this transfer, not compared
        // with selectors at another point in the reaching walk.
        for step in &original.segments {
            let Segment::RuntimeIndex { selector } = step else {
                continue;
            };
            let current = match tables
                .values
                .checked(*selector, self.machine, concerns)?
                .origin
            {
                ValueOrigin::MachineParameter { .. } => true,
                ValueOrigin::BlockParameter { block: defined, .. } => defined == block,
                ValueOrigin::Operation(operation) => {
                    let (defined, position) =
                        self.graph.locate(ProgramPoint::AfterOperation(operation))?;
                    defined == block && position <= before
                }
                ValueOrigin::MachineResult
                | ValueOrigin::StorageContent { .. }
                | ValueOrigin::StorageCase { .. } => false,
            };
            if !current {
                return Ok(0);
            }
        }
        Ok(original.segments.len())
    }

    /// A whole same-typed sum replacement can only hit this fixed-array
    /// payload's cell or miss it. Different selectors need no equality proof
    /// here: this relation supplies neither an address nor a scalar identity.
    pub(in crate::storage::places) fn selected_payload_cell_family(
        &self,
        write: &Backing,
        selected: &Backing,
        case: StructuralCaseId,
        concerns: Construct,
    ) -> Checked<Option<StructuralTypeId>> {
        let ([parent], [child]) = (write.regions.as_slice(), selected.regions.as_slice()) else {
            return Ok(None);
        };
        if !parent.place_is_exact || !child.place_is_exact {
            return Ok(None);
        }
        let Some((Segment::Field(field), payload)) = child.place.segments.split_last() else {
            return Ok(None);
        };
        let Some((Segment::Case(selected_case), cell)) = payload.split_last() else {
            return Ok(None);
        };
        if *selected_case != case
            || parent.place.root != child.place.root
            || parent.place.segments.len() != cell.len()
        {
            return Ok(None);
        }
        let origin_ok = match (&parent.origin, &child.origin) {
            (None, None) => true,
            (
                Some(DescriptorCallOrigin::Argument {
                    source: parent_source,
                    projection: left,
                }),
                Some(DescriptorCallOrigin::Argument {
                    source: child_source,
                    projection: right,
                }),
            ) if parent_source == child_source
                && *parent_source == parent.place.root
                && !left.indirect
                && !right.indirect
                && left.window.is_none()
                && right.window.is_none() =>
            {
                let (Ok(left), Ok(right)) =
                    (left.captured_address_path(), right.captured_address_path())
                else {
                    return Ok(None);
                };
                left == right
                    && left.iter().all(|step| {
                        matches!(
                            step,
                            StructuralPathSegment::Field(_)
                                | StructuralPathSegment::Case(_)
                                | StructuralPathSegment::FixedIndex(_)
                        )
                    })
            }
            _ => false,
        };
        if !origin_ok {
            return Ok(None);
        }
        let mut indexed = false;
        for (written, observed) in parent.place.segments.iter().zip(cell) {
            let segment_ok = match (written, observed) {
                (Segment::Field(left), Segment::Field(right)) if left == right => true,
                (Segment::Case(left), Segment::Case(right)) if left == right => true,
                (
                    Segment::FixedIndex(_) | Segment::RuntimeIndex { .. },
                    Segment::FixedIndex(_) | Segment::RuntimeIndex { .. },
                ) => {
                    indexed = true;
                    true
                }
                _ => false,
            };
            if !segment_ok {
                return Ok(None);
            }
        }
        if !indexed {
            return Ok(None);
        }
        let shape_at = |root, path: &[Segment]| {
            self.shape_with(root, path, concerns, |shape, segment| match segment {
                Segment::Field(_) | Segment::Case(_) => Ok(true),
                Segment::FixedIndex(_) | Segment::RuntimeIndex { .. } => {
                    let Shape::Typed(ty) = shape else {
                        return Ok(false);
                    };
                    Ok(matches!(
                        self.declaration(*ty, concerns)?.shape,
                        StructuralTypeShape::FixedArray { .. }
                    ))
                }
                Segment::FixedRange { .. }
                | Segment::Extent
                | Segment::RepresentationView { .. }
                | Segment::Referent
                | Segment::AnyElement
                | Segment::UnknownContents => Ok(false),
            })
        };
        let (Some(Shape::Typed(sum)), Some(Shape::Typed(other))) = (
            shape_at(parent.place.root, &parent.place.segments)?,
            shape_at(child.place.root, cell)?,
        ) else {
            return Ok(None);
        };
        if sum != other {
            return Ok(None);
        }
        let Some(cases) = self.declaration(sum, concerns)?.shape.sum_cases() else {
            return Ok(None);
        };
        Ok(cases
            .iter()
            .any(|selected| {
                selected.id == case
                    && selected.fields.iter().any(|member| {
                        member.id == *field && member.field_type.as_scalar().is_some()
                    })
            })
            .then_some(sum))
    }

    /// A store and read with the same current index value reach the same
    /// scalar. This supplies its value without proving physical containment,
    /// case membership, establishment or loan authority.
    pub(in crate::storage::places) fn stored_scalar_suffix<'b>(
        &self,
        tables: &MachineTables,
        row: &'b Logged,
        selected: &'b Backing,
        trace: &mut Reaching,
        concerns: Construct,
    ) -> Checked<Option<&'b [Segment]>> {
        if !matches!(row.stored, Stored::Value(_)) {
            return Ok(None);
        }
        let ([parent], [child]) = (row.backing.regions.as_slice(), selected.regions.as_slice())
        else {
            return Ok(None);
        };
        if !parent.place_is_exact
            || !child.place_is_exact
            || parent.place.root != child.place.root
            || !child.place.segments.starts_with(&parent.place.segments)
            || !parent
                .place
                .segments
                .iter()
                .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
        {
            return Ok(None);
        }
        let origin_ok = match (&parent.origin, &child.origin) {
            (None, None)
                if !parent.place.segments.contains(&Segment::Referent)
                    && !child.place.segments.contains(&Segment::Referent) =>
            {
                true
            }
            (
                Some(DescriptorCallOrigin::Argument {
                    source: parent_source,
                    projection: left,
                }),
                Some(DescriptorCallOrigin::Argument {
                    source: child_source,
                    projection: right,
                }),
            ) if parent_source == child_source
                && !parent.index_can_change_on_reentry
                && left.captured_address_is_prefix_of(right) =>
            {
                true
            }
            (Some(DescriptorCallOrigin::Argument { source, projection }), None)
            | (None, Some(DescriptorCallOrigin::Argument { source, projection }))
                if *source == parent.place.root
                    && !projection.indirect
                    && projection.window.is_none()
                    && child.place.segments.iter().all(|step| {
                        matches!(
                            step,
                            Segment::Field(_)
                                | Segment::Case(_)
                                | Segment::FixedIndex(_)
                                | Segment::RuntimeIndex { .. }
                        )
                    }) =>
            {
                true
            }
            _ => false,
        };
        if !origin_ok {
            return Ok(None);
        }
        // Initialization and unscoped queries do not identify a current
        // selector evaluation. Keep their existing conservative supply.
        let Some(used) = trace.used else {
            return Ok(None);
        };
        let before = row.position.checked_sub(1).ok_or_else(|| {
            self.foreign(
                concerns,
                "a current storage selection has no store prestate",
            )
        })?;
        let stored = if let Some(previous) = before.checked_sub(1) {
            let operation = self
                .block(row.block)?
                .operations
                .get(previous)
                .ok_or_else(|| {
                    self.foreign(concerns, "a current storage selection is past its block")
                })?;
            ProgramPoint::AfterOperation(operation.id)
        } else {
            ProgramPoint::BlockEntry(row.block)
        };
        let mut entries = Vec::new();
        // A block's structural actual, or an operation's fresh storage, is
        // rebound as well as its scalar selectors when its entry is crossed.
        let root_definition = match self.root_kind(parent.place.root, concerns)? {
            StructuralPlaceKind::BlockParameter { block, .. } => {
                Some(ProgramPoint::BlockEntry(block))
            }
            StructuralPlaceKind::OperationResult { producer, .. } => {
                Some(ProgramPoint::AfterOperation(producer))
            }
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
        };
        if let Some(definition) = root_definition {
            if !self.graph.dominates(definition, stored)?
                || !self.graph.dominates(definition, used)?
            {
                return Ok(None);
            }
            entries.push(self.graph.locate(definition)?.0);
        }
        for step in parent.place.segments.iter().chain(&child.place.segments) {
            let Segment::RuntimeIndex { selector } = step else {
                continue;
            };
            let origin = tables
                .values
                .checked(*selector, self.machine, concerns)?
                .origin;
            let definition = match origin {
                ValueOrigin::MachineParameter { .. } => continue,
                ValueOrigin::BlockParameter { block, .. } => ProgramPoint::BlockEntry(block),
                ValueOrigin::Operation(operation) => ProgramPoint::AfterOperation(operation),
                ValueOrigin::MachineResult
                | ValueOrigin::StorageContent { .. }
                | ValueOrigin::StorageCase { .. } => return Ok(None),
            };
            if !self.graph.dominates(definition, stored)?
                || !self.graph.dominates(definition, used)?
            {
                return Ok(None);
            }
            entries.push(self.graph.locate(definition)?.0);
        }
        if !entries.is_empty() {
            if entries.len() > 1 {
                if !entries.is_sorted() {
                    entries.sort_unstable();
                }
                entries.dedup();
            }
            // A capture may predate the store or read at the ends of this
            // walk. Comparing it to a fresh selection is sound when the root
            // and selectors each have one evaluation per invocation.
            let compares_capture_to_direct = parent.origin.is_some() != child.origin.is_some();
            for owner in &entries {
                if !trace.crossed_entries.is_uncrossed(index(owner.get()))
                    || (compares_capture_to_direct && self.graph.in_cycle(*owner)?)
                {
                    return Ok(None);
                }
            }
            trace.selector_entries.extend(entries);
            if trace.selector_entries.len() > 1 {
                if !trace.selector_entries.is_sorted() {
                    trace.selector_entries.sort_unstable();
                }
                trace.selector_entries.dedup();
            }
        }
        Ok(child
            .place
            .segments
            .strip_prefix(parent.place.segments.as_slice()))
    }

    /// Capture every complete storage address at the actual use. Unknown
    /// correspondence remains an error; it never becomes a new local root.
    pub(in crate::storage::places) fn backing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        block: BlockId,
        before: usize,
        concerns: Construct,
    ) -> Checked<Backing> {
        self.optional_backing(references, place, block, before, concerns, false)?
            .ok_or_else(|| {
                refusal(
                    RefusalReason::Unestablished,
                    self.machine,
                    concerns,
                    "captured storage family is empty",
                )
            })
    }

    /// Use a native formation as a symbolic name for its referent when the
    /// address has no known guest storage. A foreign formation has no local
    /// place ID. Its current descriptor bounds uses without supplying an
    /// exact place for predecessor substitution or a fact about guest storage.
    pub(in crate::storage::places) fn native_referent_backing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        subject: &Lineage,
        at: (BlockId, u32),
        concerns: Construct,
    ) -> Checked<Option<Backing>> {
        use terminal_semantics::descriptor_results::DescriptorSourceOrigin;
        let Ok(Some((_, referent, descriptor))) = self.reference_parent(subject, concerns) else {
            return Ok(None);
        };
        let Some(origins) = references.symbolic_source_origins(self.machine, at, &descriptor)
        else {
            return Ok(None);
        };
        if !origins.iter().any(|origin| {
            matches!(
                origin,
                DescriptorSourceOrigin::Backing(
                    DescriptorCallOrigin::NativeAddress { .. }
                        | DescriptorCallOrigin::AccessFormation { .. }
                )
            ) || matches!(
                origin,
                DescriptorSourceOrigin::Provider(provider) if provider.is_access_view
            )
        }) {
            return Ok(None);
        }
        let crossing = subject
            .segments
            .iter()
            .rposition(|step| *step == Segment::Referent)
            .ok_or_else(|| self.foreign(concerns, "native borrow has no referent crossing"))?;
        let suffix = &subject.segments[crossing + 1..];
        let mut regions = Vec::with_capacity(origins.len());
        for source in origins {
            let origin = match source {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty) => continue,
                DescriptorSourceOrigin::Backing(origin) => origin,
                DescriptorSourceOrigin::Provider(provider) if provider.is_access_view => {
                    let Some((formation_machine, operation)) = provider
                        .invocations
                        .first()
                        .and_then(|site| match site.owner {
                            terminal_psi::InvocationOwner::Operation(operation) => {
                                Some((site.machine, operation))
                            }
                            terminal_psi::InvocationOwner::InvokeNoNormal(_)
                            | terminal_psi::InvocationOwner::Cleanup { .. } => None,
                        })
                    else {
                        return Ok(None);
                    };
                    let formation_place = if formation_machine == self.machine {
                        self.operation(operation, concerns)
                            .ok()
                            .and_then(|lowered_op| lowered_op.result.as_structural())
                            .map_or(descriptor.root, |result_place| result_place.place)
                    } else {
                        descriptor.root
                    };
                    DescriptorCallOrigin::AccessFormation {
                        machine: formation_machine,
                        operation,
                        place: formation_place,
                        carrier: referent,
                        projection: terminal_semantics::borrowed_storage::Projection::new(&[]),
                    }
                }
                DescriptorSourceOrigin::Provider(_)
                | DescriptorSourceOrigin::OwnerBacking(_)
                | DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::IncomingContents { .. } => return Ok(None),
            };
            if let DescriptorCallOrigin::Argument { projection, .. } = &origin {
                // Offset or retyped addresses may touch the enclosing allocation.
                // A field of the new type is not a field of this storage.
                let enclosing = projection.is_native_enclosing_storage();
                let mut backing = self.captured_backing(
                    subject,
                    if enclosing { &[] } else { suffix },
                    vec![origin],
                    None,
                    concerns,
                )?;
                for region in &mut backing.regions {
                    region.place_is_exact &= !enclosing;
                }
                regions.extend(backing.regions);
                continue;
            }
            if let DescriptorCallOrigin::AccessFormation {
                machine, operation, ..
            } = &origin
                && *machine == self.machine
                && let Some((est_block, est_pos, source_arg)) =
                    self.lowered.blocks.iter().find_map(|block| {
                        block
                            .operations
                            .iter()
                            .enumerate()
                            .find_map(|(operation_index, candidate)| match &candidate.kind {
                                // A local access view (`resident: None`) aliases the guest
                                // source place's own storage, so writes through it invalidate
                                // facts on that source. A resident access view (`resident: Some(_)`)
                                // addresses the remote memory described by an `Extent`, leaving
                                // the `Extent` descriptor's `base`/`length` fields intact (while
                                // loan formation still retains the borrow on the `Extent`).
                                terminal_psi::OperationKind::EstablishAccessReference {
                                    source,
                                    resident: None,
                                } if candidate.id == *operation => Some((block.id, operation_index, source)),
                                terminal_psi::OperationKind::CpuSupports { .. } | terminal_psi::OperationKind::ActivateTaskRegister { .. } | terminal_psi::OperationKind::PackedIntegerUnary { .. } | terminal_psi::OperationKind::PackedIntegerBinary { .. } | terminal_psi::OperationKind::PackedIntegerTernary { .. } | terminal_psi::OperationKind::PackedFloatUnary { .. } | terminal_psi::OperationKind::PackedFloatBinary { .. } | terminal_psi::OperationKind::PackedFloatTernary { .. } | terminal_psi::OperationKind::ReadTaskRegister { .. } | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. } | terminal_psi::OperationKind::ReadSegmentSelector { .. } | terminal_psi::OperationKind::ReadScalarApplication { .. } | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. } | terminal_psi::OperationKind::MachineAddress { .. } | terminal_psi::OperationKind::BorrowAt { .. } | terminal_psi::OperationKind::UpgradeMutability { .. } | terminal_psi::OperationKind::StorageAddress { .. } | terminal_psi::OperationKind::StorageAlignment { .. } | terminal_psi::OperationKind::FixedArrayLength { .. } | terminal_psi::OperationKind::GlobalDescriptorTable { .. } | terminal_psi::OperationKind::FxState { .. } | terminal_psi::OperationKind::EstablishAccessReference { .. } | terminal_psi::OperationKind::EstablishReference { .. } | terminal_psi::OperationKind::ReleaseReference { .. } | terminal_psi::OperationKind::EstablishScalarArray { .. } | terminal_psi::OperationKind::EstablishActivationClaim { .. } | terminal_psi::OperationKind::ReleaseActivationClaim { .. } | terminal_psi::OperationKind::SplitActivationClaim { .. } | terminal_psi::OperationKind::MergeActivationClaim { .. } | terminal_psi::OperationKind::EstablishStructuralArray { .. } | terminal_psi::OperationKind::EstablishZeroedStructural { .. } | terminal_psi::OperationKind::EstablishStructuralLocal { .. } | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. } | terminal_psi::OperationKind::PrimitiveScalarRead { .. } | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. } | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore { .. } | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. } | terminal_psi::OperationKind::ByteSequenceStore { .. } | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. } | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. } | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. } | terminal_psi::OperationKind::StructuralScalarFieldStore { .. } | terminal_psi::OperationKind::MoveStructuralField { .. } | terminal_psi::OperationKind::StoreStructuralField { .. } | terminal_psi::OperationKind::EstablishScalarCase { .. } | terminal_psi::OperationKind::EstablishStructuralCase { .. } | terminal_psi::OperationKind::StructuralCaseMembership { .. } | terminal_psi::OperationKind::MoveStructuralValue { .. } | terminal_psi::OperationKind::DecomposeStructuralValue { .. } | terminal_psi::OperationKind::TransformContent { .. } | terminal_psi::OperationKind::StructuralLeafCopy { .. } | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. } | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. } | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. } | terminal_psi::OperationKind::ByteSequenceLength { .. } | terminal_psi::OperationKind::ByteSequenceRead { .. } | terminal_psi::OperationKind::ByteSequenceWrite { .. } | terminal_psi::OperationKind::ByteSequenceSubslice { .. } | terminal_psi::OperationKind::ByteSequencePredicate { .. } | terminal_psi::OperationKind::ByteSequenceEqual { .. } | terminal_psi::OperationKind::EstablishElementView { .. } | terminal_psi::OperationKind::EstablishMutableElementView { .. } | terminal_psi::OperationKind::ElementViewLength { .. } | terminal_psi::OperationKind::ElementViewRead { .. } | terminal_psi::OperationKind::ElementViewSubslice { .. } | terminal_psi::OperationKind::ElementViewFixedArray { .. } | terminal_psi::OperationKind::ElementViewWrite { .. } | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. } | terminal_psi::OperationKind::EstablishRecord { .. } | terminal_psi::OperationKind::SelectMachine { .. } | terminal_psi::OperationKind::CallMachine { .. } | terminal_psi::OperationKind::Call { .. } | terminal_psi::OperationKind::CallUnit { .. } | terminal_psi::OperationKind::CallStructuralScalar { .. } | terminal_psi::OperationKind::CallStructural { .. } | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. } | terminal_psi::OperationKind::BoundaryCall { .. } | terminal_psi::OperationKind::PortWrite { .. } | terminal_psi::OperationKind::RegisterAccess { .. } | terminal_psi::OperationKind::IntegerConstant { .. } | terminal_psi::OperationKind::BooleanConstant { .. } | terminal_psi::OperationKind::IeeeFloatConstant { .. } | terminal_psi::OperationKind::FloatResultPolicy { .. } | terminal_psi::OperationKind::IeeeFloatCompare { .. } | terminal_psi::OperationKind::ScalarRepresentationView { .. } | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. } | terminal_psi::OperationKind::BooleanStructuralField { .. } | terminal_psi::OperationKind::ScalarStructuralField { .. } | terminal_psi::OperationKind::BooleanNot { .. } | terminal_psi::OperationKind::BooleanEqual { .. } | terminal_psi::OperationKind::IntegerEqual { .. } | terminal_psi::OperationKind::IntegerLessThan { .. } | terminal_psi::OperationKind::IntegerLessOrEqual { .. } | terminal_psi::OperationKind::IntegerBitwiseNot { .. } | terminal_psi::OperationKind::IntegerBitOp { .. } | terminal_psi::OperationKind::IntegerWiden { .. } | terminal_psi::OperationKind::IntegerExactCast { .. } | terminal_psi::OperationKind::IntegerBitwiseAnd { .. } | terminal_psi::OperationKind::IntegerBitwiseOr { .. } | terminal_psi::OperationKind::IntegerBitwiseXor { .. } | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. } | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. } | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. } | terminal_psi::OperationKind::ExactIntegerShiftRight { .. } | terminal_psi::OperationKind::ExactIntegerAdd { .. } | terminal_psi::OperationKind::ExactIntegerSubtract { .. } | terminal_psi::OperationKind::ExactIntegerMultiply { .. } | terminal_psi::OperationKind::ExactIntegerDivide { .. } | terminal_psi::OperationKind::ExactIntegerRemainder { .. } | terminal_psi::OperationKind::WrappingIntegerDivide { .. } | terminal_psi::OperationKind::WrappingIntegerRemainder { .. } | terminal_psi::OperationKind::SaturatingIntegerDivide { .. } | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. } | terminal_psi::OperationKind::WrappingIntegerAdd { .. } | terminal_psi::OperationKind::SaturatingIntegerAdd { .. } | terminal_psi::OperationKind::WrappingIntegerSubtract { .. } | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. } | terminal_psi::OperationKind::WrappingIntegerMultiply { .. } | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. } | terminal_psi::OperationKind::TrappingInteger { .. } | terminal_psi::OperationKind::AtomicAccess { .. } | terminal_psi::OperationKind::AtomicFence { .. } => None,
                            })
                    })
            {
                let source_lineage =
                    self.stored_at(source_arg.place, &source_arg.path, concerns)?;
                if let Some(mut source_backing) = self.optional_backing(
                    references,
                    &source_lineage,
                    est_block,
                    est_pos,
                    concerns,
                    false,
                )? {
                    if !suffix.is_empty() {
                        for region in &mut source_backing.regions {
                            region.place_is_exact = false;
                        }
                    }
                    regions.extend(source_backing.regions);
                    continue;
                }
            }
            let (DescriptorCallOrigin::NativeAddress {
                machine,
                place,
                projection,
                ..
            }
            | DescriptorCallOrigin::AccessFormation {
                machine,
                place,
                projection,
                ..
            }) = &origin
            else {
                return Ok(None);
            };
            let local = *machine == self.machine
                && self
                    .lowered
                    .structural_place_type(*place)
                    .and_then(|ty| self.declaration(ty, concerns).ok())
                    .is_some_and(|decl| {
                        matches!(decl.shape, StructuralTypeShape::Reference { .. })
                    });
            let (storage, exact) = if local
                && let Some(path) = projection
                    .validate_captured_storage_address(|_| true)
                    .map_err(|detail| self.foreign(concerns, detail))?
            {
                let mut path_to_value = vec![StructuralPathSegment::Referent];
                path_to_value.extend(path);
                (
                    self.stored_beneath(*place, &path_to_value, suffix, concerns)?,
                    true,
                )
            } else {
                (subject.clone(), false)
            };
            regions.push(CapturedRegion {
                place: storage,
                place_is_exact: exact,
                native_storage: true,
                origin: Some(origin),
                window_projection: None,
                index_can_change_on_reentry: true,
            });
        }
        if regions.is_empty() {
            return Ok(None);
        }
        Backing::captured(subject, regions, None)
            .map(Some)
            .map_err(|detail| self.foreign(concerns, detail))
    }

    /// Length of the leading segment prefix that maps to a runtime storage
    /// descriptor coordinate in `terminal-semantics`. Runtime indices, extents,
    /// and `[erased]` fields have no runtime descriptor path and remain in the
    /// suffix appended after backing resolution.
    fn descriptor_prefix_len(&self, place: &Lineage, concerns: Construct) -> Checked<usize> {
        let mut prefix_len = 0usize;
        let _ = self.shape_with(place.root, &place.segments, concerns, |shape, segment| {
            let stops_descriptor = match segment {
                Segment::RuntimeIndex { .. } | Segment::Extent => true,
                Segment::Field(field_id) => {
                    let fields = match shape {
                        Shape::Typed(owner) => {
                            self.declaration(*owner, concerns)?.shape.direct_fields()
                        }
                        Shape::Payload(case) => Some(case.fields.as_slice()),
                        Shape::Scalar(_)
                        | Shape::Atomic(_)
                        | Shape::View
                        | Shape::ArrayWindow { .. } => None,
                    };
                    fields.is_some_and(|fields| {
                        fields
                            .iter()
                            .any(|field| field.id == *field_id && field.relevance.is_erased())
                    })
                }
                Segment::Referent
                | Segment::Case(_)
                | Segment::FixedIndex(_)
                | Segment::FixedRange { .. }
                | Segment::AnyElement
                | Segment::RepresentationView { .. }
                | Segment::UnknownContents => false,
            };
            if stops_descriptor {
                return Ok(false);
            }
            prefix_len += 1;
            Ok(true)
        })?;
        Ok(prefix_len)
    }

    /// Like `backing`, returning `Ok(None)` when a conservative call write
    /// names a reference slot that is inactive on every arrival.
    pub(in crate::storage::places) fn optional_backing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        block: BlockId,
        before: usize,
        concerns: Construct,
        call_write: bool,
    ) -> Checked<Option<Backing>> {
        let borrowed_arrival = self.is_borrowed_arrival(place.root, concerns)?;
        if !borrowed_arrival && !place.segments.contains(&Segment::Referent) {
            return Ok(Some(Backing::direct(place.clone())));
        }
        let requested = before;
        let before = crate::position(
            before.min(self.block(block)?.operations.len()),
            self.machine,
        )?;
        let split = self.descriptor_prefix_len(place, concerns)?;
        let (prefix, suffix) = place.segments.split_at(split);
        if suffix.contains(&Segment::Referent) {
            // `values[index].*` reads a reference the selector picks from a
            // fixed array. Its storage is any element's referent, so the
            // backing keeps every element's referent as a possible address.
            if let Some(elements) = self.selected_reference_elements(place, split, concerns)? {
                let mut parts = Vec::with_capacity(elements.len());
                for element in &elements {
                    let Some(backing) = self.optional_backing(
                        references, element, block, requested, concerns, call_write,
                    )?
                    else {
                        return Ok(None);
                    };
                    parts.push(backing);
                }
                return Backing::union(place, parts)
                    .map(Some)
                    .map_err(|detail| self.foreign(concerns, detail));
            }
            return Err(self.unsupported(
                concerns,
                "reference backing crosses a permission beneath an unresolved selector",
            ));
        }
        let location = Lineage {
            root: place.root,
            segments: prefix.to_vec(),
        }
        .descriptor_location()
        .ok_or_else(|| {
            self.foreign(
                concerns,
                "reference backing has no complete descriptor coordinate",
            )
        })?;
        let at = (block, before);
        let addresses = match references.observed_storage_family(self.lowered, at, &location) {
            Ok(Some(addresses))
                if addresses.iter().any(|source| {
                    matches!(
                        source,
                        DescriptorCallOrigin::NativeAddress { .. }
                            | DescriptorCallOrigin::AccessFormation { .. }
                    )
                }) =>
            {
                if !place.segments.contains(&Segment::Referent) {
                    let mut native_slices = Vec::new();
                    let mut ordinary_addresses = Vec::new();
                    for origin in addresses {
                        if let Some(backing) =
                            self.local_native_slice_backing(references, &origin, concerns)?
                        {
                            // A native slice's element access can affect its backing
                            // allocation without establishing the whole allocation.
                            native_slices.push(backing.enclosing_allocation());
                        } else {
                            ordinary_addresses.push(origin);
                        }
                    }
                    if !native_slices.is_empty() {
                        ordinary_addresses.retain(|origin| {
                            !native_slices
                                .iter()
                                .any(|backing| backing.covers_native_address_bound(origin))
                        });
                        if !ordinary_addresses.is_empty() {
                            native_slices.push(self.captured_backing(
                                place,
                                suffix,
                                ordinary_addresses,
                                None,
                                concerns,
                            )?);
                        }
                        return Backing::union(place, native_slices)
                            .map(Some)
                            .map_err(|detail| self.foreign(concerns, detail));
                    }
                    // Mutable element views returned from provider helpers (such as
                    // `DynamicBuffer<T>::as_mut_slice` -> `resident::borrow_slice_mut`)
                    // carry `NativeAddress` / `AccessFormation` origins without a
                    // `Segment::Referent` crossing; retain them as non-exact native
                    // storage regions so aggregate element writes (`view[i] = value`)
                    // have a sound backing without requiring a local slice anchor.
                    let mut captured_regions = Vec::new();
                    let mut remaining_ordinary = Vec::new();
                    for origin in ordinary_addresses {
                        match origin {
                            DescriptorCallOrigin::NativeAddress { .. }
                            | DescriptorCallOrigin::AccessFormation { .. } => {
                                captured_regions.push(CapturedRegion {
                                    place: place.clone(),
                                    place_is_exact: false,
                                    native_storage: true,
                                    origin: Some(origin),
                                    window_projection: None,
                                    index_can_change_on_reentry: true,
                                });
                            }
                            other @ DescriptorCallOrigin::Invocation { .. }
                            | other @ DescriptorCallOrigin::Empty
                            | other @ DescriptorCallOrigin::Argument { .. }
                            | other @ DescriptorCallOrigin::Literal { .. } => {
                                remaining_ordinary.push(other)
                            }
                        }
                    }
                    if !captured_regions.is_empty() {
                        let mut combined = vec![
                            Backing::captured(place, captured_regions, None)
                                .map_err(|detail| self.foreign(concerns, detail))?,
                        ];
                        if !remaining_ordinary.is_empty() {
                            combined.push(self.captured_backing(
                                place,
                                suffix,
                                remaining_ordinary,
                                None,
                                concerns,
                            )?);
                        }
                        return Backing::union(place, combined)
                            .map(Some)
                            .map_err(|detail| self.foreign(concerns, detail));
                    }
                }
                return self
                    .native_referent_backing(references, place, at, concerns)?
                    .map(Some)
                    .ok_or_else(|| {
                        self.foreign(concerns, "native reference has no current typed referent")
                    });
            }
            Ok(Some(addresses)) => addresses,
            Ok(None) => return Ok(None),
            Err(detail) => {
                if call_write
                    && let Some(addresses) = terminal_semantics::packages::local_call_write_origins(
                        self.module,
                        self.lowered,
                        at,
                        references,
                        &location,
                    )
                {
                    addresses
                } else if call_write
                    && let Some(descriptor) = location
                        .path
                        .split_last()
                        .filter(|(last, _)| **last == terminal_semantics::descriptor_lifetimes::DescriptorPathSegment::Referent)
                        .map(|(_, carrier)| terminal_semantics::descriptor_lifetimes::DescriptorLocation {
                            root: location.root,
                            path: carrier.to_vec(),
                        })
                    && let Some(addresses) = terminal_semantics::provider_write_footprint(
                        self.module,
                        self.lowered,
                        references,
                        at,
                        &descriptor,
                    )
                {
                    // A call can write caller storage through a reference a
                    // provider stored only where that reference's old referent
                    // was: provider-owned storage is outside this machine.
                    addresses
                } else {
                    return self
                        .native_referent_backing(references, place, at, concerns)?
                        .map(Some)
                        .ok_or_else(|| {
                            crate::refusal(
                                crate::storage::owned_cleanup::storage_family_refusal_reason(
                                    detail,
                                ),
                                self.machine,
                                concerns,
                                detail,
                            )
                        });
                }
            }
        };
        let leading_referent_only = matches!(place.segments.first(), Some(Segment::Referent))
            && !place.segments[1..].contains(&Segment::Referent);
        let owner = if borrowed_arrival && !place.segments.contains(&Segment::Referent) {
            match self.root_kind(place.root, concerns)? {
                StructuralPlaceKind::BlockParameter { block, .. } => Some(block),
                StructuralPlaceKind::Parameter { .. }
                | StructuralPlaceKind::Result
                | StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
            }
        } else if leading_referent_only
            && !self.root_replaced_after(at.0, place.root, at.1 as usize)
        {
            Some(at.0)
        } else {
            None
        };
        self.captured_backing(place, suffix, addresses, owner, concerns)
            .map(Some)
    }

    /// A captured reference keeps its owner unless a later write replaces
    /// its logical binding. Writes through the reference only affect its target.
    pub(in crate::storage::places) fn root_replaced_after(
        &self,
        block: BlockId,
        root: PlaceId,
        after: usize,
    ) -> bool {
        let replaces = |row: &Logged| {
            row.destination.segments.is_empty() && !matches!(row.stored, Stored::Vacated)
        };
        let Some(index) = &self.last_root_writes else {
            // Backing resolution also runs while the log is still being formed.
            return self.log.iter().any(|row| {
                row.block == block
                    && row.destination.root == root
                    && row.position > after
                    && replaces(row)
            });
        };
        let last = index.get_or_init(|| LastRootWrites::build(&self.log));
        last.get(&(block, root))
            .is_some_and(|&position| position > after)
    }

    /// Expands any `RuntimeIndex` into a fixed array of literal length (`<= 64`)
    /// into its finite list of concrete descriptor locations, returning `Ok(None)`
    /// if an unexpandable segment remains or the expansion exceeds 64 slots.
    pub(super) fn descriptor_locations(
        &self,
        place: &Lineage,
        concerns: Construct,
    ) -> Checked<Option<Vec<terminal_semantics::descriptor_lifetimes::DescriptorLocation>>> {
        const MAX_EXPANDED_LOCATIONS: usize = 64;
        if let Some(location) = place.descriptor_location() {
            return Ok(Some(vec![location]));
        }
        let mut expanded = Vec::new();
        let mut pending = vec![place.clone()];
        while let Some(current) = pending.pop() {
            if let Some(location) = current.descriptor_location() {
                if expanded.len() >= MAX_EXPANDED_LOCATIONS {
                    return Ok(None);
                }
                expanded.push(location);
                continue;
            }
            let Some(split) = current
                .segments
                .iter()
                .position(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
            else {
                return Ok(None);
            };
            let Some(elements) = self.selected_reference_elements(&current, split, concerns)?
            else {
                return Ok(None);
            };
            if expanded.len() + pending.len() + elements.len() > MAX_EXPANDED_LOCATIONS {
                return Ok(None);
            }
            pending.extend(elements);
        }
        Ok((!expanded.is_empty()).then_some(expanded))
    }

    /// The places a runtime selector at `segments[split]` may name when it
    /// indexes a fixed array of literal length: one lineage per element,
    /// with the selector replaced by that element's fixed index.
    fn selected_reference_elements(
        &self,
        place: &Lineage,
        split: usize,
        concerns: Construct,
    ) -> Checked<Option<Vec<Lineage>>> {
        if !matches!(
            place.segments.get(split),
            Some(Segment::RuntimeIndex { .. })
        ) {
            return Ok(None);
        }
        let array = Lineage {
            root: place.root,
            segments: place.segments[..split].to_vec(),
        };
        let Some(array_type) = self.projection_type(&array, concerns) else {
            return Ok(None);
        };
        let StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        } = self.declaration(array_type, concerns)?.shape
        else {
            return Ok(None);
        };
        // Each element adds one possible address; a large array would
        // multiply every later conflict check, so it stays unsupported.
        const MAX_SELECTED_REFERENCES: u64 = 64;
        if length == 0 || length > MAX_SELECTED_REFERENCES {
            return Ok(None);
        }
        Ok(Some(
            (0..length)
                .map(|position| {
                    let mut element = place.clone();
                    element.segments[split] = Segment::FixedIndex(position);
                    element
                })
                .collect(),
        ))
    }

    /// A borrowed element and a read or write through a view can select the
    /// same inline array cell. Resolve the original selection only when every
    /// offset has one fixed value in this machine.
    pub(in crate::storage::places) fn fixed_array_cell(
        &self,
        source: PlaceId,
        projection: &terminal_semantics::borrowed_storage::Projection,
        concerns: Construct,
    ) -> Checked<Option<(Lineage, StructuralTypeId)>> {
        if projection.is_native_enclosing_storage() {
            return Ok(None);
        }
        let Some(path) = projection.fixed_storage_path_with(|at, value| {
            let (block, position) = at;
            if usize::try_from(position).ok()? > self.block(block).ok()?.operations.len() {
                return None;
            }
            let expressions = self.read_selectors.get_or_init(|| {
                terminal_semantics::descriptor_results::TerminalScalarExpressions::new(self.lowered)
            });
            let (_, literal) = expressions.expression(value)?.integer_value()?;
            super::super::reads::read_selectors::fixed_index(literal)
        }) else {
            return Ok(None);
        };
        let Some((StructuralPathSegment::FixedIndex(position), prefix)) = path.split_last() else {
            return Ok(None);
        };
        if !prefix.iter().all(|step| {
            matches!(
                step,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::Case(_)
                    | StructuralPathSegment::FixedIndex(_)
            )
        }) {
            return Ok(None);
        }
        let mut array = self.stored_at(source, prefix, concerns)?;
        let Some(array_type) = self.projection_type(&array, concerns) else {
            return Ok(None);
        };
        let StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } = self.declaration(array_type, concerns)?.shape
        else {
            return Ok(None);
        };
        if *position >= length {
            return Ok(None);
        }
        array.segments.push(Segment::FixedIndex(*position));
        Ok(Some((array, element)))
    }

    /// Compare offsets only when the range and the selected element use the
    /// same array and units. A second reference crossing can leave the window.
    pub(in crate::storage::places) fn array_window_and_element(
        &self,
        written: &Backing,
        watched: &Backing,
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<Option<(ProgramPoint, IndexSelector, IndexSelector, IndexSelector)>> {
        let ([region], [cell]) = (written.regions.as_slice(), watched.regions.as_slice()) else {
            return Ok(None);
        };
        if written.native_operand.is_some()
            || watched.native_operand.is_some()
            || region.native_storage
            || cell.native_storage
            || !cell.place_is_exact
            || region.index_can_change_on_reentry
            || cell.index_can_change_on_reentry
            || written
                .place
                .segments
                .iter()
                .filter(|step| **step == Segment::Referent)
                .count()
                > 1
        {
            return Ok(None);
        }
        let Some((index, prefix)) = cell.place.segments.split_last() else {
            return Ok(None);
        };
        let Some(element) = backing_index_selector(index) else {
            return Ok(None);
        };
        if !prefix.iter().all(|step| {
            matches!(
                step,
                Segment::Field(_) | Segment::FixedIndex(_) | Segment::Case(_)
            )
        }) {
            return Ok(None);
        }
        let (bounds, captured, comparison) = if let Some(window) = &region.window_projection
            && let Some(formation) = window.collection_formation
        {
            if region.place.root != cell.place.root || region.place.segments != prefix {
                return Ok(None);
            }
            let (Some(bounds), Some(captured)) =
                (window.projection.window, window.projection.captured_at)
            else {
                return Ok(None);
            };
            // The whole view has no use before its one subslice except length
            // and scalar arithmetic. At formation its endpoints may still be
            // ahead of us, so compare after that arithmetic has produced them.
            let comparison = if self.block_point(formation.0, formation.1 as usize)? == point {
                self.block_point(captured.0, captured.1 as usize)?
            } else {
                point
            };
            (bounds, captured, comparison)
        } else {
            let Some(DescriptorCallOrigin::Argument { source, projection }) =
                written.single_window()
            else {
                return Ok(None);
            };
            if *source != cell.place.root {
                return Ok(None);
            }
            let root = self.root_type(*source, concerns)?;
            let Some(window) =
                projection.captured_array_window(self.type_index, root, |(block, index)| {
                    self.block(block)
                        .is_ok_and(|block| (index as usize) < block.operations.len())
                })
            else {
                return Ok(None);
            };
            let array = self.stored_at(*source, window.backing(), concerns)?;
            if array.segments != prefix {
                return Ok(None);
            }
            let (Some(bounds), Some(captured)) = (window.element_offsets, projection.captured_at)
            else {
                return Ok(None);
            };
            (bounds, captured, point)
        };
        // A different loop arrival can renew an endpoint without executing
        // the subslice. Its current value cannot justify the old address.
        if self.graph.in_cycle(captured.0)?
            && !self.graph.dominates(
                self.block_point(captured.0, captured.1 as usize)?,
                comparison,
            )?
        {
            return Ok(None);
        }
        let (start, end) = bounds;
        Ok(Some((
            comparison,
            IndexSelector::Runtime(start),
            IndexSelector::Runtime(end),
            element,
        )))
    }

    /// Ordinary uses and cleanup actions interpret the same authenticated
    /// addresses; only the replay point that supplies them differs.
    pub(in crate::storage::places) fn captured_backing(
        &self,
        subject: &Lineage,
        suffix: &[Segment],
        addresses: Vec<DescriptorCallOrigin>,
        owner: Option<BlockId>,
        concerns: Construct,
    ) -> Checked<Backing> {
        let mut regions = Vec::with_capacity(addresses.len());
        for origin in addresses {
            let DescriptorCallOrigin::Argument { source, projection } = &origin else {
                return Err(self.foreign(
                    concerns,
                    "reference backing is not an original storage address",
                ));
            };
            let retained = match projection.validate_captured_storage_address(|_| true) {
                Ok(path) => path,
                Err(_)
                    if projection.stripped_reference_origin_path().is_some()
                        || projection.is_within_region_enclosing_storage() =>
                {
                    None
                }
                Err(detail) => return Err(self.foreign(concerns, detail)),
            };
            let cell = if retained.is_none() || projection.index_captures().next().is_some() {
                self.fixed_array_cell(*source, projection, concerns)?
            } else {
                None
            };
            let (resolved, place_is_exact) = if let Some((mut cell, _)) = cell {
                cell.segments.extend_from_slice(suffix);
                self.shape(&cell, concerns)?;
                (cell, true)
            } else if let Some(path) = retained {
                (self.stored_beneath(*source, &path, suffix, concerns)?, true)
            } else if let Some(owner) = projection.enclosing_storage() {
                (
                    self.stored_beneath(*source, &owner.path, &[], concerns)?,
                    false,
                )
            } else if projection.stripped_reference_origin_path().is_some() {
                (self.stored_beneath(*source, &[], &[], concerns)?, false)
            } else {
                return Err(
                    self.foreign(concerns, "captured borrow scope has no enclosing storage")
                );
            };
            let mut index_can_change_on_reentry = false;
            for (selector, (block, _)) in projection.index_captures() {
                if self.graph.in_cycle(block)?
                    && !self
                        .lowered
                        .parameters
                        .iter()
                        .any(|param| param.id == selector)
                {
                    index_can_change_on_reentry = true;
                    break;
                }
            }
            regions.push(CapturedRegion {
                place: resolved,
                place_is_exact,
                native_storage: false,
                origin: Some(origin),
                window_projection: None,
                index_can_change_on_reentry,
            });
        }
        Backing::captured(subject, regions, owner).map_err(|detail| self.foreign(concerns, detail))
    }
}

#[cfg(test)]
mod address_comparison_tests {
    use super::*;

    #[test]
    fn a_window_overlaps_its_owner_without_becoming_the_whole_place() {
        use terminal_semantics::borrowed_storage::Projection;

        let root = PlaceId::new(1).unwrap();
        let bounds = Lineage {
            root,
            segments: Vec::new(),
        };
        let subject = Lineage {
            root: PlaceId::new(4).unwrap(),
            segments: Vec::new(),
        };
        let capture = DescriptorCallOrigin::Argument {
            source: root,
            projection: Projection::window(
                ValueId::new(1).unwrap(),
                ValueId::new(2).unwrap(),
                (BlockId::new(1).unwrap(), 0),
            ),
        };
        let window = Backing::captured(
            &subject,
            vec![CapturedRegion {
                place: bounds.clone(),
                place_is_exact: false,
                native_storage: false,
                origin: Some(capture.clone()),
                window_projection: None,
                index_can_change_on_reentry: true,
            }],
            None,
        )
        .unwrap();
        let whole = Backing::direct(bounds);
        assert!(overlap(&Default::default(), &window, &whole));
        assert_eq!(window.place, subject);
        assert_eq!(window.single_place(), None);
        assert_eq!(window.single_window(), Some(&capture));
        assert!(!window.has_alternatives());
        assert!(!window.same_single_region(&whole));
        assert!(!window.definitely_contains(&whole));
        assert!(!whole.definitely_contains(&window));
        assert!(whole.contains_reborrow(&window));
        assert_eq!(
            window.relative_suffix(&whole, &CrossedEntries::new(0)),
            None
        );
    }

    #[test]
    fn complete_address_families_share_the_single_place_overlap_policy() {
        let root = |id| PlaceId::new(id).unwrap();
        let field = |id| Segment::Field(semantic_vocabulary::StructuralFieldId::new(id).unwrap());
        let place = |root, segments| Lineage { root, segments };
        let family = |addresses: Vec<Lineage>| {
            let subject = addresses[0].clone();
            Backing::captured(
                &subject,
                addresses
                    .into_iter()
                    .map(|place| CapturedRegion {
                        place,
                        place_is_exact: true,
                        native_storage: false,
                        origin: None,
                        window_projection: None,
                        index_can_change_on_reentry: false,
                    })
                    .collect(),
                None,
            )
            .unwrap()
        };
        let left = family(vec![
            place(root(1), vec![field(1)]),
            place(root(2), vec![field(1)]),
        ]);
        let disjoint = family(vec![
            place(root(1), vec![field(2)]),
            place(root(3), vec![field(1)]),
        ]);
        assert!(!overlap(&Default::default(), &left, &disjoint));
        assert!(!overlap(&Default::default(), &disjoint, &left));
        let descendant = family(vec![
            place(root(1), vec![field(1), field(2)]),
            place(root(3), vec![field(2)]),
        ]);
        assert!(overlap(&Default::default(), &left, &descendant));
        let runtime = family(vec![
            place(
                root(1),
                vec![Segment::RuntimeIndex {
                    selector: ValueId::new(1).unwrap(),
                }],
            ),
            place(root(2), vec![field(1)]),
        ]);
        let fixed = family(vec![
            place(root(1), vec![Segment::FixedIndex(0)]),
            place(root(3), vec![field(2)]),
        ]);
        assert!(overlap(&Default::default(), &runtime, &fixed));
        let singleton = place(root(1), vec![field(1), field(3)]);
        assert!(overlap(&Default::default(), &singleton, &left));
        assert!(overlap(&Default::default(), &left, &singleton));
        let other_root = place(root(4), vec![field(1)]);
        assert!(!overlap(&Default::default(), &other_root, &left));
        assert!(!overlap(&Default::default(), &left, &other_root));
    }

    #[test]
    fn selected_view_requires_the_direct_lenders_stable_index() {
        let root = PlaceId::new(1).unwrap();
        let index = ValueId::new(1).unwrap();
        let row = Lineage {
            root,
            segments: vec![Segment::RuntimeIndex { selector: index }],
        };
        let lender = Backing::direct(row.clone());
        let captured = |source, selector, changes| {
            let path = [StructuralPathSegment::RuntimeIndex {
                index: selector,
                obligation: ObligationId::new(1).unwrap(),
            }];
            let mut view = Backing::direct(row.clone());
            view.regions[0].origin = Some(DescriptorCallOrigin::Argument {
                source,
                projection: Projection::new(&path).at((BlockId::new(1).unwrap(), 0)),
            });
            view.regions[0].index_can_change_on_reentry = changes;
            view
        };
        let view = captured(root, index, false);
        let projects = |child: &Backing| child.projections_from(std::iter::once(&lender));
        assert!(projects(&view));
        assert!(!lender.definitely_contains(&view));
        assert!(!projects(&captured(root, ValueId::new(2).unwrap(), false)));
        assert!(!projects(&captured(PlaceId::new(2).unwrap(), index, false)));
        assert!(!projects(&captured(root, index, true)));
    }

    #[test]
    fn indexed_field_view_must_reuse_the_lenders_exact_capture() {
        let root = PlaceId::new(1).unwrap();
        let index = ValueId::new(1).unwrap();
        let place = Lineage {
            root,
            segments: vec![
                Segment::RuntimeIndex { selector: index },
                Segment::Field(semantic_vocabulary::StructuralFieldId::new(1).unwrap()),
            ],
        };
        let capture = |index, position| {
            Projection::new(&[StructuralPathSegment::RuntimeIndex {
                index,
                obligation: ObligationId::new(1).unwrap(),
            }])
            .at((BlockId::new(1).unwrap(), position))
        };
        let mut lender = Backing::direct(place.clone());
        lender.regions[0].origin = Some(DescriptorCallOrigin::Argument {
            source: root,
            projection: capture(index, 0),
        });
        lender.regions[0].index_can_change_on_reentry = true;
        let view = |selector, position| {
            Backing::direct(place.clone()).with_window_projection(capture(selector, position))
        };
        let child = view(index, 0);
        assert!(lender.contains_reborrow(&child));
        assert!(!lender.definitely_contains(&child));
        assert!(!lender.contains_reborrow(&view(index, 1)));
        assert!(!lender.contains_reborrow(&view(ValueId::new(2).unwrap(), 0)));
        assert!(!lender.contains_reborrow(&Backing::direct(place.clone())));
        let mut other_field = child.clone();
        other_field.regions[0].place.segments[1] =
            Segment::Field(semantic_vocabulary::StructuralFieldId::new(2).unwrap());
        assert!(!lender.contains_reborrow(&other_field));
    }

    #[test]
    fn whole_storage_and_indexed_reborrow_relations_preserve_soundness_boundaries() {
        let root = |id| PlaceId::new(id).unwrap();
        let field = |id| Segment::Field(semantic_vocabulary::StructuralFieldId::new(id).unwrap());
        let runtime = |id| Segment::RuntimeIndex {
            selector: ValueId::new(id).unwrap(),
        };
        let place = |root, segments| Lineage { root, segments };
        let exact = |p: Lineage| CapturedRegion {
            place: p,
            place_is_exact: true,
            native_storage: false,
            origin: None,
            window_projection: None,
            index_can_change_on_reentry: false,
        };
        let family = |regions: Vec<CapturedRegion>| {
            let subject = regions[0].place.clone();
            Backing::captured(&subject, regions, None).unwrap()
        };

        // `covers_whole_storage` accepts dynamic/windowed children beneath an exact index-free prefix,
        // and rejects runtime-indexed or non-exact parents and unrelated roots.
        let array = Backing::direct(place(root(1), vec![field(3)]));
        let dynamic_elem = Backing::direct(place(root(1), vec![field(3), runtime(1)]));
        let other_root = Backing::direct(place(root(2), vec![field(3), runtime(1)]));
        assert!(array.covers_whole_storage(&dynamic_elem));
        assert!(!dynamic_elem.covers_whole_storage(&array));
        assert!(!array.covers_whole_storage(&other_root));

        // `contains_reborrow` accepts `RuntimeIndex -> FixedIndex(0..N)` expansion and
        // rejects mismatches in root or field.
        let runtime_elem = Backing::direct(place(root(1), vec![field(3), runtime(1)]));
        let expanded = family(vec![
            exact(place(
                root(1),
                vec![field(3), Segment::FixedIndex(0), field(9)],
            )),
            exact(place(
                root(1),
                vec![field(3), Segment::FixedIndex(1), field(9)],
            )),
        ]);
        let wrong_field = family(vec![exact(place(
            root(1),
            vec![field(4), Segment::FixedIndex(0)],
        ))]);
        assert!(runtime_elem.contains_reborrow(&expanded));
        assert!(!runtime_elem.contains_reborrow(&wrong_field));

        // After a join the reborrow must still correspond in both directions.
        // A runtime-indexed owner can account for the expanded family but
        // cannot cover a different field or an additional incoming lender.
        assert!(expanded.projections_from([&runtime_elem].into_iter()));
        assert!(!expanded.projections_from([&runtime_elem, &other_root].into_iter()));
        assert!(!wrong_field.projections_from([&runtime_elem].into_iter()));
        assert!(!other_root.projections_from([&runtime_elem].into_iter()));
        let joined = family(vec![
            exact(place(
                root(1),
                vec![field(3), Segment::FixedIndex(0), field(9)],
            )),
            exact(place(
                root(2),
                vec![field(3), Segment::FixedIndex(1), field(9)],
            )),
        ]);
        assert!(joined.projections_from([&runtime_elem, &other_root].into_iter()));
        assert!(!joined.projections_from([&runtime_elem].into_iter()));
        let different_selector = Backing::direct(place(root(1), vec![field(3), runtime(2)]));
        assert!(!different_selector.projections_from([&runtime_elem].into_iter()));

        // `covers_complete_fixed_array_reborrow` accepts an enclosing fixed array only when
        // every index 0..N is covered as an exact element region of the parent.
        let complete = family(vec![
            exact(place(root(1), vec![field(3), Segment::FixedIndex(0)])),
            exact(place(root(1), vec![field(3), Segment::FixedIndex(1)])),
            exact(place(root(1), vec![field(3), Segment::FixedIndex(2)])),
        ]);
        let partial = family(vec![
            exact(place(root(1), vec![field(3), Segment::FixedIndex(0)])),
            exact(place(root(1), vec![field(3), Segment::FixedIndex(1)])),
        ]);
        let subfield_only = family(vec![
            exact(place(
                root(1),
                vec![field(3), Segment::FixedIndex(0), field(9)],
            )),
            exact(place(
                root(1),
                vec![field(3), Segment::FixedIndex(1), field(9)],
            )),
            exact(place(
                root(1),
                vec![field(3), Segment::FixedIndex(2), field(9)],
            )),
        ]);
        let len_of = |p: &Lineage| -> Result<Option<u64>, ()> {
            Ok((p.segments == [field(3)]).then_some(3))
        };
        assert!(
            complete
                .covers_complete_fixed_array_reborrow(&array, len_of)
                .unwrap()
        );
        assert!(
            !partial
                .covers_complete_fixed_array_reborrow(&array, len_of)
                .unwrap()
        );
        assert!(
            !subfield_only
                .covers_complete_fixed_array_reborrow(&array, len_of)
                .unwrap()
        );
        let wrong_array = Backing::direct(place(root(1), vec![field(4)]));
        assert!(
            !complete
                .covers_complete_fixed_array_reborrow(&wrong_array, len_of)
                .unwrap()
        );
        let other_root_array = Backing::direct(place(root(2), vec![field(3)]));
        assert!(
            !complete
                .covers_complete_fixed_array_reborrow(&other_root_array, len_of)
                .unwrap()
        );
    }
}
