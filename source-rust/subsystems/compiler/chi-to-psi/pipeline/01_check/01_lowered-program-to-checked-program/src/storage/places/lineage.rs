// Place lineages, conservative address-family overlap, and immutable
// entry/call storage boundary indices shared across checking phases.

use super::*;

/// A place as its root and the segments from the root down to it. A place
/// the table has not interned (a leaf beneath a place used whole) has a
/// lineage too, which is why the walk works on lineages.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Lineage {
    pub(in crate::storage::places) root: PlaceId,
    pub(in crate::storage::places) segments: Vec<Segment>,
}

/// A complete storage-address family, sorted by root and then path.
/// Unknown or empty captured families are refused before this interface.
pub(crate) trait StorageAddresses {
    fn native_storage(&self, _index: usize) -> bool {
        false
    }
    fn address_count(&self) -> usize;
    fn address(&self, index: usize) -> &Lineage;
}

impl StorageAddresses for Lineage {
    fn address_count(&self) -> usize {
        1
    }

    fn address(&self, index: usize) -> &Lineage {
        &std::slice::from_ref(self)[index]
    }
}

pub(in crate::storage::places) enum CallWriteAccess {
    Ordinary,
    BorrowUpgrade,
    SharedAtomic,
    /// Every argument that lends the destination is write-only, so the
    /// callee replaces it without observing the descriptors it held.
    WriteOnly,
}

/// Descriptor storage and the payload it permits access to are different
/// places. Initializing or replacing a descriptor does not write payload bytes.
pub(in crate::storage::places) enum StorageEffect {
    /// Retain the lender resolved while recording this call's possible write.
    CallWrite {
        place: Lineage,
        backing: Backing,
        access: CallWriteAccess,
    },
    NativeWrite(Lineage, Backing),
    Storage(Lineage),
    Payload {
        place: Lineage,
        path: Vec<StructuralPathSegment>,
    },
}

impl Lineage {
    /// The same subvalue after its containing storage has been transferred.
    pub(in crate::storage::places) fn beneath(&self, suffix: &[Segment]) -> Self {
        let mut segments = Vec::with_capacity(self.segments.len() + suffix.len());
        segments.extend_from_slice(&self.segments);
        segments.extend_from_slice(suffix);
        Self {
            root: self.root,
            segments,
        }
    }

    pub(crate) fn descriptor_location(
        &self,
    ) -> Option<terminal_semantics::descriptor_lifetimes::DescriptorLocation> {
        use terminal_semantics::descriptor_lifetimes::DescriptorLocation;
        DescriptorLocation::captured(self.root, &self.segments)
    }
}

pub(crate) fn root_of_place(
    machine: MachineId,
    places: &terminal_check_tables::PlaceRows,
    place: ExactPlaceId,
) -> Checked<PlaceId> {
    visit_path(machine, places, place, |_| {})
}

pub(crate) fn lineage(
    machine: MachineId,
    places: &terminal_check_tables::PlaceRows,
    place: ExactPlaceId,
) -> Checked<Lineage> {
    lineage_with_segments(machine, places, place, Vec::new())
}

/// A batch of snapshots can reuse the same path storage between leaves.
pub(super) fn lineage_with_segments(
    machine: MachineId,
    places: &terminal_check_tables::PlaceRows,
    place: ExactPlaceId,
    mut segments: Vec<Segment>,
) -> Checked<Lineage> {
    segments.clear();
    let root = visit_path(machine, places, place, |segment| segments.push(segment))?;
    segments.reverse();
    Ok(Lineage { root, segments })
}

fn visit_path(
    machine: MachineId,
    places: &terminal_check_tables::PlaceRows,
    place: ExactPlaceId,
    mut visit: impl FnMut(Segment),
) -> Checked<PlaceId> {
    let mut at = place;
    for _ in 0..places.len() {
        let row = places.checked(at, machine, Construct::Place(at))?;
        match row.origin {
            PlaceOrigin::Root(root) => return Ok(root),
            PlaceOrigin::Projection { parent, segment } => {
                visit(segment);
                at = parent;
            }
        }
    }
    Err(refusal(
        RefusalReason::ForeignIdentity,
        machine,
        Construct::Place(place),
        "a structural place lineage does not reach an owning root",
    ))
}

/// The shared conservative comparison for storage addresses.
///
/// Different roots and fixed indices are disjoint. Record fields can share physical bits. A place
/// shares storage with its ancestors and descendants. Variant payloads can
/// overlay, and different runtime selectors alone do not prove disjointness
/// (structural_access.md). The semantic path comparison owns these rules.
///
/// This operation accepts a single lineage or a complete captured-address
/// family, including leaves the place table has not interned.
pub(crate) fn overlap(
    fields: &terminal_psi::OverlappingFields,
    left: &impl StorageAddresses,
    right: &impl StorageAddresses,
) -> bool {
    // The admitted families are complete, nonempty and sorted by root/path.
    // Partition them by common prefixes rather than multiplying arrivals.
    fn partition(
        addresses: &impl StorageAddresses,
        range: std::ops::Range<usize>,
        mut same: impl FnMut(&Lineage, usize) -> bool,
    ) -> usize {
        let mut start = range.start;
        let mut end = range.end;
        while start < end {
            let middle = start + (end - start) / 2;
            if same(addresses.address(middle), middle) {
                start = middle + 1;
            } else {
                end = middle;
            }
        }
        start
    }

    fn paths(
        left: &impl StorageAddresses,
        left_range: std::ops::Range<usize>,
        right: &impl StorageAddresses,
        right_range: std::ops::Range<usize>,
        depth: usize,
        fields: &terminal_psi::OverlappingFields,
    ) -> bool {
        if left_range.len() == 1 && right_range.len() == 1 {
            return terminal_psi::types::descriptor_locations::may_overlap(
                fields,
                &left.address(left_range.start).segments[depth..],
                &right.address(right_range.start).segments[depth..],
            );
        }
        if left.address(left_range.start).segments.len() == depth
            || right.address(right_range.start).segments.len() == depth
        {
            return true;
        }
        let first = left.address(left_range.start).segments[depth];
        if left.address(left_range.end - 1).segments[depth] == first
            && right.address(right_range.start).segments[depth] == first
            && right.address(right_range.end - 1).segments[depth] == first
        {
            return paths(left, left_range, right, right_range, depth + 1, fields);
        }
        let empty_fields = terminal_psi::OverlappingFields::default();
        let mut last = first;
        for segment in left_range
            .clone()
            .map(|index| left.address(index).segments[depth])
            .chain(
                right_range
                    .clone()
                    .map(|index| right.address(index).segments[depth]),
            )
        {
            if segment != last {
                last = segment;
                if segment != first
                    && terminal_semantics::storage::place_paths::may_overlap(
                        &empty_fields,
                        &[first],
                        &[segment],
                    )
                {
                    return true;
                }
            }
        }
        if !fields.is_empty() {
            // Distinct ordered field groups can intersect. Look up just their
            // declared neighbors in the opposite family at this common prefix.
            let mut at = left_range.start;
            while at < left_range.end {
                let segment = left.address(at).segments[depth];
                if let Segment::Field(field) = segment {
                    for other in fields.siblings(field) {
                        let other = Segment::Field(other);
                        let target_index = partition(right, right_range.clone(), |path, _| {
                            path.segments[depth] < other
                        });
                        if target_index < right_range.end
                            && right.address(target_index).segments[depth] == other
                        {
                            return true;
                        }
                    }
                }
                at = partition(left, at..left_range.end, |path, _| {
                    path.segments[depth] == segment
                });
            }
        }
        let mut left_index = left_range.start;
        let mut right_index = right_range.start;
        while left_index < left_range.end && right_index < right_range.end {
            let left_segment = left.address(left_index).segments[depth];
            let right_segment = right.address(right_index).segments[depth];
            match left_segment.cmp(&right_segment) {
                std::cmp::Ordering::Less => {
                    left_index = partition(left, left_index + 1..left_range.end, |place, _| {
                        place.segments[depth] < right_segment
                    });
                }
                std::cmp::Ordering::Greater => {
                    right_index = partition(right, right_index + 1..right_range.end, |place, _| {
                        place.segments[depth] < left_segment
                    });
                }
                std::cmp::Ordering::Equal => {
                    let left_end = partition(left, left_index + 1..left_range.end, |place, _| {
                        place.segments[depth] == left_segment
                    });
                    let right_end =
                        partition(right, right_index + 1..right_range.end, |place, _| {
                            place.segments[depth] == right_segment
                        });
                    if paths(
                        left,
                        left_index..left_end,
                        right,
                        right_index..right_end,
                        depth + 1,
                        fields,
                    ) {
                        return true;
                    }
                    left_index = left_end;
                    right_index = right_end;
                }
            }
        }
        false
    }

    if left.address_count() == 1 && right.address_count() == 1 {
        let left_addr = left.address(0);
        let right_addr = right.address(0);
        return left_addr.root == right_addr.root
            && left.native_storage(0) == right.native_storage(0)
            && terminal_psi::types::descriptor_locations::may_overlap(
                fields,
                &left_addr.segments,
                &right_addr.segments,
            );
    }

    let mut left_index = 0;
    let mut right_index = 0;
    let left_count = left.address_count();
    let right_count = right.address_count();
    while left_index < left_count && right_index < right_count {
        let left_key = (
            left.address(left_index).root,
            left.native_storage(left_index),
        );
        let right_key = (
            right.address(right_index).root,
            right.native_storage(right_index),
        );
        match left_key.cmp(&right_key) {
            std::cmp::Ordering::Less => {
                left_index = partition(left, left_index + 1..left_count, |place, address_index| {
                    (place.root, left.native_storage(address_index)) < right_key
                });
            }
            std::cmp::Ordering::Greater => {
                right_index = partition(
                    right,
                    right_index + 1..right_count,
                    |place, address_index| {
                        (place.root, right.native_storage(address_index)) < left_key
                    },
                );
            }
            std::cmp::Ordering::Equal => {
                let left_end =
                    partition(left, left_index + 1..left_count, |place, address_index| {
                        (place.root, left.native_storage(address_index)) == left_key
                    });
                let right_end = partition(
                    right,
                    right_index + 1..right_count,
                    |place, address_index| {
                        (place.root, right.native_storage(address_index)) == right_key
                    },
                );
                if paths(
                    left,
                    left_index..left_end,
                    right,
                    right_index..right_end,
                    0,
                    fields,
                ) {
                    return true;
                }
                left_index = left_end;
                right_index = right_end;
            }
        }
    }
    false
}

/// Whether a field stores a shared byte view, the one view a record holds:
/// structural_access.md, "`StructuralByteViewFieldStore` replaces the
/// descriptor of one shared borrowed-view field"; "Qualified mutable,
/// write-only, and access-unspecified view fields remain unsupported". A
/// predicate-bearing view owes proofs this route does not state yet, so it
/// is not one of these.
///
/// A shared view whose field type carries primitive byte predicates is stored
/// inline as a view descriptor; each store into the field is judged against
/// those predicates (`Storage::byte_predicate_establishments`), while
/// zero-construction checks reject predicates that do not hold for the empty
/// view (`zeroed_structural`).
pub(in crate::storage::places) fn is_stored_view(field_type: &StructuralFieldType) -> bool {
    let shared = |carrier: &terminal_psi::ByteSequenceCarrier| {
        matches!(
            carrier,
            terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
            }
        )
    };
    match field_type {
        StructuralFieldType::ByteSequence(carrier)
        | StructuralFieldType::PredicateByteSequence { carrier, .. } => shared(carrier),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::Structural(_)
        | StructuralFieldType::Erased { .. } => false,
    }
}

// A shared view is one established descriptor. Its backing is supplied by
// construction or borrowing; checking a whole value does not project elements
// or invent a fixed extent. Mutable views still need their separate custody.
pub(in crate::storage::places) fn is_shared_view(shape: &StructuralTypeShape) -> bool {
    shape.is_shared_readable_byte_view()
        || matches!(
            shape,
            StructuralTypeShape::ElementView {
                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                ..
            }
        )
}

pub(in crate::storage::places) fn provider_value_scalar(scalar: ScalarType) -> bool {
    match scalar {
        ScalarType::Integer(integer) if integer.is_address() => true,
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => false,
        ScalarType::BooleanBits(_) | ScalarType::Integer(_) | ScalarType::IeeeFloat(_) => matches!(
            terminal_semantics::reference_storage_byte_width(scalar),
            Some(1..=8)
        ),
    }
}

pub(in crate::storage::places) fn asked_root(asked: Asked<'_>) -> PlaceId {
    asked.place().root
}

/// Lowering fixes the snapshot names and control-flow shape before inference
/// can publish contracts. Each proof phase reads the same boundary indices.
pub(crate) struct StorageBoundaries {
    pub(in crate::storage::places) entry: Vec<Option<ValueId>>, // Indexed by `ExactPlaceId - 1`; `Some` holds the entry snapshot value.
    pub(in crate::storage::places) entry_values: Vec<(ExactPlaceId, ValueId)>, // Dense sorted `(place, value)` list for `after: None` storage contents.
    call_offsets: Vec<u32>, // CSR offsets per operation slot into `call_entries`; empty when no call publishes snapshots.
    call_entries: Vec<(ExactPlaceId, ValueId)>, // Sorted by `ExactPlaceId` within each call slot for binary search.
    pub(in crate::storage::places) entry_cases: Vec<CaseName>, // Sorted by `(place, case)` at machine entry.
    call_case_offsets: Vec<u32>, // CSR offsets per operation slot into `call_case_entries`.
    call_case_entries: Vec<CaseName>, // Sorted by `(place, case)` within each call slot.
    pub(in crate::storage::places) reaching_budget: usize, // Upper bound on copy-chain depth (`ops + block_args + 1`).
}

impl StorageBoundaries {
    #[inline]
    pub(in crate::storage::places) fn call_values(
        &self,
        op_slot: usize,
    ) -> &[(ExactPlaceId, ValueId)] {
        if self.call_offsets.is_empty() || op_slot + 1 >= self.call_offsets.len() {
            return &[];
        }
        let start = self.call_offsets[op_slot] as usize;
        let end = self.call_offsets[op_slot + 1] as usize;
        &self.call_entries[start..end]
    }

    #[inline]
    pub(in crate::storage::places) fn call_case_values(&self, op_slot: usize) -> &[CaseName] {
        if self.call_case_offsets.is_empty() || op_slot + 1 >= self.call_case_offsets.len() {
            return &[];
        }
        let start = self.call_case_offsets[op_slot] as usize;
        let end = self.call_case_offsets[op_slot + 1] as usize;
        &self.call_case_entries[start..end]
    }

    #[inline]
    pub(in crate::storage::places) fn call_case_boundaries(
        &self,
    ) -> impl Iterator<Item = (usize, &[CaseName])> + '_ {
        let op_count = self.call_case_offsets.len().saturating_sub(1);
        (0..op_count).filter_map(move |op_slot| {
            let start = self.call_case_offsets[op_slot] as usize;
            let end = self.call_case_offsets[op_slot + 1] as usize;
            (start < end).then_some((op_slot, &self.call_case_entries[start..end]))
        })
    }

    fn build_csr<T: Copy>(op_count: usize, raw: Vec<(u32, T)>) -> (Vec<u32>, Vec<T>) {
        if raw.is_empty() {
            return (Vec::new(), Vec::new());
        }
        let mut counts = vec![0u32; op_count];
        for &(op_slot, _) in &raw {
            counts[op_slot as usize] += 1;
        }
        let mut offsets = Vec::with_capacity(op_count + 1);
        offsets.push(0u32);
        let mut running = 0u32;
        for count in counts {
            running += count;
            offsets.push(running);
        }
        let mut cursors = offsets[..op_count].to_vec();
        let mut entries = Vec::with_capacity(raw.len());
        entries.resize(raw.len(), raw[0].1);
        for (op_slot, item) in raw {
            let slot = op_slot as usize;
            let destination = cursors[slot] as usize;
            entries[destination] = item;
            cursors[slot] += 1;
        }
        (offsets, entries)
    }

    pub(crate) fn form(
        machine: MachineId,
        lowered: &TerminalMachine,
        tables: &MachineTables,
        graph: &Graph,
    ) -> Checked<std::sync::Arc<Self>> {
        // First, because every lineage below is read through the place
        // table's parent links.
        log::places_are_interned(machine, tables)?;
        let reaching_budget = lowered
            .blocks
            .iter()
            .map(|block| {
                block.operations.len()
                    + block
                        .terminator
                        .successor_block_arguments()
                        .iter()
                        .map(|arguments| arguments.len())
                        .sum::<usize>()
            })
            .sum::<usize>()
            + 1;
        let op_count = graph.operation_count();
        let mut entry = vec![None; tables.places.len()];
        let mut entry_values = Vec::new();
        let mut entry_cases = Vec::new();
        let mut raw_calls: Vec<(u32, (ExactPlaceId, ValueId))> =
            Vec::with_capacity(tables.values.len() / 4);
        let mut raw_call_cases: Vec<(u32, CaseName)> = Vec::new();
        let mut previous = None;
        let mut previous_case = None;
        for (value, row) in tables.values.iter() {
            if let ValueOrigin::StorageCase { place, case, after } = row.origin {
                let key = (place, after, case);
                if previous_case.is_some_and(|previous| previous >= key) {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Value(value),
                        "storage case values are not in the order of their places, boundaries and cases",
                    ));
                }
                previous_case = Some(key);
                if index(place.get()) >= tables.places.len() {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Value(value),
                        "case of a place past the end of this machine",
                    ));
                }
                let name = CaseName { place, case, value };
                match after {
                    None => entry_cases.push(name),
                    Some(call) => {
                        let call_slot = index(call.get());
                        let call_slot_u32 = u32::try_from(call_slot)
                            .ok()
                            .filter(|_| call_slot < op_count)
                            .ok_or_else(|| {
                                refusal(
                                    RefusalReason::ForeignIdentity,
                                    machine,
                                    Construct::Value(value),
                                    "storage case names a call past the end of this machine",
                                )
                            })?;
                        raw_call_cases.push((call_slot_u32, name));
                    }
                }
                continue;
            }
            let ValueOrigin::StorageContent { place, after } = row.origin else {
                continue;
            };
            let key = (place, after);
            if previous.is_some_and(|previous| previous >= key) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Value(value),
                    "storage content values are not in the order of their leaves and call boundaries",
                ));
            }
            previous = Some(key);
            let entry_slot = entry.get_mut(index(place.get())).ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Value(value),
                    "content of a place past the end of this machine",
                )
            })?;
            if let Some(call) = after {
                let call_slot = index(call.get());
                let call_slot_u32 = u32::try_from(call_slot)
                    .ok()
                    .filter(|_| call_slot < op_count)
                    .ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            machine,
                            Construct::Value(value),
                            "storage content names a call past the end of this machine",
                        )
                    })?;
                raw_calls.push((call_slot_u32, (place, value)));
            } else {
                *entry_slot = Some(value);
                entry_values.push((place, value));
            }
        }
        let (call_offsets, call_entries) = Self::build_csr(op_count, raw_calls);
        let (call_case_offsets, call_case_entries) = Self::build_csr(op_count, raw_call_cases);
        Ok(std::sync::Arc::new(Self {
            entry,
            entry_values,
            call_offsets,
            call_entries,
            entry_cases,
            call_case_offsets,
            call_case_entries,
            reaching_budget,
        }))
    }
}

#[cfg(test)]
mod tests {
    // Place lineages, conservative address-family overlap, and immutable
    // entry/call storage boundary indices shared across checking phases.

    use super::*;
    use semantic_vocabulary::StructuralFieldId;

    struct Family(Vec<(Lineage, bool)>);

    impl StorageAddresses for Family {
        fn native_storage(&self, index: usize) -> bool {
            self.0[index].1
        }

        fn address_count(&self) -> usize {
            self.0.len()
        }

        fn address(&self, index: usize) -> &Lineage {
            &self.0[index].0
        }
    }

    fn place(root: u64, segments: &[Segment]) -> Lineage {
        Lineage {
            root: PlaceId::new(root).unwrap(),
            segments: segments.to_vec(),
        }
    }

    fn field(id: u64) -> Segment {
        Segment::Field(StructuralFieldId::new(id).unwrap())
    }

    #[test]
    fn overlap_fast_paths_agree_across_single_and_sorted_families() {
        let empty = terminal_psi::OverlappingFields::default();

        // Single-address fast path (same root vs native flag vs disjoint fixed index).
        let first_element = Family(vec![(place(1, &[Segment::FixedIndex(0)]), false)]);
        let native_first_element = Family(vec![(place(1, &[Segment::FixedIndex(0)]), true)]);
        let second_element = Family(vec![(place(1, &[Segment::FixedIndex(1)]), false)]);
        let nested_field = Family(vec![(place(1, &[Segment::FixedIndex(0), field(2)]), false)]);
        assert!(!overlap(&empty, &first_element, &native_first_element));
        assert!(!overlap(&empty, &first_element, &second_element));
        assert!(overlap(&empty, &first_element, &nested_field));

        // Identical-prefix O(1) recursion into deep differing fields.
        let left = Family(vec![
            (place(1, &[field(1), field(2), field(10)]), false),
            (place(1, &[field(1), field(2), field(20)]), false),
        ]);
        let right_disjoint = Family(vec![
            (place(1, &[field(1), field(2), field(15)]), false),
            (place(1, &[field(1), field(2), field(25)]), false),
        ]);
        let right_hit = Family(vec![
            (place(1, &[field(1), field(2), field(15)]), false),
            (place(1, &[field(1), field(2), field(20)]), false),
        ]);
        assert!(!overlap(&empty, &left, &right_disjoint));
        assert!(overlap(&empty, &left, &right_hit));

        // Sorted shortest-prefix O(1) check: ancestor [field(1)] sorts first and overlaps descendant.
        let ancestor = Family(vec![
            (place(1, &[field(1)]), false),
            (place(1, &[field(1), field(2), field(30)]), false),
        ]);
        assert!(overlap(&empty, &ancestor, &right_disjoint));
        assert!(overlap(&empty, &right_disjoint, &ancestor));

        // Multi-root and multi-segment galloping skips across disjoint prefixes to a late hit or miss.
        let multi_root_left = Family(vec![
            (place(1, &[field(1)]), false),
            (place(2, &[field(1)]), false),
            (place(3, &[field(1)]), false),
            (place(10, &[field(1), field(2)]), false),
            (place(10, &[field(1), field(5)]), false),
            (place(10, &[field(1), field(9)]), false),
        ]);
        let multi_root_miss = Family(vec![
            (place(4, &[field(1)]), false),
            (place(7, &[field(1)]), false),
            (place(10, &[field(1), field(3)]), false),
            (place(10, &[field(1), field(8)]), false),
            (place(10, &[field(1), field(12)]), false),
        ]);
        let multi_root_hit = Family(vec![
            (place(5, &[field(1)]), false),
            (place(10, &[field(1), field(3)]), false),
            (place(10, &[field(1), field(9)]), false),
        ]);
        assert!(!overlap(&empty, &multi_root_left, &multi_root_miss));
        assert!(!overlap(&empty, &multi_root_miss, &multi_root_left));
        assert!(overlap(&empty, &multi_root_left, &multi_root_hit));
        assert!(overlap(&empty, &multi_root_hit, &multi_root_left));
    }
}
