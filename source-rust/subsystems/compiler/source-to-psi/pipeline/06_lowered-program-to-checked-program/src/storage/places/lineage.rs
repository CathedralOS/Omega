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
    Payload(Lineage),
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

pub(crate) fn lineage(
    machine: MachineId,
    places: &IdTable<ExactPlaceId, PlaceRow>,
    place: ExactPlaceId,
) -> Checked<Lineage> {
    let mut segments = Vec::new();
    let mut at = place;
    for _ in 0..places.len() {
        let row = terminal_check_tables::row(places, at, machine, Construct::Place(at))?;
        match row.origin {
            PlaceOrigin::Root(root) => {
                segments.reverse();
                return Ok(Lineage { root, segments });
            }
            PlaceOrigin::Projection { parent, segment } => {
                segments.push(segment);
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
        if left_range
            .clone()
            .any(|index| left.address(index).segments.len() == depth)
            || right_range
                .clone()
                .any(|index| right.address(index).segments.len() == depth)
        {
            return true;
        }
        let first = left.address(left_range.start).segments[depth];
        let mut differing = false;
        for segment in left_range
            .clone()
            .map(|index| left.address(index).segments[depth])
            .chain(
                right_range
                    .clone()
                    .map(|index| right.address(index).segments[depth]),
            )
        {
            if segment != first {
                differing = true;
                if terminal_semantics::storage::place_paths::may_overlap(
                    &Default::default(),
                    &[first],
                    &[segment],
                ) {
                    return true;
                }
            }
        }
        if !differing {
            return paths(left, left_range, right, right_range, depth + 1, fields);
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
                        let i = partition(right, right_range.clone(), |path, _| {
                            path.segments[depth] < other
                        });
                        if i < right_range.end && right.address(i).segments[depth] == other {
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
            let a = left.address(left_index).segments[depth];
            let b = right.address(right_index).segments[depth];
            let left_end = partition(left, left_index..left_range.end, |place, _| {
                place.segments[depth] == a
            });
            let right_end = partition(right, right_index..right_range.end, |place, _| {
                place.segments[depth] == b
            });
            match a.cmp(&b) {
                std::cmp::Ordering::Less => left_index = left_end,
                std::cmp::Ordering::Greater => right_index = right_end,
                std::cmp::Ordering::Equal => {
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

    let mut left_index = 0;
    let mut right_index = 0;
    while left_index < left.address_count() && right_index < right.address_count() {
        let a = (
            left.address(left_index).root,
            left.native_storage(left_index),
        );
        let b = (
            right.address(right_index).root,
            right.native_storage(right_index),
        );
        let left_end = partition(left, left_index..left.address_count(), |place, i| {
            (place.root, left.native_storage(i)) == a
        });
        let right_end = partition(right, right_index..right.address_count(), |place, i| {
            (place.root, right.native_storage(i)) == b
        });
        match a.cmp(&b) {
            std::cmp::Ordering::Less => left_index = left_end,
            std::cmp::Ordering::Greater => right_index = right_end,
            std::cmp::Ordering::Equal => {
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
/// A shared view whose field type carries primitive byte predicates is one
/// too, when the empty view, its zero, satisfies them: a record holding it is
/// then zero-constructible like any other, and each store into the field is
/// judged against the predicates (`Storage::byte_predicate_establishments`). One the
/// empty view does not satisfy would make its owner gated, which this route
/// does not judge.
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
        StructuralFieldType::ByteSequence(carrier) => shared(carrier),
        StructuralFieldType::PredicateByteSequence {
            carrier,
            predicates,
        } => shared(carrier) && predicates.holds_for(&[]),
        _ => false,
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
        ScalarType::Callable(_) => false,
        _ => matches!(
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
    pub(in crate::storage::places) entry: Vec<Option<ValueId>>,
    pub(in crate::storage::places) calls: Vec<Vec<(ExactPlaceId, ValueId)>>,
    pub(in crate::storage::places) entry_cases: Vec<CaseName>,
    pub(in crate::storage::places) call_cases: Vec<Vec<CaseName>>,
    pub(in crate::storage::places) reaching_budget: usize,
}

impl StorageBoundaries {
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
        let mut contents = Self {
            reaching_budget,
            entry: vec![None; tables.places.len()],
            calls: vec![Vec::new(); graph.operation_count()],
            entry_cases: Vec::new(),
            call_cases: vec![Vec::new(); graph.operation_count()],
        };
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
                    None => contents.entry_cases.push(name),
                    Some(call) => contents
                        .call_cases
                        .get_mut(index(call.get()))
                        .ok_or_else(|| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                machine,
                                Construct::Value(value),
                                "storage case names a call past the end of this machine",
                            )
                        })?
                        .push(name),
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
            let entry = contents.entry.get_mut(index(place.get())).ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Value(value),
                    "content of a place past the end of this machine",
                )
            })?;
            if let Some(call) = after {
                let returned = contents.calls.get_mut(index(call.get())).ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine,
                        Construct::Value(value),
                        "storage content names a call past the end of this machine",
                    )
                })?;
                returned.push((place, value));
            } else {
                *entry = Some(value);
            }
        }
        Ok(std::sync::Arc::new(contents))
    }
}
