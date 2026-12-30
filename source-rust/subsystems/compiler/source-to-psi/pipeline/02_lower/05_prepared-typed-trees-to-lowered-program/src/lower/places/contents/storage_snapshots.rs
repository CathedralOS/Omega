// Canonical StorageContent and StorageCase snapshot emission and resolution.

use super::*;

#[derive(Default)]
pub(in crate::lower) struct SnapshotScratch {
    root_kind: Vec<Option<StructuralPlaceKind>>,
    entry_state: Vec<u8>,
    overwrite_ranges: Vec<(u32, u32)>,
    has_overwrite_above: Vec<bool>,
    calls: Vec<OperationId>,
}

impl Lowering<'_> {
    pub(in crate::lower) fn name_storage_contents(
        &mut self,
        machine: &TerminalMachine,
        scratch: &mut SnapshotScratch,
    ) -> Checked<()> {
        let has_contents = self.demanded_places.iter().any(|row| row.content.is_some());
        let has_cases = self.demanded_places.iter().any(|row| row.case.is_some());
        if !has_contents && !has_cases {
            return Ok(());
        }
        let overwrites: Vec<_> = if self.writes.is_empty() {
            Vec::new()
        } else {
            let mut call_operations: Vec<_> = machine
                .blocks
                .iter()
                .flat_map(|block| &block.operations)
                .filter(|operation| {
                    operation.kind.declared_invocation().is_some()
                        || operation.kind.callable_invocation().is_some()
                })
                .map(|operation| operation.id)
                .collect();
            if call_operations.is_empty() {
                Vec::new()
            } else {
                if call_operations.len() > 1 && !call_operations.is_sorted() {
                    call_operations.sort_unstable();
                }
                let mut overwrites: Vec<_> = self
                    .writes
                    .iter()
                    .filter_map(|write| {
                        let (Content::Overwritten, ProgramPoint::AfterOperation(call)) =
                            (write.content, write.at)
                        else {
                            return None;
                        };
                        call_operations
                            .binary_search(&call)
                            .is_ok()
                            .then_some((write.place, call))
                    })
                    .collect();
                if overwrites.len() > 1 && !overwrites.is_sorted() {
                    overwrites.sort_unstable();
                }
                overwrites
            }
        };
        // Precompute top-down `(root_kind, entry_state, overwrite_range, has_overwrite_above)`
        // in O(places + overwrites) so each demanded leaf resolves its entry status and
        // call overwrites in O(1) without per-leaf parent walks or binary searches.
        let place_count = self.tables.places.len();
        let SnapshotScratch {
            root_kind: root_kind_fast,
            entry_state: entry_state_fast,
            overwrite_ranges,
            has_overwrite_above,
            calls: calls_scratch,
        } = scratch;
        root_kind_fast.clear();
        root_kind_fast.reserve(place_count);
        entry_state_fast.clear();
        entry_state_fast.reserve(place_count);
        overwrite_ranges.clear();
        has_overwrite_above.clear();
        if !overwrites.is_empty() {
            has_overwrite_above.reserve(place_count);
            overwrite_ranges.resize(place_count, (0, 0));
            let mut cursor = 0usize;
            while cursor < overwrites.len() {
                let place_id = overwrites[cursor].0;
                let start = cursor;
                while cursor < overwrites.len() && overwrites[cursor].0 == place_id {
                    cursor += 1;
                }
                let slot = (place_id.get() - 1) as usize;
                if slot < place_count {
                    overwrite_ranges[slot] = (start as u32, cursor as u32);
                }
            }
        }
        // 0 = invalid entry, 1 = valid static path, 2 = valid dynamic path.
        let mut topological = true;
        for slot in 0..place_count {
            let exact = ExactPlaceId::new(slot as u64 + 1)
                .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
            let row = self
                .tables
                .places
                .get(exact)
                .ok_or_else(|| self.internal("a demanded storage leaf has no place row"))?;
            match row.origin {
                PlaceOrigin::Root(root) => {
                    let kind = self.roots.get(root).map(|(kind, _)| *kind);
                    let root_valid = match kind {
                        Some(StructuralPlaceKind::Parameter { .. }) => true,
                        Some(StructuralPlaceKind::BlockParameter { block, position }) => {
                            let formal = machine
                                .blocks
                                .get(block.get() as usize - 1)
                                .filter(|body| body.id == block)
                                .and_then(|body| body.structural_parameters.get(position as usize))
                                .filter(|formal| formal.place == root)
                                .ok_or_else(|| {
                                    self.internal("a block content has no structural formal")
                                })?;
                            terminal_psi::structural_access_covers(
                                formal.access,
                                StructuralAccess::SharedBorrow,
                            )
                        }
                        Some(
                            StructuralPlaceKind::Result
                            | StructuralPlaceKind::OperationResult { .. }
                            | StructuralPlaceKind::ByteSequenceLiteral { .. }
                            | StructuralPlaceKind::ProviderAttachment { .. }
                            | StructuralPlaceKind::TrivialAffineLocal { .. },
                        )
                        | None => false,
                    };
                    root_kind_fast.push(kind);
                    entry_state_fast.push(u8::from(root_valid));
                    if let Some(&(start, end)) = overwrite_ranges.get(slot) {
                        has_overwrite_above.push(start < end);
                    }
                }
                PlaceOrigin::Projection { parent, segment } => {
                    let parent_slot = (parent.get() - 1) as usize;
                    if parent_slot >= slot {
                        topological = false;
                        break;
                    }
                    let kind = root_kind_fast[parent_slot];
                    let parent_state = entry_state_fast[parent_slot];
                    let next_state = if parent_state == 0 {
                        0
                    } else if let Some(kind) = kind {
                        if (parent_state == 2 && segment == Segment::Referent)
                            || !terminal_check_tables::bindings::entry_snapshot_segment(
                                segment,
                                kind,
                                &self.tables.values,
                            )
                        {
                            0
                        } else if matches!(segment, Segment::RuntimeIndex { .. } | Segment::Extent)
                        {
                            2
                        } else {
                            parent_state
                        }
                    } else {
                        0
                    };
                    root_kind_fast.push(kind);
                    entry_state_fast.push(next_state);
                    if let Some(&(start, end)) = overwrite_ranges.get(slot) {
                        has_overwrite_above.push(start < end || has_overwrite_above[parent_slot]);
                    }
                }
            }
        }
        let collect_calls_fast = |places: &terminal_check_tables::PlaceRows,
                                  overwrite_ranges: &[(u32, u32)],
                                  has_overwrite_above: &[bool],
                                  overwrites: &[(ExactPlaceId, OperationId)],
                                  leaf: ExactPlaceId,
                                  out: &mut Vec<OperationId>| {
            out.clear();
            if overwrites.is_empty() {
                return;
            }
            let mut at = leaf;
            loop {
                let slot = (at.get() - 1) as usize;
                if !has_overwrite_above[slot] {
                    break;
                }
                let (start, end) = overwrite_ranges[slot];
                if start < end {
                    for &(_, call) in &overwrites[start as usize..end as usize] {
                        out.push(call);
                    }
                }
                match places.get(at).map(|row| row.origin) {
                    Some(PlaceOrigin::Projection { parent, .. }) => at = parent,
                    Some(PlaceOrigin::Root(_)) | None => break,
                }
            }
            retain_unique_snapshot_calls(out);
        };
        if has_contents {
            for slot in 0..self.demanded_places.len() {
                let demand = self.demanded_places[slot];
                let Some(scalar_type) = demand.content else {
                    continue;
                };
                let leaf = ExactPlaceId::new(slot as u64 + 1)
                    .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
                let named_entry = if topological && slot < place_count {
                    if demand.entry_only {
                        calls_scratch.clear();
                    } else {
                        collect_calls_fast(
                            &self.tables.places,
                            overwrite_ranges,
                            has_overwrite_above,
                            &overwrites,
                            leaf,
                            calls_scratch,
                        );
                    }
                    entry_state_fast[slot] != 0
                } else {
                    let (entry, calls) = snapshot_boundaries_in(
                        machine,
                        &self.tables.places,
                        &self.tables.values,
                        |root| self.roots.get(root).map(|(kind, _)| *kind),
                        leaf,
                        &overwrites,
                        |detail| self.internal(detail),
                    )?;
                    if demand.entry_only {
                        calls_scratch.clear();
                    } else {
                        *calls_scratch = calls;
                    }
                    entry
                };
                if named_entry {
                    self.value(
                        scalar_type,
                        ValueOrigin::StorageContent {
                            place: leaf,
                            after: None,
                        },
                    );
                }
                if !demand.entry_only {
                    for &call in calls_scratch.iter() {
                        self.value(
                            scalar_type,
                            ValueOrigin::StorageContent {
                                place: leaf,
                                after: Some(call),
                            },
                        );
                    }
                }
            }
        }
        // A sum's case is named at the same boundaries as a leaf's contents,
        // one Boolean per declared case, in place, boundary and case order.
        if has_cases {
            for slot in 0..self.demanded_places.len() {
                let Some(sum_type) = self.demanded_places[slot].case else {
                    continue;
                };
                let sum = ExactPlaceId::new(slot as u64 + 1)
                    .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
                let named_entry = if topological && slot < place_count {
                    collect_calls_fast(
                        &self.tables.places,
                        overwrite_ranges,
                        has_overwrite_above,
                        &overwrites,
                        sum,
                        calls_scratch,
                    );
                    entry_state_fast[slot] != 0
                } else {
                    let (entry, calls) = snapshot_boundaries_in(
                        machine,
                        &self.tables.places,
                        &self.tables.values,
                        |root| self.roots.get(root).map(|(kind, _)| *kind),
                        sum,
                        &overwrites,
                        |detail| self.internal(detail),
                    )?;
                    *calls_scratch = calls;
                    entry
                };
                let mut cases: Vec<_> = self
                    .record_type(sum_type)?
                    .cases()
                    .iter()
                    .map(|case| case.id)
                    .collect();
                if cases.len() > 1 && !cases.is_sorted() {
                    cases.sort_unstable();
                }
                // A block formal is bound anew on each arrival, and the checker
                // names no case of it yet: only an invocation formal's entry.
                let invocation_formal = if topological && slot < place_count {
                    matches!(
                        root_kind_fast[slot],
                        Some(StructuralPlaceKind::Parameter { .. })
                    )
                } else {
                    let root = self.root_of(sum)?;
                    matches!(
                        self.roots.get(root),
                        Some((StructuralPlaceKind::Parameter { .. }, _))
                    )
                };
                if named_entry && invocation_formal {
                    for &case in &cases {
                        self.value(
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                            ValueOrigin::StorageCase {
                                place: sum,
                                case,
                                after: None,
                            },
                        );
                    }
                }
                for &call in calls_scratch.iter() {
                    for &case in &cases {
                        self.value(
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                            ValueOrigin::StorageCase {
                                place: sum,
                                case,
                                after: Some(call),
                            },
                        );
                    }
                }
            }
        }
        Ok(())
    }
}

/// Where the storage at `place` has a snapshot a logical name can stand
/// for: at entry, when its root is a readable formal, and at the normal
/// return of each call that alone overwrites it or a place above it, in
/// call order.
fn snapshot_boundaries_in(
    machine: &TerminalMachine,
    places: &terminal_check_tables::PlaceRows,
    values: &MachineValues,
    root_kind_of: impl Fn(PlaceId) -> Option<StructuralPlaceKind>,
    place: ExactPlaceId,
    overwrites: &[(ExactPlaceId, OperationId)],
    internal: impl Fn(&'static str) -> terminal_check_tables::Refusal,
) -> Checked<(bool, Vec<OperationId>)> {
    let mut at = place;
    let mut calls = Vec::<OperationId>::new();
    let mut segments = Vec::new();
    let root = loop {
        let row = places
            .get(at)
            .ok_or_else(|| internal("a demanded storage leaf has no place row"))?;
        let start = overwrites.partition_point(|(place, _)| *place < at);
        calls.extend(
            overwrites[start..]
                .iter()
                .take_while(|(place, _)| *place == at)
                .map(|(_, call)| *call),
        );
        match row.origin {
            PlaceOrigin::Root(root) => break root,
            PlaceOrigin::Projection { parent, segment } => {
                segments.push(segment);
                at = parent;
            }
        }
    };
    // Inference discovers a helper's condition after lowering. Every
    // demanded, readable field therefore needs its entry name, even
    // when no authored header clause named it. A selector must already
    // be available when the formal receives its incoming storage, and a
    // referent crossing beneath a dynamic selector has no statically fixed
    // entry descriptor coordinate.
    let mut crossed_dynamic = false;
    let mut referent_after_dynamic = false;
    for &step in segments.iter().rev() {
        if matches!(step, Segment::RuntimeIndex { .. } | Segment::Extent) {
            crossed_dynamic = true;
        } else if crossed_dynamic && step == Segment::Referent {
            referent_after_dynamic = true;
            break;
        }
    }
    let owner = root_kind_of(root);
    let named_entry = match owner.filter(|kind| {
        !referent_after_dynamic
            && segments.iter().all(|&step| {
                terminal_check_tables::bindings::entry_snapshot_segment(step, *kind, values)
            })
    }) {
        Some(StructuralPlaceKind::Parameter { .. }) => true,
        Some(StructuralPlaceKind::BlockParameter { block, position }) => {
            let formal = machine
                .blocks
                .get(block.get() as usize - 1)
                .filter(|body| body.id == block)
                .and_then(|body| body.structural_parameters.get(position as usize))
                .filter(|formal| formal.place == root)
                .ok_or_else(|| internal("a block content has no structural formal"))?;
            terminal_psi::structural_access_covers(formal.access, StructuralAccess::SharedBorrow)
        }
        _ => false,
    };
    retain_unique_snapshot_calls(&mut calls);
    Ok((named_entry, calls))
}

// A call that overwrites the same place through several exclusive
// arguments has no unique owner. Leave it unnamed for the loan checker.
pub(super) fn retain_unique_snapshot_calls(calls: &mut Vec<OperationId>) {
    if calls.len() <= 1 {
        return;
    }
    if !calls.is_sorted() {
        calls.sort_unstable();
    }
    let mut read = 0;
    let mut write = 0;
    while read < calls.len() {
        let call = calls[read];
        let mut end = read + 1;
        while end < calls.len() && calls[end] == call {
            end += 1;
        }
        if end == read + 1 {
            calls[write] = call;
            write += 1;
        }
        read = end;
    }
    calls.truncate(write);
}

pub(crate) fn interned_place(
    places: &terminal_check_tables::PlaceRows,
    mut place: ExactPlaceId,
    segments: &[Segment],
) -> Option<ExactPlaceId> {
    for &segment in segments {
        place = places.get(place)?.child(places, segment)?;
    }
    Some(place)
}

fn lineage_in(
    places: &terminal_check_tables::PlaceRows,
    mut place: ExactPlaceId,
    internal: impl Fn(&'static str) -> terminal_check_tables::Refusal,
) -> Checked<(PlaceId, Vec<Segment>)> {
    let mut segments = Vec::new();
    let root = loop {
        let row = places
            .get(place)
            .ok_or_else(|| internal("a storage place is missing from the place table"))?;
        match row.origin {
            PlaceOrigin::Root(root) => break root,
            PlaceOrigin::Projection { parent, segment } => {
                segments.push(segment);
                place = parent;
            }
        }
    };
    segments.reverse();
    Ok((root, segments))
}

/// Name additional storage snapshots discovered through interprocedural
/// `DescriptorAnalysis` (for example, reads or writes through a reference
/// returned by a callee) and rebuild the `StorageContent` / `StorageCase` tail
/// of `tables.values` in canonical order.
pub(crate) fn append_resolved_storage_contents(
    module: &TerminalModule,
    machine: &TerminalMachine,
    requirements: &terminal_semantics::structural_qualifications::DefaultRequirements<'_>,
    tables: &mut MachineTables,
    extra_demands: &[(PlaceId, Vec<Segment>, ScalarType)],
    extra_clauses: &[(PlaceId, Vec<Segment>, StructuralTypeId, Proposition)],
) -> Checked<()> {
    let id: MachineId = machine.id;
    let internal = |detail: &'static str| super::super::declaration::foreign_identity(id, detail);
    let types = &module.types.structural_types;
    let subject = terminal_check_tables::program::self_place()
        .ok_or_else(|| internal("default clause subject identity"))?;

    // Separate the non-storage prefix from the StorageContent / StorageCase tail.
    let mut demanded_contents: Vec<Option<(ScalarType, bool)>> = vec![None; tables.places.len()];
    let mut saved_cases: Vec<ValueRow> = Vec::new();
    let mut tail_start = None;
    for (value, row) in tables.values.iter() {
        match row.origin {
            ValueOrigin::StorageContent { place, after } => {
                if tail_start.is_none() {
                    tail_start = Some((value.get() - 1) as usize);
                }
                let slot = (place.get() - 1) as usize;
                if demanded_contents.len() <= slot {
                    demanded_contents.resize(slot + 1, None);
                }
                let entry_only = match demanded_contents[slot] {
                    Some((_, previous_entry_only)) => previous_entry_only && after.is_none(),
                    None => after.is_none(),
                };
                demanded_contents[slot] = Some((row.scalar_type, entry_only));
            }
            ValueOrigin::StorageCase { .. } => {
                if tail_start.is_none() {
                    tail_start = Some((value.get() - 1) as usize);
                }
                saved_cases.push(row);
            }
            _ => {
                if tail_start.is_some() {
                    return Err(internal(
                        "a non-storage value follows storage snapshots in machine tables",
                    ));
                }
            }
        }
    }

    let demand_leaf = |demanded: &mut Vec<Option<(ScalarType, bool)>>,
                       leaf: ExactPlaceId,
                       scalar_type: ScalarType|
     -> Checked<()> {
        let slot = (leaf.get() - 1) as usize;
        if demanded.len() <= slot {
            demanded.resize(slot + 1, None);
        }
        if demanded[slot].is_some_and(|(previous, _)| previous != scalar_type) {
            return Err(internal("a demanded storage leaf has two scalar types"));
        }
        demanded[slot] = Some((scalar_type, false));
        Ok(())
    };

    let mut next_place = tables.places.len() + 1;
    let mut clauses = ClauseObservations::default();
    let mut by_clause = ClauseIndex::default();

    for (root, segments, scalar_type) in extra_demands {
        let Some(&exact_root) = tables.roots.get(*root) else {
            continue;
        };
        let mut leaf = exact_root;
        for &segment in segments {
            leaf = intern_projection(id, &mut tables.places, leaf, segment)?;
        }
        demand_leaf(&mut demanded_contents, leaf, *scalar_type)?;
    }

    for (root, segments, carrier, clause) in extra_clauses {
        let Some(&exact_root) = tables.roots.get(*root) else {
            continue;
        };
        let mut exact = exact_root;
        for &segment in segments {
            exact = intern_projection(id, &mut tables.places, exact, segment)?;
        }
        let index = by_clause.intern(*carrier, clause.clone(), &mut clauses);
        for observation in clauses.get(index) {
            if observation.root != subject {
                continue;
            }
            let mut leaf = exact;
            for &segment in &observation.path {
                leaf = intern_projection(id, &mut tables.places, leaf, projection(segment))?;
            }
            if observation.extent {
                leaf = intern_projection(id, &mut tables.places, leaf, Segment::Extent)?;
            }
            demand_leaf(&mut demanded_contents, leaf, observation.scalar_type)?;
        }
    }

    // Close default clauses over all newly interned places and their ancestors.
    let result_root = machine.result.structural().map(|result| result.place);
    let mut checked: Vec<bool> = Vec::new();
    while next_place <= tables.places.len() {
        let exact = ExactPlaceId::new(next_place as u64)
            .ok_or_else(|| internal("a storage observation identity overflow"))?;
        next_place += 1;
        let mut ancestor = exact;
        loop {
            let slot = (ancestor.get() - 1) as usize;
            if slot >= checked.len() {
                checked.resize(slot + 1, false);
            }
            if checked[slot] {
                break;
            }
            checked[slot] = true;
            let (root, segments) = lineage_in(&tables.places, ancestor, internal)?;
            if Some(root) != result_root
                && let Some(root_type) = machine.structural_place_type(root)
                && let Some((structural_path, carrier)) =
                    segment_path_to_structural_carrier(types, root_type, &segments)
            {
                let required = requirements
                    .snapshot_at(root, &structural_path, carrier)
                    .map_err(|error| internal(error.detail))?;
                for item in required {
                    let clause = requirements
                        .clause(&item)
                        .map_err(|error| internal(error.detail))?;
                    let index = by_clause.intern(item.carrier, clause, &mut clauses);
                    for observation in clauses.get(index) {
                        if observation.root != subject {
                            continue;
                        }
                        let mut leaf = ancestor;
                        for &segment in &observation.path {
                            leaf = intern_projection(
                                id,
                                &mut tables.places,
                                leaf,
                                projection(segment),
                            )?;
                        }
                        if observation.extent {
                            leaf =
                                intern_projection(id, &mut tables.places, leaf, Segment::Extent)?;
                        }
                        demand_leaf(&mut demanded_contents, leaf, observation.scalar_type)?;
                    }
                }
            }
            match tables.places.get(ancestor).map(|row| row.origin) {
                Some(PlaceOrigin::Projection { parent, .. }) => ancestor = parent,
                _ => break,
            }
        }
    }

    // Reconstruct call overwrites from the machine's call operations.
    let mut overwrites: Vec<(ExactPlaceId, OperationId)> = Vec::new();
    for operation in machine.operations() {
        if operation.kind.declared_invocation().is_none()
            && operation.kind.callable_invocation().is_none()
        {
            continue;
        }
        if let Some(result) = operation.result.structural()
            && let Some(&exact_root) = tables.roots.get(result.place)
        {
            overwrites.push((exact_root, operation.id));
        }
        for argument in operation.kind.structural_arguments() {
            if !matches!(
                argument.access,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            ) {
                continue;
            }
            if let Some(&exact_root) = tables.roots.get(argument.place)
                && let Some(root_type) = machine.structural_place_type(argument.place)
                && let Some(segments) =
                    structural_path_to_segments(types, root_type, &argument.path)
                && let Some(exact) = interned_place(&tables.places, exact_root, &segments)
            {
                overwrites.push((exact, operation.id));
            }
        }
    }
    if overwrites.len() > 1 && !overwrites.is_sorted() {
        overwrites.sort_unstable();
    }

    // Rebuild the StorageContent + StorageCase tail in exact canonical order.
    let keep = tail_start.unwrap_or(tables.values.len());
    let mut rebuilt = MachineValues::default();
    for row in tables.values.values().take(keep) {
        rebuilt.push(row);
    }
    for (slot, entry) in demanded_contents.iter().enumerate() {
        let Some((scalar_type, entry_only)) = *entry else {
            continue;
        };
        let leaf = ExactPlaceId::new(slot as u64 + 1)
            .ok_or_else(|| internal("a storage observation identity overflow"))?;
        let (named_entry, calls) = snapshot_boundaries_in(
            machine,
            &tables.places,
            &tables.values,
            |root| machine.structural_place(root).map(|place| place.kind),
            leaf,
            &overwrites,
            internal,
        )?;
        if named_entry {
            rebuilt.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::StorageContent {
                    place: leaf,
                    after: None,
                },
                rigid: None,
            });
        }
        if !entry_only {
            for call in calls {
                rebuilt.push(ValueRow {
                    scalar_type,
                    origin: ValueOrigin::StorageContent {
                        place: leaf,
                        after: Some(call),
                    },
                    rigid: None,
                });
            }
        }
    }
    for row in saved_cases {
        rebuilt.push(row);
    }
    tables.values = rebuilt;
    tables.compact_storage();
    Ok(())
}
