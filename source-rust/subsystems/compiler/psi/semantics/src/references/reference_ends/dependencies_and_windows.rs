// Retained-loan dependency collection and parent-home window propagation.

use super::*;

/// A new permission depends on the descriptor that supplied its backing.
pub(super) fn retained_loan_source(
    kind: &terminal_psi::OperationKind,
) -> Option<&StructuralArgument> {
    use terminal_psi::OperationKind;
    match kind {
        OperationKind::EstablishReference { source, .. }
        | OperationKind::EstablishAccessReference { source, .. }
        | OperationKind::EstablishElementView { source, .. }
        | OperationKind::EstablishMutableElementView { source, .. }
        | OperationKind::UpgradeMutability { source }
        | OperationKind::ByteSequenceSubslice { source, .. }
        | OperationKind::ElementViewSubslice { source, .. }
        | OperationKind::ElementViewFixedArray { source, .. } => Some(source),
        _ => None,
    }
}

pub(super) fn add_dependencies(
    type_index: &StructuralTypeIndex<'_>,
    prepared: &crate::descriptor_results::DescriptorMachine,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
    acyclic: bool,
    birth: DescriptorPosition,
    lifetime: &crate::descriptor_lifetimes::DescriptorLifetime,
    source: &StructuralArgument,
    dependencies: &mut PositionMap<Vec<(DescriptorLocation, DescriptorLocation)>>,
    live: &mut PositionMap<Vec<DescriptorLocation>>,
) -> Result<Vec<DescriptorLocation>, String> {
    if lifetime.authorized.is_empty()
        && lifetime.demanded.is_empty()
        && lifetime.surviving.is_empty()
    {
        return Ok(Vec::new());
    }
    let same_block_max = if acyclic {
        let mut max_ord = birth.1;
        let mut all_same_block = true;
        for &(block, ord) in lifetime
            .authorized
            .keys()
            .chain(lifetime.demanded.keys())
            .chain(lifetime.surviving.keys())
        {
            if block != birth.0 {
                all_same_block = false;
                break;
            }
            if ord > max_ord {
                max_ord = ord;
            }
        }
        all_same_block.then_some((birth.0, max_ord))
    } else {
        None
    };
    let source_type = prepared
        .place_types
        .get(&source.place)
        .copied()
        .ok_or("reference parent lost its source type")?;
    // A runtime element selector has no static slot, but every parent
    // descriptor the reference can borrow from lies inside the storage before
    // that selector. Ordering against all of them is a superset of the real
    // ancestry, so it can only add end-ordering constraints, never drop one.
    let static_prefix = source
        .path
        .iter()
        .position(|segment| segment.runtime_index().is_some())
        .unwrap_or(source.path.len());
    let mut captured = type_index
        .descriptor_location(
            source.place,
            source_type,
            &source.path[..static_prefix],
            None,
        )
        .ok_or("reference parent has no exact captured path")?;
    let parents = if let Some(crossing) = captured.path.iter().position(|segment| {
        matches!(
            segment,
            crate::descriptor_lifetimes::DescriptorPathSegment::Referent
        )
    }) {
        captured.path.truncate(crossing);
        vec![captured]
    } else {
        // A borrow of a generic value retains any loans in its unknown
        // contents together. The opaque coordinate orders releases without
        // inventing an addressable descriptor leaf inside the value.
        DescriptorSlotKind::BorrowedStorage
            .owned_inventory_indexed(type_index, source.place, source_type)
            .ok_or("reference parent has no finite descriptor inventory")?
            .into_observations()
            .filter(|parent| captured.contains(parent))
            .collect()
    };
    for parent in &parents {
        let homes = descriptor_continuation_locations_indexed(
            flow,
            predecessors,
            same_block_max,
            birth,
            parent,
        );
        record_parent_homes(
            predecessors,
            lifetime,
            ParentHomes::FlatMap(&homes),
            None,
            dependencies,
            live,
            |_| true,
        );
    }
    Ok(parents)
}

/// Return whether any child position lacked a parent home to order against.
pub(super) fn record_parent_homes(
    predecessors: &FlowPredecessors<'_>,
    child: &crate::descriptor_lifetimes::DescriptorLifetime,
    homes: ParentHomes<'_>,
    surviving_homes: Option<ParentHomes<'_>>,
    dependencies: &mut PositionMap<Vec<(DescriptorLocation, DescriptorLocation)>>,
    live: &mut PositionMap<Vec<DescriptorLocation>>,
    keep_position: impl Fn(DescriptorPosition) -> bool,
) -> bool {
    let mut missing_home = false;
    let mut parents_at = |at: DescriptorPosition| {
        let parents = homes
            .get(at)
            .or_else(|| surviving_homes.and_then(|surviving| surviving.get(at)));
        missing_home |= parents.is_none();
        parents
    };
    // An opaque or provider result can keep an input borrowed without granting
    // access to it. Keep that input alive while the result still needs it.
    for (&at, demanded) in &child.demanded {
        if !keep_position(at) {
            continue;
        }
        if !demanded.is_empty()
            && !child
                .authorized
                .get(&at)
                .is_some_and(|names| demanded.is_subset(names))
            && let Some(parents) = parents_at(at)
        {
            let target = live.entry_mut(at, predecessors);
            parents.for_each(|parent| target.push(parent.clone()));
        }
    }
    // A live child loan that has no direct must-authorized slot at `at` (for
    // example, a retained call lifetime whose `authorized` map is empty, or a
    // borrow surviving inside one arm of a branch-joined sum) still forbids
    // releasing its parent loan at `at`.
    for &at in &child.live {
        if !keep_position(at) {
            continue;
        }
        if !child.authorized.get(&at).is_some_and(|set| !set.is_empty())
            && let Some(parents) = parents_at(at)
        {
            let target = live.entry_mut(at, predecessors);
            parents.for_each(|parent| target.push(parent.clone()));
        }
    }
    let mut record = |at: DescriptorPosition, children: &FlatIdSet<DescriptorLocation>| {
        if !keep_position(at) {
            return;
        }
        // A narrowed window carries its parent's authority. Its own moved
        // or copied homes can therefore occur in both continuations.
        // Another home of this child is never a parent to release after it.
        if let Some(parents) = parents_at(at) {
            let target = dependencies.entry_mut(at, predecessors);
            parents.for_each(|parent| {
                if !children.contains(parent) {
                    for child in children {
                        target.push((child.clone(), parent.clone()));
                    }
                }
            });
        }
    };
    for (&at, children) in &child.authorized {
        record(at, children);
    }
    for (&at, children) in &child.surviving {
        if !child.authorized.get(&at).is_some_and(|set| !set.is_empty()) {
            record(at, children);
        }
    }
    missing_home
}
