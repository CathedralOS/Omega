// Simultaneous block-edge parameter binding, arrival qualification casts, and
// cleanup-schedule preflight for `instructions::terminators`.
//
// When a block branches or jumps, `prepare_block_bindings` captures every
// outgoing scalar and structural operand into a staged `BlockBindings` bundle
// without mutating the live frame. Next, `prepare_cleanup_actions` simulates
// the edge's cleanup schedule over `CleanupHomes` and `CleanupFrontier` deltas
// so we validate affine-frontier retirement, claim transfers, and storage-cell
// budgets before charging the work meter. Only after the meter accepts the edge
// do we reserve staged identities, commit projected transfers, run any owned
// cleanup calls, and call `BlockBindings::commit` to retire owned sources and
// install the successor's parameters atomically.
//
// Scope boundary: this module prepares and commits intra-machine block-edge
// transitions and return cleanup preflight. Cross-machine call argument
// marshaling lives in `instructions/calls`, and caller restoration lives in
// `terminators/completion.rs`.

#[cfg(test)]
mod tests;

use super::cleanup_delta::{CleanupFrontier, CleanupHomes, ProjectedTransfers};
use crate::SortedIdSet;
use crate::boundary::structural_inputs::case_membership::{
    case_projection_with_checked_membership_is_active, stored_case_at_projection,
};
use crate::engine::custody::{
    AffineFrontier, StructuralHomes, bind_active_retained_arguments,
    bind_active_structural_arguments, bind_affine_frontier, bind_sparse_arguments,
    frontier_place_range, projected_ownership_claims, resolve_single_structural_argument,
    verified_structural_place, whole_path_discard,
};
use crate::storage::runtime_rows::RuntimeRows;
use crate::storage::scalar_storage::ScalarCell;

use semantic_vocabulary::{
    BlockId, ClaimId, EdgeId, PlaceId, StructuralPlaceKind, StructuralTypeId,
};
use terminal_psi::{
    StructuralAccess, StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralTypeShape,
};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
use crate::engine::execution::{LiveClaim, TerminalExecution};
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use terminal_semantics::{borrowed_storage_parameter, view_descriptor_parameter};

fn frontier_at_place(
    frontier: &SortedIdSet<StructuralAffineDiscard>,
    place: PlaceId,
) -> &[StructuralAffineDiscard] {
    &frontier.as_slice()[frontier_place_range(frontier, place)]
}

fn frontier_has_place(frontier: &SortedIdSet<StructuralAffineDiscard>, place: PlaceId) -> bool {
    !frontier_at_place(frontier, place).is_empty()
}

fn frontier_has_projected_place(
    frontier: &SortedIdSet<StructuralAffineDiscard>,
    place: PlaceId,
) -> bool {
    // Empty paths sort before every projection of the same place.
    frontier_at_place(frontier, place)
        .last()
        .is_some_and(|entry| !entry.path.is_empty())
}

fn retire_source_ownership(
    sources: &SortedIdSet<PlaceId>,
    claims: &mut crate::SortedIdMap<ClaimId, LiveClaim>,
    frontier: &mut SortedIdSet<StructuralAffineDiscard>,
) {
    let mut remaining = sources.as_slice();
    match remaining {
        [] => return,
        [source] => {
            claims.retain(|_, claim| claim.place != Some(*source));
            let range = frontier_place_range(frontier, *source);
            if !range.is_empty() {
                frontier.remove_range(range);
            }
            return;
        }
        _ => {}
    }

    // Claims are ordered by identity. Only the frontier and owned sources
    // share place order, so we can advance through those two tables together.
    claims.retain(|_, claim| !claim.place.is_some_and(|place| sources.contains(&place)));
    frontier.retain(|entry| {
        while let Some((source, rest)) = remaining.split_first() {
            if *source >= entry.place {
                return *source != entry.place;
            }
            remaining = rest;
        }
        true
    });
}

// Structural binding has already verified that parameter places are unique.
// Consume arrivals once, keeping claim identity order within each parameter.
fn bind_block_entry_claims(
    claims: crate::SortedIdMap<ClaimId, LiveClaim>,
    parameters: &[StructuralParameterDeclaration],
    catalogue: &[terminal_psi::EntryClaim],
    mut is_active: impl FnMut(&terminal_psi::EntryClaim) -> Result<bool, TerminalInterpretError>,
) -> Result<crate::SortedIdMap<ClaimId, LiveClaim>, TerminalInterpretError> {
    if catalogue.is_empty() {
        if claims.values().any(|claim| {
            !parameters
                .iter()
                .any(|parameter| claim.place == Some(parameter.place))
        }) {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        return Ok(claims);
    }

    let arrival_count = claims.len();
    let mut arrivals = claims.into_iter().collect::<Vec<_>>();
    let mut bound = crate::SortedIdMap::new();
    let mut active = Vec::new();
    for parameter in parameters {
        // An absent catalogue preserves identities. An inactive catalogue
        // instead requires that no claims arrived for this parameter.
        let mut has_bindings = false;
        for binding in catalogue
            .iter()
            .filter(|binding| binding.input == parameter.place)
        {
            has_bindings = true;
            if is_active(binding)? {
                active.push(binding);
            }
        }
        for (identity, claim) in
            arrivals.extract_if(.., |(_, claim)| claim.place == Some(parameter.place))
        {
            let destination = if has_bindings {
                let matching = active
                    .iter()
                    .position(|binding| binding.path == claim.path)
                    .ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
                let binding = active.swap_remove(matching);
                let expected = LiveClaim::path_multiplicity(&binding.path, parameter.multiplicity);
                if claim.multiplicity != Some(expected) {
                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                }
                binding.claim
            } else {
                identity
            };
            if bound.insert(destination, claim).is_some() {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        if !active.is_empty() {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
    }
    if bound.len() != arrival_count {
        return Err(TerminalInterpretError::ClaimTransferMismatch);
    }
    Ok(bound)
}

pub(super) enum CleanupExit<'a> {
    Successor,
    Return,
    ReturnStructural(PlaceId, &'a [terminal_psi::StructuralResultClaimBinding]),
}

pub(crate) struct BlockBindings {
    scalars: crate::storage::scalar_slots::SparseScalarBindings, // Staged successor scalar parameters; installed simultaneously on commit.
    structural: crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>, // Staged successor structural descriptors keyed by target parameter place.
    aggregate_backings:
        crate::storage::runtime_rows::DensePlaceRows<crate::storage::reference::AggregateBacking>, // Aggregate view backings for presented borrowed parameters.
    byte_sequences: crate::storage::runtime_rows::DensePlaceRows<ByteSequenceBinding>, // Byte-sequence descriptors and loans bound to successor parameters.
    primitive_loans: crate::storage::runtime_rows::DensePlaceRows<
        crate::storage::primitive_storage::PrimitiveLoan,
    >, // Primitive scalar loans captured for borrowed primitive parameters.
    element_views:
        crate::storage::runtime_rows::DensePlaceRows<crate::storage::element_views::ElementView>, // Element-view descriptors and scalar-array loans bound to successor parameters.
    owned_sources: crate::SortedIdSet<PlaceId>, // Whole owned places moved into the successor; retired on commit.
    claims: crate::SortedIdMap<ClaimId, LiveClaim>, // Rebound linear/affine claims entering the successor block.
    pub(crate) projected_sources: crate::SortedIdSet<PlaceId>, // Owned places with a projected subpath transferred out before cleanup runs.
    affine_destinations: SortedIdSet<StructuralAffineDiscard>, // New affine-frontier entries introduced by owned successor parameters.
    aggregate_payload: crate::storage::record::storage::ConstructorStorage, // Staged backing rows materialized for owned/packed arrivals.
    identity_cursor: Option<u64>, // Staged identity allocator watermark; committed once the edge is charged.
}

impl Default for BlockBindings {
    fn default() -> Self {
        Self {
            scalars: crate::storage::scalar_slots::SparseScalarBindings::default(),
            structural: crate::storage::runtime_rows::DensePlaceRows::new(None),
            aggregate_backings: crate::storage::runtime_rows::DensePlaceRows::new(None),
            byte_sequences: crate::storage::runtime_rows::DensePlaceRows::new(None),
            primitive_loans: crate::storage::runtime_rows::DensePlaceRows::new(None),
            element_views: crate::storage::runtime_rows::DensePlaceRows::new(None),
            owned_sources: crate::SortedIdSet::new(),
            claims: crate::SortedIdMap::new(),
            projected_sources: crate::SortedIdSet::new(),
            affine_destinations: SortedIdSet::new(),
            aggregate_payload: crate::storage::record::storage::ConstructorStorage::new(None),
            identity_cursor: None,
        }
    }
}

impl BlockBindings {
    fn with_scalars(
        scalars: crate::storage::scalar_slots::SparseScalarBindings,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
        identity_cursor: Option<u64>,
    ) -> Self {
        Self {
            scalars,
            structural: crate::storage::runtime_rows::DensePlaceRows::new(account),
            aggregate_backings: crate::storage::runtime_rows::DensePlaceRows::new(account),
            byte_sequences: crate::storage::runtime_rows::DensePlaceRows::new(account),
            primitive_loans: crate::storage::runtime_rows::DensePlaceRows::new(account),
            element_views: crate::storage::runtime_rows::DensePlaceRows::new(account),
            owned_sources: crate::SortedIdSet::new(),
            claims: crate::SortedIdMap::new(),
            projected_sources: crate::SortedIdSet::new(),
            affine_destinations: SortedIdSet::new(),
            aggregate_payload: crate::storage::record::storage::ConstructorStorage::new(account),
            identity_cursor,
        }
    }

    pub(crate) fn retain_storage(
        &self,
        retained: &mut crate::storage::structural_storage::StorageLoans,
    ) {
        for value in self.structural.values() {
            retained.value(value);
        }
        for backing in self.aggregate_backings.values() {
            retained.aggregate_backing(backing);
        }
        for view in self.element_views.values() {
            view.retain_storage(retained);
        }
        for loan in self.primitive_loans.values() {
            retained.primitive_endpoint(&loan.storage.endpoint);
        }
        for binding in self.byte_sequences.values() {
            retained.byte_binding(binding);
        }
        self.aggregate_payload.retain_storage(retained);
    }

    pub(crate) fn reserve_identities(&self, execution: &mut TerminalExecution) {
        execution
            .local_structural_identities
            .commit_cursor(self.identity_cursor);
    }

    pub(crate) fn commit(
        mut self,
        execution: &mut TerminalExecution,
        target: BlockId,
    ) -> Result<(), TerminalInterpretError> {
        retire_source_ownership(
            &self.owned_sources,
            &mut execution.live_claims,
            &mut execution.live_affine_frontier,
        );
        for source in &self.owned_sources {
            if let Some(retired) = execution.structural_values.remove(source) {
                let origin = execution
                    .reference_referents
                    .get(&crate::boundary::values::StructuralRuntimePlace::from(
                        &retired,
                    ))
                    .cloned();
                execution.record_retired_structural_home(*source, retired, origin);
            }
            execution.aggregate_argument_backings.remove(source);
            execution.byte_sequence_values.remove(source);
            execution.scalar_array_values.remove(source);
            execution.element_view_values.remove(source);
            execution.primitive_loan_values.remove(source);
        }
        execution.retire_reentered_results(target)?;
        for destination in self.structural.keys() {
            if let Some(previous) = execution.structural_values.remove(destination) {
                let home = crate::boundary::values::StructuralRuntimePlace::from(&previous);
                let origin = execution.reference_referents.get(&home).cloned();
                execution.record_retired_structural_home(*destination, previous, origin);
            }
            execution.aggregate_argument_backings.remove(destination);
            execution.scalar_array_values.remove(destination);
            execution.primitive_loan_values.remove(destination);
            execution.element_view_values.remove(destination);
            execution.byte_sequence_values.remove(destination);
        }
        execution.transfer_successor_storage(&self);
        if self
            .structural
            .keys()
            .any(|place| execution.scalar_array_values.retains_retired(place))
        {
            return Err(malformed());
        }
        self.aggregate_payload.publish(execution)?;
        if !self.claims.is_empty() {
            execution.live_claims.extend(self.claims);
        }
        execution.values.append_sparse(&mut self.scalars)?;
        self.scalars.recycle_into(&mut execution.scratch.arrivals);
        execution.structural_values.append(&mut self.structural)?;
        execution
            .aggregate_argument_backings
            .append(&mut self.aggregate_backings)?;
        execution
            .byte_sequence_values
            .append(&mut self.byte_sequences)?;
        execution
            .primitive_loan_values
            .append(&mut self.primitive_loans)?;
        execution
            .element_view_values
            .append(&mut self.element_views)?;
        if !self.affine_destinations.is_empty() {
            execution
                .live_affine_frontier
                .extend(self.affine_destinations);
        }
        Ok(())
    }

    pub(in crate::instructions::terminators) fn prepare_cleanup_actions(
        &self,
        execution: &mut TerminalExecution,
        structural_arguments: &[StructuralArgument],
        actions: &[terminal_psi::TerminalAffineCleanupAction],
        exit: CleanupExit<'_>,
    ) -> Result<
        (
            Vec<terminal_psi::TerminalAffineCleanupAction>,
            ProjectedTransfers,
        ),
        TerminalInterpretError,
    > {
        use terminal_psi::TerminalAffineCleanupAction;
        let mut selected = actions.to_vec();
        for (action, selected) in actions.iter().zip(&mut selected) {
            match selected {
                TerminalAffineCleanupAction::DiscardResidual(discard) => {
                    if discard
                        .path
                        .iter()
                        .any(|segment| segment.runtime_index().is_some())
                    {
                        execution.select_runtime_projection(
                            action.place(),
                            execution.live_structural_type(action.place())?,
                            action.path(),
                            &mut discard.path,
                        )?;
                    }
                }
                TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
                    if cleanup
                        .subject
                        .path
                        .iter()
                        .any(|segment| segment.runtime_index().is_some())
                    {
                        let mut owned = cleanup.subject.path.to_vec();
                        execution.select_runtime_projection(
                            action.place(),
                            execution.live_structural_type(action.place())?,
                            action.path(),
                            &mut owned,
                        )?;
                        cleanup.subject.path = owned.into();
                    }
                }
                TerminalAffineCleanupAction::DiscardRoot(_)
                | TerminalAffineCleanupAction::RetireHome(_) => {}
            }
        }
        let account = execution.account.as_ref();
        let types = execution.structural_types();
        let cases_cell = std::cell::OnceCell::new();
        let get_cases = || {
            cases_cell.get_or_init(|| {
                execution
                    .array_initialization
                    .cases(&execution.structural_cases)
            })
        };
        let mut values = CleanupHomes::new(execution)?;
        let mut projected_frontier = CleanupFrontier {
            base: &execution.live_affine_frontier,
            changes: RuntimeRows::new(account),
        };
        let mut transferred_claims = RuntimeRows::<ClaimId, ()>::new(account);
        for argument in structural_arguments.iter().filter(|argument| {
            argument.access == StructuralAccess::Owned
                && !argument.path.is_empty()
                && self.projected_sources.contains(&argument.place)
        }) {
            let held = projected_ownership_claims(
                execution
                    .live_claims
                    .iter()
                    .filter(|(id, _)| !transferred_claims.contains_key(id)),
                argument,
            )?;
            let affine = crate::engine::custody::consume_projected_affine_complement(
                &types,
                &values,
                get_cases(),
                &mut projected_frontier,
                argument,
            )?;
            if !affine && held.is_empty() {
                return Err(TerminalInterpretError::AffineFrontierMismatch);
            }
            for (id, _) in held {
                transferred_claims.insert(id, ())?;
            }
        }
        let mut frontier = CleanupFrontier {
            base: &projected_frontier,
            changes: RuntimeRows::new(account),
        };
        let mut removed_claims = RuntimeRows::<ClaimId, ()>::new(account);
        let claims = || {
            execution
                .live_claims
                .iter()
                .filter(|(id, _)| !transferred_claims.contains_key(id))
        };
        for action in &selected {
            let place = action.place();
            let path = action.path();
            if self.owned_sources.contains(&place)
                || (path.is_empty()
                    && self.projected_sources.contains(&place)
                    && !matches!(action, TerminalAffineCleanupAction::RetireHome(_)))
            {
                return Err(TerminalInterpretError::AffineFrontierMismatch);
            }
            let remaining_claims = || claims().filter(|(id, _)| !removed_claims.contains_key(id));
            match action {
                TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
                    terminal_semantics::nominal_cleanup::owned_target(
                        types,
                        execution.program.machines().values(),
                        cleanup,
                    )
                    .map_err(|_| malformed())?;
                    // The full call transaction runs after edge capture.
                    // Preflight removes only the caller's transferred
                    // custody; it never simulates the target's body.
                    let cases = get_cases();
                    let held = crate::engine::custody::projected_ownership_claims(
                        remaining_claims(),
                        &cleanup.subject,
                    )?;
                    let mut expected = held.iter().map(|(id, claim)| (*id, claim.path.as_slice()));
                    for transfer in &cleanup.claim_transfers {
                        if transfer.argument_index != 0 {
                            return Err(TerminalInterpretError::ClaimTransferMismatch);
                        }
                        let mut path =
                            Vec::with_capacity(cleanup.subject.path.len() + transfer.path.len());
                        path.extend_from_slice(&cleanup.subject.path);
                        path.extend_from_slice(&transfer.path);
                        if crate::boundary::structural_inputs::case_membership::case_projection_is_active(
                            &types, &values, cases, place, &path,
                        )? {
                            if expected.next() != Some((transfer.claim, transfer.path.as_slice())) {
                                return Err(TerminalInterpretError::ClaimTransferMismatch);
                            }
                        } else if execution.live_claims.contains_key(&transfer.claim)
                            && !transferred_claims.contains_key(&transfer.claim)
                            && !removed_claims.contains_key(&transfer.claim)
                        {
                            return Err(TerminalInterpretError::ClaimTransferMismatch);
                        }
                    }
                    if expected.next().is_some() {
                        return Err(TerminalInterpretError::ClaimTransferMismatch);
                    }
                    if held.is_empty() {
                        crate::engine::custody::consume_affine_projection(
                            &types,
                            &values,
                            cases,
                            &mut frontier,
                            &cleanup.subject,
                        )?;
                    } else {
                        let decomposed_linear_component = !cleanup.subject.path.is_empty()
                            && matches!(
                                held.as_slice(),
                                [(_, claim)]
                                    if claim.path.is_empty()
                                        && claim.multiplicity
                                            == Some(StructuralMultiplicity::Linear)
                            );
                        let component = terminal_psi::StructuralAffineDiscard {
                            place: cleanup.subject.place,
                            path: cleanup.subject.path.to_vec(),
                            structural_type: cleanup.structural_type,
                        };
                        if decomposed_linear_component
                            && frontier.entries().any(|entry| entry == &component)
                        {
                            frontier.discard(&component)?;
                        } else {
                            let owned = crate::engine::custody::validate_complete_affine_frontier(
                                &types,
                                &values,
                                cases,
                                &frontier,
                                remaining_claims().map(|(_, claim)| claim),
                                &cleanup.subject,
                                cleanup.structural_type,
                            )?;
                            for entry in owned {
                                frontier.discard(&entry)?;
                            }
                        }
                        for (id, _) in held {
                            removed_claims.insert(id, ())?;
                        }
                    }
                    if cleanup.subject.path.is_empty() {
                        values.remove(cleanup.subject.place)?;
                    }
                }
                TerminalAffineCleanupAction::DiscardRoot(_) => {
                    let structural_type = values.require_home(place)?.structural_type;
                    if remaining_claims().any(|(_, claim)| claim.place == Some(place))
                        || frontier
                            .entries()
                            .filter(|entry| entry.place == place)
                            .ne(std::iter::once(&whole_path_discard(place, structural_type)))
                    {
                        return Err(TerminalInterpretError::AffineFrontierMismatch);
                    }
                    frontier.discard(&whole_path_discard(place, structural_type))?;
                    values.remove(place)?;
                }

                TerminalAffineCleanupAction::DiscardResidual(discard) => {
                    crate::engine::custody::consume_affine_discard(
                        &types,
                        &values,
                        get_cases(),
                        &mut frontier,
                        remaining_claims().map(|(_, claim)| claim),
                        discard,
                    )?;
                }
                TerminalAffineCleanupAction::RetireHome(_) => {
                    if remaining_claims().any(|(_, claim)| claim.place == Some(place)) {
                        return Err(TerminalInterpretError::AffineFrontierMismatch);
                    }
                    values.retire(place)?;
                    frontier.discard_matching(|entry| entry.place == place)?;
                }
            }
        }
        if self.structural.keys().any(|place| {
            execution.live_affine_discard_at(*place).is_some()
                && !self.owned_sources.contains(place)
                && !self.projected_sources.contains(place)
                && !selected.iter().any(|action| action.place() == *place)
        }) {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        let kept = |id: &ClaimId, claim: &LiveClaim| {
            !transferred_claims.contains_key(id)
                && !removed_claims.contains_key(id)
                && !claim
                    .place
                    .is_some_and(|place| self.owned_sources.contains(&place))
        };
        if self.claims.keys().any(|id| {
            execution
                .live_claims
                .get(id)
                .is_some_and(|claim| kept(id, claim))
        }) {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        if let CleanupExit::ReturnStructural(source, expected) = exit {
            let remaining = || {
                execution
                    .live_claims
                    .iter()
                    .filter(|(id, claim)| kept(id, claim))
            };
            if !remaining()
                .map(|(id, claim)| (claim.place, *id, claim.path.as_slice()))
                .eq(expected
                    .iter()
                    .map(|binding| (Some(source), binding.claim, binding.path.as_ref())))
            {
                let mut actual = Vec::new();
                let mut unreturned = Vec::new();
                for (id, claim) in remaining() {
                    if claim.place == Some(source) {
                        actual.push(terminal_psi::StructuralResultClaimBinding {
                            claim: *id,
                            path: claim.path.clone().into(),
                        });
                    } else {
                        unreturned.push(*id);
                    }
                }
                return Err(TerminalInterpretError::StructuralReturnClaimsMismatch {
                    source,
                    expected: expected.to_vec(),
                    actual,
                    unreturned,
                });
            }
        }
        if !matches!(exit, CleanupExit::Successor) {
            let returned_place = match exit {
                CleanupExit::ReturnStructural(place, _) => Some(place),
                CleanupExit::Successor | CleanupExit::Return => None,
            };
            let mut affine = frontier
                .entries()
                .filter(|entry| Some(entry.place) != returned_place)
                .peekable();
            let mut claims = execution
                .live_claims
                .iter()
                .filter(|(id, claim)| {
                    kept(id, claim) && !(returned_place.is_some() && claim.place == returned_place)
                })
                .peekable();
            if affine.peek().is_some() || claims.peek().is_some() {
                return Err(TerminalInterpretError::UnsettledReturnFrontier {
                    affine: affine.cloned().collect(),
                    claims: claims.map(|(id, _)| *id).collect(),
                });
            }
        }
        Ok((
            selected,
            ProjectedTransfers {
                frontier: projected_frontier.changes,
                claims: transferred_claims,
            },
        ))
    }
}

// The catalog is ordered by machine, edge and argument. Even at an
// endpoint a second row for the same argument must be rejected.
fn arrival_change(
    changes: &[terminal_psi::StructuralQualificationChange],
    key: (semantic_vocabulary::MachineId, EdgeId, u32),
) -> Result<Option<&terminal_psi::StructuralQualificationChange>, TerminalInterpretError> {
    let Some(first) = changes.first() else {
        return Ok(None);
    };
    let key_of = |row: &terminal_psi::StructuralQualificationChange| {
        (row.machine, row.edge, row.argument_ordinal)
    };
    let first_key = key_of(first);
    let last = changes.len() - 1;
    let last_key = key_of(&changes[last]);
    if key < first_key || key > last_key {
        return Ok(None);
    }
    let index = if key == first_key {
        0
    } else if key == last_key {
        if key_of(&changes[last - 1]) == key {
            return Err(malformed());
        }
        last
    } else {
        1 + changes[1..last].partition_point(|row| key_of(row) < key)
    };
    let change = &changes[index];
    if key_of(change) != key {
        return Ok(None);
    }
    if changes
        .get(index + 1)
        .is_some_and(|next| key_of(next) == key)
    {
        return Err(malformed());
    }
    Ok(Some(change))
}

impl TerminalExecution<'_> {
    /// Value capture and descriptor backing checks must present the same
    /// memberships for the one argument named by a structural cast.
    pub(crate) fn present_arrival_memberships(
        &self,
        edge: EdgeId,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        mut value: TerminalStructuralValue,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        let changes = &self.program.catalogs.types.structural_qualification_changes;
        let key = (self.current_machine, edge, parameter.position);
        let Some(change) = arrival_change(changes, key)? else {
            return Ok(value);
        };
        if change.source != argument.place
            || change.destination != parameter.place
            || !argument.path.is_empty()
        {
            return Err(malformed());
        }
        value.qualifications = parameter.qualifications.to_vec();
        // Whole-value casts normally preserve every projected membership.
        // Keep the captured paths when the descriptor already presents them.
        if value.projected_qualifications != parameter.projected_qualifications {
            value.projected_qualifications = parameter.projected_qualifications.to_vec();
        }
        Ok(value)
    }

    pub(crate) fn prepare_block_bindings(
        &mut self,
        edge: EdgeId,
        target: BlockId,
        scalar_arguments: &[TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
    ) -> Result<BlockBindings, TerminalInterpretError> {
        let machine = self.program.verified_machine(self.current_machine)?;
        let block = machine
            .block(&target)
            .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
        let scalars = bind_sparse_arguments(
            &block.parameters,
            scalar_arguments,
            self.local_account.as_ref(),
            std::mem::take(&mut self.scratch.arrivals),
        )?;
        if block.structural_parameters.len() != structural_arguments.len() {
            return Err(TerminalInterpretError::StructuralArgumentCount {
                expected: block.structural_parameters.len(),
                actual: structural_arguments.len(),
            });
        }
        if block.structural_parameters.is_empty() {
            return Ok(BlockBindings::with_scalars(
                scalars,
                self.account.as_ref(),
                self.local_structural_identities.cursor(),
            ));
        }
        let types = self.structural_types();
        let cases_cell = std::cell::OnceCell::new();
        let get_cases =
            || cases_cell.get_or_init(|| self.array_initialization.cases(&self.structural_cases));
        let mut resolved_arguments = Vec::with_capacity(structural_arguments.len());
        let mut aggregate_backings =
            crate::storage::runtime_rows::DensePlaceRows::new_local(self.local_account.as_ref());
        let contains_payloads = structural_arguments
            .iter()
            .any(|argument| self.scalar_array_values.contains_key(&argument.place));
        let mut descriptor_parameters = Vec::new();
        let mut descriptor_arguments = Vec::new();
        let mut packed_arguments = Vec::new();
        let mut primitive_loans =
            crate::storage::runtime_rows::DensePlaceRows::new_local(self.local_account.as_ref());
        let mut array_loans =
            crate::storage::runtime_rows::DensePlaceRows::new_local(self.local_account.as_ref());
        let mut byte_loans =
            crate::storage::runtime_rows::DensePlaceRows::new_local(self.local_account.as_ref());
        let mut local_array_roots =
            crate::storage::runtime_rows::DensePlaceRows::new_local(self.local_account.as_ref());
        let mut identity_cursor = self.local_structural_identities.cursor();
        let mut owned_sources = crate::SortedIdSet::new();
        let mut claims = crate::SortedIdMap::new();
        let mut projected_sources = crate::SortedIdSet::new();
        for (position, (parameter, argument)) in block
            .structural_parameters
            .iter()
            .zip(structural_arguments)
            .enumerate()
        {
            self.require_owned_value_claims(argument)?;
            if usize::try_from(parameter.position).ok() != Some(position)
                || argument.access != parameter.access
            {
                return Err(malformed());
            }
            if parameter.access != StructuralAccess::Owned
                && matches!(
                    self.structural_declaration(parameter.structural_type)?
                        .shape,
                    StructuralTypeShape::PrimitiveScalar(_)
                )
            {
                if !self.block_parameter_is_declared(target, parameter) {
                    return Err(malformed());
                }
                let loan = self
                    .capture_primitive_loan(parameter, argument, &mut identity_cursor)
                    .map_err(|error| {
                        error.in_argument_preparation("capture primitive state arrival")
                    })?;
                resolved_arguments.push(loan.referent.clone());
                primitive_loans.insert(parameter.place, loan)?;
                if contains_payloads {
                    descriptor_parameters.push(parameter.clone());
                    descriptor_arguments.push(argument.clone());
                }
                continue;
            }
            if let Some((referent, loan)) = self
                .prepare_scalar_array_loan(
                    parameter,
                    argument,
                    &mut identity_cursor,
                    &mut local_array_roots,
                )
                .map_err(|error| error.in_argument_preparation("capture array state arrival"))?
            {
                if !self.block_parameter_is_declared(target, parameter)
                    || self.live_affine_discard_at(parameter.place).is_some()
                    || array_loans.insert(parameter.place, loan)?.is_some()
                {
                    return Err(malformed());
                }
                resolved_arguments.push(referent);
                if contains_payloads {
                    descriptor_parameters.push(parameter.clone());
                    descriptor_arguments.push(argument.clone());
                }
                continue;
            }
            if parameter.access != StructuralAccess::Owned
                && matches!(
                    self.structural_declaration(parameter.structural_type)?
                        .shape,
                    StructuralTypeShape::ByteSequence(_)
                )
                && let Some((referent, binding)) = self
                    .prepare_byte_sequence_loan(
                        parameter,
                        argument,
                        &mut identity_cursor,
                        &mut local_array_roots,
                    )
                    .map_err(|error| error.in_argument_preparation("capture byte state arrival"))?
            {
                if !self.block_parameter_is_declared(target, parameter)
                    || frontier_has_place(&self.live_affine_frontier, parameter.place)
                    || frontier_has_projected_place(&self.live_affine_frontier, argument.place)
                    || byte_loans.insert(parameter.place, binding)?.is_some()
                {
                    return Err(malformed());
                }
                resolved_arguments.push(referent);
                if contains_payloads {
                    descriptor_parameters.push(parameter.clone());
                    descriptor_arguments.push(argument.clone());
                }
                continue;
            }
            if let Some(root) = self.scalar_array_values.get(&argument.place) {
                let source_matches = self.owned_source_for(
                    argument.place,
                    root.structural_type,
                    StructuralMultiplicity::Unrestricted,
                );
                let value =
                    crate::storage::record::storage::ConstructorValue::resolve(self, argument)?;
                if !self.block_parameter_is_declared(target, parameter)
                    || !source_matches
                    || parameter.access != StructuralAccess::Owned
                    || parameter.multiplicity != StructuralMultiplicity::Unrestricted
                    || parameter.structural_type != value.structural_type()
                    || machine
                        .block_entry_claims
                        .iter()
                        .any(|claim| claim.input == parameter.place)
                    || self.live_claims.values().any(|claim| {
                        claim.place == Some(argument.place) || claim.place == Some(parameter.place)
                    })
                    || frontier_has_place(&self.live_affine_frontier, argument.place)
                    || frontier_has_place(&self.live_affine_frontier, parameter.place)
                {
                    return Err(malformed());
                }
                packed_arguments.push((parameter, argument, value));
                continue;
            }
            let value = verified_structural_place(&self.structural_values, argument.place)?;
            let mut projected_value = None;
            match parameter.access {
                StructuralAccess::Owned => {
                    if !self.block_parameter_is_declared(target, parameter) {
                        return Err(malformed());
                    }
                    if argument.path.is_empty()
                        || parameter.multiplicity == StructuralMultiplicity::Unrestricted
                    {
                        let selected = resolve_single_structural_argument(
                            &types,
                            &self.structural_values,
                            argument,
                        )?;
                        let selected = self.present_owned_descriptor(
                            selected,
                            parameter.structural_type,
                            parameter.multiplicity,
                        )?;
                        let source_matches = self.owned_source_for(
                            argument.place,
                            value.structural_type,
                            parameter.multiplicity,
                        );
                        if !source_matches {
                            return Err(malformed());
                        }
                        let carried = crate::engine::custody::whole_value_frontier(
                            &types,
                            argument.place,
                            value.structural_type,
                            parameter.multiplicity,
                            self.live_claim_paths_at(argument.place),
                            &|current| {
                                self.stored_case_at_discard(&self.structural_values, current)
                            },
                        )?;
                        if frontier_at_place(&self.live_affine_frontier, argument.place)
                            != carried.as_slice()
                            || projected_sources.contains(&argument.place)
                        {
                            return Err(TerminalInterpretError::AffineFrontierMismatch);
                        }
                        if parameter.multiplicity != StructuralMultiplicity::Unrestricted
                            && !owned_sources.insert(argument.place)
                        {
                            return Err(TerminalInterpretError::AffineFrontierMismatch);
                        }
                        let mut count = 0;
                        for (identity, claim) in &self.live_claims {
                            if claim.place != Some(argument.place) {
                                continue;
                            }
                            if parameter.multiplicity == StructuralMultiplicity::Unrestricted {
                                return Err(malformed());
                            }
                            let mut moved = claim.clone();
                            moved.place = Some(parameter.place);
                            if claims.insert(*identity, moved).is_some() {
                                return Err(malformed());
                            }
                            count += 1;
                        }
                        if parameter.multiplicity == StructuralMultiplicity::Linear && count == 0 {
                            return Err(malformed());
                        }
                        projected_value = Some(selected);
                    } else {
                        let root = value;
                        let view = resolve_single_structural_argument(
                            &types,
                            &self.structural_values,
                            argument,
                        )?;
                        if view.structural_type != parameter.structural_type {
                            return Err(TerminalInterpretError::StructuralArgumentType {
                                place: parameter.place,
                                expected: parameter.structural_type,
                                actual: view.structural_type,
                            });
                        }
                        // The source owns the aggregate, while the parameter
                        // receives only the selected subtree. A linear parent
                        // can retain independent claims on sibling fields.
                        let source_matches = matches!(
                            self.owned_source_multiplicity(argument.place, root.structural_type),
                            Some(StructuralMultiplicity::Affine | StructuralMultiplicity::Linear)
                        );
                        if !source_matches
                            || !matches!(
                                parameter.multiplicity,
                                StructuralMultiplicity::Affine | StructuralMultiplicity::Linear
                            )
                        {
                            return Err(malformed());
                        }
                        let selected_claims =
                            projected_ownership_claims(&self.live_claims, argument)?;
                        let claims_match = match parameter.multiplicity {
                            StructuralMultiplicity::Linear => {
                                matches!(selected_claims.as_slice(),
                            [(_, claim)] if claim.path.is_empty()
                                && claim.multiplicity == Some(StructuralMultiplicity::Linear))
                            }
                            StructuralMultiplicity::Affine => selected_claims
                                .iter()
                                .all(|(_, claim)| !claim.path.is_empty()),
                            StructuralMultiplicity::Unrestricted => false,
                        };
                        if !claims_match || owned_sources.contains(&argument.place) {
                            return Err(TerminalInterpretError::AffineFrontierMismatch);
                        }
                        for (identity, mut claim) in selected_claims {
                            claim.place = Some(parameter.place);
                            if claims.insert(identity, claim).is_some() {
                                return Err(TerminalInterpretError::ClaimTransferMismatch);
                            }
                        }
                        projected_sources.insert(argument.place);
                        projected_value = Some(view);
                    }
                }
                terminal_psi::reading_borrow_pair_pattern!()
                    if view_descriptor_parameter(parameter, types) =>
                {
                    if !self.block_parameter_is_declared(target, parameter)
                        || frontier_has_place(&self.live_affine_frontier, parameter.place)
                        || frontier_has_projected_place(&self.live_affine_frontier, argument.place)
                    {
                        return Err(malformed());
                    }
                    projected_value = Some(self.install_presented_descriptor(
                        argument,
                        parameter,
                        &mut aggregate_backings,
                    )?);
                }
                StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
                    if borrowed_storage_parameter(parameter, types) =>
                {
                    if parameter.multiplicity != StructuralMultiplicity::Unrestricted
                        || self.live_affine_discard_at(parameter.place).is_some()
                        || !self.borrowed_argument_source(argument, parameter.access)
                        || (parameter.access != StructuralAccess::SharedBorrow
                            && !self.block_parameter_is_declared(target, parameter))
                    {
                        return Err(malformed());
                    }
                    projected_value = Some(self.install_presented_descriptor(
                        argument,
                        parameter,
                        &mut aggregate_backings,
                    )?);
                }
                StructuralAccess::SharedBorrow => {
                    if parameter.multiplicity != StructuralMultiplicity::Unrestricted
                        || self.live_affine_discard_at(parameter.place).is_some()
                    {
                        return Err(malformed());
                    }
                    if matches!(types.get(&parameter.structural_type), Some(declaration)
                                        if declaration.shape.is_borrowed_byte_carrier())
                    {
                        if !argument.path.is_empty()
                            || self.live_affine_discard_at(argument.place).is_some()
                        {
                            return Err(malformed());
                        }
                    } else {
                        return Err(malformed());
                    }
                }
                StructuralAccess::MutableBorrow => {
                    if parameter.multiplicity != StructuralMultiplicity::Unrestricted
                        || !matches!(types.get(&parameter.structural_type), Some(declaration)
                                                if declaration.shape.is_borrowed_byte_carrier())
                        || frontier_has_place(&self.live_affine_frontier, argument.place)
                        || frontier_has_place(&self.live_affine_frontier, parameter.place)
                    {
                        return Err(malformed());
                    }
                    self.mutable_byte_sequence_storage(argument.place)?;
                }
                _ => return Err(malformed()),
            }
            if contains_payloads {
                descriptor_parameters.push(parameter.clone());
                descriptor_arguments.push(argument.clone());
            }
            let arrived = projected_value.unwrap_or_else(|| value.clone());
            // An explicit structural cast (`value as +D`, `value as -D`)
            // arrives in its destination's whole-value domains, and a
            // reference in the domains its destination displays on its
            // referent; the verified module already admitted the change,
            // its issuer and its proof.
            let arrived = self.present_arrival_memberships(edge, parameter, argument, arrived)?;
            resolved_arguments.push(arrived);
        }
        for parameter in &block.structural_parameters {
            if crate::engine::custody::place_is_claimed(&self.live_claims, parameter.place)
                && !owned_sources.contains(&parameter.place)
            {
                return Err(malformed());
            }
        }
        let descriptor_parameters = if contains_payloads {
            descriptor_parameters.as_slice()
        } else {
            &block.structural_parameters
        };
        let descriptor_arguments = if contains_payloads {
            descriptor_arguments.as_slice()
        } else {
            structural_arguments
        };
        let mut byte_sequences = if byte_loans.is_empty() {
            self.bind_byte_sequence_arguments(
                descriptor_parameters,
                descriptor_arguments,
                &resolved_arguments,
                Some(edge),
            )
            .map_err(|error| error.in_argument_preparation("bind byte state arrivals"))?
        } else {
            let mut parameters = Vec::new();
            let mut arguments = Vec::new();
            let mut values = Vec::new();
            for ((parameter, argument), value) in descriptor_parameters
                .iter()
                .zip(descriptor_arguments)
                .zip(&resolved_arguments)
            {
                if !byte_loans.contains_key(&parameter.place) {
                    parameters.push(parameter.clone());
                    arguments.push(argument.clone());
                    values.push(value.clone());
                }
            }
            self.bind_byte_sequence_arguments(&parameters, &arguments, &values, Some(edge))
                .map_err(|error| error.in_argument_preparation("bind byte state arrivals"))?
        };
        if byte_loans
            .keys()
            .any(|place| byte_sequences.contains_key(place))
        {
            return Err(malformed());
        }
        byte_sequences.append(&mut byte_loans)?;
        for (parameter, value) in descriptor_parameters.iter().zip(&mut resolved_arguments) {
            if parameter.access == StructuralAccess::Owned
                && byte_sequences.contains_key(&parameter.place)
            {
                value.absorb_qualifications(&parameter.qualifications);
            }
        }
        let provenance = self.structural_argument_provenance(descriptor_arguments)?;
        let mut structural = bind_active_retained_arguments(
            descriptor_parameters,
            descriptor_arguments,
            &resolved_arguments,
            &provenance,
            &|argument_index, path| {
                let source = &descriptor_arguments[argument_index];
                case_projection_with_checked_membership_is_active(
                    &types,
                    resolved_arguments[argument_index].structural_type,
                    path,
                    &|prefix| {
                        // A Referent crosses the descriptor's captured backing.
                        // Resolve before cleanup or destination rebinding. This
                        // metadata query grants no payload read/write access.
                        let mut selected;
                        let path = if source.path.is_empty() {
                            prefix
                        } else if prefix.is_empty() {
                            source.path.as_slice()
                        } else {
                            selected = Vec::with_capacity(source.path.len() + prefix.len());
                            selected.extend_from_slice(&source.path);
                            selected.extend_from_slice(prefix);
                            selected.as_slice()
                        };
                        let carrier = self.resolve_case_guard_carrier(source.place, path)?;
                        Ok(stored_case_at_projection(&types, &carrier, get_cases(), &[]))
                    },
                )
            },
            &types,
            self.account.as_ref(),
        )
        .map_err(|error| {
        if std::env::var_os("OMEGA_STATE_REFERENCE_DIAGNOSTICS").is_some() {
            for (((parameter, source), value), origin) in descriptor_parameters
                .iter()
                .zip(descriptor_arguments)
                .zip(&resolved_arguments)
                .zip(&provenance)
            {
                eprintln!(
                    "STATE arrival refused: error={error:?} parameter={parameter:?} source={source:?} value={value:?} source_parameter={:?} reference_projection={:?}",
                    origin.parameter,
                    origin.reference_projection,
                );
            }
        }
        error.in_argument_preparation("bind captured state arrivals")
    })?;
        let claims = bind_block_entry_claims(
            claims,
            descriptor_parameters,
            &machine.block_entry_claims,
            |binding| {
                crate::boundary::structural_inputs::case_membership::case_projection_is_active(
                    &types,
                    &structural,
                    get_cases(),
                    binding.input,
                    &binding.path,
                )
            },
        )?;
        let mut affine_destinations =
            bind_affine_frontier(descriptor_parameters, &structural, &types)?;
        if !claims.is_empty() && !affine_destinations.is_empty() {
            crate::engine::custody::exclude_linear_regions(
                &types,
                &mut affine_destinations,
                claims
                    .values()
                    .filter_map(|claim| claim.place.map(|place| (place, claim.path.as_slice()))),
                &|current| self.stored_case_at_discard(&structural, current),
            )?;
        }
        let mut element_views = self
            .bind_element_view_arguments(
                descriptor_parameters,
                descriptor_arguments,
                &resolved_arguments,
            )
            .map_err(|error| error.in_argument_preparation("bind element state arrivals"))?;
        if array_loans
            .keys()
            .any(|place| element_views.contains_key(place))
        {
            return Err(malformed());
        }
        element_views.append(&mut array_loans)?;
        let mut aggregate_payload = self
            .stage_owned_value_arguments(
                descriptor_parameters,
                &mut structural,
                &mut identity_cursor,
            )
            .map_err(|error| error.in_argument_preparation("stage owned state arrivals"))?;
        for (parameter, argument, value) in packed_arguments {
            let identity = self
                .local_structural_identities
                .allocate_staged(&mut identity_cursor)?;
            let (whole, projected) = value.memberships();
            let mut captured = TerminalStructuralValue::minted(
                identity,
                parameter.structural_type,
                whole.to_vec(),
            );
            captured.projected_qualifications = projected.to_vec();
            if let crate::storage::record::storage::ConstructorValue::PackedScalars {
                elements,
                ..
            } = &value
            {
                self.validate_scalar_array_contents_qualifications(
                    parameter.structural_type,
                    elements.iter().map(ScalarCell::scalar_type),
                    &parameter.qualifications,
                )?;
                captured.absorb_qualifications(&parameter.qualifications);
            }
            let admitted = bind_active_structural_arguments(
                std::slice::from_ref(parameter),
                std::slice::from_ref(&captured),
                &types,
                get_cases(),
                self.account.as_ref(),
            )?;
            let captured = admitted.get(&parameter.place).cloned().ok_or(malformed())?;
            aggregate_payload.stage(
                self,
                argument,
                &value,
                &crate::boundary::values::StructuralRuntimePlace::from(&captured),
                false,
            )?;
            if structural.insert(parameter.place, captured)?.is_some() {
                return Err(malformed());
            }
        }
        Ok(BlockBindings {
            scalars,
            structural,
            aggregate_backings,
            byte_sequences,
            primitive_loans,
            element_views,
            owned_sources,
            claims,
            projected_sources,
            affine_destinations,
            aggregate_payload,
            identity_cursor,
        })
    }

    fn borrowed_argument_source(
        &self,
        argument: &StructuralArgument,
        requested: StructuralAccess,
    ) -> bool {
        let place = argument.place;
        let Some(value) = self.structural_values.get(&place) else {
            return false;
        };
        let multiplicity = if let Some(source) = self.owned_block_source(place) {
            if source.structural_type != value.structural_type
                || !crate::storage::reference::access_covers(source.access, requested)
                || (source.access != StructuralAccess::Owned
                    && source.multiplicity != StructuralMultiplicity::Unrestricted)
            {
                return false;
            }
            source.multiplicity
        } else {
            let Some(machine) = self.program.machines().get(&self.current_machine) else {
                return false;
            };
            let Some(source) = terminal_semantics::structural_argument_source(machine, place, 0)
            else {
                return false;
            };
            if source.structural_type != value.structural_type
                || source.access != StructuralAccess::Owned
            {
                return false;
            }
            source.multiplicity
        };
        match multiplicity {
            StructuralMultiplicity::Unrestricted => {
                !frontier_has_place(&self.live_affine_frontier, place)
            }
            StructuralMultiplicity::Affine | StructuralMultiplicity::Linear => self
                .reference_carrier_access(place, value.structural_type, &argument.path)
                .is_ok_and(|access| crate::storage::reference::access_covers(access, requested)),
        }
    }

    fn block_parameter_is_declared(
        &self,
        target: BlockId,
        parameter: &StructuralParameterDeclaration,
    ) -> bool {
        self.owned_block_source(parameter.place) == Some(parameter)
            && self
                .program
                .machines()
                .get(&self.current_machine)
                .is_some_and(|machine| {
                    machine.structural_places.iter().any(|declaration| {
                        declaration.id == parameter.place
                            && declaration.kind
                                == StructuralPlaceKind::BlockParameter {
                                    block: target,
                                    position: parameter.position,
                                }
                    })
                })
    }

    pub(crate) fn owned_source_for(
        &self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        multiplicity: StructuralMultiplicity,
    ) -> bool {
        self.owned_source_multiplicity(place, structural_type) == Some(multiplicity)
    }

    fn owned_source_multiplicity(
        &self,
        place: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Option<StructuralMultiplicity> {
        let machine = self.program.machines().get(&self.current_machine)?;
        let source = terminal_semantics::structural_argument_source(machine, place, 0)?;
        (source.structural_type == structural_type && source.access == StructuralAccess::Owned)
            .then_some(source.multiplicity)
    }

    fn install_presented_descriptor(
        &self,
        argument: &StructuralArgument,
        parameter: &StructuralParameterDeclaration,
        aggregate_backings: &mut crate::storage::runtime_rows::DensePlaceRows<
            crate::storage::reference::AggregateBacking,
        >,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        let (view, backing) =
            self.present_structural_argument(argument, parameter.structural_type)?;
        if let Some(backing) = backing
            && aggregate_backings
                .insert(parameter.place, backing)?
                .is_some()
        {
            return Err(malformed());
        }
        if view.structural_type != parameter.structural_type {
            return Err(TerminalInterpretError::StructuralArgumentType {
                place: parameter.place,
                expected: parameter.structural_type,
                actual: view.structural_type,
            });
        }
        Ok(view)
    }

    pub(crate) fn owned_block_source(
        &self,
        place: PlaceId,
    ) -> Option<&StructuralParameterDeclaration> {
        let machine = self.program.machines().get(&self.current_machine)?;
        terminal_semantics::arrival_parameter(machine, place)
    }
}
