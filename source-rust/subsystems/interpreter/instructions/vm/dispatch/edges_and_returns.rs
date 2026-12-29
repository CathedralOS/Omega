// Fast-VM successor edge rebinding, fast cleanups, and scalar/structural returns.

use super::super::*;

impl TerminalExecution<'_> {
    /// Charges any deferred `FastReturnUnit` edges accumulated by in-place tail
    /// calls on `finished_slot` in exact LIFO order. If the work budget runs
    /// out mid-drain, latches `self.draining_tail_returns = Some(finished_slot)`
    /// so the remaining edges finish charging before the caller resumes.
    #[inline]
    pub(crate) fn drain_tail_return_edges(
        &mut self,
        finished_slot: u32,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::boundary::results::TerminalExecutionStatus>, TerminalInterpretError>
    {
        while let Some(&(slot, edge, units)) = self.tail_return_edges.as_slice().last() {
            if slot != finished_slot {
                break;
            }
            if let Err(error) = meter.charge_verified_edge(edge, units) {
                self.draining_tail_returns = Some(finished_slot);
                return crate::boundary::results::meter_status(error).map(Some);
            }
            let _ = self.tail_return_edges.pop();
        }
        Ok(None)
    }

    /// Execute a fast-path successor edge (no structural transfers or cleanups;
    /// supports rebinding unrestricted borrowed structural parameters and
    /// retiring non-local borrowed structural parameters from non-dominating
    /// blocks).
    #[inline(always)]
    fn has_live_retire_place_fast(
        &self,
        edge: &FastEdge,
        retire_places: &[PlaceId],
        plain_env_clean: bool,
    ) -> bool {
        if retire_places.is_empty() {
            return false;
        }
        if !plain_env_clean
            && self.scalar_array_values.has_live()
            && self.has_live_retire_scalar_array_slow(retire_places)
        {
            return true;
        }
        if let Some(mask) = edge.retire_dense_mask {
            return self.structural_values.intersects_dense_mask(mask);
        }
        self.has_live_retire_place_slow(retire_places)
    }

    #[cold]
    #[inline(never)]
    fn has_live_retire_scalar_array_slow(&self, retire_places: &[PlaceId]) -> bool {
        retire_places
            .iter()
            .any(|place| self.scalar_array_values.contains_key(place))
    }

    #[cold]
    #[inline(never)]
    fn has_live_retire_place_slow(&self, retire_places: &[PlaceId]) -> bool {
        if self.structural_values.is_empty() {
            return false;
        }
        let first_retire = retire_places[0];
        let last_index = retire_places.len() - 1;
        let last_retire = retire_places[last_index];
        if self.structural_values.len() < retire_places.len() {
            let first_raw = first_retire.get();
            let is_contiguous = last_retire.get() - first_raw == last_index as u64;
            if is_contiguous {
                return self
                    .structural_values
                    .range_has_any(first_retire, last_retire);
            }
        }
        retire_places
            .iter()
            .any(|place| self.structural_values.contains_key(place))
    }

    #[inline(always)]
    fn sorted_places_contains(sorted_places: &[PlaceId], target: PlaceId) -> bool {
        let Some(&first) = sorted_places.first() else {
            return false;
        };
        if target < first {
            return false;
        }
        if target == first {
            return true;
        }
        let last_index = sorted_places.len() - 1;
        if last_index == 0 {
            return false;
        }
        let last = sorted_places[last_index];
        if target > last {
            return false;
        }
        if target == last {
            return true;
        }
        if last_index <= 1 {
            return false;
        }
        let first_raw = first.get();
        if last.get() - first_raw == last_index as u64 {
            return true;
        }
        let offset = (target.get() - first_raw) as usize;
        (offset < last_index && sorted_places[offset] == target)
            || sorted_places[1..last_index].binary_search(&target).is_ok()
    }

    #[inline]
    fn preflight_fast_cleanups(
        &self,
        actions: &[FastCleanupAction],
        records_retired_homes: bool,
    ) -> bool {
        if actions.is_empty() {
            return true;
        }
        if records_retired_homes || !self.linear_homes.is_empty() {
            return false;
        }
        // Reject duplicate targets in one fast cleanup batch so each action
        // validates independently without mutating live tables before charging.
        if actions.len() > 1 {
            for (index, left) in actions.iter().enumerate() {
                let left_place = match left {
                    FastCleanupAction::DiscardRoot(p) | FastCleanupAction::RetireHome(p) => *p,
                };
                for right in &actions[index + 1..] {
                    let right_place = match right {
                        FastCleanupAction::DiscardRoot(p) | FastCleanupAction::RetireHome(p) => *p,
                    };
                    if left_place == right_place {
                        return false;
                    }
                }
            }
        }
        let has_live_scalar_arrays = self.scalar_array_values.has_live();
        for action in actions {
            match action {
                FastCleanupAction::DiscardRoot(place) => {
                    if has_live_scalar_arrays && self.scalar_array_values.contains_key(place) {
                        return false;
                    }
                    let Some(val) = self.structural_values.get(place) else {
                        return false;
                    };
                    if self.needs_descriptor_retirement(val)
                        || crate::engine::custody::place_is_claimed(&self.live_claims, *place)
                    {
                        return false;
                    }
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *place,
                    );
                    if range.len() != 1
                        || !self.live_affine_frontier.as_slice()[range.start]
                            .path
                            .is_empty()
                    {
                        return false;
                    }
                }
                FastCleanupAction::RetireHome(place) => {
                    if !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *place,
                    )
                    .is_empty()
                        || crate::engine::custody::place_is_claimed(&self.live_claims, *place)
                    {
                        return false;
                    }
                    let has_scalar_array =
                        has_live_scalar_arrays && self.scalar_array_values.contains_key(place);
                    if let Some(val) = self.structural_values.get(place) {
                        if has_scalar_array || self.needs_descriptor_retirement(val) {
                            return false;
                        }
                    } else if !has_scalar_array {
                        return false;
                    }
                }
            }
        }
        true
    }

    #[inline]
    fn commit_fast_cleanups(&mut self, actions: &[FastCleanupAction]) {
        if actions.is_empty() {
            return;
        }
        let has_bytes = !self.byte_sequence_values.is_empty();
        let has_views = !self.element_view_values.is_empty();
        let has_backings = !self.aggregate_argument_backings.is_empty();
        let has_loans = !self.primitive_loan_values.is_empty();
        for action in actions {
            match action {
                FastCleanupAction::DiscardRoot(place) => {
                    self.structural_values.remove(place);
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *place,
                    );
                    if range.len() == 1 {
                        self.live_affine_frontier.remove_range(range);
                    }
                    if has_bytes {
                        self.byte_sequence_values.remove(place);
                    }
                    if has_views {
                        self.element_view_values.remove(place);
                    }
                }
                FastCleanupAction::RetireHome(place) => {
                    if self.structural_values.remove(place).is_none() {
                        self.scalar_array_values.remove(place);
                    }
                    if has_bytes {
                        self.byte_sequence_values.remove(place);
                    }
                    if has_views {
                        self.element_view_values.remove(place);
                    }
                    if has_backings {
                        self.aggregate_argument_backings.remove(place);
                    }
                    if has_loans {
                        self.primitive_loan_values.remove(place);
                    }
                }
            }
        }
    }

    #[inline(always)]
    fn charge_verified_fast_successor(
        &self,
        edge: &FastEdge,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<(), terminal_work::WorkMeterError> {
        meter.charge_verified_edge(edge.edge, edge.edge_units)?;
        if meter.has_branch_profile() {
            meter.record_verified_branch(
                self.program.identity.semantic(),
                self.current_machine,
                edge.edge,
            );
        }
        Ok(())
    }

    #[inline(always)]
    pub(crate) fn is_plain_fast_env(&self) -> bool {
        self.account.is_none()
            && self.linear_homes.is_empty()
            && self.live_affine_frontier.is_empty()
            && self.live_claims.is_empty()
            && self.byte_sequence_values.is_empty()
            && self.element_view_values.is_empty()
            && self.primitive_loan_values.is_empty()
            && self.aggregate_argument_backings.is_empty()
            && !self.scalar_array_values.has_live()
            && self.access_view_occurrences.is_empty()
            && self.package_owner_storage.is_empty()
            && self.provider_storage.completed_profiles.is_empty()
            && self.original_storage_roots.is_empty()
            && self.component_lent_host_atoms.is_empty()
            && self.structural_host_atoms.is_empty()
            && !self.may_have_descriptor_cells()
    }

    /// Ultra-compact 1-byte `bool` plain fast-edge executor used when the
    /// caller already proved deferred work headroom for `edge.edge_units` (no
    /// branch profile, no custom `WorkPayment`, no budget exhaustion possible).
    /// Eliminates packing the 144-byte `TerminatorFlow` on every block edge.
    /// Returns `Ok(true)` on `Continue`, `Ok(false)` when validation falls back
    /// without mutating state, or `Err` if post-validation mutation fails.
    #[inline(always)]
    pub(crate) fn try_execute_plain_fast_edge_deferred(
        &mut self,
        edge: &FastEdge,
        pools: &CompiledMachinePools,
        plain_env_clean: bool,
        transfers_clean: &mut bool,
        verified_place: &mut Option<(PlaceId, StructuralTypeId, u64)>,
    ) -> Result<bool, TerminalInterpretError> {
        if edge.cleanup_actions.len != 0 || edge.rebind_places.len > 1 {
            return Ok(false);
        }
        if !plain_env_clean
            && !(self.account.is_none()
                && self.linear_homes.is_empty()
                && self.live_affine_frontier.is_empty()
                && self.live_claims.is_empty()
                && self.byte_sequence_values.is_empty()
                && self.element_view_values.is_empty()
                && self.primitive_loan_values.is_empty()
                && self.aggregate_argument_backings.is_empty()
                && !self.scalar_array_values.has_live()
                && self.access_view_occurrences.is_empty())
        {
            return Ok(false);
        }
        let retire_places = edge.retire_places.slice(&pools.places);
        let argument_slots = edge.arg_slots.slice(&pools.slot_indices);
        let parameter_slots = edge.param_slots.slice(&pools.param_slots);
        if edge.rebind_places.len == 0 {
            let needs_retire = !retire_places.is_empty()
                && self.has_live_retire_place_fast(edge, retire_places, plain_env_clean);
            if needs_retire
                && (edge.retire_has_primitive_locals
                    || (!plain_env_clean && self.may_have_descriptor_cells())
                    || self.structural_values.len() <= 1
                    || !self.check_empty_rebind_alias_retires(retire_places))
            {
                return Ok(false);
            }
            if argument_slots.len() != parameter_slots.len()
                || (!argument_slots.is_empty()
                    && !self.valid_scalar_sources(argument_slots, parameter_slots))
            {
                return Ok(false);
            }
            if !argument_slots.is_empty() {
                self.copy_plain_edge_scalars(
                    edge.has_self_rebind,
                    argument_slots,
                    parameter_slots,
                )?;
            }
            if needs_retire {
                self.remove_retired_aliases_except(retire_places, None);
                *verified_place = None;
            }
            if self.retired_storage_dirty {
                self.settle_storage_transfers();
                *transfers_clean =
                    !self.retired_storage_dirty && !self.has_pending_storage_transfers();
            } else if !*transfers_clean {
                if self.has_pending_storage_transfers() {
                    self.settle_storage_transfers();
                }
                *transfers_clean =
                    !self.retired_storage_dirty && !self.has_pending_storage_transfers();
            }
            self.current = edge.target_id;
            self.next_operation = 0;
            return Ok(true);
        }
        let rebind = &edge.rebind_places.slice(&pools.edge_rebinds)[0];
        if !matches!(
            rebind.kind,
            BorrowedParamKind::Plain | BorrowedParamKind::MutablePlain
        ) || rebind.required_qualifications.len != 0
        {
            return Ok(false);
        }
        let Some(value) = self.structural_values.get(&rebind.arg_place) else {
            return Ok(false);
        };
        if value.structural_type != rebind.expected_type
            || !value.path.is_empty()
            || !value.projected_qualifications.is_empty()
        {
            return Ok(false);
        }
        if matches!(rebind.kind, BorrowedParamKind::MutablePlain) {
            if !value.qualifications.is_empty() {
                return Ok(false);
            }
        } else if value
            .qualifications
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
        {
            return Ok(false);
        }
        let identity = value.opaque_identity;
        let may_have_desc = !plain_env_clean && self.may_have_descriptor_cells();
        if may_have_desc && self.needs_descriptor_retirement(value) {
            return Ok(false);
        }
        let has_live_retires = !retire_places.is_empty()
            && self.has_live_retire_place_fast(edge, retire_places, plain_env_clean);
        if has_live_retires
            && (edge.retire_has_primitive_locals
                || !self.check_retired_places_match_identity(
                    retire_places,
                    identity,
                    may_have_desc,
                ))
        {
            return Ok(false);
        }
        let param_already_identical = if rebind.param_place == rebind.arg_place {
            true
        } else if let Some(existing_param) = self.structural_values.get(&rebind.param_place) {
            let identical = existing_param.opaque_identity == identity
                && existing_param.structural_type == rebind.expected_type
                && existing_param.path.is_empty()
                && existing_param.projected_qualifications.is_empty()
                && existing_param.qualifications == value.qualifications;
            if !identical
                && (existing_param.opaque_identity != identity
                    || !existing_param.path.is_empty()
                    || !Self::sorted_places_contains(retire_places, rebind.param_place))
            {
                return Ok(false);
            }
            identical
        } else {
            false
        };
        if argument_slots.len() != parameter_slots.len()
            || (!argument_slots.is_empty()
                && !self.valid_scalar_sources(argument_slots, parameter_slots))
        {
            return Ok(false);
        }
        if !argument_slots.is_empty() {
            self.copy_plain_edge_scalars(edge.has_self_rebind, argument_slots, parameter_slots)?;
        }
        if param_already_identical {
            if has_live_retires {
                self.remove_retired_aliases_except(retire_places, Some(rebind.param_place));
            }
        } else {
            let retires_arg =
                has_live_retires && Self::sorted_places_contains(retire_places, rebind.arg_place);
            if has_live_retires {
                self.remove_retired_aliases_except(retire_places, Some(rebind.arg_place));
            }
            if retires_arg {
                if !self
                    .structural_values
                    .move_place_unaccounted(rebind.arg_place, rebind.param_place)
                {
                    let moved = self
                        .structural_values
                        .remove(&rebind.arg_place)
                        .ok_or_else(malformed)?;
                    self.structural_values.insert(rebind.param_place, moved)?;
                }
            } else {
                let cloned = if matches!(rebind.kind, BorrowedParamKind::MutablePlain) {
                    TerminalStructuralValue::minted(identity, rebind.expected_type, Vec::new())
                } else {
                    self.structural_values
                        .get(&rebind.arg_place)
                        .ok_or_else(malformed)?
                        .clone()
                };
                self.structural_values.insert(rebind.param_place, cloned)?;
            }
        }
        *verified_place = Some((rebind.param_place, rebind.expected_type, identity));
        if self.retired_storage_dirty {
            self.settle_storage_transfers();
            *transfers_clean = !self.retired_storage_dirty && !self.has_pending_storage_transfers();
        } else if !*transfers_clean {
            if self.has_pending_storage_transfers() {
                self.settle_storage_transfers();
            }
            *transfers_clean = !self.retired_storage_dirty && !self.has_pending_storage_transfers();
        }
        self.current = edge.target_id;
        self.next_operation = 0;
        Ok(true)
    }

    #[inline(always)]
    pub(crate) fn try_execute_fast_edge(
        &mut self,
        edge: &FastEdge,
        pools: &CompiledMachinePools,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        let mut plain_env_clean = false;
        let mut transfers_clean = false;
        self.try_execute_fast_edge_with_hints(
            edge,
            pools,
            meter,
            &mut plain_env_clean,
            &mut transfers_clean,
        )
    }

    #[inline(never)]
    pub(crate) fn try_execute_fast_edge_with_hints(
        &mut self,
        edge: &FastEdge,
        pools: &CompiledMachinePools,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
        plain_env_clean: &mut bool,
        transfers_clean: &mut bool,
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        let cleanup_actions = edge.cleanup_actions.slice(&pools.cleanups);
        let rebind_places = edge.rebind_places.slice(&pools.edge_rebinds);
        // Ultra-fast path for unaccounted plain-borrow state transitions with no
        // cleanups, descriptors, claims, or affine frontiers (e.g. tight state-machine loops).
        if cleanup_actions.is_empty()
            && rebind_places.len() <= 1
            && (*plain_env_clean
                || (self.account.is_none()
                    && self.linear_homes.is_empty()
                    && self.live_affine_frontier.is_empty()
                    && self.live_claims.is_empty()
                    && self.byte_sequence_values.is_empty()
                    && self.element_view_values.is_empty()
                    && self.primitive_loan_values.is_empty()
                    && self.aggregate_argument_backings.is_empty()
                    && !self.scalar_array_values.has_live()
                    && self.access_view_occurrences.is_empty()))
            && let Some(flow) = self.try_execute_plain_fast_edge(
                edge,
                pools,
                rebind_places,
                meter,
                *plain_env_clean,
                transfers_clean,
            )?
        {
            return Ok(Some(flow));
        }
        *plain_env_clean = false;
        *transfers_clean = false;
        self.stage_fast_edge_outlined(edge, pools, meter)
    }

    #[inline(never)]
    fn stage_fast_edge_outlined(
        &mut self,
        edge: &FastEdge,
        pools: &CompiledMachinePools,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        self.with_scratch(|execution| execution.stage_fast_edge(edge, pools, meter))
    }

    #[inline(never)]
    fn copy_plain_edge_scalars(
        &mut self,
        has_self_rebind: bool,
        argument_slots: &[usize],
        parameter_slots: &[(usize, ScalarType)],
    ) -> Result<(), TerminalInterpretError> {
        if has_self_rebind {
            for &source in argument_slots.iter().rev() {
                let value = self.values.get_dense(source).ok_or_else(malformed)?;
                self.scratch.scalars.push(value.clone());
            }
            for &(destination, _) in parameter_slots {
                let value = self.scratch.scalars.pop().ok_or_else(malformed)?;
                self.values.set_dense_discard(destination, value)?;
            }
        } else {
            for (&source, &(destination, _)) in argument_slots.iter().zip(parameter_slots) {
                if source != destination {
                    let value = self.values.get_dense(source).ok_or_else(malformed)?.clone();
                    self.values.set_dense_discard(destination, value)?;
                }
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn check_empty_rebind_alias_retires(&self, retire_places: &[PlaceId]) -> bool {
        let mut shared_identity: Option<u64> = None;
        let mut has_survivor = false;
        let all_same_whole = self.structural_values.all_live_matching_places_satisfy(
            |place| {
                if !Self::sorted_places_contains(retire_places, place) {
                    has_survivor = true;
                }
                true
            },
            |value| {
                if !value.path.is_empty() {
                    return false;
                }
                match shared_identity {
                    Some(id) => value.opaque_identity == id,
                    None => {
                        shared_identity = Some(value.opaque_identity);
                        true
                    }
                }
            },
        );
        all_same_whole && has_survivor
    }

    #[inline(never)]
    fn check_retired_places_match_identity(
        &self,
        retire_places: &[PlaceId],
        identity: u64,
        may_have_desc: bool,
    ) -> bool {
        self.structural_values.all_live_matching_places_satisfy(
            |place| Self::sorted_places_contains(retire_places, place),
            |other| {
                other.opaque_identity == identity
                    && other.path.is_empty()
                    && !(may_have_desc && self.needs_descriptor_retirement(other))
            },
        )
    }

    #[inline(never)]
    fn remove_retired_aliases_except(&mut self, retire_places: &[PlaceId], keep: Option<PlaceId>) {
        self.structural_values
            .remove_live_places_where_unaccounted(|place| {
                keep != Some(place) && Self::sorted_places_contains(retire_places, place)
            });
    }

    #[inline(always)]
    fn try_execute_plain_fast_edge(
        &mut self,
        edge: &FastEdge,
        pools: &CompiledMachinePools,
        rebind_places: &[FastEdgeRebind],
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
        plain_env_clean: bool,
        transfers_clean: &mut bool,
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        let retire_places = edge.retire_places.slice(&pools.places);
        let argument_slots = edge.arg_slots.slice(&pools.slot_indices);
        let parameter_slots = edge.param_slots.slice(&pools.param_slots);
        if rebind_places.is_empty() {
            let needs_retire = !retire_places.is_empty()
                && self.has_live_retire_place_fast(edge, retire_places, plain_env_clean);
            if needs_retire
                && (edge.retire_has_primitive_locals
                    || (!plain_env_clean && self.may_have_descriptor_cells())
                    || self.structural_values.len() <= 1
                    || !self.check_empty_rebind_alias_retires(retire_places))
            {
                return Ok(None);
            }
            if argument_slots.len() != parameter_slots.len()
                || (!argument_slots.is_empty()
                    && !self.valid_scalar_sources(argument_slots, parameter_slots))
            {
                return Ok(None);
            }
            if let Err(error) = self.charge_verified_fast_successor(edge, meter) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            if !argument_slots.is_empty() {
                self.copy_plain_edge_scalars(
                    edge.has_self_rebind,
                    argument_slots,
                    parameter_slots,
                )?;
            }
            if needs_retire {
                self.remove_retired_aliases_except(retire_places, None);
            }
            if self.retired_storage_dirty {
                self.settle_storage_transfers();
                *transfers_clean =
                    !self.retired_storage_dirty && !self.has_pending_storage_transfers();
            } else if !*transfers_clean {
                if self.has_pending_storage_transfers() {
                    self.settle_storage_transfers();
                }
                *transfers_clean =
                    !self.retired_storage_dirty && !self.has_pending_storage_transfers();
            }
            self.current = edge.target_id;
            self.next_operation = 0;
            return Ok(Some(crate::engine::execution::TerminatorFlow::Continue));
        }
        // Single plain or mutable-plain whole-identity borrow rebind (forward
        // dominator alias or loop back-edge retiring aliases of the SAME identity).
        // Because `identity` is already live at `arg_place` and remains live at
        // `param_place`, no allocation enters or leaves the frame -> zero settle!
        let rebind = &rebind_places[0];
        if !matches!(
            rebind.kind,
            BorrowedParamKind::Plain | BorrowedParamKind::MutablePlain
        ) || rebind.required_qualifications.len != 0
        {
            return Ok(None);
        }
        let Some(value) = self.structural_values.get(&rebind.arg_place) else {
            return Ok(None);
        };
        if value.structural_type != rebind.expected_type
            || !value.path.is_empty()
            || !value.projected_qualifications.is_empty()
        {
            return Ok(None);
        }
        if matches!(rebind.kind, BorrowedParamKind::MutablePlain) {
            if !value.qualifications.is_empty() {
                return Ok(None);
            }
        } else if value
            .qualifications
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
        {
            return Ok(None);
        }
        let identity = value.opaque_identity;
        let may_have_desc = !plain_env_clean && self.may_have_descriptor_cells();
        if may_have_desc && self.needs_descriptor_retirement(value) {
            return Ok(None);
        }
        let has_live_retires = !retire_places.is_empty()
            && self.has_live_retire_place_fast(edge, retire_places, plain_env_clean);
        if has_live_retires
            && (edge.retire_has_primitive_locals
                || !self.check_retired_places_match_identity(
                    retire_places,
                    identity,
                    may_have_desc,
                ))
        {
            return Ok(None);
        }
        let param_already_identical = if rebind.param_place == rebind.arg_place {
            true
        } else if let Some(existing_param) = self.structural_values.get(&rebind.param_place) {
            let identical = existing_param.opaque_identity == identity
                && existing_param.structural_type == rebind.expected_type
                && existing_param.path.is_empty()
                && existing_param.projected_qualifications.is_empty()
                && existing_param.qualifications == value.qualifications;
            if !identical
                && (existing_param.opaque_identity != identity
                    || !existing_param.path.is_empty()
                    || !Self::sorted_places_contains(retire_places, rebind.param_place))
            {
                return Ok(None);
            }
            identical
        } else {
            false
        };
        if argument_slots.len() != parameter_slots.len()
            || (!argument_slots.is_empty()
                && !self.valid_scalar_sources(argument_slots, parameter_slots))
        {
            return Ok(None);
        }
        if let Err(error) = self.charge_verified_fast_successor(edge, meter) {
            return crate::boundary::results::meter_status(error)
                .map(crate::engine::execution::TerminatorFlow::Yield)
                .map(Some);
        }
        if !argument_slots.is_empty() {
            self.copy_plain_edge_scalars(edge.has_self_rebind, argument_slots, parameter_slots)?;
        }
        if param_already_identical {
            if has_live_retires {
                self.remove_retired_aliases_except(retire_places, Some(rebind.param_place));
            }
        } else {
            let retires_arg =
                has_live_retires && Self::sorted_places_contains(retire_places, rebind.arg_place);
            if has_live_retires {
                self.remove_retired_aliases_except(retire_places, Some(rebind.arg_place));
            }
            if retires_arg {
                if !self
                    .structural_values
                    .move_place_unaccounted(rebind.arg_place, rebind.param_place)
                {
                    let moved = self
                        .structural_values
                        .remove(&rebind.arg_place)
                        .ok_or_else(malformed)?;
                    self.structural_values.insert(rebind.param_place, moved)?;
                }
            } else {
                let cloned = if matches!(rebind.kind, BorrowedParamKind::MutablePlain) {
                    TerminalStructuralValue::minted(identity, rebind.expected_type, Vec::new())
                } else {
                    self.structural_values
                        .get(&rebind.arg_place)
                        .ok_or_else(malformed)?
                        .clone()
                };
                self.structural_values.insert(rebind.param_place, cloned)?;
            }
        }
        if self.retired_storage_dirty {
            self.settle_storage_transfers();
            *transfers_clean = !self.retired_storage_dirty && !self.has_pending_storage_transfers();
        } else if !*transfers_clean {
            if self.has_pending_storage_transfers() {
                self.settle_storage_transfers();
            }
            *transfers_clean = !self.retired_storage_dirty && !self.has_pending_storage_transfers();
        }
        self.current = edge.target_id;
        self.next_operation = 0;
        Ok(Some(crate::engine::execution::TerminatorFlow::Continue))
    }

    #[inline]
    fn stage_fast_edge(
        &mut self,
        edge: &FastEdge,
        pools: &CompiledMachinePools,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        let cleanup_actions = edge.cleanup_actions.slice(&pools.cleanups);
        let retire_places = edge.retire_places.slice(&pools.places);
        let rebind_places = edge.rebind_places.slice(&pools.edge_rebinds);
        let argument_slots = edge.arg_slots.slice(&pools.slot_indices);
        let parameter_slots = edge.param_slots.slice(&pools.param_slots);
        if !self.linear_homes.is_empty() {
            return Ok(None);
        }
        if !self.preflight_fast_cleanups(cleanup_actions, edge.records_retired_homes) {
            return Ok(None);
        }
        // Check that neither `retire_places` nor `rebind_places` conflicts with
        // live affine discards or live claims (unrelated affine locals in the
        // frame stay untouched on the fast edge!).
        if !self.live_affine_frontier.is_empty() {
            if !retire_places.is_empty()
                && self.live_affine_frontier.iter().any(|entry| {
                    Self::sorted_places_contains(retire_places, entry.place)
                        && !cleanup_actions.iter().any(|action| {
                            matches!(action, FastCleanupAction::DiscardRoot(p) if *p == entry.place)
                        })
                        && !rebind_places.iter().any(|rebind| {
                            rebind.kind.is_affine_owned() && rebind.arg_place == entry.place
                        })
                })
            {
                return Ok(None);
            }
            for rebind in rebind_places.iter() {
                let param_is_retired_by_move =
                    rebind.kind.is_affine_owned() && rebind.arg_place == rebind.param_place;
                let parameter_is_cleaned = cleanup_actions.iter().any(|action| {
                    matches!(action, FastCleanupAction::DiscardRoot(p) if *p == rebind.param_place)
                });
                if !param_is_retired_by_move
                    && !parameter_is_cleaned
                    && !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        rebind.param_place,
                    )
                    .is_empty()
                {
                    return Ok(None);
                }
                match rebind.kind {
                    BorrowedParamKind::Plain
                    | BorrowedParamKind::MutablePlain
                    | BorrowedParamKind::PrimitiveLoan { .. }
                    | BorrowedParamKind::OwnedPlain { .. }
                    | BorrowedParamKind::OwnedByteSequence { .. }
                    | BorrowedParamKind::OwnedElementView { .. } => {}
                    BorrowedParamKind::SharedByteSequence => {
                        if !crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            rebind.arg_place,
                        )
                        .is_empty()
                        {
                            return Ok(None);
                        }
                    }
                    BorrowedParamKind::SharedElementView => {
                        let range = crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            rebind.arg_place,
                        );
                        if self.live_affine_frontier.as_slice()[range]
                            .last()
                            .is_some_and(|entry| !entry.path.is_empty())
                        {
                            return Ok(None);
                        }
                    }
                }
            }
        }
        if !self.live_claims.is_empty() {
            if !retire_places.is_empty()
                && self.live_claims.values().any(|claim| {
                    claim
                        .place
                        .is_some_and(|p| Self::sorted_places_contains(retire_places, p))
                })
            {
                return Ok(None);
            }
            if rebind_places.iter().any(|rebind| {
                crate::engine::custody::place_is_claimed(&self.live_claims, rebind.param_place)
            }) {
                return Ok(None);
            }
        }
        let needs_retire = self.has_live_retire_place_fast(edge, retire_places, false);
        if needs_retire
            && (edge.retire_has_primitive_locals
                || !self.access_view_occurrences.is_empty()
                || self.scalar_array_values.has_live()
                || !self.aggregate_argument_backings.is_empty()
                || !self.primitive_loan_values.is_empty()
                || (self.may_have_descriptor_cells()
                    && retire_places.iter().any(|place| {
                        self.structural_values
                            .get(place)
                            .is_some_and(|val| self.needs_descriptor_retirement(val))
                    })))
        {
            return Ok(None);
        }
        if !rebind_places.is_empty()
            && ((self.may_have_descriptor_cells()
                && rebind_places.iter().any(|rebind| {
                    rebind.arg_place != rebind.param_place
                        && self
                            .structural_values
                            .get(&rebind.param_place)
                            .is_some_and(|val| self.needs_descriptor_retirement(val))
                }))
                || (self.scalar_array_values.has_live()
                    && rebind_places
                        .iter()
                        .any(|rebind| self.scalar_array_values.contains_key(&rebind.param_place))))
        {
            return Ok(None);
        }
        let has_cleanups = !cleanup_actions.is_empty();
        let has_affine_owned_move = rebind_places
            .iter()
            .any(|rebind| rebind.kind.is_affine_owned());
        let mut rebind_cells = 0usize;
        for rebind in rebind_places.iter().rev() {
            let Some(binding) = self.fast_borrowed_binding(
                rebind.arg_place,
                rebind.expected_type,
                rebind.required_qualifications.slice(&pools.domains),
                rebind.kind,
            ) else {
                return Ok(None);
            };
            if rebind_places.len() > 1
                || rebind.arg_place != rebind.param_place
                || needs_retire
                || has_cleanups
                || (matches!(rebind.kind, BorrowedParamKind::PrimitiveLoan { .. })
                    && !self.primitive_loan_values.contains_key(&rebind.param_place))
            {
                rebind_cells += binding.cell_count();
                self.scratch.borrowed.push(binding);
            }
        }
        if !self.valid_scalar_sources(argument_slots, parameter_slots) {
            return Ok(None);
        }
        let scalar_cells = if self.account.is_some() {
            argument_slots
                .iter()
                .zip(parameter_slots.iter())
                .filter(|&(&arg_slot, &(param_slot, _))| {
                    (edge.has_self_rebind || arg_slot != param_slot)
                        && !self.values.is_dense_occupied(param_slot)
                })
                .count()
        } else {
            0
        };
        if let Err(error) = self.charge_verified_fast_successor(edge, meter) {
            return crate::boundary::results::meter_status(error)
                .map(crate::engine::execution::TerminatorFlow::Yield)
                .map(Some);
        }
        let mut budget = self.reserve_cell_budget(scalar_cells + rebind_cells)?;
        // Overlapping moves read the original register file simultaneously.
        if edge.has_self_rebind {
            for &source in argument_slots.iter().rev() {
                let value = self.values.get_dense(source).ok_or_else(malformed)?;
                self.scratch.scalars.push(value.clone());
            }
            for &(destination, _) in parameter_slots {
                let value = self.scratch.scalars.pop().ok_or_else(malformed)?;
                self.values
                    .set_dense_funded(destination, value, &mut budget)?;
            }
        } else {
            for (&source, &(destination, _)) in argument_slots.iter().zip(parameter_slots) {
                if source != destination {
                    let value = self.values.get_dense(source).ok_or_else(malformed)?.clone();
                    self.values
                        .set_dense_funded(destination, value, &mut budget)?;
                }
            }
        }
        self.commit_fast_cleanups(cleanup_actions);
        if has_affine_owned_move {
            for rebind in rebind_places.iter() {
                if rebind.kind.is_affine_owned()
                    && (rebind_places.len() > 1
                        || rebind.arg_place != rebind.param_place
                        || needs_retire
                        || has_cleanups)
                {
                    self.structural_values.remove(&rebind.arg_place);
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        rebind.arg_place,
                    );
                    if range.len() == 1 {
                        self.live_affine_frontier.remove_range(range);
                    }
                    match rebind.kind {
                        BorrowedParamKind::OwnedByteSequence { .. } => {
                            self.byte_sequence_values.remove(&rebind.arg_place);
                        }
                        BorrowedParamKind::OwnedElementView { .. } => {
                            self.element_view_values.remove(&rebind.arg_place);
                        }
                        BorrowedParamKind::Plain
                        | BorrowedParamKind::MutablePlain
                        | BorrowedParamKind::PrimitiveLoan { .. }
                        | BorrowedParamKind::SharedByteSequence
                        | BorrowedParamKind::SharedElementView
                        | BorrowedParamKind::OwnedPlain { .. } => {}
                    }
                }
            }
        }
        if needs_retire {
            let has_bytes = !self.byte_sequence_values.is_empty();
            let has_views = !self.element_view_values.is_empty();
            if self.structural_values.len() < retire_places.len() {
                let last_index = retire_places.len() - 1;
                let first_retire = retire_places[0];
                let last_retire = retire_places[last_index];
                let first_raw = first_retire.get();
                let is_contiguous = last_retire.get() - first_raw == last_index as u64;
                let in_retire_set = |place: PlaceId| -> bool {
                    if place < first_retire || place > last_retire {
                        return false;
                    }
                    if is_contiguous || place == first_retire || place == last_retire {
                        return true;
                    }
                    if last_index <= 1 {
                        return false;
                    }
                    let offset = (place.get() - first_raw) as usize;
                    (offset < last_index && retire_places[offset] == place)
                        || retire_places[1..last_index].binary_search(&place).is_ok()
                };
                self.structural_values
                    .retain(|&place, _| !in_retire_set(place));
                if has_bytes {
                    self.byte_sequence_values
                        .retain(|&place, _| !in_retire_set(place));
                }
                if has_views {
                    self.element_view_values
                        .retain(|&place, _| !in_retire_set(place));
                }
            } else {
                for &place in retire_places.iter() {
                    if self.structural_values.remove(&place).is_some() {
                        if has_bytes {
                            self.byte_sequence_values.remove(&place);
                        }
                        if has_views {
                            self.element_view_values.remove(&place);
                        }
                    }
                }
            }
        }
        let did_rebind = !self.scratch.borrowed.is_empty();
        if did_rebind {
            for rebind in rebind_places {
                self.install_staged_binding(
                    rebind.param_place,
                    rebind.expected_type,
                    rebind.kind,
                    &mut budget,
                )?;
            }
        }
        // A compiled edge can jump directly to its successor without resolving
        // the block again. Finish transfers only when bindings or owners changed.
        if needs_retire
            || has_cleanups
            || did_rebind
            || self.retired_storage_dirty
            || self.call_stack.has_changed_slots()
            || self.core_residents.has_ownership_transfers()
            || self.reference_referents.has_changed_owners()
            || self.structural_element_view_fields.has_changed_owners()
            || self.structural_byte_sequence_fields.has_changed_owners()
            || self.structural_byte_descriptors.has_changed_owners()
        {
            self.settle_storage_transfers();
        }
        self.current = edge.target_id;
        self.next_operation = 0;
        Ok(Some(crate::engine::execution::TerminatorFlow::Continue))
    }

    /// Execute a fast-path scalar/unit return back to an ordinary caller frame.
    #[inline]
    pub(crate) fn try_execute_fast_return(
        &mut self,
        return_edge: EdgeId,
        return_units: u64,
        returned: Option<(usize, ScalarType)>,
        has_primitive_locals: bool,
        primitive_local_places: &[PlaceId],
        cleanup_actions: &[FastCleanupAction],
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if self.entry_results.is_some()
            || self.scalar_entry_checks.is_some()
            || !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.call_stack.is_empty()
            || self.returning_owned_activation()
            || self.activation_storage.has_ledgers()
            || (has_primitive_locals && !self.primitive_loan_values.is_empty())
            || !self.access_view_occurrences.is_empty()
            || self.scalar_array_values.has_retired()
        {
            return Ok(None);
        }
        if self.may_have_descriptor_cells()
            && self
                .structural_values
                .values()
                .any(|val| self.needs_descriptor_retirement(val))
        {
            return Ok(None);
        }
        if !self.preflight_fast_cleanups(cleanup_actions, false) {
            return Ok(None);
        }
        // Every live affine discard in the callee must be settled by `cleanup_actions`.
        let discard_root_count = cleanup_actions
            .iter()
            .filter(|action| matches!(action, FastCleanupAction::DiscardRoot(_)))
            .count();
        if self.live_affine_frontier.len() != discard_root_count {
            return Ok(None);
        }
        let Some(caller_ref) = self.call_stack.last() else {
            return Ok(None);
        };
        if !caller_ref.loan_completions.is_empty() {
            return Ok(None);
        }
        let caller_dst =
            if let (SuspendedCallResult::Scalar(id), Some(_)) = (&caller_ref.result, returned) {
                Some(*id)
            } else if let (SuspendedCallResult::Unit, None) = (&caller_ref.result, returned) {
                None
            } else {
                return Ok(None);
            };
        if let Some((slot, expected_type)) = returned {
            let Some(value) = self.values.get_dense(slot) else {
                return Ok(None);
            };
            if value.scalar_type() != expected_type || !terminal_scalar_belongs_to_type(value) {
                return Ok(None);
            }
        }
        if let Err(error) = meter.charge_verified_edge(return_edge, return_units) {
            return crate::boundary::results::meter_status(error)
                .map(crate::engine::execution::TerminatorFlow::Yield)
                .map(Some);
        }
        let returned_val = match returned {
            Some((slot, _)) => Some(self.values.take_return(slot).ok_or_else(malformed)?),
            None => None,
        };
        if has_primitive_locals && !self.structural_values.is_empty() {
            for &place in primitive_local_places {
                if let Some(view) = self.structural_values.remove(&place) {
                    self.structural_primitive_storage
                        .remove(&StructuralRuntimePlace::from(&view));
                }
            }
        }
        let finished_slot = u32::try_from(self.call_stack.current()).map_err(|_| malformed())?;
        let can_skip_settle = !has_primitive_locals
            && cleanup_actions.is_empty()
            && !self.storage_lifetimes.has_frame(self.call_stack.current())
            && !self.retired_storage_dirty
            && !self.has_pending_storage_transfers();
        if can_skip_settle {
            let caller = self.call_stack.pop_unchanged().expect("checked non-empty");
            let _expected = self.restore_return_caller(caller);
            if let (Some(dst_id), Some(val)) = (caller_dst, returned_val) {
                self.values.insert(dst_id, val)?;
            }
            if let Some(status) = self.drain_tail_return_edges(finished_slot, meter)? {
                return Ok(Some(crate::engine::execution::TerminatorFlow::Yield(
                    status,
                )));
            }
            return Ok(Some(
                crate::engine::execution::TerminatorFlow::ContinueNoSettle,
            ));
        }
        let caller = self.call_stack.pop().expect("checked non-empty");
        let _expected = self.restore_return_caller(caller);
        self.mark_retired_storage_dirty_if_needed();
        if let (Some(dst_id), Some(val)) = (caller_dst, returned_val) {
            self.values.insert(dst_id, val)?;
        }
        if let Some(status) = self.drain_tail_return_edges(finished_slot, meter)? {
            return Ok(Some(crate::engine::execution::TerminatorFlow::Yield(
                status,
            )));
        }
        Ok(Some(crate::engine::execution::TerminatorFlow::Continue))
    }

    /// Execute a fast-path plain structural return back to an ordinary caller frame.
    #[inline]
    pub(crate) fn try_execute_fast_return_structural(
        &mut self,
        return_edge: EdgeId,
        return_units: u64,
        source: PlaceId,
        expected_type: StructuralTypeId,
        expected_qualifications: &[semantic_vocabulary::StructuralDomainId],
        multiplicity: StructuralMultiplicity,
        has_primitive_locals: bool,
        cleanup_actions: &[FastCleanupAction],
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if self.entry_results.is_some()
            || self.scalar_entry_checks.is_some()
            || !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.call_stack.is_empty()
            || self.returning_owned_activation()
            || self.activation_storage.has_ledgers()
            || has_primitive_locals
            || !self.access_view_occurrences.is_empty()
            || self.scalar_array_values.has_retired()
            || self.scalar_array_values.contains_key(&source)
            || (self.may_have_descriptor_cells()
                && self
                    .structural_values
                    .iter()
                    .any(|(&place, val)| place != source && self.needs_descriptor_retirement(val)))
        {
            return Ok(None);
        }
        if !self.preflight_fast_cleanups(cleanup_actions, false) {
            return Ok(None);
        }
        let Some(value) = self.structural_values.get(&source) else {
            return Ok(None);
        };
        if value.structural_type != expected_type
            || !value.projected_qualifications.is_empty()
            || !value.path.is_empty()
            || expected_qualifications
                .iter()
                .any(|domain| !value.qualifications.contains(domain))
        {
            return Ok(None);
        }
        let discard_root_count = cleanup_actions
            .iter()
            .filter(|action| matches!(action, FastCleanupAction::DiscardRoot(_)))
            .count();
        let source_range =
            crate::engine::custody::frontier_place_range(&self.live_affine_frontier, source);
        let expected_source_frontier = usize::from(multiplicity == StructuralMultiplicity::Affine);
        if source_range.len() != expected_source_frontier
            || self.live_affine_frontier.len() != discard_root_count + expected_source_frontier
        {
            return Ok(None);
        }
        if expected_source_frontier == 1 {
            let entry = &self.live_affine_frontier.as_slice()[source_range.start];
            if !entry.path.is_empty() || entry.structural_type != expected_type {
                return Ok(None);
            }
        }
        let byte_sequence = match self.byte_sequence_values.get(&source) {
            None => None,
            Some(
                binding @ crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                    bytes,
                ),
            ) if bytes.matches_descriptor_home(value) => Some(binding.clone()),
            Some(
                crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(_)
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(_)
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableArray {
                    ..
                }
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableField {
                    ..
                }
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableOwner {
                    ..
                },
            ) => return Ok(None),
        };
        let element_view = match self.element_view_values.get(&source) {
            None => None,
            Some(view) if view.matches_descriptor_home(value) => Some(view.clone()),
            Some(_) => return Ok(None),
        };
        let Some(caller_ref) = self.call_stack.last() else {
            return Ok(None);
        };
        if !caller_ref.loan_completions.is_empty() {
            return Ok(None);
        }
        let dest_place = match &caller_ref.result {
            SuspendedCallResult::Structural {
                result,
                opened_owner: None,
                claim_origin: crate::engine::execution::ResultClaimOrigin::CalleeReturn,
                expected_reference_backings,
                preserved_projected_qualifications,
                profile_completion: None,
            } if expected_reference_backings.all_items().is_empty()
                && result.structural_type == expected_type
                && result.multiplicity == multiplicity
                && result.qualifications.as_slice() == expected_qualifications
                && result.projected_qualifications.is_empty()
                && result.claims.is_empty()
                && preserved_projected_qualifications.is_empty()
                && !caller_ref.structural_values.contains_key(&result.place)
                && !caller_ref.scalar_array_values.contains_key(&result.place)
                && !caller_ref.element_view_values.contains_key(&result.place)
                && !caller_ref.byte_sequence_values.contains_key(&result.place)
                && crate::engine::custody::frontier_place_range(
                    &caller_ref.live_affine_frontier,
                    result.place,
                )
                .is_empty() =>
            {
                result.place
            }
            SuspendedCallResult::Unit
            | SuspendedCallResult::Scalar(_)
            | SuspendedCallResult::Structural { .. }
            | SuspendedCallResult::NoNormal { .. }
            | SuspendedCallResult::ExternalCompletion { .. }
            | SuspendedCallResult::OwnedCleanups { .. } => return Ok(None),
        };
        let returned_value = value.clone();
        if let Err(error) = meter.charge_verified_edge(return_edge, return_units) {
            return crate::boundary::results::meter_status(error)
                .map(crate::engine::execution::TerminatorFlow::Yield)
                .map(Some);
        }
        let finished_slot = u32::try_from(self.call_stack.current()).map_err(|_| malformed())?;
        let caller = self.call_stack.pop().expect("checked non-empty");
        let _expected = self.restore_return_caller(caller);
        if self
            .tail_return_edges
            .as_slice()
            .last()
            .is_some_and(|&(slot, _, _)| slot == finished_slot)
        {
            self.draining_tail_returns = Some(finished_slot);
        }
        self.mark_retired_storage_dirty_if_needed();
        let needed_cells =
            1 + usize::from(byte_sequence.is_some()) + usize::from(element_view.is_some());
        let mut budget = self.reserve_cell_budget(needed_cells)?;
        self.structural_values
            .insert_funded(dest_place, returned_value, &mut budget)?;
        if let Some(binding) = byte_sequence {
            self.byte_sequence_values
                .insert_funded(dest_place, binding, &mut budget)?;
        }
        if let Some(view) = element_view {
            self.element_view_values
                .insert_funded(dest_place, view, &mut budget)?;
        }
        if multiplicity == StructuralMultiplicity::Affine {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place: dest_place,
                    path: Vec::new(),
                    structural_type: expected_type,
                });
        }
        Ok(Some(crate::engine::execution::TerminatorFlow::Continue))
    }
}
