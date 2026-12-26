// Fast-VM successor edge rebinding, fast cleanups, and scalar/structural returns.

use super::super::*;
use super::calls::FastBorrowedValue;

impl TerminalExecution<'_> {
    /// Execute a fast-path successor edge (no structural transfers or cleanups;
    /// supports rebinding unrestricted borrowed structural parameters and
    /// retiring non-local borrowed structural parameters from non-dominating
    /// blocks).
    #[inline]
    fn has_live_retire_place(&self, retire_places: &[PlaceId]) -> bool {
        if retire_places.is_empty() {
            return false;
        }
        if !self.scalar_array_values.is_empty() {
            return true;
        }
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
            retire_places
                .iter()
                .any(|place| self.structural_values.contains_key(place))
        } else {
            retire_places
                .iter()
                .any(|place| self.structural_values.contains_key(place))
        }
    }

    #[inline]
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
        if records_retired_homes
            || !self.linear_homes.is_empty()
            || !self.scalar_array_values.is_empty()
        {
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
        for action in actions {
            match action {
                FastCleanupAction::DiscardRoot(place) => {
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
                    let Some(val) = self.structural_values.get(place) else {
                        return false;
                    };
                    if self.needs_descriptor_retirement(val)
                        || !crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            *place,
                        )
                        .is_empty()
                        || crate::engine::custody::place_is_claimed(&self.live_claims, *place)
                    {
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
                    self.structural_values.remove(place);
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

    #[inline]
    pub(crate) fn try_execute_fast_edge(
        &mut self,
        edge: &FastEdge,
        pools: &CompiledMachinePools,
        terminator: &Terminator,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        let cleanup_actions = edge.cleanup_actions.slice(&pools.cleanups);
        let retire_places = edge.retire_places.slice(&pools.places);
        let rebind_places = edge.rebind_places.slice(&pools.edge_rebinds);
        let arg_slots = edge.arg_slots.slice(&pools.slot_indices);
        let param_slots = edge.param_slots.slice(&pools.param_slots);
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
                let param_is_cleaned = cleanup_actions.iter().any(|action| {
                    matches!(action, FastCleanupAction::DiscardRoot(p) if *p == rebind.param_place)
                });
                if !param_is_retired_by_move
                    && !param_is_cleaned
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
        let needs_retire = self.has_live_retire_place(retire_places);
        if needs_retire
            && (edge.retire_has_primitive_locals
                || !self.access_view_occurrences.is_empty()
                || !self.scalar_array_values.is_empty()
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
                || (!self.scalar_array_values.is_empty()
                    && rebind_places
                        .iter()
                        .any(|rebind| self.scalar_array_values.contains_key(&rebind.param_place))))
        {
            return Ok(None);
        }
        let mut single_rebind: Option<(
            PlaceId,
            StructuralTypeId,
            BorrowedParamKind,
            FastBorrowedValue,
        )> = None;
        let mut inline_rebinds: [Option<(
            PlaceId,
            StructuralTypeId,
            BorrowedParamKind,
            FastBorrowedValue,
        )>; 4] = [const { None }; 4];
        let mut inline_rebind_count = 0usize;
        let mut multi_rebind: Vec<(
            PlaceId,
            StructuralTypeId,
            BorrowedParamKind,
            FastBorrowedValue,
        )> = Vec::new();
        let has_cleanups = !cleanup_actions.is_empty();
        let has_affine_owned_move = rebind_places
            .iter()
            .any(|rebind| rebind.kind.is_affine_owned());
        let mut rebind_cells = 0usize;
        if rebind_places.len() == 1 {
            let rebind = &rebind_places[0];
            let Some(binding) = self.fast_borrowed_binding(
                rebind.arg_place,
                rebind.expected_type,
                rebind.required_qualifications.slice(&pools.domains),
                rebind.kind,
            ) else {
                return Ok(None);
            };
            if rebind.arg_place != rebind.param_place || needs_retire || has_cleanups {
                rebind_cells = binding.cell_count();
                single_rebind = Some((
                    rebind.param_place,
                    rebind.expected_type,
                    rebind.kind,
                    binding,
                ));
            }
        } else if rebind_places.len() <= 4 && !rebind_places.is_empty() {
            for (slot_out, rebind) in inline_rebinds[..rebind_places.len()]
                .iter_mut()
                .zip(rebind_places.iter())
            {
                let Some(binding) = self.fast_borrowed_binding(
                    rebind.arg_place,
                    rebind.expected_type,
                    rebind.required_qualifications.slice(&pools.domains),
                    rebind.kind,
                ) else {
                    return Ok(None);
                };
                rebind_cells += binding.cell_count();
                *slot_out = Some((
                    rebind.param_place,
                    rebind.expected_type,
                    rebind.kind,
                    binding,
                ));
            }
            inline_rebind_count = rebind_places.len();
        } else if !rebind_places.is_empty() {
            multi_rebind.reserve(rebind_places.len());
            for rebind in rebind_places.iter() {
                let Some(binding) = self.fast_borrowed_binding(
                    rebind.arg_place,
                    rebind.expected_type,
                    rebind.required_qualifications.slice(&pools.domains),
                    rebind.kind,
                ) else {
                    return Ok(None);
                };
                rebind_cells += binding.cell_count();
                multi_rebind.push((
                    rebind.param_place,
                    rebind.expected_type,
                    rebind.kind,
                    binding,
                ));
            }
        }
        let scalar_cells = if self.account.is_some() {
            arg_slots
                .iter()
                .zip(param_slots.iter())
                .filter(|&(&arg_slot, &(param_slot, _))| {
                    (edge.has_self_rebind || arg_slot != param_slot)
                        && !self.values.is_dense_occupied(param_slot)
                })
                .count()
        } else {
            0
        };
        let mut budget;
        if arg_slots.is_empty() {
            if let Err(error) = meter.charge_successor(
                self.program.identity.semantic(),
                self.current_machine,
                edge.edge,
                terminator,
            ) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            budget = self.reserve_cell_budget(rebind_cells)?;
        } else if !edge.has_self_rebind {
            for (&arg_slot, &(_, expected_ty)) in arg_slots.iter().zip(param_slots.iter()) {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
            }
            if let Err(error) = meter.charge_successor(
                self.program.identity.semantic(),
                self.current_machine,
                edge.edge,
                terminator,
            ) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            budget = self.reserve_cell_budget(scalar_cells + rebind_cells)?;
            for (&arg_slot, &(param_slot, _)) in arg_slots.iter().zip(param_slots.iter()) {
                if arg_slot != param_slot {
                    let val = self
                        .values
                        .get_dense(arg_slot)
                        .expect("validated dense argument slot before meter charge")
                        .clone();
                    self.values.set_dense_funded(param_slot, val, &mut budget)?;
                }
            }
        } else if arg_slots.len() <= 8 {
            let mut inline: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
            for (slot_out, (&arg_slot, &(_, expected_ty))) in inline[..arg_slots.len()]
                .iter_mut()
                .zip(arg_slots.iter().zip(param_slots.iter()))
            {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
                *slot_out = Some(val.clone());
            }
            if let Err(error) = meter.charge_successor(
                self.program.identity.semantic(),
                self.current_machine,
                edge.edge,
                terminator,
            ) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            budget = self.reserve_cell_budget(scalar_cells + rebind_cells)?;
            for ((param_slot, _), slot_in) in
                param_slots.iter().zip(inline[..arg_slots.len()].iter_mut())
            {
                if let Some(val) = slot_in.take() {
                    self.values
                        .set_dense_funded(*param_slot, val, &mut budget)?;
                }
            }
        } else {
            let mut staged = Vec::with_capacity(arg_slots.len());
            for (&arg_slot, &(_, expected_ty)) in arg_slots.iter().zip(param_slots.iter()) {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
                staged.push(val.clone());
            }
            if let Err(error) = meter.charge_successor(
                self.program.identity.semantic(),
                self.current_machine,
                edge.edge,
                terminator,
            ) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            budget = self.reserve_cell_budget(scalar_cells + rebind_cells)?;
            for ((param_slot, _), val) in param_slots.iter().zip(staged) {
                self.values
                    .set_dense_funded(*param_slot, val, &mut budget)?;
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
        if let Some((param_place, param_ty, kind, binding)) = single_rebind {
            self.install_fast_borrowed_funded(param_place, binding, &mut budget)?;
            if kind.is_affine_owned() {
                self.live_affine_frontier
                    .insert(terminal_psi::StructuralAffineDiscard {
                        place: param_place,
                        path: Vec::new(),
                        structural_type: param_ty,
                    });
            }
        } else if inline_rebind_count > 0 {
            for slot_in in &mut inline_rebinds[..inline_rebind_count] {
                if let Some((param_place, param_ty, kind, binding)) = slot_in.take() {
                    self.install_fast_borrowed_funded(param_place, binding, &mut budget)?;
                    if kind.is_affine_owned() {
                        self.live_affine_frontier
                            .insert(terminal_psi::StructuralAffineDiscard {
                                place: param_place,
                                path: Vec::new(),
                                structural_type: param_ty,
                            });
                    }
                }
            }
        } else {
            for (param_place, param_ty, kind, binding) in multi_rebind {
                self.install_fast_borrowed_funded(param_place, binding, &mut budget)?;
                if kind.is_affine_owned() {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: param_place,
                            path: Vec::new(),
                            structural_type: param_ty,
                        });
                }
            }
        }
        // A compiled edge can jump directly to its successor without resolving
        // the block again. Finish transfers after all parallel moves have landed.
        if needs_retire || has_cleanups || !rebind_places.is_empty() || self.has_new_storage() {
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
        returned: Option<(usize, ScalarType)>,
        has_primitive_locals: bool,
        cleanup_actions: &[FastCleanupAction],
        terminator: &Terminator,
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
        let returned_val = match returned {
            Some((slot, expected_type)) => {
                let Some(val) = self.values.get_dense(slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_type || !terminal_scalar_belongs_to_type(val) {
                    return Ok(None);
                }
                Some(val.clone())
            }
            None => None,
        };
        if let Err(error) = meter.charge_terminator(terminator) {
            return crate::boundary::results::meter_status(error)
                .map(crate::engine::execution::TerminatorFlow::Yield)
                .map(Some);
        }
        let caller = self.call_stack.pop().expect("checked non-empty");
        let _expected = self.restore_return_caller(caller);
        if !self.retired_descriptor_homes.is_empty() || self.scalar_array_values.has_retired() {
            self.retired_storage_dirty = true;
        }
        if let (Some(dst_id), Some(val)) = (caller_dst, returned_val) {
            self.values.insert(dst_id, val)?;
        }
        Ok(Some(crate::engine::execution::TerminatorFlow::Continue))
    }

    /// Execute a fast-path plain structural return back to an ordinary caller frame.
    #[inline]
    pub(crate) fn try_execute_fast_return_structural(
        &mut self,
        source: PlaceId,
        expected_type: StructuralTypeId,
        expected_qualifications: &[semantic_vocabulary::StructuralDomainId],
        multiplicity: StructuralMultiplicity,
        has_primitive_locals: bool,
        cleanup_actions: &[FastCleanupAction],
        terminator: &Terminator,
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
        if let Err(error) = meter.charge_terminator(terminator) {
            return crate::boundary::results::meter_status(error)
                .map(crate::engine::execution::TerminatorFlow::Yield)
                .map(Some);
        }
        let caller = self.call_stack.pop().expect("checked non-empty");
        let _expected = self.restore_return_caller(caller);
        if !self.retired_descriptor_homes.is_empty() || self.scalar_array_values.has_retired() {
            self.retired_storage_dirty = true;
        }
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
