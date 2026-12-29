// Fast-VM pure-scalar and borrowed-structural call dispatch.

use super::super::*;

pub(crate) enum FastBorrowedValue {
    Plain(TerminalStructuralValue),
    SharedByteSequence(
        TerminalStructuralValue,
        crate::storage::byte_sequences::binding::ByteSequenceBinding,
    ),
    SharedElementView(
        TerminalStructuralValue,
        crate::storage::element_views::ElementView,
    ),
    PrimitiveLoan(
        TerminalStructuralValue,
        crate::storage::primitive_storage::PrimitiveLoan,
    ),
}

impl FastBorrowedValue {
    #[inline]
    pub(super) fn cell_count(&self) -> usize {
        match self {
            Self::Plain(_) => 1,
            Self::SharedByteSequence(_, _)
            | Self::SharedElementView(_, _)
            | Self::PrimitiveLoan(_, _) => 2,
        }
    }
}

impl TerminalExecution<'_> {
    pub(super) fn is_borrowed_entry_identity(&self, identity: u64) -> bool {
        self.borrowed_entry_storage
            .iter()
            .any(|(_, _, value)| value.opaque_identity == identity)
    }
    /// Fast calls and edges copy only a structural value. A fixed array may
    /// have packed backing or carry an element view from an earlier borrow.
    /// Let ordinary binding capture that storage and its loan coordinates.
    #[inline]
    pub(super) fn fast_borrowed_binding(
        &self,
        place: PlaceId,
        expected_type: StructuralTypeId,
        required_qualifications: &[semantic_vocabulary::StructuralDomainId],
        kind: BorrowedParamKind,
    ) -> Option<FastBorrowedValue> {
        let value = self.structural_values.get(&place)?;
        if value.structural_type != expected_type
            || !value.projected_qualifications.is_empty()
            || self.aggregate_argument_backings.contains_key(&place)
            || self.scalar_array_values.backing(&place).is_some()
        {
            return None;
        }
        if kind == BorrowedParamKind::MutablePlain {
            if !value.qualifications.is_empty() {
                return None;
            }
        } else if value
            .qualifications
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
            || required_qualifications
                .iter()
                .any(|domain| !value.qualifications.contains(domain))
        {
            return None;
        }
        if kind.is_owned() {
            if !value.path.is_empty()
                || crate::engine::custody::place_is_claimed(&self.live_claims, place)
            {
                return None;
            }
            let range =
                crate::engine::custody::frontier_place_range(&self.live_affine_frontier, place);
            if kind.is_affine_owned() {
                if range.len() != 1 {
                    return None;
                }
                let entry = &self.live_affine_frontier.as_slice()[range.start];
                if !entry.path.is_empty() || entry.structural_type != expected_type {
                    return None;
                }
            } else if !range.is_empty() {
                return None;
            }
        }
        match kind {
            BorrowedParamKind::Plain
            | BorrowedParamKind::MutablePlain
            | BorrowedParamKind::OwnedPlain { .. } => {
                if self.element_view_values.contains_key(&place)
                    || self.byte_sequence_values.contains_key(&place)
                {
                    return None;
                }
                Some(FastBorrowedValue::Plain(value.clone()))
            }
            BorrowedParamKind::PrimitiveLoan { access } => {
                if !value.qualifications.is_empty()
                    || self.element_view_values.contains_key(&place)
                    || self.byte_sequence_values.contains_key(&place)
                {
                    return None;
                }
                if let Some(loan) = self.primitive_loan_values.get(&place) {
                    if *value != loan.referent
                        || (access != StructuralAccess::SharedBorrow
                            && loan.access == StructuralAccess::SharedBorrow)
                        || (access == StructuralAccess::SharedBorrow
                            && loan.access == StructuralAccess::WriteOnlyBorrow)
                        || (access == StructuralAccess::MutableBorrow
                            && loan.access == StructuralAccess::WriteOnlyBorrow)
                    {
                        return None;
                    }
                    let mut rebound = loan.clone();
                    rebound.access = access;
                    return Some(FastBorrowedValue::PrimitiveLoan(value.clone(), rebound));
                }
                if !value.path.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.original_storage_roots.is_empty()
                {
                    return None;
                }
                let root = StructuralRuntimePlace::from(value);
                if !matches!(
                    self.structural_primitive_storage.get(&root),
                    Some(crate::storage::scalar_storage::ScalarCell::Local(_))
                ) {
                    return None;
                }
                let StructuralTypeShape::PrimitiveScalar(scalar_type) =
                    self.structural_types().get(&expected_type)?.shape
                else {
                    return None;
                };
                let loan = crate::storage::primitive_storage::PrimitiveLoan {
                    storage: crate::storage::primitive_storage::PrimitiveStorage::canonical(
                        crate::storage::primitive_storage::PrimitiveStorageEndpoint::Scalar(root),
                    ),
                    scalar_type,
                    shared_view: access == StructuralAccess::SharedBorrow,
                    access,
                    referent: value.clone(),
                };
                Some(FastBorrowedValue::PrimitiveLoan(value.clone(), loan))
            }
            BorrowedParamKind::SharedByteSequence | BorrowedParamKind::OwnedByteSequence { .. } => {
                if self.element_view_values.contains_key(&place) {
                    return None;
                }
                let crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(bytes) =
                    self.byte_sequence_values.get(&place)?
                else {
                    return None;
                };
                if !bytes.matches_descriptor_home(value) {
                    return None;
                }
                Some(FastBorrowedValue::SharedByteSequence(
                    value.clone(),
                    crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                        bytes.clone(),
                    ),
                ))
            }
            BorrowedParamKind::SharedElementView | BorrowedParamKind::OwnedElementView { .. } => {
                if self.byte_sequence_values.contains_key(&place) {
                    return None;
                }
                let view = self.element_view_values.get(&place)?;
                if view.access() != StructuralAccess::SharedBorrow
                    || !view.matches_descriptor_home(value)
                {
                    return None;
                }
                if let BorrowedParamKind::OwnedElementView { is_affine } = kind {
                    let expected_mult = if is_affine {
                        StructuralMultiplicity::Affine
                    } else {
                        StructuralMultiplicity::Unrestricted
                    };
                    let declaration = self.structural_types().get(&expected_type)?;
                    if view.owned_multiplicity(declaration) != Some(expected_mult) {
                        return None;
                    }
                }
                Some(FastBorrowedValue::SharedElementView(
                    value.clone(),
                    view.clone(),
                ))
            }
        }
    }

    #[inline]
    pub(super) fn install_fast_borrowed_funded(
        &mut self,
        parameter_place: PlaceId,
        binding: FastBorrowedValue,
        budget: &mut Option<build_model::accounting::EvaluationStorageLease>,
    ) -> Result<(), TerminalInterpretError> {
        match binding {
            FastBorrowedValue::Plain(value) => {
                self.structural_values
                    .insert_funded(parameter_place, value, budget)?;
            }
            FastBorrowedValue::SharedByteSequence(value, bytes) => {
                self.structural_values
                    .insert_funded(parameter_place, value, budget)?;
                self.byte_sequence_values
                    .insert_funded(parameter_place, bytes, budget)?;
            }
            FastBorrowedValue::SharedElementView(value, view) => {
                self.structural_values
                    .insert_funded(parameter_place, value, budget)?;
                self.element_view_values
                    .insert_funded(parameter_place, view, budget)?;
            }
            FastBorrowedValue::PrimitiveLoan(value, loan) => {
                self.structural_values
                    .insert_funded(parameter_place, value, budget)?;
                self.primitive_loan_values
                    .insert_funded(parameter_place, loan, budget)?;
            }
        }
        Ok(())
    }

    #[inline(always)]
    pub(super) fn valid_scalar_sources(
        &self,
        arguments: &[usize],
        parameters: &[(usize, ScalarType)],
    ) -> bool {
        arguments.len() == parameters.len()
            && arguments
                .iter()
                .zip(parameters)
                .all(|(&source, &(_, expected))| {
                    self.values
                        .get_dense(source)
                        .is_some_and(|value| value.scalar_type() == expected)
                })
    }

    // Suspension keeps the caller's registers alive and disjoint from the
    // callee. Copy directly from that snapshot after validation and funding.
    #[inline]
    fn bind_suspended_scalars(
        &mut self,
        arguments: &[usize],
        parameters: &[(usize, ScalarType)],
        budget: &mut Option<build_model::accounting::EvaluationStorageLease>,
    ) -> Result<(), TerminalInterpretError> {
        let caller = self.call_stack.last().ok_or_else(malformed)?;
        for (&source, &(destination, _)) in arguments.iter().zip(parameters) {
            let value = caller.values.get_dense(source).ok_or_else(malformed)?;
            self.values
                .set_dense_funded(destination, value.clone(), budget)?;
        }
        Ok(())
    }

    #[inline]
    pub(super) fn exec_pure_scalar_call(
        &mut self,
        callee_index: usize,
        arguments: &[usize],
        destination: Option<(usize, ValueId)>,
        program: &AdmittedTerminalProgram<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.call_observations.is_some()
            || self.entry_results.is_some()
            || self.scalar_entry_checks.is_some()
        {
            return Ok(None);
        }
        if !std::ptr::eq(program, self.program.as_ref()) {
            return Err(malformed());
        }
        let callee = program.compiled_machine(callee_index)?;
        self.enter_scalar_frame(callee, arguments, destination)
    }

    #[inline]
    pub(in crate::instructions::vm) fn enter_scalar_frame(
        &mut self,
        callee: &CompiledMachine,
        arguments: &[usize],
        destination: Option<(usize, ValueId)>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if arguments.len() != callee.scalar_params.len as usize {
            return Ok(None);
        }
        let callee_scalar_parameters = callee.scalar_params.slice(&callee.pools.param_slots);
        if self.next_operation.checked_add(1).is_none() {
            return Err(malformed());
        }
        let result = match destination {
            Some((_, id)) => SuspendedCallResult::Scalar(id),
            None => SuspendedCallResult::Unit,
        };
        let caller_loans_unchanged = !self.retired_storage_dirty
            && !self.has_pending_storage_transfers()
            && (self.storage_lifetimes.has_frame(self.call_stack.current())
                || !self.call_stack.is_empty());
        if arguments.is_empty() {
            let mut budget = None;
            if caller_loans_unchanged {
                self.suspend_with_funded_unchanged(result, Vec::new(), &mut budget)?;
            } else {
                self.suspend_with_funded(result, Vec::new(), &mut budget)?;
            }
        } else {
            if !self.valid_scalar_sources(arguments, callee_scalar_parameters) {
                return Ok(None);
            }
            let mut budget = self.reserve_cell_budget(1 + arguments.len())?;
            if caller_loans_unchanged {
                self.suspend_with_funded_unchanged(result, Vec::new(), &mut budget)?;
            } else {
                self.suspend_with_funded(result, Vec::new(), &mut budget)?;
            }
            self.bind_suspended_scalars(arguments, callee_scalar_parameters, &mut budget)?;
        }
        self.current_machine = callee.id;
        self.current = callee.entry_block_id;
        self.next_operation = 0;
        Ok(Some(OperationFlow::Redispatch))
    }

    #[inline]
    pub(super) fn install_staged_binding(
        &mut self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        kind: BorrowedParamKind,
        budget: &mut Option<build_model::accounting::EvaluationStorageLease>,
    ) -> Result<(), TerminalInterpretError> {
        let binding = self.scratch.borrowed.pop().ok_or_else(malformed)?;
        self.install_fast_borrowed_funded(place, binding, budget)?;
        if kind.is_affine_owned() {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place,
                    path: Vec::new(),
                    structural_type,
                });
        }
        Ok(())
    }

    #[inline]
    pub(super) fn exec_fast_borrowed_call(
        &mut self,
        callee_index: usize,
        scalar_arguments: &[usize],
        structural_arguments: &[FastStructuralArg],
        destination: &FastCallDestination,
        pools: &CompiledMachinePools,
        program: &AdmittedTerminalProgram<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.call_observations.is_some()
            || self.entry_results.is_some()
            || self.scalar_entry_checks.is_some()
            || !self.aggregate_argument_backings.is_empty()
            || !self.opened_call_references.is_empty()
        {
            return Ok(None);
        }
        if !std::ptr::eq(program, self.program.as_ref()) {
            return Err(malformed());
        }
        let callee = program.compiled_machine(callee_index)?;
        let callee_scalar_parameters = callee.scalar_params.slice(&callee.pools.param_slots);
        if scalar_arguments.len() != callee_scalar_parameters.len()
            || structural_arguments.len() != callee.structural_params.len()
        {
            return Ok(None);
        }
        if self.next_operation.checked_add(1).is_none() {
            return Err(malformed());
        }
        let mut structural_cells = 0usize;
        for argument in structural_arguments.iter().rev() {
            let Some(binding) = self.fast_borrowed_binding(
                argument.place,
                argument.expected_type,
                argument.required_qualifications.slice(&pools.domains),
                argument.kind,
            ) else {
                return Ok(None);
            };
            structural_cells += binding.cell_count();
            self.scratch.borrowed.push(binding);
        }
        if !self.valid_scalar_sources(scalar_arguments, callee_scalar_parameters) {
            return Ok(None);
        }
        let call_result = match destination {
            FastCallDestination::Unit => SuspendedCallResult::Unit,
            FastCallDestination::Scalar { id, .. } => SuspendedCallResult::Scalar(*id),
            FastCallDestination::Structural(result_index) => {
                let result = &pools.structural_results[*result_index as usize];
                if self.structural_values.contains_key(&result.place)
                    || self.scalar_array_values.contains_key(&result.place)
                    || self.byte_sequence_values.contains_key(&result.place)
                    || self.element_view_values.contains_key(&result.place)
                    || !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        result.place,
                    )
                    .is_empty()
                {
                    return Ok(None);
                }
                SuspendedCallResult::Structural {
                    result: result.clone(),
                    opened_owner: None,
                    claim_origin: crate::engine::execution::ResultClaimOrigin::CalleeReturn,
                    expected_reference_backings: Default::default(),
                    preserved_projected_qualifications: Vec::new(),
                    profile_completion: None,
                }
            }
        };
        if self.may_have_descriptor_cells()
            && structural_arguments.iter().any(|arg| {
                arg.kind.is_affine_owned()
                    && self
                        .structural_values
                        .get(&arg.place)
                        .is_some_and(|val| self.needs_descriptor_retirement(val))
            })
        {
            return Ok(None);
        }
        // Reserve every callee frame, scalar, and structural cell upfront so
        // budget exhaustion fails before retiring caller affine sources.
        let mut budget = self.reserve_cell_budget(1 + scalar_arguments.len() + structural_cells)?;
        // Retire affine owned sources from the caller before suspending.
        let mut has_affine_owned = false;
        let mut all_plain_borrows = true;
        for arg in structural_arguments.iter() {
            if !matches!(
                arg.kind,
                BorrowedParamKind::Plain | BorrowedParamKind::MutablePlain
            ) {
                all_plain_borrows = false;
            }
            if arg.kind.is_affine_owned() {
                has_affine_owned = true;
                self.structural_values.remove(&arg.place);
                let range = crate::engine::custody::frontier_place_range(
                    &self.live_affine_frontier,
                    arg.place,
                );
                if range.len() == 1 {
                    self.live_affine_frontier.remove_range(range);
                }
                match arg.kind {
                    BorrowedParamKind::OwnedByteSequence { .. } => {
                        self.byte_sequence_values.remove(&arg.place);
                    }
                    BorrowedParamKind::OwnedElementView { .. } => {
                        self.element_view_values.remove(&arg.place);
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
        let caller_loans_unchanged = !has_affine_owned
            && all_plain_borrows
            && !self.retired_storage_dirty
            && !self.has_pending_storage_transfers()
            && (self.storage_lifetimes.has_frame(self.call_stack.current())
                || !self.call_stack.is_empty());
        let caller = if caller_loans_unchanged {
            self.suspend_with_funded_unchanged(call_result, Vec::new(), &mut budget)?
        } else {
            self.suspend_with_funded(call_result, Vec::new(), &mut budget)?
        };
        if !structural_arguments.is_empty() {
            caller.recycle_bindings = true;
            self.acquire_borrowed_bindings();
        }
        for &(place, structural_type, kind) in callee.structural_params.iter() {
            self.install_staged_binding(place, structural_type, kind, &mut budget)?;
        }
        self.bind_suspended_scalars(scalar_arguments, callee_scalar_parameters, &mut budget)?;
        self.current_machine = callee.id;
        self.current = callee.entry_block_id;
        self.next_operation = 0;
        Ok(Some(OperationFlow::Redispatch))
    }

    /// Reuses the current frame in place for a unit-returning plain-borrow tail
    /// call (`FastBorrowedCall { dst: Unit }` immediately followed by
    /// `FastReturnUnit` with no cleanups or primitive locals). Preserves exact
    /// work metering by deferring `(current_slot, return_edge, return_units)` to
    /// `tail_return_edges`, drained in LIFO order when the reused frame returns.
    #[inline]
    pub(crate) fn try_execute_tail_borrowed_call(
        &mut self,
        callee_index: usize,
        scalar_arguments: &[usize],
        structural_arguments: &[FastStructuralArg],
        return_edge: EdgeId,
        return_units: u64,
        program: &AdmittedTerminalProgram<'_>,
    ) -> Result<bool, TerminalInterpretError> {
        if self.account.is_some()
            || self.call_stack.is_empty()
            || structural_arguments.len() != 1
            || self.structural_values.is_empty()
            || self.retired_storage_dirty
            || self.call_observations.is_some()
            || self.entry_results.is_some()
            || self.scalar_entry_checks.is_some()
            || !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || !self.live_affine_frontier.is_empty()
            || !self.access_view_occurrences.is_empty()
            || !self.retired_structural_homes.is_empty()
            || self.returning_owned_activation()
            || self.activation_storage.has_ledgers()
            || !self.aggregate_argument_backings.is_empty()
            || !self.opened_call_references.is_empty()
            || !self.byte_sequence_values.is_empty()
            || !self.element_view_values.is_empty()
            || !self.primitive_loan_values.is_empty()
            || self.scalar_array_values.has_live()
        {
            return Ok(false);
        }
        if !std::ptr::eq(program, self.program.as_ref()) {
            return Err(malformed());
        }
        let arg = &structural_arguments[0];
        if !matches!(
            arg.kind,
            BorrowedParamKind::Plain | BorrowedParamKind::MutablePlain
        ) || arg.required_qualifications.len != 0
        {
            return Ok(false);
        }
        let callee = program.compiled_machine(callee_index)?;
        let callee_scalar_parameters = callee.scalar_params.slice(&callee.pools.param_slots);
        if scalar_arguments.len() != callee_scalar_parameters.len()
            || callee.structural_params.len() != 1
        {
            return Ok(false);
        }
        let (callee_param_place, callee_param_type, callee_param_kind) =
            callee.structural_params[0];
        if callee_param_type != arg.expected_type || callee_param_kind != arg.kind {
            return Ok(false);
        }
        let Some(value) = self.structural_values.get(&arg.place) else {
            return Ok(false);
        };
        if value.structural_type != arg.expected_type
            || !value.path.is_empty()
            || !value.projected_qualifications.is_empty()
        {
            return Ok(false);
        }
        if matches!(arg.kind, BorrowedParamKind::MutablePlain) {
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
        let may_have_desc = self.may_have_descriptor_cells();
        if may_have_desc && self.needs_descriptor_retirement(value) {
            return Ok(false);
        }
        if self.structural_values.len() > 1
            && !self.structural_values.all_live_values_match(|other| {
                other.opaque_identity == identity
                    && other.path.is_empty()
                    && !(may_have_desc && self.needs_descriptor_retirement(other))
            })
        {
            return Ok(false);
        }
        if !scalar_arguments.is_empty()
            && !self.valid_scalar_sources(scalar_arguments, callee_scalar_parameters)
        {
            return Ok(false);
        }
        // Flush any one-time pending slot transfers before checking frame loans
        // so subsequent tail calls see a clean settled slot.
        if self.has_pending_storage_transfers() {
            self.settle_storage_transfers();
        }
        let current_slot = self.call_stack.current();
        if !self
            .storage_lifetimes
            .frame_holds_only_whole(current_slot, identity)
        {
            return Ok(false);
        }
        // Rebind scalar arguments directly into the cleared active register file.
        if scalar_arguments.is_empty() {
            self.values.clear_in_place();
        } else {
            for &source in scalar_arguments.iter().rev() {
                let value = self.values.get_dense(source).ok_or_else(malformed)?;
                self.scratch.scalars.push(value.clone());
            }
            self.values.clear_in_place();
            for &(destination, _) in callee_scalar_parameters {
                let value = self.scratch.scalars.pop().ok_or_else(malformed)?;
                self.values.set_dense_discard(destination, value)?;
            }
        }
        // Keep or move the sole borrowed structural binding in place without cloning.
        if self.structural_values.len() == 1 {
            if arg.place != callee_param_place
                && !self
                    .structural_values
                    .move_place_unaccounted(arg.place, callee_param_place)
            {
                let moved = self
                    .structural_values
                    .remove(&arg.place)
                    .ok_or_else(malformed)?;
                self.structural_values.insert(callee_param_place, moved)?;
            }
        } else {
            let moved = self
                .structural_values
                .remove(&arg.place)
                .ok_or_else(malformed)?;
            self.structural_values.clear();
            self.structural_values.insert(callee_param_place, moved)?;
        }
        self.storage_lifetimes
            .trim_frame_to_single_whole(current_slot, identity);
        let frame_slot = u32::try_from(current_slot).map_err(|_| malformed())?;
        let _ = self
            .tail_return_edges
            .push((frame_slot, return_edge, return_units));
        self.current_machine = callee.id;
        self.current = callee.entry_block_id;
        self.next_operation = 0;
        Ok(true)
    }
}
