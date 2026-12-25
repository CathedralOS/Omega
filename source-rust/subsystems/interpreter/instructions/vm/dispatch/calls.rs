// Fast-VM pure-scalar and borrowed-structural call dispatch.

use super::super::*;

pub(super) enum FastBorrowedValue {
    Plain(TerminalStructuralValue),
    SharedByteSequence(
        TerminalStructuralValue,
        crate::storage::byte_sequences::binding::ByteSequenceBinding,
    ),
    SharedElementView(
        TerminalStructuralValue,
        crate::storage::element_views::ElementView,
    ),
}

impl FastBorrowedValue {
    #[inline]
    pub(super) fn cell_count(&self) -> usize {
        match self {
            Self::Plain(_) => 1,
            Self::SharedByteSequence(_, _) | Self::SharedElementView(_, _) => 2,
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
                    let decl = self.structural_types().get(&expected_type)?;
                    if view.owned_multiplicity(decl) != Some(expected_mult) {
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
        param_place: PlaceId,
        binding: FastBorrowedValue,
        budget: &mut Option<build_model::accounting::EvaluationStorageLease>,
    ) -> Result<(), TerminalInterpretError> {
        match binding {
            FastBorrowedValue::Plain(value) => {
                self.structural_values
                    .insert_funded(param_place, value, budget)?;
            }
            FastBorrowedValue::SharedByteSequence(value, bytes) => {
                self.structural_values
                    .insert_funded(param_place, value, budget)?;
                self.byte_sequence_values
                    .insert_funded(param_place, bytes, budget)?;
            }
            FastBorrowedValue::SharedElementView(value, view) => {
                self.structural_values
                    .insert_funded(param_place, value, budget)?;
                self.element_view_values
                    .insert_funded(param_place, view, budget)?;
            }
        }
        Ok(())
    }

    #[inline]
    pub(super) fn exec_pure_scalar_call(
        &mut self,
        callee_idx: usize,
        args: &[usize],
        dst: Option<(usize, ValueId)>,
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
        let callee = program.compiled_machine(callee_idx)?;
        if args.len() != callee.scalar_params.len as usize {
            return Ok(None);
        }
        let callee_scalar_params = callee.scalar_params.slice(&callee.pools.param_slots);
        if self.next_operation.checked_add(1).is_none() {
            return Err(malformed());
        }
        let result = match dst {
            Some((_, id)) => SuspendedCallResult::Scalar(id),
            None => SuspendedCallResult::Unit,
        };
        if args.is_empty() {
            self.suspend_with(result, Vec::new())?;
        } else if args.len() <= 8 {
            let mut inline: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
            for (slot_out, (&arg_slot, &(_, expected_ty))) in inline[..args.len()]
                .iter_mut()
                .zip(args.iter().zip(callee_scalar_params.iter()))
            {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
                *slot_out = Some(val.clone());
            }
            let mut budget = self.reserve_cell_budget(1 + args.len())?;
            self.suspend_with_funded(result, Vec::new(), &mut budget)?;
            for ((param_slot, _), slot_in) in callee_scalar_params
                .iter()
                .zip(inline[..args.len()].iter_mut())
            {
                if let Some(val) = slot_in.take() {
                    self.values
                        .set_dense_funded(*param_slot, val, &mut budget)?;
                }
            }
        } else {
            let mut arg_vals = Vec::with_capacity(args.len());
            for (&arg_slot, &(_, expected_ty)) in args.iter().zip(callee_scalar_params.iter()) {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
                arg_vals.push(val.clone());
            }
            let mut budget = self.reserve_cell_budget(1 + args.len())?;
            self.suspend_with_funded(result, Vec::new(), &mut budget)?;
            for ((param_slot, _), val) in callee_scalar_params.iter().zip(arg_vals) {
                self.values
                    .set_dense_funded(*param_slot, val, &mut budget)?;
            }
        }
        self.current_machine = callee.id;
        self.current = callee.entry_block_id;
        self.next_operation = 0;
        Ok(Some(OperationFlow::Redispatch))
    }

    #[inline]
    pub(super) fn exec_fast_borrowed_call(
        &mut self,
        callee_idx: usize,
        scalar_args: &[usize],
        structural_args: &[FastStructuralArg],
        dst: &FastCallDestination,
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
        let callee = program.compiled_machine(callee_idx)?;
        let callee_scalar_params = callee.scalar_params.slice(&callee.pools.param_slots);
        if scalar_args.len() != callee_scalar_params.len()
            || structural_args.len() != callee.structural_params.len()
        {
            return Ok(None);
        }
        if self.next_operation.checked_add(1).is_none() {
            return Err(malformed());
        }
        let mut inline_structural: [Option<FastBorrowedValue>; 4] = [const { None }; 4];
        let mut overflow_structural = Vec::new();
        let mut structural_cells = 0usize;
        if structural_args.len() <= 4 {
            for (slot_out, arg) in inline_structural[..structural_args.len()]
                .iter_mut()
                .zip(structural_args.iter())
            {
                let Some(binding) = self.fast_borrowed_binding(
                    arg.place,
                    arg.expected_type,
                    arg.required_qualifications.slice(&pools.domains),
                    arg.kind,
                ) else {
                    return Ok(None);
                };
                structural_cells += binding.cell_count();
                *slot_out = Some(binding);
            }
        } else {
            overflow_structural.reserve(structural_args.len());
            for arg in structural_args.iter() {
                let Some(binding) = self.fast_borrowed_binding(
                    arg.place,
                    arg.expected_type,
                    arg.required_qualifications.slice(&pools.domains),
                    arg.kind,
                ) else {
                    return Ok(None);
                };
                structural_cells += binding.cell_count();
                overflow_structural.push(binding);
            }
        }
        let mut staged_scalars: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
        let mut overflow_scalars = Vec::new();
        if scalar_args.len() <= 8 {
            for (slot_out, (&arg_slot, &(_, expected_ty))) in staged_scalars[..scalar_args.len()]
                .iter_mut()
                .zip(scalar_args.iter().zip(callee_scalar_params.iter()))
            {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
                *slot_out = Some(val.clone());
            }
        } else {
            overflow_scalars.reserve(scalar_args.len());
            for (&arg_slot, &(_, expected_ty)) in
                scalar_args.iter().zip(callee_scalar_params.iter())
            {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                };
                overflow_scalars.push(val.clone());
            }
        }
        let call_result = match dst {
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
            && structural_args.iter().any(|arg| {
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
        let mut budget = self.reserve_cell_budget(1 + scalar_args.len() + structural_cells)?;
        // Retire affine owned sources from the caller before suspending.
        for arg in structural_args.iter() {
            if arg.kind.is_affine_owned() {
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
                    | BorrowedParamKind::SharedByteSequence
                    | BorrowedParamKind::SharedElementView
                    | BorrowedParamKind::OwnedPlain { .. } => {}
                }
            }
        }
        self.suspend_with_funded(call_result, Vec::new(), &mut budget)?;
        if structural_args.len() <= 4 {
            for (&(param_place, param_ty, kind), slot_in) in callee
                .structural_params
                .iter()
                .zip(inline_structural[..structural_args.len()].iter_mut())
            {
                if let Some(binding) = slot_in.take() {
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
            for (&(param_place, param_ty, kind), binding) in
                callee.structural_params.iter().zip(overflow_structural)
            {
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
        if scalar_args.len() <= 8 {
            for ((param_slot, _), slot_in) in callee_scalar_params
                .iter()
                .zip(staged_scalars[..scalar_args.len()].iter_mut())
            {
                if let Some(val) = slot_in.take() {
                    self.values
                        .set_dense_funded(*param_slot, val, &mut budget)?;
                }
            }
        } else {
            for ((param_slot, _), val) in callee_scalar_params.iter().zip(overflow_scalars) {
                self.values
                    .set_dense_funded(*param_slot, val, &mut budget)?;
            }
        }
        self.current_machine = callee.id;
        self.current = callee.entry_block_id;
        self.next_operation = 0;
        Ok(Some(OperationFlow::Redispatch))
    }
}
