// Fast-VM bytecode interpreter loop and borrowed-value execution helpers.

use super::*;

enum FastBorrowedValue {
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
    fn cell_count(&self) -> usize {
        match self {
            Self::Plain(_) => 1,
            Self::SharedByteSequence(_, _) | Self::SharedElementView(_, _) => 2,
        }
    }
}

impl TerminalExecution<'_> {
    #[inline]
    pub(crate) fn reserve_cell_budget(
        &self,
        cells: usize,
    ) -> Result<Option<build_model::accounting::EvaluationStorageLease>, TerminalInterpretError>
    {
        if cells == 0 {
            return Ok(None);
        }
        let Some(account) = self.account.as_ref() else {
            return Ok(None);
        };
        let count = u64::try_from(cells).map_err(|_| malformed())?;
        account
            .reserve_storage(count, 0)
            .map(Some)
            .map_err(TerminalInterpretError::Storage)
    }

    #[inline]
    fn is_borrowed_entry_identity(&self, identity: u64) -> bool {
        self.borrowed_entry_storage
            .iter()
            .any(|(_, _, value)| value.opaque_identity == identity)
    }
    /// Fast calls and edges copy only a structural value. A fixed array may
    /// have packed backing or carry an element view from an earlier borrow.
    /// Let ordinary binding capture that storage and its loan coordinates.
    #[inline]
    fn fast_borrowed_binding(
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
    fn install_fast_borrowed_funded(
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

    /// Execute a pre-compiled fast-path operation. Returns `Ok(Some(flow))` if
    /// handled by the fast path, or `Ok(None)` to fall back to the general
    /// dispatcher (e.g. for `WideInteger`, `HostAddress`, zeroed overlays, etc.).
    #[inline]
    pub(crate) fn try_execute_compiled_op(
        &mut self,
        compiled_op: &CompiledOp,
        program: &AdmittedTerminalProgram<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        match compiled_op {
            CompiledOp::IntegerConstant {
                dst,
                scalar_type,
                value,
            } => {
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *scalar_type,
                        value: *value,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::BooleanConstant { width, dst, value } => {
                self.values
                    .set_dense(*dst, TerminalScalarValue::BooleanBits(*value, *width))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::BoolNot { width, dst, src } => {
                let Some(TerminalScalarValue::BooleanBits(v, _)) = self.values.get_dense(*src)
                else {
                    return Ok(None);
                };
                self.values
                    .set_dense(*dst, TerminalScalarValue::BooleanBits(!*v, *width))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::BoolEq {
                width,
                dst,
                lhs,
                rhs,
            } => {
                let (
                    Some(TerminalScalarValue::BooleanBits(l, _)),
                    Some(TerminalScalarValue::BooleanBits(r, _)),
                ) = (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                else {
                    return Ok(None);
                };
                self.values
                    .set_dense(*dst, TerminalScalarValue::BooleanBits(*l == *r, *width))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntCmp {
                width,
                op,
                dst,
                lhs,
                rhs,
            } => {
                let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: lt,
                        value: lv,
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: rt,
                        value: rv,
                    }),
                ) = (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                else {
                    return Ok(None);
                };
                let (lt, lv, rt, rv) = (*lt, *lv, *rt, *rv);
                let ordering = if lt == rt {
                    match (lv, rv) {
                        (IntegerValue::Unsigned(a), IntegerValue::Unsigned(b)) => a.cmp(&b),
                        (IntegerValue::Signed(a), IntegerValue::Signed(b)) => a.cmp(&b),
                        _ => return Err(malformed()),
                    }
                } else {
                    lt.compare_with(lv, rt, rv).ok_or(malformed())?
                };
                let res = match op {
                    FastIntCmpOp::Eq => ordering.is_eq(),
                    FastIntCmpOp::Lt => ordering.is_lt(),
                    FastIntCmpOp::Le => !ordering.is_gt(),
                };
                self.values
                    .set_dense(*dst, TerminalScalarValue::BooleanBits(res, *width))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntBitNot { dst, src, ty } => {
                let Some(TerminalScalarValue::Integer {
                    scalar_type: st,
                    value: sv,
                }) = self.values.get_dense(*src)
                else {
                    return Ok(None);
                };
                if *st != *ty {
                    return Err(malformed());
                }
                let val = ty.bitwise_not(*sv).ok_or(malformed())?;
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *ty,
                        value: val,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntCast {
                exact,
                dst,
                src,
                dst_ty,
                obligation,
            } => {
                let Some(TerminalScalarValue::Integer {
                    scalar_type: st,
                    value: sv,
                }) = self.values.get_dense(*src)
                else {
                    return Ok(None);
                };
                let result = if *exact {
                    st.exact_cast_value_to(*dst_ty, *sv)
                } else {
                    st.widen_value_to(*dst_ty, *sv)
                };
                let value = match result {
                    Some(v) => v,
                    None => {
                        return Err(match obligation {
                            Some(ob) => {
                                TerminalInterpretError::ScalarObligationViolated { obligation: *ob }
                            }
                            None => malformed(),
                        });
                    }
                };
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *dst_ty,
                        value,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntBinOp {
                op,
                dst,
                lhs,
                rhs,
                ty,
                obligation,
            } => {
                let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: lt,
                        value: lv,
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: rt,
                        value: rv,
                    }),
                ) = (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                else {
                    return Ok(None);
                };
                let (lt, lv, rt, rv) = (*lt, *lv, *rt, *rv);
                let result = match op {
                    FastIntBinOp::ExactAdd => {
                        if !ty.admits_exact_add_operands(lt, rt) {
                            return Err(malformed());
                        }
                        ty.exact_add_values(lt, lv, rt, rv)
                    }
                    FastIntBinOp::ExactSub => {
                        if !ty.admits_exact_subtract_operands(lt, rt) {
                            return Err(malformed());
                        }
                        ty.exact_subtract_values(lt, lv, rt, rv)
                    }
                    FastIntBinOp::WrapShl => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.wrapping_shift_left(lv, rt, rv)
                    }
                    FastIntBinOp::WrapShr => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.wrapping_shift_right(lv, rt, rv)
                    }
                    FastIntBinOp::ExactShl => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.exact_shift_left(lv, rt, rv)
                    }
                    FastIntBinOp::ExactShr => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.exact_shift_right(lv, rt, rv)
                    }
                    FastIntBinOp::WrappingAdd
                    | FastIntBinOp::WrappingSub
                    | FastIntBinOp::ExactMul
                    | FastIntBinOp::WrappingMul
                    | FastIntBinOp::ExactDiv
                    | FastIntBinOp::ExactRem
                    | FastIntBinOp::WrappingDiv
                    | FastIntBinOp::WrappingRem
                    | FastIntBinOp::SatDiv
                    | FastIntBinOp::SatRem
                    | FastIntBinOp::SatAdd
                    | FastIntBinOp::SatSub
                    | FastIntBinOp::SatMul
                    | FastIntBinOp::BitAnd
                    | FastIntBinOp::BitOr
                    | FastIntBinOp::BitXor => {
                        if lt != *ty || rt != *ty {
                            return Err(malformed());
                        }
                        match op {
                            FastIntBinOp::WrappingAdd => ty.wrapping_add(lv, rv),
                            FastIntBinOp::WrappingSub => ty.wrapping_sub(lv, rv),
                            FastIntBinOp::ExactMul => ty.exact_mul(lv, rv),
                            FastIntBinOp::WrappingMul => ty.wrapping_mul(lv, rv),
                            FastIntBinOp::ExactDiv => ty.exact_div(lv, rv),
                            FastIntBinOp::ExactRem => ty.exact_rem(lv, rv),
                            FastIntBinOp::WrappingDiv => ty.wrapping_div(lv, rv),
                            FastIntBinOp::WrappingRem => ty.wrapping_rem(lv, rv),
                            FastIntBinOp::SatDiv => ty.saturating_div(lv, rv),
                            FastIntBinOp::SatRem => ty.saturating_rem(lv, rv),
                            FastIntBinOp::SatAdd => ty.saturating_add(lv, rv),
                            FastIntBinOp::SatSub => ty.saturating_sub(lv, rv),
                            FastIntBinOp::SatMul => ty.saturating_mul(lv, rv),
                            FastIntBinOp::BitAnd => ty.bitwise_and(lv, rv),
                            FastIntBinOp::BitOr => ty.bitwise_or(lv, rv),
                            FastIntBinOp::BitXor => ty.bitwise_xor(lv, rv),
                            FastIntBinOp::ExactAdd
                            | FastIntBinOp::ExactSub
                            | FastIntBinOp::WrapShl
                            | FastIntBinOp::WrapShr
                            | FastIntBinOp::ExactShl
                            | FastIntBinOp::ExactShr => unreachable!(),
                        }
                    }
                };
                let value = match result {
                    Some(v) => v,
                    None => {
                        return Err(match obligation {
                            Some(ob) => {
                                TerminalInterpretError::ScalarObligationViolated { obligation: *ob }
                            }
                            None => malformed(),
                        });
                    }
                };
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *ty,
                        value,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::PureScalarCall {
                callee_idx,
                args,
                dst,
            } => {
                if self.call_observations.is_some()
                    || self.entry_results.is_some()
                    || self.scalar_entry_checks.is_some()
                {
                    return Ok(None);
                }
                if !std::ptr::eq(program, self.program.as_ref()) {
                    return Err(malformed());
                }
                let callee = program.compiled_machine(*callee_idx)?;
                if args.len() != callee.scalar_params.len() {
                    return Ok(None);
                }
                if self.next_operation.checked_add(1).is_none() {
                    return Err(malformed());
                }
                let result = match dst {
                    Some((_, id)) => SuspendedCallResult::Scalar(*id),
                    None => SuspendedCallResult::Unit,
                };
                if args.is_empty() {
                    self.suspend_with(result, Vec::new())?;
                } else if args.len() <= 8 {
                    let mut inline: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
                    for (slot_out, (&arg_slot, &(_, expected_ty))) in inline[..args.len()]
                        .iter_mut()
                        .zip(args.iter().zip(callee.scalar_params.iter()))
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
                    for ((param_slot, _), slot_in) in callee
                        .scalar_params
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
                    for (&arg_slot, &(_, expected_ty)) in
                        args.iter().zip(callee.scalar_params.iter())
                    {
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
                    for ((param_slot, _), val) in callee.scalar_params.iter().zip(arg_vals) {
                        self.values
                            .set_dense_funded(*param_slot, val, &mut budget)?;
                    }
                }
                self.current_machine = callee.id;
                self.current = callee.entry_block_id;
                self.next_operation = 0;
                Ok(Some(OperationFlow::Redispatch))
            }
            CompiledOp::FastBorrowedCall {
                callee_idx,
                scalar_args,
                structural_args,
                dst,
            } => {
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
                let callee = program.compiled_machine(*callee_idx)?;
                if scalar_args.len() != callee.scalar_params.len()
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
                            &arg.required_qualifications,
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
                            &arg.required_qualifications,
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
                    for (slot_out, (&arg_slot, &(_, expected_ty))) in staged_scalars
                        [..scalar_args.len()]
                        .iter_mut()
                        .zip(scalar_args.iter().zip(callee.scalar_params.iter()))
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
                        scalar_args.iter().zip(callee.scalar_params.iter())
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
                    FastCallDestination::Structural(result) => {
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
                            result: (**result).clone(),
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
                let mut budget =
                    self.reserve_cell_budget(1 + scalar_args.len() + structural_cells)?;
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
                                self.live_affine_frontier.insert(
                                    terminal_psi::StructuralAffineDiscard {
                                        place: param_place,
                                        path: Vec::new(),
                                        structural_type: param_ty,
                                    },
                                );
                            }
                        }
                    }
                } else {
                    for (&(param_place, param_ty, kind), binding) in
                        callee.structural_params.iter().zip(overflow_structural)
                    {
                        self.install_fast_borrowed_funded(param_place, binding, &mut budget)?;
                        if kind.is_affine_owned() {
                            self.live_affine_frontier.insert(
                                terminal_psi::StructuralAffineDiscard {
                                    place: param_place,
                                    path: Vec::new(),
                                    structural_type: param_ty,
                                },
                            );
                        }
                    }
                }
                if scalar_args.len() <= 8 {
                    for ((param_slot, _), slot_in) in callee
                        .scalar_params
                        .iter()
                        .zip(staged_scalars[..scalar_args.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.values
                                .set_dense_funded(*param_slot, val, &mut budget)?;
                        }
                    }
                } else {
                    for ((param_slot, _), val) in callee.scalar_params.iter().zip(overflow_scalars)
                    {
                        self.values
                            .set_dense_funded(*param_slot, val, &mut budget)?;
                    }
                }
                self.current_machine = callee.id;
                self.current = callee.entry_block_id;
                self.next_operation = 0;
                Ok(Some(OperationFlow::Redispatch))
            }
            CompiledOp::FastEstablishScalarRecord {
                place,
                structural_type,
                is_affine,
                fields,
            } => {
                if self.structural_values.contains_key(place)
                    || self.scalar_array_values.contains_key(place)
                    || (*is_affine
                        && !crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            *place,
                        )
                        .is_empty())
                {
                    return Ok(None);
                }
                let mut inline_vals: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
                let mut overflow_vals = Vec::new();
                if fields.len() <= 8 {
                    for (slot_out, &(_, value_slot, expected_ty)) in
                        inline_vals[..fields.len()].iter_mut().zip(fields.iter())
                    {
                        let Some(val) = self.values.get_dense(value_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty || !terminal_scalar_belongs_to_type(val)
                        {
                            return Ok(None);
                        }
                        *slot_out = Some(val.clone());
                    }
                } else {
                    overflow_vals.reserve(fields.len());
                    for &(_, value_slot, expected_ty) in fields.iter() {
                        let Some(val) = self.values.get_dense(value_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty || !terminal_scalar_belongs_to_type(val)
                        {
                            return Ok(None);
                        };
                        overflow_vals.push(val.clone());
                    }
                }
                let mut budget = self.reserve_cell_budget(1 + fields.len())?;
                let identity = self.local_structural_identities.allocate()?;
                let value = TerminalStructuralValue::minted(identity, *structural_type, Vec::new());
                let root = StructuralRuntimePlace::from(&value);
                if fields.len() <= 8 {
                    for (&(field_id, _, _), slot_in) in
                        fields.iter().zip(inline_vals[..fields.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.structural_scalar_fields.insert_funded(
                                StructuralScalarRuntimeField::member(root.clone(), field_id),
                                val,
                                &mut budget,
                            )?;
                        }
                    }
                } else {
                    for (&(field_id, _, _), val) in fields.iter().zip(overflow_vals) {
                        self.structural_scalar_fields.insert_funded(
                            StructuralScalarRuntimeField::member(root.clone(), field_id),
                            val,
                            &mut budget,
                        )?;
                    }
                }
                self.structural_values
                    .insert_funded(*place, value, &mut budget)?;
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *place,
                            path: Vec::new(),
                            structural_type: *structural_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastSharedDescriptorCopy {
                source,
                expected_source_type,
                field,
                result_place,
                result_type,
                result_qualifications,
                is_affine,
                kind,
            } => {
                if self.structural_values.contains_key(result_place)
                    || !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *result_place,
                    )
                    .is_empty()
                {
                    return Ok(None);
                }
                let Some(source_val) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                let qualifications_match = if field.is_none() {
                    source_val.qualifications.as_slice() == result_qualifications.as_ref()
                } else {
                    source_val.qualifications.is_empty() && result_qualifications.is_empty()
                };
                if source_val.structural_type != *expected_source_type
                    || !qualifications_match
                    || !source_val.projected_qualifications.is_empty()
                    || !source_val.path.is_empty()
                {
                    return Ok(None);
                }
                match kind {
                    FastDescriptorKind::ByteSequence => {
                        if self.byte_sequence_values.contains_key(result_place) {
                            return Ok(None);
                        }
                        let copied_bytes = if let Some(field_id) = field {
                            let field_segment = [StructuralPathSegment::Field(*field_id)];
                            let Some(
                                crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                                    bytes,
                                ),
                            ) = self.structural_byte_descriptors.get_by(|existing| {
                                crate::storage::flat_ordered_map::cmp_runtime_place(
                                    existing,
                                    source_val.opaque_identity,
                                    &field_segment,
                                )
                            })
                            else {
                                return Ok(None);
                            };
                            bytes.clone()
                        } else {
                            let Some(
                                crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                                    bytes,
                                ),
                            ) = self.byte_sequence_values.get(source)
                            else {
                                return Ok(None);
                            };
                            if !bytes.matches_descriptor_home(source_val) {
                                return Ok(None);
                            }
                            bytes.clone()
                        };
                        let mut budget = self.reserve_cell_budget(2)?;
                        let identity = self.local_structural_identities.allocate()?;
                        let copied = TerminalStructuralValue::minted(
                            identity,
                            *result_type,
                            result_qualifications.to_vec(),
                        );
                        self.byte_sequence_values.insert_funded(
                            *result_place,
                            crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                                copied_bytes.with_descriptor_home(copied.clone()),
                            ),
                            &mut budget,
                        )?;
                        self.structural_values
                            .insert_funded(*result_place, copied, &mut budget)?;
                    }
                    FastDescriptorKind::ElementView => {
                        if self.element_view_values.contains_key(result_place) {
                            return Ok(None);
                        }
                        let copied_view = if let Some(field_id) = field {
                            let field_segment = [StructuralPathSegment::Field(*field_id)];
                            let Some(view) =
                                self.structural_element_view_fields.get_by(|existing| {
                                    crate::storage::flat_ordered_map::cmp_runtime_place(
                                        existing,
                                        source_val.opaque_identity,
                                        &field_segment,
                                    )
                                })
                            else {
                                return Ok(None);
                            };
                            if view.access() != StructuralAccess::SharedBorrow {
                                return Ok(None);
                            }
                            view.clone()
                        } else {
                            let Some(view) = self.element_view_values.get(source) else {
                                return Ok(None);
                            };
                            if view.access() != StructuralAccess::SharedBorrow
                                || !view.matches_descriptor_home(source_val)
                            {
                                return Ok(None);
                            }
                            view.clone()
                        };
                        let mut budget = self.reserve_cell_budget(2)?;
                        let identity = self.local_structural_identities.allocate()?;
                        let copied = TerminalStructuralValue::minted(
                            identity,
                            *result_type,
                            result_qualifications.to_vec(),
                        );
                        self.element_view_values.insert_funded(
                            *result_place,
                            copied_view.with_descriptor_home(copied.clone()),
                            &mut budget,
                        )?;
                        self.structural_values
                            .insert_funded(*result_place, copied, &mut budget)?;
                    }
                }
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *result_place,
                            path: Vec::new(),
                            structural_type: *result_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastCopyScalarRecord {
                source,
                expected_source_type,
                parent_field,
                result_place,
                result_type,
                is_affine,
                fields,
            } => {
                if self.may_have_descriptor_cells()
                    || !self.original_storage_roots.is_empty()
                    || !self.structural_primitive_entry_places.is_empty()
                    || !self.provider_storage.descriptors.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.component_byte_arrays.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.access_view_occurrences.is_empty()
                    || !self.aggregate_argument_backings.is_empty()
                    || !self.structural_byte_descriptors.is_empty()
                    || self.structural_values.contains_key(result_place)
                    || self.scalar_array_values.contains_key(result_place)
                    || !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *result_place,
                    )
                    .is_empty()
                {
                    return Ok(None);
                }
                let Some(source_val) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if source_val.structural_type != *expected_source_type
                    || !source_val.qualifications.is_empty()
                    || !source_val.projected_qualifications.is_empty()
                    || !source_val.path.is_empty()
                    || self.is_borrowed_entry_identity(source_val.opaque_identity)
                {
                    return Ok(None);
                }
                let parent_segment;
                let source_path: &[StructuralPathSegment] = match parent_field {
                    None => source_val.path.as_slice(),
                    Some(field_id) => {
                        parent_segment = [StructuralPathSegment::Field(*field_id)];
                        &parent_segment
                    }
                };
                let mut inline_vals: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
                let mut overflow_vals = Vec::new();
                if fields.len() <= 8 {
                    for (slot_out, &field_id) in
                        inline_vals[..fields.len()].iter_mut().zip(fields.iter())
                    {
                        let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) =
                            self.structural_scalar_fields.get_by_scalar_field(
                                source_val.opaque_identity,
                                source_path,
                                crate::boundary::values::StructuralFieldNamespace::Member,
                                field_id,
                            )
                        else {
                            return Ok(None);
                        };
                        *slot_out = Some(val.clone());
                    }
                } else {
                    overflow_vals.reserve(fields.len());
                    for &field_id in fields.iter() {
                        let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) =
                            self.structural_scalar_fields.get_by_scalar_field(
                                source_val.opaque_identity,
                                source_path,
                                crate::boundary::values::StructuralFieldNamespace::Member,
                                field_id,
                            )
                        else {
                            return Ok(None);
                        };
                        overflow_vals.push(val.clone());
                    }
                }
                let mut budget = self.reserve_cell_budget(1 + fields.len())?;
                let identity = self.local_structural_identities.allocate()?;
                let copied = TerminalStructuralValue::minted(identity, *result_type, Vec::new());
                let dest_root = StructuralRuntimePlace::from(&copied);
                if fields.len() <= 8 {
                    for (&field_id, slot_in) in
                        fields.iter().zip(inline_vals[..fields.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.structural_scalar_fields.insert_funded(
                                StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                                val,
                                &mut budget,
                            )?;
                        }
                    }
                } else {
                    for (&field_id, val) in fields.iter().zip(overflow_vals) {
                        self.structural_scalar_fields.insert_funded(
                            StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                            val,
                            &mut budget,
                        )?;
                    }
                }
                self.structural_values
                    .insert_funded(*result_place, copied, &mut budget)?;
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *result_place,
                            path: Vec::new(),
                            structural_type: *result_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastStoreScalarRecord {
                destination,
                expected_destination_type,
                parent_field,
                source,
                expected_source_type,
                is_vacant,
                destination_is_affine,
                source_is_affine,
                fields,
            } => {
                if !self.live_claims.is_empty()
                    || !self.linear_homes.is_empty()
                    || self.may_have_descriptor_cells()
                    || !self.original_storage_roots.is_empty()
                    || !self.structural_primitive_entry_places.is_empty()
                    || !self.provider_storage.descriptors.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.component_byte_arrays.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.access_view_occurrences.is_empty()
                    || !self.aggregate_argument_backings.is_empty()
                    || !self.structural_byte_descriptors.is_empty()
                    || self.scalar_array_values.contains_key(destination)
                    || self.scalar_array_values.contains_key(source)
                    || self.byte_sequence_values.contains_key(destination)
                    || self.byte_sequence_values.contains_key(source)
                    || self.element_view_values.contains_key(destination)
                    || self.element_view_values.contains_key(source)
                {
                    return Ok(None);
                }
                let Some(source_val) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if source_val.structural_type != *expected_source_type
                    || !source_val.qualifications.is_empty()
                    || !source_val.projected_qualifications.is_empty()
                    || !source_val.path.is_empty()
                    || self.is_borrowed_entry_identity(source_val.opaque_identity)
                {
                    return Ok(None);
                }
                let source_frontier_idx = if *source_is_affine {
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *source,
                    );
                    if range.len() != 1 {
                        return Ok(None);
                    }
                    let entry = &self.live_affine_frontier.as_slice()[range.start];
                    if !entry.path.is_empty() || entry.structural_type != *expected_source_type {
                        return Ok(None);
                    }
                    Some(range.start)
                } else {
                    None
                };
                let existing_dest = self.structural_values.get(destination);
                let existing_dest_identity = match (existing_dest, *is_vacant, parent_field) {
                    (Some(dest_val), _, _) => {
                        if dest_val.structural_type != *expected_destination_type
                            || !dest_val.qualifications.is_empty()
                            || !dest_val.projected_qualifications.is_empty()
                            || !dest_val.path.is_empty()
                            || self.is_borrowed_entry_identity(dest_val.opaque_identity)
                        {
                            return Ok(None);
                        }
                        if *is_vacant {
                            // Vacant store into a live home must not already have a live
                            // frontier entry for the destination's target path.
                            let range = crate::engine::custody::frontier_place_range(
                                &self.live_affine_frontier,
                                *destination,
                            );
                            if !range.is_empty() {
                                return Ok(None);
                            }
                        }
                        Some(dest_val.opaque_identity)
                    }
                    (None, true, None) => {
                        if !crate::engine::custody::frontier_place_range(
                            &self.live_affine_frontier,
                            *destination,
                        )
                        .is_empty()
                        {
                            return Ok(None);
                        }
                        None
                    }
                    (None, false, _) | (None, true, Some(_)) => return Ok(None),
                };
                let source_root = StructuralRuntimePlace::from(source_val);
                let mut inline_vals: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
                let mut overflow_vals = Vec::new();
                if fields.len() <= 8 {
                    for (slot_out, &field_id) in
                        inline_vals[..fields.len()].iter_mut().zip(fields.iter())
                    {
                        let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) = self
                            .structural_scalar_fields
                            .get(&StructuralScalarRuntimeField::member(
                                source_root.clone(),
                                field_id,
                            ))
                        else {
                            return Ok(None);
                        };
                        *slot_out = Some(val.clone());
                    }
                } else {
                    overflow_vals.reserve(fields.len());
                    for &field_id in fields.iter() {
                        let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) = self
                            .structural_scalar_fields
                            .get(&StructuralScalarRuntimeField::member(
                                source_root.clone(),
                                field_id,
                            ))
                        else {
                            return Ok(None);
                        };
                        overflow_vals.push(val.clone());
                    }
                }
                let needed_cells = if self.account.is_some() {
                    match existing_dest_identity {
                        None => 1 + fields.len(),
                        Some(dest_identity) => {
                            let probe_segment;
                            let probe_path: &[StructuralPathSegment] = match parent_field {
                                None => &[],
                                Some(field_id) => {
                                    probe_segment = [StructuralPathSegment::Field(*field_id)];
                                    &probe_segment
                                }
                            };
                            fields
                                .iter()
                                .filter(|&&field_id| {
                                    !self.structural_scalar_fields.contains_key_by_scalar_field(
                                        dest_identity,
                                        probe_path,
                                        crate::boundary::values::StructuralFieldNamespace::Member,
                                        field_id,
                                    )
                                })
                                .count()
                        }
                    }
                } else {
                    0
                };
                let mut budget = self.reserve_cell_budget(needed_cells)?;
                let dest_identity = match existing_dest_identity {
                    None => {
                        let id = self.local_structural_identities.allocate()?;
                        let minted = TerminalStructuralValue::minted(
                            id,
                            *expected_destination_type,
                            Vec::new(),
                        );
                        self.structural_values
                            .insert_funded(*destination, minted, &mut budget)?;
                        if *destination_is_affine {
                            self.live_affine_frontier.insert(
                                terminal_psi::StructuralAffineDiscard {
                                    place: *destination,
                                    path: Vec::new(),
                                    structural_type: *expected_destination_type,
                                },
                            );
                        }
                        id
                    }
                    Some(id) => id,
                };
                let dest_root = match parent_field {
                    None => StructuralRuntimePlace {
                        opaque_identity: dest_identity,
                        path: Vec::new(),
                    },
                    Some(field_id) => StructuralRuntimePlace {
                        opaque_identity: dest_identity,
                        path: vec![StructuralPathSegment::Field(*field_id)],
                    },
                };
                if fields.len() <= 8 {
                    for (&field_id, slot_in) in
                        fields.iter().zip(inline_vals[..fields.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.structural_scalar_fields.insert_funded(
                                StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                                val,
                                &mut budget,
                            )?;
                        }
                    }
                } else {
                    for (&field_id, val) in fields.iter().zip(overflow_vals) {
                        self.structural_scalar_fields.insert_funded(
                            StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                            val,
                            &mut budget,
                        )?;
                    }
                }
                if let Some(index) = source_frontier_idx {
                    self.live_affine_frontier.remove_range(index..index + 1);
                    self.structural_values.remove(source);
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastByteSequenceSubslice {
                source,
                expected_source_type,
                start_slot,
                end_slot,
                length_slot,
                result_place,
                result_type,
                is_affine,
            } => {
                if crate::engine::custody::place_is_claimed(&self.live_claims, *source)
                    || crate::engine::custody::place_is_claimed(&self.live_claims, *result_place)
                    || !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *result_place,
                    )
                    .is_empty()
                    || self.structural_values.contains_key(result_place)
                    || self.byte_sequence_values.contains_key(result_place)
                {
                    return Ok(None);
                }
                let Some(TerminalScalarValue::Integer {
                    scalar_type: start_ty,
                    value: IntegerValue::Unsigned(start_u128),
                }) = self.values.get_dense(*start_slot)
                else {
                    return Ok(None);
                };
                let Some(TerminalScalarValue::Integer {
                    scalar_type: end_ty,
                    value: IntegerValue::Unsigned(end_u128),
                }) = self.values.get_dense(*end_slot)
                else {
                    return Ok(None);
                };
                let Some(TerminalScalarValue::Integer {
                    scalar_type: len_ty,
                    value: IntegerValue::Unsigned(len_u128),
                }) = self.values.get_dense(*length_slot)
                else {
                    return Ok(None);
                };
                if start_ty.bits() != Some(64)
                    || end_ty.bits() != Some(64)
                    || len_ty.bits() != Some(64)
                    || start_ty.sign() != IntegerSign::Unsigned
                    || end_ty.sign() != IntegerSign::Unsigned
                    || len_ty.sign() != IntegerSign::Unsigned
                {
                    return Ok(None);
                }
                let (Ok(start), Ok(end), Ok(length)) = (
                    usize::try_from(*start_u128),
                    usize::try_from(*end_u128),
                    usize::try_from(*len_u128),
                ) else {
                    return Ok(None);
                };
                let Some(source_val) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if source_val.structural_type != *expected_source_type
                    || !source_val.path.is_empty()
                {
                    return Ok(None);
                }
                let Some(crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                    bytes,
                )) = self.byte_sequence_values.get(source)
                else {
                    return Ok(None);
                };
                if !bytes.matches_descriptor_home(source_val)
                    || bytes.len() != length
                    || start > end
                    || end > length
                {
                    return Ok(None);
                }
                let Some(narrowed) = bytes.subslice(start, end) else {
                    return Ok(None);
                };
                let mut budget = self.reserve_cell_budget(2)?;
                let identity = self.local_structural_identities.allocate()?;
                let destination =
                    TerminalStructuralValue::minted(identity, *result_type, Vec::new());
                self.byte_sequence_values.insert_funded(
                    *result_place,
                    crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                        narrowed.with_descriptor_home(destination.clone()),
                    ),
                    &mut budget,
                )?;
                self.structural_values
                    .insert_funded(*result_place, destination, &mut budget)?;
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *result_place,
                            path: Vec::new(),
                            structural_type: *result_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastEstablishStructuralLocal {
                place,
                structural_type,
                is_affine,
            } => {
                if self.result_place_in_use(*place) {
                    return Ok(None);
                }
                let mut budget = self.reserve_cell_budget(1)?;
                let identity = self.local_structural_identities.allocate()?;
                let home = TerminalStructuralValue::minted(identity, *structural_type, Vec::new());
                self.structural_values
                    .insert_funded(*place, home, &mut budget)?;
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *place,
                            path: Vec::new(),
                            structural_type: *structural_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastReleaseDescriptor {
                source,
                expected_type,
                kind,
                owns_unrestricted,
                records_retired_home,
            } => {
                if *records_retired_home {
                    return Ok(None);
                }
                let Some(owner) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if owner.structural_type != *expected_type
                    || !owner.path.is_empty()
                    || self.needs_descriptor_retirement(owner)
                {
                    return Ok(None);
                }
                match kind {
                    FastDescriptorKind::ByteSequence => {
                        let Some(
                            crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                                bytes,
                            ),
                        ) = self.byte_sequence_values.get(source)
                        else {
                            return Ok(None);
                        };
                        if !bytes.matches_descriptor_home(owner) {
                            return Ok(None);
                        }
                    }
                    FastDescriptorKind::ElementView => {
                        let Some(view) = self.element_view_values.get(source) else {
                            return Ok(None);
                        };
                        if !view.matches_descriptor_home(owner) {
                            return Ok(None);
                        }
                    }
                }
                let range = crate::engine::custody::frontier_place_range(
                    &self.live_affine_frontier,
                    *source,
                );
                let remove_frontier_index = match range.len() {
                    0 => {
                        if !*owns_unrestricted {
                            return Ok(None);
                        }
                        None
                    }
                    1 => {
                        let entry = &self.live_affine_frontier.as_slice()[range.start];
                        if !entry.path.is_empty() || entry.structural_type != *expected_type {
                            return Ok(None);
                        }
                        Some(range.start)
                    }
                    2.. => return Ok(None),
                };
                if let Some(index) = remove_frontier_index {
                    self.live_affine_frontier.remove_range(index..index + 1);
                }
                let mut removed = self.structural_values.remove(source).is_some();
                match kind {
                    FastDescriptorKind::ByteSequence => {
                        removed |= self.byte_sequence_values.remove(source).is_some();
                    }
                    FastDescriptorKind::ElementView => {
                        removed |= self.element_view_values.remove(source).is_some();
                    }
                }
                removed |= self.aggregate_argument_backings.remove(source).is_some();
                removed |= self.primitive_loan_values.remove(source).is_some();
                if removed {
                    self.mark_retired_storage_dirty_if_needed();
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastByteSequenceLength {
                dst,
                source,
                expected_type,
            } => {
                let Some(selected) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if selected.structural_type != *expected_type {
                    return Ok(None);
                }
                let length = match self.byte_sequence_values.get(source) {
                    Some(
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                            bytes,
                        ),
                    ) if bytes.matches_descriptor_home(selected) => bytes.len(),
                    Some(
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(
                            view,
                        ),
                    ) if view.matches_descriptor_home(selected) => view.len(),
                    None
                    | Some(
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(_)
                        | crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(_)
                        | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableArray { .. }
                        | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableField { .. }
                        | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableOwner { .. },
                    ) => return Ok(None),
                };
                let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: u64_type,
                        value: IntegerValue::Unsigned(length as u128),
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastByteSequenceRead {
                dst,
                source,
                expected_type,
                index_slot,
                length_slot,
                result_int_type,
                width,
            } => {
                let Some(selected) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if selected.structural_type != *expected_type {
                    return Ok(None);
                }
                let Some(crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                    bytes,
                )) = self.byte_sequence_values.get(source)
                else {
                    return Ok(None);
                };
                if !bytes.matches_descriptor_home(selected) {
                    return Ok(None);
                }
                let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
                let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: index_ty,
                        value: IntegerValue::Unsigned(raw_index),
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: length_ty,
                        value: IntegerValue::Unsigned(raw_length),
                    }),
                ) = (
                    self.values.get_dense(*index_slot),
                    self.values.get_dense(*length_slot),
                )
                else {
                    return Ok(None);
                };
                if *index_ty != u64_type || *length_ty != u64_type {
                    return Ok(None);
                }
                let slice = bytes.bytes();
                let Ok(start) = usize::try_from(*raw_index) else {
                    return Ok(None);
                };
                let width_usize = usize::from(*width);
                if *raw_length != slice.len() as u128
                    || start > slice.len()
                    || width_usize > slice.len() - start
                {
                    return Ok(None);
                }
                let assembled: u64 = if *width == 1 {
                    u64::from(slice[start])
                } else if *width == 4 {
                    u64::from(u32::from_le_bytes(
                        slice[start..start + 4]
                            .try_into()
                            .expect("checked 4-byte window"),
                    ))
                } else if *width == 8 {
                    u64::from_le_bytes(
                        slice[start..start + 8]
                            .try_into()
                            .expect("checked 8-byte window"),
                    )
                } else {
                    return Ok(None);
                };
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *result_int_type,
                        value: IntegerValue::Unsigned(u128::from(assembled)),
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastElementViewLength {
                dst,
                source,
                expected_type,
            } => {
                let Some(selected) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if selected.structural_type != *expected_type {
                    return Ok(None);
                }
                let Some(view) = self.element_view_values.get(source) else {
                    return Ok(None);
                };
                if !view.matches_descriptor_home(selected) {
                    return Ok(None);
                }
                let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: u64_type,
                        value: IntegerValue::Unsigned(view.len() as u128),
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastRecordFieldRead {
                dst,
                source,
                expected_type,
                field,
                scalar_type,
            } => {
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                {
                    return Ok(None);
                }
                let Some(sv) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if sv.structural_type != *expected_type {
                    return Ok(None);
                }
                if sv.path.is_empty() {
                    let version = self.structural_scalar_fields.version();
                    let identity = sv.opaque_identity;
                    if let Some(cached) = self.fast_field_table.get(version, identity, *field) {
                        if cached.scalar_type() != *scalar_type {
                            return Err(malformed());
                        }
                        self.values.set_dense(*dst, cached.clone())?;
                        return Ok(Some(OperationFlow::Advance));
                    }
                    let Some(cell) = self.structural_scalar_fields.get_by_scalar_field(
                        identity,
                        &[],
                        crate::boundary::values::StructuralFieldNamespace::Member,
                        *field,
                    ) else {
                        return Ok(None);
                    };
                    let is_local =
                        matches!(cell, crate::storage::scalar_storage::ScalarCell::Local(_));
                    let value = cell.read()?;
                    if value.scalar_type() != *scalar_type
                        || !terminal_scalar_belongs_to_type(&value)
                    {
                        return Err(malformed());
                    }
                    if is_local {
                        self.fast_field_table
                            .set(version, identity, *field, value.clone());
                    }
                    self.values.set_dense(*dst, value)?;
                    return Ok(Some(OperationFlow::Advance));
                }
                let Some(cell) = self.structural_scalar_fields.get_by_scalar_field(
                    sv.opaque_identity,
                    &sv.path,
                    crate::boundary::values::StructuralFieldNamespace::Member,
                    *field,
                ) else {
                    return Ok(None);
                };
                let value = cell.read()?;
                if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
                    return Err(malformed());
                }
                self.values.set_dense(*dst, value)?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastRecordFieldStore {
                destination,
                expected_type,
                path,
                field,
                value_slot,
                scalar_type,
            } => {
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.provider_storage.completed_profiles.is_empty()
                    || !self.original_storage_roots.is_empty()
                {
                    return Ok(None);
                }
                let Some(parent) = self.structural_values.get(destination) else {
                    return Ok(None);
                };
                if parent.structural_type != *expected_type {
                    return Ok(None);
                }
                let Some(val) = self.values.get_dense(*value_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(val) {
                    return Err(malformed());
                }
                let identity = parent.opaque_identity;
                let has_overlays = self
                    .program
                    .target_layouts
                    .as_ref()
                    .is_some_and(|layouts| !layouts.overlay_fields.is_empty());
                let val = val.clone();
                if path.is_empty() {
                    let empty_path = parent.path.is_empty();
                    let should_update_fast_field = empty_path
                        && usize::try_from(field.get())
                            .is_ok_and(|field_index| field_index < FastFieldTable::MAX_FIELD_INDEX);
                    if self
                        .structural_scalar_fields
                        .write_local_in_place_by_scalar_field(
                            identity,
                            &parent.path,
                            crate::boundary::values::StructuralFieldNamespace::Member,
                            *field,
                            val.clone(),
                        )
                    {
                        if should_update_fast_field {
                            let version = self.structural_scalar_fields.version();
                            self.fast_field_table.set(version, identity, *field, val);
                        }
                    } else {
                        let parent_path = parent.path.clone();
                        let key = StructuralScalarRuntimeField::member(
                            StructuralRuntimePlace {
                                opaque_identity: identity,
                                path: parent_path,
                            },
                            *field,
                        );
                        if let Some(cell) = self.structural_scalar_fields.get_mut(&key) {
                            cell.write(val)?;
                        } else if self.array_initialization.rows.is_empty() || !has_overlays {
                            self.structural_scalar_fields.insert(key, val)?;
                        } else {
                            return Ok(None);
                        }
                    }
                } else {
                    let full_path = if parent.path.is_empty() {
                        path.to_vec()
                    } else {
                        let mut combined = Vec::with_capacity(parent.path.len() + path.len());
                        combined.extend_from_slice(&parent.path);
                        combined.extend_from_slice(path);
                        combined
                    };
                    if !self
                        .structural_scalar_fields
                        .write_local_in_place_by_scalar_field(
                            identity,
                            &full_path,
                            crate::boundary::values::StructuralFieldNamespace::Member,
                            *field,
                            val.clone(),
                        )
                    {
                        let key = StructuralScalarRuntimeField::member(
                            StructuralRuntimePlace {
                                opaque_identity: identity,
                                path: full_path,
                            },
                            *field,
                        );
                        if let Some(cell) = self.structural_scalar_fields.get_mut(&key) {
                            cell.write(val)?;
                        } else if self.array_initialization.rows.is_empty() || !has_overlays {
                            self.structural_scalar_fields.insert(key, val)?;
                        } else {
                            return Ok(None);
                        }
                    }
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastRecordFixedArrayRead {
                dst,
                source,
                expected_type,
                field_identity,
                index_slot,
                array_len,
                scalar_type,
            } => {
                let is_u8 = scalar_type.as_integer().is_some_and(|int_ty| {
                    int_ty.sign() == IntegerSign::Unsigned && int_ty.bits() == Some(8)
                });
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || (is_u8 && !self.structural_byte_storage.is_empty())
                    || self.element_view_values.contains_key(source)
                    || !self.original_storage_roots.is_empty()
                {
                    return Ok(None);
                }
                let Some(parent) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if parent.structural_type != *expected_type || !parent.path.is_empty() {
                    return Ok(None);
                }
                let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
                    self.values.get_dense(*index_slot)
                else {
                    return Ok(None);
                };
                let element_index = match *raw_idx {
                    IntegerValue::Unsigned(unsigned_index) => {
                        let Ok(index) = u64::try_from(unsigned_index) else {
                            return Ok(None);
                        };
                        index
                    }
                    IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                        let Ok(index) = u64::try_from(signed_index) else {
                            return Ok(None);
                        };
                        index
                    }
                    IntegerValue::Signed(_) => return Ok(None),
                };
                if element_index >= *array_len {
                    return Ok(None);
                }
                let identity = parent.opaque_identity;
                let version = self.structural_primitive_storage.version();
                if let Ok(index_usize) = usize::try_from(element_index)
                    && let Some(cached) =
                        self.fast_array_table
                            .get(version, identity, *field_identity, index_usize)
                {
                    if cached.scalar_type() != *scalar_type {
                        return Err(malformed());
                    }
                    self.values.set_dense(*dst, cached.clone())?;
                    return Ok(Some(OperationFlow::Advance));
                }
                self.scratch_array_place.opaque_identity = identity;
                self.scratch_array_place.path.clear();
                self.scratch_array_place
                    .path
                    .push(StructuralPathSegment::Field(*field_identity));
                self.scratch_array_place
                    .path
                    .push(StructuralPathSegment::FixedIndex(element_index));
                let Some(cell) = self
                    .structural_primitive_storage
                    .get(&self.scratch_array_place)
                else {
                    return Ok(None);
                };
                let is_local = matches!(cell, crate::storage::scalar_storage::ScalarCell::Local(_));
                let value = cell.read()?;
                if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
                    return Err(malformed());
                }
                if is_local
                    && let (Ok(index_usize), Ok(len_usize)) =
                        (usize::try_from(element_index), usize::try_from(*array_len))
                {
                    self.fast_array_table.set(
                        version,
                        identity,
                        *field_identity,
                        index_usize,
                        len_usize,
                        value.clone(),
                    );
                }
                self.values.set_dense(*dst, value)?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastRecordFixedArrayStore {
                destination,
                expected_type,
                field_identity,
                index_slot,
                value_slot,
                array_len,
                scalar_type,
            } => {
                let is_u8 = scalar_type.as_integer().is_some_and(|int_ty| {
                    int_ty.sign() == IntegerSign::Unsigned && int_ty.bits() == Some(8)
                });
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || (is_u8 && !self.structural_byte_storage.is_empty())
                    || self.element_view_values.contains_key(destination)
                    || !self.original_storage_roots.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.provider_storage.completed_profiles.is_empty()
                {
                    return Ok(None);
                }
                let Some(parent) = self.structural_values.get(destination) else {
                    return Ok(None);
                };
                if parent.structural_type != *expected_type || !parent.path.is_empty() {
                    return Ok(None);
                }
                let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
                    self.values.get_dense(*index_slot)
                else {
                    return Ok(None);
                };
                let element_index = match *raw_idx {
                    IntegerValue::Unsigned(unsigned_index) => {
                        let Ok(index) = u64::try_from(unsigned_index) else {
                            return Ok(None);
                        };
                        index
                    }
                    IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                        let Ok(index) = u64::try_from(signed_index) else {
                            return Ok(None);
                        };
                        index
                    }
                    IntegerValue::Signed(_) => return Ok(None),
                };
                if element_index >= *array_len {
                    return Ok(None);
                }
                let Some(val) = self.values.get_dense(*value_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(val) {
                    return Err(malformed());
                }
                let identity = parent.opaque_identity;
                self.scratch_array_place.opaque_identity = identity;
                self.scratch_array_place.path.clear();
                self.scratch_array_place
                    .path
                    .push(StructuralPathSegment::Field(*field_identity));
                self.scratch_array_place
                    .path
                    .push(StructuralPathSegment::FixedIndex(element_index));
                let val = val.clone();
                if self
                    .structural_primitive_storage
                    .write_local_in_place(&self.scratch_array_place, val.clone())
                {
                    if let (Ok(index_usize), Ok(len_usize)) =
                        (usize::try_from(element_index), usize::try_from(*array_len))
                    {
                        let version = self.structural_primitive_storage.version();
                        self.fast_array_table.set(
                            version,
                            identity,
                            *field_identity,
                            index_usize,
                            len_usize,
                            val,
                        );
                    }
                } else if let Some(cell) = self
                    .structural_primitive_storage
                    .get_mut(&self.scratch_array_place)
                {
                    cell.write(val)?;
                } else if self.array_initialization.rows.is_empty() {
                    self.structural_primitive_storage
                        .insert(self.scratch_array_place.clone(), val)?;
                } else {
                    return Ok(None);
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastEstablishScalarCase {
                place,
                structural_type,
                result_case,
                is_affine,
                fields,
            } => {
                if self.structural_values.contains_key(place)
                    || self.scalar_array_values.contains_key(place)
                {
                    return Ok(None);
                }
                let mut inline_vals: [Option<TerminalScalarValue>; 4] = [const { None }; 4];
                let mut overflow_vals = Vec::new();
                if fields.len() <= 4 {
                    for (slot_out, &(_, _, value_slot, scalar_type)) in
                        inline_vals[..fields.len()].iter_mut().zip(fields.iter())
                    {
                        let Some(val) = self.values.get_dense(value_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != scalar_type || !terminal_scalar_belongs_to_type(val)
                        {
                            return Err(malformed());
                        }
                        *slot_out = Some(val.clone());
                    }
                } else {
                    overflow_vals.reserve(fields.len());
                    for &(_, _, value_slot, scalar_type) in fields.iter() {
                        let Some(val) = self.values.get_dense(value_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != scalar_type || !terminal_scalar_belongs_to_type(val)
                        {
                            return Err(malformed());
                        }
                        overflow_vals.push(val.clone());
                    }
                }
                let mut budget = self.reserve_cell_budget(2 + fields.len())?;
                let identity = self.local_structural_identities.allocate()?;
                let value = TerminalStructuralValue::minted(identity, *structural_type, Vec::new());
                let root = StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: Vec::new(),
                };
                self.structural_cases.insert_funded(
                    root.clone(),
                    crate::embedding::boundary_inputs::case_membership::StructuralCaseContents {
                        structural_type: *structural_type,
                        case: *result_case,
                    },
                    &mut budget,
                )?;
                if fields.len() <= 4 {
                    for (&(namespace, field_id, _, _), slot_in) in
                        fields.iter().zip(inline_vals[..fields.len()].iter_mut())
                    {
                        if let Some(val) = slot_in.take() {
                            self.structural_scalar_fields.insert_funded(
                                StructuralScalarRuntimeField {
                                    parent: root.clone(),
                                    namespace,
                                    field: field_id,
                                },
                                val,
                                &mut budget,
                            )?;
                        }
                    }
                } else {
                    for (&(namespace, field_id, _, _), val) in fields.iter().zip(overflow_vals) {
                        self.structural_scalar_fields.insert_funded(
                            StructuralScalarRuntimeField {
                                parent: root.clone(),
                                namespace,
                                field: field_id,
                            },
                            val,
                            &mut budget,
                        )?;
                    }
                }
                self.structural_values
                    .insert_funded(*place, value, &mut budget)?;
                if *is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *place,
                            path: Vec::new(),
                            structural_type: *structural_type,
                        });
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastStorePlainInline {
                destination,
                expected_destination_type,
                steps,
                source,
                expected_source_type,
                source_is_affine,
            } => {
                if !self.live_claims.is_empty()
                    || !self.linear_homes.is_empty()
                    || self.may_have_descriptor_cells()
                    || !self.reference_referents.is_empty()
                    || !self.original_storage_roots.is_empty()
                    || !self.structural_primitive_entry_places.is_empty()
                    || !self.provider_storage.descriptors.is_empty()
                    || !self.provider_storage.completed_profiles.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.component_byte_arrays.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.access_view_occurrences.is_empty()
                    || !self.aggregate_argument_backings.is_empty()
                    || !self.structural_byte_descriptors.is_empty()
                    || self.scalar_array_values.contains_key(destination)
                    || self.scalar_array_values.contains_key(source)
                    || self.byte_sequence_values.contains_key(destination)
                    || self.byte_sequence_values.contains_key(source)
                    || self.element_view_values.contains_key(destination)
                    || self.element_view_values.contains_key(source)
                {
                    return Ok(None);
                }
                let (Some(dest_val), Some(source_val)) = (
                    self.structural_values.get(destination),
                    self.structural_values.get(source),
                ) else {
                    return Ok(None);
                };
                if dest_val.structural_type != *expected_destination_type
                    || !dest_val.qualifications.is_empty()
                    || !dest_val.projected_qualifications.is_empty()
                    || source_val.structural_type != *expected_source_type
                    || !source_val.qualifications.is_empty()
                    || !source_val.projected_qualifications.is_empty()
                    || !source_val.path.is_empty()
                    || dest_val.opaque_identity == source_val.opaque_identity
                    || self.is_borrowed_entry_identity(dest_val.opaque_identity)
                    || self.is_borrowed_entry_identity(source_val.opaque_identity)
                    || crate::storage::structural_storage::identity_has_cells(
                        &self.array_initialization.rows,
                        source_val.opaque_identity,
                    )
                    || crate::storage::structural_storage::identity_has_cells(
                        &self.structural_primitive_storage,
                        source_val.opaque_identity,
                    )
                {
                    return Ok(None);
                }
                let dest_frontier_range = crate::engine::custody::frontier_place_range(
                    &self.live_affine_frontier,
                    *destination,
                );
                match dest_frontier_range.len() {
                    0 => {}
                    1 => {
                        let entry =
                            &self.live_affine_frontier.as_slice()[dest_frontier_range.start];
                        if !entry.path.is_empty()
                            || entry.structural_type != *expected_destination_type
                        {
                            return Ok(None);
                        }
                    }
                    2.. => return Ok(None),
                }
                let source_frontier_idx = if *source_is_affine {
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *source,
                    );
                    if range.len() != 1 {
                        return Ok(None);
                    }
                    let entry = &self.live_affine_frontier.as_slice()[range.start];
                    if !entry.path.is_empty() || entry.structural_type != *expected_source_type {
                        return Ok(None);
                    }
                    Some(range.start)
                } else if !crate::engine::custody::frontier_place_range(
                    &self.live_affine_frontier,
                    *source,
                )
                .is_empty()
                {
                    return Ok(None);
                } else {
                    None
                };
                let source_root = StructuralRuntimePlace::from(source_val);
                let mut target_path = Vec::with_capacity(dest_val.path.len() + steps.len());
                target_path.extend_from_slice(&dest_val.path);
                for step in steps.iter() {
                    match *step {
                        FastStorePathStep::Field(identity) => {
                            target_path.push(StructuralPathSegment::Field(identity));
                        }
                        FastStorePathStep::FixedIndex(index) => {
                            target_path.push(StructuralPathSegment::FixedIndex(index));
                        }
                        FastStorePathStep::RuntimeIndex {
                            index_slot,
                            array_len,
                        } => {
                            let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
                                self.values.get_dense(index_slot)
                            else {
                                return Ok(None);
                            };
                            let element_index = match *raw_idx {
                                IntegerValue::Unsigned(unsigned_index) => {
                                    let Ok(index) = u64::try_from(unsigned_index) else {
                                        return Ok(None);
                                    };
                                    index
                                }
                                IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                                    let Ok(index) = u64::try_from(signed_index) else {
                                        return Ok(None);
                                    };
                                    index
                                }
                                IntegerValue::Signed(_) => return Ok(None),
                            };
                            if element_index >= array_len {
                                return Ok(None);
                            }
                            target_path.push(StructuralPathSegment::FixedIndex(element_index));
                        }
                    }
                }
                let target_place = StructuralRuntimePlace {
                    opaque_identity: dest_val.opaque_identity,
                    path: target_path,
                };
                let mut relocated_cases = Vec::new();
                for (key, case_contents) in
                    crate::storage::structural_storage::cells(&self.structural_cases, &source_root)
                {
                    let mut new_path = Vec::with_capacity(target_place.path.len() + key.path.len());
                    new_path.extend_from_slice(&target_place.path);
                    new_path.extend_from_slice(&key.path);
                    relocated_cases.push((
                        StructuralRuntimePlace {
                            opaque_identity: target_place.opaque_identity,
                            path: new_path,
                        },
                        *case_contents,
                    ));
                }
                let mut relocated_fields = Vec::new();
                for (key, cell) in crate::storage::structural_storage::cells(
                    &self.structural_scalar_fields,
                    &source_root,
                ) {
                    let crate::storage::scalar_storage::ScalarCell::Local(val) = cell else {
                        return Ok(None);
                    };
                    let mut new_path =
                        Vec::with_capacity(target_place.path.len() + key.parent.path.len());
                    new_path.extend_from_slice(&target_place.path);
                    new_path.extend_from_slice(&key.parent.path);
                    relocated_fields.push((
                        StructuralScalarRuntimeField {
                            parent: StructuralRuntimePlace {
                                opaque_identity: target_place.opaque_identity,
                                path: new_path,
                            },
                            namespace: key.namespace,
                            field: key.field,
                        },
                        val.clone(),
                    ));
                }
                if relocated_cases.is_empty() && relocated_fields.is_empty() {
                    return Ok(None);
                }
                let array_retirement = if !self.array_initialization.rows.is_empty() {
                    Some(self.array_initialization.prepare_retirement(
                        &self.structural_types(),
                        self.account.as_ref(),
                        &target_place,
                    )?)
                } else {
                    None
                };
                let mut budget =
                    self.reserve_cell_budget(relocated_cases.len() + relocated_fields.len())?;
                self.structural_scalar_fields.prune(&target_place);
                crate::storage::structural_storage::prune_rows(
                    &mut self.structural_cases,
                    &target_place,
                );
                self.structural_primitive_storage.prune(&target_place);
                if let Some(retirement) = array_retirement {
                    self.array_initialization.retire(retirement)?;
                }
                for (place_key, case_contents) in relocated_cases {
                    self.structural_cases
                        .insert_funded(place_key, case_contents, &mut budget)?;
                }
                for (field_key, val) in relocated_fields {
                    self.structural_scalar_fields
                        .insert_funded(field_key, val, &mut budget)?;
                }
                if let Some(index) = source_frontier_idx {
                    self.live_affine_frontier.remove_range(index..index + 1);
                    self.structural_values.remove(source);
                    crate::storage::structural_storage::prune_rows(
                        &mut self.structural_cases,
                        &source_root,
                    );
                    self.structural_scalar_fields.prune(&source_root);
                }
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::Generic => Ok(None),
        }
    }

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
        terminator: &Terminator,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if !self.linear_homes.is_empty() {
            return Ok(None);
        }
        if !self.preflight_fast_cleanups(&edge.cleanup_actions, edge.records_retired_homes) {
            return Ok(None);
        }
        // Check that neither `retire_places` nor `rebind_places` conflicts with
        // live affine discards or live claims (unrelated affine locals in the
        // frame stay untouched on the fast edge!).
        if !self.live_affine_frontier.is_empty() {
            if !edge.retire_places.is_empty()
                && self.live_affine_frontier.iter().any(|entry| {
                    Self::sorted_places_contains(&edge.retire_places, entry.place)
                        && !edge.cleanup_actions.iter().any(|action| {
                            matches!(action, FastCleanupAction::DiscardRoot(p) if *p == entry.place)
                        })
                        && !edge.rebind_places.iter().any(|rebind| {
                            rebind.kind.is_affine_owned() && rebind.arg_place == entry.place
                        })
                })
            {
                return Ok(None);
            }
            for rebind in edge.rebind_places.iter() {
                let param_is_retired_by_move =
                    rebind.kind.is_affine_owned() && rebind.arg_place == rebind.param_place;
                let param_is_cleaned = edge.cleanup_actions.iter().any(|action| {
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
            if !edge.retire_places.is_empty()
                && self.live_claims.values().any(|claim| {
                    claim
                        .place
                        .is_some_and(|p| Self::sorted_places_contains(&edge.retire_places, p))
                })
            {
                return Ok(None);
            }
            if edge.rebind_places.iter().any(|rebind| {
                crate::engine::custody::place_is_claimed(&self.live_claims, rebind.param_place)
            }) {
                return Ok(None);
            }
        }
        let needs_retire = self.has_live_retire_place(&edge.retire_places);
        if needs_retire
            && (edge.retire_has_primitive_locals
                || !self.access_view_occurrences.is_empty()
                || !self.scalar_array_values.is_empty()
                || !self.aggregate_argument_backings.is_empty()
                || !self.primitive_loan_values.is_empty()
                || (self.may_have_descriptor_cells()
                    && edge.retire_places.iter().any(|place| {
                        self.structural_values
                            .get(place)
                            .is_some_and(|val| self.needs_descriptor_retirement(val))
                    })))
        {
            return Ok(None);
        }
        if !edge.rebind_places.is_empty()
            && ((self.may_have_descriptor_cells()
                && edge.rebind_places.iter().any(|rebind| {
                    rebind.arg_place != rebind.param_place
                        && self
                            .structural_values
                            .get(&rebind.param_place)
                            .is_some_and(|val| self.needs_descriptor_retirement(val))
                }))
                || (!self.scalar_array_values.is_empty()
                    && edge
                        .rebind_places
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
        let has_cleanups = !edge.cleanup_actions.is_empty();
        let has_affine_owned_move = edge
            .rebind_places
            .iter()
            .any(|rebind| rebind.kind.is_affine_owned());
        let mut rebind_cells = 0usize;
        if edge.rebind_places.len() == 1 {
            let rebind = &edge.rebind_places[0];
            let Some(binding) = self.fast_borrowed_binding(
                rebind.arg_place,
                rebind.expected_type,
                &rebind.required_qualifications,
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
        } else if edge.rebind_places.len() <= 4 && !edge.rebind_places.is_empty() {
            for (slot_out, rebind) in inline_rebinds[..edge.rebind_places.len()]
                .iter_mut()
                .zip(edge.rebind_places.iter())
            {
                let Some(binding) = self.fast_borrowed_binding(
                    rebind.arg_place,
                    rebind.expected_type,
                    &rebind.required_qualifications,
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
            inline_rebind_count = edge.rebind_places.len();
        } else if !edge.rebind_places.is_empty() {
            multi_rebind.reserve(edge.rebind_places.len());
            for rebind in edge.rebind_places.iter() {
                let Some(binding) = self.fast_borrowed_binding(
                    rebind.arg_place,
                    rebind.expected_type,
                    &rebind.required_qualifications,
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
            edge.arg_slots
                .iter()
                .zip(edge.param_slots.iter())
                .filter(|&(&arg_slot, &(param_slot, _))| {
                    (edge.has_self_rebind || arg_slot != param_slot)
                        && !self.values.is_dense_occupied(param_slot)
                })
                .count()
        } else {
            0
        };
        let mut budget;
        if edge.arg_slots.is_empty() {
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
            for (&arg_slot, &(_, expected_ty)) in edge.arg_slots.iter().zip(edge.param_slots.iter())
            {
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
            for (&arg_slot, &(param_slot, _)) in edge.arg_slots.iter().zip(edge.param_slots.iter())
            {
                if arg_slot != param_slot {
                    let val = self
                        .values
                        .get_dense(arg_slot)
                        .expect("validated dense argument slot before meter charge")
                        .clone();
                    self.values.set_dense_funded(param_slot, val, &mut budget)?;
                }
            }
        } else if edge.arg_slots.len() <= 8 {
            let mut inline: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
            for (slot_out, (&arg_slot, &(_, expected_ty))) in inline[..edge.arg_slots.len()]
                .iter_mut()
                .zip(edge.arg_slots.iter().zip(edge.param_slots.iter()))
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
            for ((param_slot, _), slot_in) in edge
                .param_slots
                .iter()
                .zip(inline[..edge.arg_slots.len()].iter_mut())
            {
                if let Some(val) = slot_in.take() {
                    self.values
                        .set_dense_funded(*param_slot, val, &mut budget)?;
                }
            }
        } else {
            let mut staged = Vec::with_capacity(edge.arg_slots.len());
            for (&arg_slot, &(_, expected_ty)) in edge.arg_slots.iter().zip(edge.param_slots.iter())
            {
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
            for ((param_slot, _), val) in edge.param_slots.iter().zip(staged) {
                self.values
                    .set_dense_funded(*param_slot, val, &mut budget)?;
            }
        }
        self.commit_fast_cleanups(&edge.cleanup_actions);
        if has_affine_owned_move {
            for rebind in edge.rebind_places.iter() {
                if rebind.kind.is_affine_owned()
                    && (edge.rebind_places.len() > 1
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
            if self.structural_values.len() < edge.retire_places.len() {
                let last_index = edge.retire_places.len() - 1;
                let first_retire = edge.retire_places[0];
                let last_retire = edge.retire_places[last_index];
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
                    (offset < last_index && edge.retire_places[offset] == place)
                        || edge.retire_places[1..last_index]
                            .binary_search(&place)
                            .is_ok()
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
                for &place in edge.retire_places.iter() {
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
