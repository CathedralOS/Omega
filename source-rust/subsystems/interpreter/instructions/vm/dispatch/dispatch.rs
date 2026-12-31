// Fast-VM bytecode interpreter dispatch entry point.
//
// Room layout:
// - `dispatch.rs`: scalar ops, cell-budget helper, and exhaustive `CompiledOp` dispatch.
// - `calls.rs`: pure-scalar and borrowed-structural call dispatch.
// - `records_and_descriptors.rs`: scalar records, descriptors, and byte-sequence subslices.
// - `fields_and_views.rs`: lengths, reads, field/array accesses, scalar cases, inline stores.
// - `edges_and_returns.rs`: fast successor edges, cleanups, and returns.

mod calls;
mod edges_and_returns;
mod fields_and_views;
mod records_and_descriptors;

use super::*;

#[inline(always)]
pub(super) fn integer_types_equal(left: IntegerType, right: IntegerType) -> bool {
    let left_tag = left.fast_fixed_tag();
    if left_tag != 0 {
        left_tag == right.fast_fixed_tag()
    } else {
        integer_types_equal_cold(left, right)
    }
}

#[inline(always)]
pub(super) fn fast_int_belongs_to_type(
    scalar_type: IntegerType,
    value: IntegerValue,
    full_value: &TerminalScalarValue,
) -> bool {
    match (scalar_type.fast_fixed_tag(), value) {
        (32, IntegerValue::Signed(raw)) => {
            raw >= i128::from(i32::MIN) && raw <= i128::from(i32::MAX)
        }
        (64, IntegerValue::Signed(raw)) => {
            raw >= i128::from(i64::MIN) && raw <= i128::from(i64::MAX)
        }
        (0x1_0040, IntegerValue::Unsigned(raw)) => raw <= u128::from(u64::MAX),
        (0x1_0020, IntegerValue::Unsigned(raw)) => raw <= u128::from(u32::MAX),
        (0x1_0008, IntegerValue::Unsigned(raw)) => raw <= u128::from(u8::MAX),
        _ => terminal_scalar_belongs_to_type(full_value),
    }
}

#[cold]
#[inline(never)]
fn integer_types_equal_cold(left: IntegerType, right: IntegerType) -> bool {
    left == right
}

// Temporary operands never belong to a suspended frame. Stack in reverse
// source order so committing in declaration order moves each value once.
#[derive(Default)]
pub(crate) struct DispatchScratch {
    pub(crate) scalars: arena::IdTable<ValueId, TerminalScalarValue>,
    pub(crate) arrivals: crate::storage::scalar_slots::SparseScalarBindings,
    borrowed: arena::IdTable<PlaceId, calls::FastBorrowedValue>,
}

impl DispatchScratch {
    #[inline]
    fn reset(&mut self) {
        while self.scalars.pop().is_some() {}
        while self.borrowed.pop().is_some() {}
    }
}

impl TerminalExecution<'_> {
    // Reset on success, rejection, trap and meter yield alike.
    #[inline]
    fn with_scratch<Output>(&mut self, execute: impl FnOnce(&mut Self) -> Output) -> Output {
        let output = execute(self);
        self.scratch.reset();
        output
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
    fn dense_value_id(slot: usize) -> ValueId {
        ValueId::new((slot as u64) + 1).expect("dense scalar slot is 0-based")
    }

    #[cold]
    #[inline(never)]
    fn exec_int_cmp_cold(
        &mut self,
        width: semantic_vocabulary::BooleanWidth,
        comparison: FastIntCmpOp,
        destination_slot: usize,
        left_operand_slot: usize,
        right_operand_slot: usize,
    ) -> Result<(), TerminalInterpretError> {
        let left = self.values.get_dense(left_operand_slot).ok_or_else(|| {
            TerminalInterpretError::VerifiedValueMissing(Self::dense_value_id(left_operand_slot))
        })?;
        let right = self.values.get_dense(right_operand_slot).ok_or_else(|| {
            TerminalInterpretError::VerifiedValueMissing(Self::dense_value_id(right_operand_slot))
        })?;
        let ordering =
            crate::engine::scalar_operations::integer::compare_integer_values(left, right)?;
        let comparison_result = match comparison {
            FastIntCmpOp::Eq => ordering.is_eq(),
            FastIntCmpOp::Lt => ordering.is_lt(),
            FastIntCmpOp::Le => !ordering.is_gt(),
        };
        self.values
            .set_dense_bool_fast(destination_slot, comparison_result, width)?;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn exec_int_cast_cold(
        &mut self,
        exact: bool,
        dst: usize,
        src: usize,
        dst_ty: IntegerType,
        obligation: Option<ObligationId>,
    ) -> Result<(), TerminalInterpretError> {
        let operand = self.values.get_dense(src).ok_or_else(|| {
            TerminalInterpretError::VerifiedValueMissing(Self::dense_value_id(src))
        })?;
        let value =
            crate::engine::scalar_operations::integer::try_integer_cast(!exact, dst_ty, operand)?
                .ok_or_else(|| Self::scalar_obligation_error(obligation))?;
        self.values.set_dense_discard(dst, value)?;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn exec_int_binop_cold(
        &mut self,
        op: FastIntBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
        ty: IntegerType,
        obligation: Option<ObligationId>,
    ) -> Result<(), TerminalInterpretError> {
        let left = self.values.get_dense(lhs).ok_or_else(|| {
            TerminalInterpretError::VerifiedValueMissing(Self::dense_value_id(lhs))
        })?;
        let right = self.values.get_dense(rhs).ok_or_else(|| {
            TerminalInterpretError::VerifiedValueMissing(Self::dense_value_id(rhs))
        })?;
        let value = crate::engine::scalar_operations::integer::eval_integer_binop(
            op, ty, obligation, left, right,
        )?;
        self.values.set_dense_discard(dst, value)?;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn exec_int_bit_not_cold(
        &mut self,
        dst: usize,
        src: usize,
        ty: IntegerType,
    ) -> Result<(), TerminalInterpretError> {
        let operand = self.values.get_dense(src).ok_or_else(|| {
            TerminalInterpretError::VerifiedValueMissing(Self::dense_value_id(src))
        })?;
        let value = crate::engine::scalar_operations::integer::bitwise_not(ty, operand)?;
        self.values.set_dense_discard(dst, value)?;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn invalid_bool_operand(&self, slot: usize) -> TerminalInterpretError {
        match self.values.get_dense(slot) {
            None => TerminalInterpretError::VerifiedValueMissing(Self::dense_value_id(slot)),
            Some(_) => malformed(),
        }
    }

    #[cold]
    #[inline(never)]
    fn scalar_obligation_error(obligation: Option<ObligationId>) -> TerminalInterpretError {
        match obligation {
            Some(ob) => TerminalInterpretError::ScalarObligationViolated { obligation: ob },
            None => malformed(),
        }
    }

    /// Executes any of the 11 hot straight-line opcodes (`>99%` of dynamic VM
    /// execution) to completion with zero fallback bailouts to another loop:
    /// compact inline fast paths execute in registers while wide integers,
    /// host addresses, missing values, and non-local structural storage route
    /// directly to outlined `#[cold] #[inline(never)]` handlers.
    ///
    /// Returns `Ok(true)` when the opcode was a hot op and completed cleanly, or
    /// `Ok(false)` when it belongs to the outlined cold compiled-op dispatcher.
    #[inline(always)]
    pub(crate) fn execute_hot_compiled_op(
        &mut self,
        compiled_op: &CompiledOp,
        original_op: crate::embedding::program::body_view::LazyOperation<'_>,
        plain_env_clean: &mut bool,
        verified_place: &mut Option<(PlaceId, StructuralTypeId, u64)>,
    ) -> Result<bool, TerminalInterpretError> {
        match compiled_op {
            CompiledOp::IntegerConstant {
                dst,
                scalar_type,
                value,
            } => {
                self.values.set_dense_int_fast(*dst, *scalar_type, *value)?;
                Ok(true)
            }
            CompiledOp::FastRecordFieldRead {
                dst,
                source,
                expected_type,
                field,
                scalar_type,
            } => {
                self.exec_fast_record_field_read(
                    dst,
                    source,
                    expected_type,
                    field,
                    scalar_type,
                    original_op,
                    plain_env_clean,
                    verified_place,
                )?;
                Ok(true)
            }
            CompiledOp::IntCmp {
                width,
                op: comparison,
                dst: destination_slot,
                lhs: left_operand_slot,
                rhs: right_operand_slot,
            } => {
                if let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: left_scalar_type,
                        value: left_integer,
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: right_scalar_type,
                        value: right_integer,
                    }),
                ) = (
                    self.values.get_dense(*left_operand_slot),
                    self.values.get_dense(*right_operand_slot),
                ) && integer_types_equal(*left_scalar_type, *right_scalar_type)
                {
                    let comparison_result = match (*left_integer, *right_integer) {
                        (IntegerValue::Signed(left_value), IntegerValue::Signed(right_value)) => {
                            match comparison {
                                FastIntCmpOp::Eq => left_value == right_value,
                                FastIntCmpOp::Lt => left_value < right_value,
                                FastIntCmpOp::Le => left_value <= right_value,
                            }
                        }
                        (
                            IntegerValue::Unsigned(left_value),
                            IntegerValue::Unsigned(right_value),
                        ) => match comparison {
                            FastIntCmpOp::Eq => left_value == right_value,
                            FastIntCmpOp::Lt => left_value < right_value,
                            FastIntCmpOp::Le => left_value <= right_value,
                        },
                        _ => return Err(malformed()),
                    };
                    self.values.set_dense_bool_fast(
                        *destination_slot,
                        comparison_result,
                        *width,
                    )?;
                    return Ok(true);
                }
                self.exec_int_cmp_cold(
                    *width,
                    *comparison,
                    *destination_slot,
                    *left_operand_slot,
                    *right_operand_slot,
                )?;
                Ok(true)
            }
            CompiledOp::IntBinOp {
                op,
                dst,
                lhs,
                rhs,
                ty,
                obligation,
            } => {
                if let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: lt,
                        value: lv,
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: rt,
                        value: rv,
                    }),
                ) = (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                {
                    let (lt, lv, rt, rv) = (*lt, *lv, *rt, *rv);
                    let target_tag = ty.fast_fixed_tag();
                    if target_tag != 0
                        && lt.fast_fixed_tag() == target_tag
                        && rt.fast_fixed_tag() == target_tag
                    {
                        if target_tag == 32
                            && let (IntegerValue::Signed(left_raw), IntegerValue::Signed(right_raw)) =
                                (lv, rv)
                            && let (Ok(left_i32), Ok(right_i32)) =
                                (i32::try_from(left_raw), i32::try_from(right_raw))
                        {
                            let fast_i32 = match op {
                                FastIntBinOp::ExactAdd => Some(left_i32.checked_add(right_i32)),
                                FastIntBinOp::ExactSub => Some(left_i32.checked_sub(right_i32)),
                                FastIntBinOp::ExactMul => Some(left_i32.checked_mul(right_i32)),
                                FastIntBinOp::ExactDiv => Some(left_i32.checked_div(right_i32)),
                                FastIntBinOp::ExactRem => Some(left_i32.checked_rem(right_i32)),
                                FastIntBinOp::WrappingAdd => {
                                    Some(Some(left_i32.wrapping_add(right_i32)))
                                }
                                FastIntBinOp::WrappingSub => {
                                    Some(Some(left_i32.wrapping_sub(right_i32)))
                                }
                                FastIntBinOp::WrappingMul => {
                                    Some(Some(left_i32.wrapping_mul(right_i32)))
                                }
                                FastIntBinOp::SatAdd => {
                                    Some(Some(left_i32.saturating_add(right_i32)))
                                }
                                FastIntBinOp::SatSub => {
                                    Some(Some(left_i32.saturating_sub(right_i32)))
                                }
                                FastIntBinOp::SatMul => {
                                    Some(Some(left_i32.saturating_mul(right_i32)))
                                }
                                FastIntBinOp::BitAnd => Some(Some(left_i32 & right_i32)),
                                FastIntBinOp::BitOr => Some(Some(left_i32 | right_i32)),
                                FastIntBinOp::BitXor => Some(Some(left_i32 ^ right_i32)),
                                FastIntBinOp::ExactShr => Some(
                                    (0..32)
                                        .contains(&right_i32)
                                        .then(|| left_i32 >> (right_i32 as u32)),
                                ),
                                FastIntBinOp::ExactShl => Some(if (0..32).contains(&right_i32) {
                                    let shift = right_i32 as u32;
                                    (left_i32 >= (i32::MIN >> shift)
                                        && left_i32 <= (i32::MAX >> shift))
                                        .then(|| left_i32.wrapping_shl(shift))
                                } else {
                                    None
                                }),
                                FastIntBinOp::WrapShr if (0..32).contains(&right_i32) => {
                                    Some(Some(left_i32 >> (right_i32 as u32)))
                                }
                                FastIntBinOp::WrapShl if (0..32).contains(&right_i32) => {
                                    Some(Some(left_i32.wrapping_shl(right_i32 as u32)))
                                }
                                FastIntBinOp::WrapShl
                                | FastIntBinOp::WrapShr
                                | FastIntBinOp::WrappingDiv
                                | FastIntBinOp::WrappingRem
                                | FastIntBinOp::SatDiv
                                | FastIntBinOp::SatRem => None,
                            };
                            if let Some(outcome) = fast_i32 {
                                let Some(v) = outcome else {
                                    return Err(Self::scalar_obligation_error(*obligation));
                                };
                                self.values.set_dense_int_fast(
                                    *dst,
                                    *ty,
                                    IntegerValue::Signed(i128::from(v)),
                                )?;
                                return Ok(true);
                            }
                        } else if target_tag == 64
                            && let (IntegerValue::Signed(left_raw), IntegerValue::Signed(right_raw)) =
                                (lv, rv)
                            && let (Ok(left_i64), Ok(right_i64)) =
                                (i64::try_from(left_raw), i64::try_from(right_raw))
                        {
                            let fast_i64 = match op {
                                FastIntBinOp::ExactAdd => Some(left_i64.checked_add(right_i64)),
                                FastIntBinOp::ExactSub => Some(left_i64.checked_sub(right_i64)),
                                FastIntBinOp::ExactMul => Some(left_i64.checked_mul(right_i64)),
                                FastIntBinOp::ExactDiv => Some(left_i64.checked_div(right_i64)),
                                FastIntBinOp::ExactRem => Some(left_i64.checked_rem(right_i64)),
                                FastIntBinOp::WrappingAdd => {
                                    Some(Some(left_i64.wrapping_add(right_i64)))
                                }
                                FastIntBinOp::WrappingSub => {
                                    Some(Some(left_i64.wrapping_sub(right_i64)))
                                }
                                FastIntBinOp::WrappingMul => {
                                    Some(Some(left_i64.wrapping_mul(right_i64)))
                                }
                                FastIntBinOp::BitAnd => Some(Some(left_i64 & right_i64)),
                                FastIntBinOp::BitOr => Some(Some(left_i64 | right_i64)),
                                FastIntBinOp::BitXor => Some(Some(left_i64 ^ right_i64)),
                                FastIntBinOp::ExactShr => Some(
                                    (0..64)
                                        .contains(&right_i64)
                                        .then(|| left_i64 >> (right_i64 as u32)),
                                ),
                                FastIntBinOp::ExactShl => Some(if (0..64).contains(&right_i64) {
                                    let shift = right_i64 as u32;
                                    (left_i64 >= (i64::MIN >> shift)
                                        && left_i64 <= (i64::MAX >> shift))
                                        .then(|| left_i64.wrapping_shl(shift))
                                } else {
                                    None
                                }),
                                FastIntBinOp::WrapShr
                                | FastIntBinOp::WrapShl
                                | FastIntBinOp::WrappingDiv
                                | FastIntBinOp::WrappingRem
                                | FastIntBinOp::SatDiv
                                | FastIntBinOp::SatRem
                                | FastIntBinOp::SatAdd
                                | FastIntBinOp::SatSub
                                | FastIntBinOp::SatMul => None,
                            };
                            if let Some(outcome) = fast_i64 {
                                let Some(v) = outcome else {
                                    return Err(Self::scalar_obligation_error(*obligation));
                                };
                                self.values.set_dense_int_fast(
                                    *dst,
                                    *ty,
                                    IntegerValue::Signed(i128::from(v)),
                                )?;
                                return Ok(true);
                            }
                        } else if target_tag == 0x1_0040
                            && let (
                                IntegerValue::Unsigned(left_raw),
                                IntegerValue::Unsigned(right_raw),
                            ) = (lv, rv)
                            && let (Ok(left_u64), Ok(right_u64)) =
                                (u64::try_from(left_raw), u64::try_from(right_raw))
                        {
                            let fast_u64 = match op {
                                FastIntBinOp::ExactAdd => Some(left_u64.checked_add(right_u64)),
                                FastIntBinOp::ExactSub => Some(left_u64.checked_sub(right_u64)),
                                FastIntBinOp::ExactMul => Some(left_u64.checked_mul(right_u64)),
                                FastIntBinOp::ExactDiv => Some(left_u64.checked_div(right_u64)),
                                FastIntBinOp::ExactRem => Some(left_u64.checked_rem(right_u64)),
                                FastIntBinOp::WrappingAdd => {
                                    Some(Some(left_u64.wrapping_add(right_u64)))
                                }
                                FastIntBinOp::WrappingSub => {
                                    Some(Some(left_u64.wrapping_sub(right_u64)))
                                }
                                FastIntBinOp::WrappingMul => {
                                    Some(Some(left_u64.wrapping_mul(right_u64)))
                                }
                                FastIntBinOp::BitAnd => Some(Some(left_u64 & right_u64)),
                                FastIntBinOp::BitOr => Some(Some(left_u64 | right_u64)),
                                FastIntBinOp::BitXor => Some(Some(left_u64 ^ right_u64)),
                                FastIntBinOp::ExactShr => {
                                    Some((right_u64 < 64).then(|| left_u64 >> (right_u64 as u32)))
                                }
                                FastIntBinOp::ExactShl => Some(if right_u64 < 64 {
                                    let shift = right_u64 as u32;
                                    (left_u64 <= (u64::MAX >> shift))
                                        .then(|| left_u64.wrapping_shl(shift))
                                } else {
                                    None
                                }),
                                FastIntBinOp::WrapShr
                                | FastIntBinOp::WrapShl
                                | FastIntBinOp::WrappingDiv
                                | FastIntBinOp::WrappingRem
                                | FastIntBinOp::SatDiv
                                | FastIntBinOp::SatRem
                                | FastIntBinOp::SatAdd
                                | FastIntBinOp::SatSub
                                | FastIntBinOp::SatMul => None,
                            };
                            if let Some(outcome) = fast_u64 {
                                let Some(v) = outcome else {
                                    return Err(Self::scalar_obligation_error(*obligation));
                                };
                                self.values.set_dense_int_fast(
                                    *dst,
                                    *ty,
                                    IntegerValue::Unsigned(u128::from(v)),
                                )?;
                                return Ok(true);
                            }
                        }
                    }
                }
                self.exec_int_binop_cold(*op, *dst, *lhs, *rhs, *ty, *obligation)?;
                Ok(true)
            }
            CompiledOp::FastRecordFieldStore {
                destination,
                expected_type,
                path,
                field,
                value_slot,
                scalar_type,
            } => {
                self.exec_fast_record_field_store(
                    destination,
                    expected_type,
                    path,
                    field,
                    value_slot,
                    scalar_type,
                    original_op,
                    plain_env_clean,
                    verified_place,
                )?;
                Ok(true)
            }
            CompiledOp::IntCast {
                exact,
                dst,
                src,
                dst_ty,
                obligation,
            } => {
                if let Some(TerminalScalarValue::Integer {
                    scalar_type: st,
                    value: sv,
                }) = self.values.get_dense(*src)
                {
                    let (st, sv) = (*st, *sv);
                    let src_tag = st.fast_fixed_tag();
                    let dst_tag = dst_ty.fast_fixed_tag();
                    if src_tag != 0 && dst_tag != 0 {
                        let fast = match (src_tag, dst_tag, sv) {
                            (32, 0x1_0040, IntegerValue::Signed(raw)) if *exact => {
                                Some((raw >= 0).then_some(IntegerValue::Unsigned(raw as u128)))
                            }
                            (32, 64, IntegerValue::Signed(raw)) => {
                                Some(Some(IntegerValue::Signed(raw)))
                            }
                            (0x1_0040, 32, IntegerValue::Unsigned(raw)) if *exact => Some(
                                (raw <= i32::MAX as u128)
                                    .then_some(IntegerValue::Signed(raw as i128)),
                            ),
                            (32, 0x1_0020, IntegerValue::Signed(raw)) if *exact => {
                                Some((raw >= 0).then_some(IntegerValue::Unsigned(raw as u128)))
                            }
                            _ => None,
                        };
                        if let Some(outcome) = fast {
                            let Some(value) = outcome else {
                                return Err(Self::scalar_obligation_error(*obligation));
                            };
                            self.values.set_dense_int_fast(*dst, *dst_ty, value)?;
                            return Ok(true);
                        }
                    }
                }
                self.exec_int_cast_cold(*exact, *dst, *src, *dst_ty, *obligation)?;
                Ok(true)
            }
            CompiledOp::FastFixedArrayRead {
                dst,
                source,
                expected_type,
                field_identity,
                index_slot,
                array_len,
                scalar_type,
            } => {
                self.exec_fast_fixed_array_read(
                    fields_and_views::FastFixedArrayReadOp {
                        dst: *dst,
                        source: *source,
                        expected_type: *expected_type,
                        field_identity: *field_identity,
                        index_slot: *index_slot,
                        array_len: *array_len,
                        scalar_type,
                    },
                    original_op,
                    plain_env_clean,
                    verified_place,
                )?;
                Ok(true)
            }
            CompiledOp::FastFixedArrayStore {
                destination,
                expected_type,
                field_identity,
                index_slot,
                value_slot,
                array_len,
                scalar_type,
            } => {
                self.exec_fast_fixed_array_store(
                    fields_and_views::FastFixedArrayStoreOp {
                        destination: *destination,
                        expected_type: *expected_type,
                        field_identity: *field_identity,
                        index_slot: *index_slot,
                        value_slot: *value_slot,
                        array_len: *array_len,
                        scalar_type,
                    },
                    original_op,
                    plain_env_clean,
                    verified_place,
                )?;
                Ok(true)
            }
            CompiledOp::BooleanConstant { width, dst, value } => {
                self.values.set_dense_bool_fast(*dst, *value, *width)?;
                Ok(true)
            }
            CompiledOp::BoolNot { width, dst, src } => {
                let Some(v) = self
                    .values
                    .get_dense(*src)
                    .and_then(TerminalScalarValue::boolean_value)
                else {
                    return Err(self.invalid_bool_operand(*src));
                };
                let negated = !v;
                self.values.set_dense_bool_fast(*dst, negated, *width)?;
                Ok(true)
            }
            CompiledOp::BoolEq {
                width,
                dst,
                lhs,
                rhs,
            } => {
                let Some(l) = self
                    .values
                    .get_dense(*lhs)
                    .and_then(TerminalScalarValue::boolean_value)
                else {
                    return Err(self.invalid_bool_operand(*lhs));
                };
                let Some(r) = self
                    .values
                    .get_dense(*rhs)
                    .and_then(TerminalScalarValue::boolean_value)
                else {
                    return Err(self.invalid_bool_operand(*rhs));
                };
                let equal = l == r;
                self.values.set_dense_bool_fast(*dst, equal, *width)?;
                Ok(true)
            }
            CompiledOp::IntBitNot { .. }
            | CompiledOp::FastEstablishPrimitiveLocal { .. }
            | CompiledOp::FastEstablishScalarArray { .. }
            | CompiledOp::PureScalarCall { .. }
            | CompiledOp::FastBorrowedCall { .. }
            | CompiledOp::FastEstablishScalarRecord { .. }
            | CompiledOp::FastSharedDescriptorCopy { .. }
            | CompiledOp::FastCopyScalarRecord { .. }
            | CompiledOp::FastStoreScalarRecord { .. }
            | CompiledOp::FastByteSequenceSubslice { .. }
            | CompiledOp::FastEstablishStructuralLocal { .. }
            | CompiledOp::FastReleaseDescriptor { .. }
            | CompiledOp::FastByteSequenceLength { .. }
            | CompiledOp::FastByteSequenceRead { .. }
            | CompiledOp::FastElementViewLength { .. }
            | CompiledOp::FastEstablishScalarCase { .. }
            | CompiledOp::FastStorePlainInline { .. }
            | CompiledOp::FastEstablishZeroed { .. }
            | CompiledOp::FastEstablishPlainCase { .. }
            | CompiledOp::FastEstablishPlainRecord { .. }
            | CompiledOp::FastMovePlainValue { .. }
            | CompiledOp::FastCopyPlainInline { .. }
            | CompiledOp::Cold => Ok(false),
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn try_execute_cold_compiled_op(
        &mut self,
        compiled_op: &CompiledOp,
        pools: &CompiledMachinePools,
        program: &AdmittedTerminalProgram<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        match compiled_op {
            CompiledOp::IntegerConstant { .. }
            | CompiledOp::BooleanConstant { .. }
            | CompiledOp::BoolNot { .. }
            | CompiledOp::BoolEq { .. }
            | CompiledOp::IntCmp { .. }
            | CompiledOp::IntCast { .. }
            | CompiledOp::IntBinOp { .. }
            | CompiledOp::FastRecordFieldRead { .. }
            | CompiledOp::FastRecordFieldStore { .. }
            | CompiledOp::FastFixedArrayRead { .. }
            | CompiledOp::FastFixedArrayStore { .. } => unreachable!(),
            CompiledOp::IntBitNot { dst, src, ty } => {
                if let Some(TerminalScalarValue::Integer {
                    scalar_type: source_type,
                    value: scalar_value,
                }) = self.values.get_dense(*src)
                    && *source_type == *ty
                    && let Some(inverted_value) = ty.bitwise_not(*scalar_value)
                {
                    self.values.set_dense_int_fast(*dst, *ty, inverted_value)?;
                    return Ok(Some(OperationFlow::Advance));
                }
                self.exec_int_bit_not_cold(*dst, *src, *ty)?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastEstablishPrimitiveLocal {
                place,
                structural_type,
                value_slot,
                scalar_type,
            } => self.exec_fast_establish_primitive_local(
                *place,
                *structural_type,
                *value_slot,
                *scalar_type,
            ),
            CompiledOp::FastEstablishScalarArray {
                place,
                structural_type,
                scalar_type,
                element_slots,
            } => self.exec_fast_establish_scalar_array(
                *place,
                *structural_type,
                *scalar_type,
                element_slots.slice(&pools.slot_indices),
            ),

            CompiledOp::PureScalarCall {
                callee_idx,
                args,
                dst,
            } => self.exec_pure_scalar_call(
                *callee_idx,
                args.slice(&pools.slot_indices),
                *dst,
                program,
            ),
            CompiledOp::FastBorrowedCall {
                callee_idx,
                scalar_args,
                structural_args,
                dst,
            } => self.with_scratch(|execution| {
                execution.exec_fast_borrowed_call(
                    *callee_idx,
                    scalar_args.slice(&pools.slot_indices),
                    structural_args.slice(&pools.structural_args),
                    dst,
                    pools,
                    program,
                )
            }),
            CompiledOp::FastEstablishScalarRecord {
                place,
                structural_type,
                is_affine,
                fields,
            } => self.exec_fast_establish_scalar_record(
                place,
                structural_type,
                is_affine,
                fields.slice(&pools.record_fields),
            ),
            CompiledOp::FastSharedDescriptorCopy {
                source,
                expected_source_type,
                field,
                result_place,
                result_type,
                result_qualifications,
                is_affine,
                kind,
            } => self.exec_fast_shared_descriptor_copy(
                records_and_descriptors::FastSharedDescriptorCopyOp {
                    source: *source,
                    expected_source_type: *expected_source_type,
                    field: *field,
                    result_place: *result_place,
                    result_type: *result_type,
                    result_qualifications: result_qualifications.slice(&pools.domains),
                    is_affine: *is_affine,
                    kind: *kind,
                },
            ),
            CompiledOp::FastCopyScalarRecord {
                source,
                expected_source_type,
                parent_field,
                result_place,
                result_type,
                is_affine,
                fields,
            } => self.with_scratch(|execution| {
                execution.exec_fast_copy_scalar_record(
                    records_and_descriptors::FastCopyScalarRecordOp {
                        source: *source,
                        expected_source_type: *expected_source_type,
                        parent_field: *parent_field,
                        result_place: *result_place,
                        result_type: *result_type,
                        is_affine: *is_affine,
                        fields: fields.slice(&pools.field_ids),
                    },
                )
            }),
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
            } => self.with_scratch(|execution| {
                execution.exec_fast_store_scalar_record(
                    records_and_descriptors::FastStoreScalarRecordOp {
                        destination: *destination,
                        expected_destination_type: *expected_destination_type,
                        parent_field: *parent_field,
                        source: *source,
                        expected_source_type: *expected_source_type,
                        is_vacant: *is_vacant,
                        destination_is_affine: *destination_is_affine,
                        source_is_affine: *source_is_affine,
                        fields: fields.slice(&pools.field_ids),
                    },
                )
            }),
            CompiledOp::FastByteSequenceSubslice {
                source,
                expected_source_type,
                start_slot,
                end_slot,
                length_slot,
                result_place,
                result_type,
                is_affine,
            } => self.exec_fast_byte_sequence_subslice(
                records_and_descriptors::FastByteSequenceSubsliceOp {
                    source: *source,
                    expected_source_type: *expected_source_type,
                    start_slot: *start_slot,
                    end_slot: *end_slot,
                    length_slot: *length_slot,
                    result_place: *result_place,
                    result_type: *result_type,
                    is_affine: *is_affine,
                },
            ),
            CompiledOp::FastEstablishStructuralLocal {
                place,
                structural_type,
                is_affine,
            } => self.exec_fast_establish_structural_local(place, structural_type, is_affine),
            CompiledOp::FastReleaseDescriptor {
                source,
                expected_type,
                kind,
                owns_unrestricted,
                records_retired_home,
            } => self.exec_fast_release_descriptor(
                source,
                expected_type,
                kind,
                owns_unrestricted,
                records_retired_home,
            ),
            CompiledOp::FastByteSequenceLength {
                dst,
                source,
                expected_type,
            } => self.exec_fast_byte_sequence_length(dst, source, expected_type),
            CompiledOp::FastByteSequenceRead {
                dst,
                source,
                expected_type,
                index_slot,
                length_slot,
                result_int_type,
                width,
            } => self.exec_fast_byte_sequence_read(fields_and_views::FastByteSequenceReadOp {
                dst: *dst,
                source: *source,
                expected_type: *expected_type,
                index_slot: *index_slot,
                length_slot: *length_slot,
                result_int_type: *result_int_type,
                width: *width,
            }),
            CompiledOp::FastElementViewLength {
                dst,
                source,
                expected_type,
            } => self.exec_fast_element_view_length(dst, source, expected_type),

            CompiledOp::FastEstablishScalarCase {
                place,
                structural_type,
                result_case,
                is_affine,
                fields,
            } => self.exec_fast_establish_scalar_case(
                place,
                structural_type,
                result_case,
                is_affine,
                fields,
            ),
            CompiledOp::FastStorePlainInline {
                destination,
                expected_destination_type,
                steps,
                source,
                expected_source_type,
                is_vacant,
                source_is_affine,
            } => self.exec_fast_store_plain_inline(fields_and_views::FastStorePlainInlineOp {
                destination: *destination,
                expected_destination_type: *expected_destination_type,
                steps,
                source: *source,
                expected_source_type: *expected_source_type,
                is_vacant: *is_vacant,
                source_is_affine: *source_is_affine,
            }),
            CompiledOp::FastEstablishZeroed {
                place,
                structural_type,
                is_affine,
                plan,
            } => self.exec_fast_establish_zeroed(place, structural_type, is_affine, plan),
            CompiledOp::FastEstablishPlainCase {
                place,
                structural_type,
                result_case,
                is_affine,
                fields,
            } => self.execute_fast_establish_plain_aggregate(
                *place,
                *structural_type,
                Some(*result_case),
                *is_affine,
                fields,
            ),
            CompiledOp::FastEstablishPlainRecord {
                place,
                structural_type,
                is_affine,
                fields,
            } => self.execute_fast_establish_plain_aggregate(
                *place,
                *structural_type,
                None,
                *is_affine,
                fields,
            ),
            CompiledOp::FastMovePlainValue {
                source,
                target,
                structural_type,
            } => self.exec_fast_move_plain_value(source, *target, structural_type),
            CompiledOp::FastCopyPlainInline {
                source,
                expected_source_type,
                parent_field,
                result_place,
                result_type,
            } => self.exec_fast_copy_plain_inline(
                source,
                expected_source_type,
                parent_field,
                result_place,
                result_type,
            ),
            CompiledOp::Cold => Ok(None),
        }
    }
}
