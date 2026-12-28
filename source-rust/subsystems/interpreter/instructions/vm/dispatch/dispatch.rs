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

    /// Execute a pre-compiled fast-path operation. Returns `Ok(Some(flow))` if
    /// handled by the fast path, or `Ok(None)` to fall back to the general
    /// dispatcher (e.g. for `WideInteger`, `HostAddress`, zeroed overlays, etc.).
    #[inline]
    pub(crate) fn try_execute_compiled_op(
        &mut self,
        compiled_op: &CompiledOp,
        pools: &CompiledMachinePools,
        program: &AdmittedTerminalProgram<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        match compiled_op {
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
                op: comparison,
                dst: destination_slot,
                lhs: left_operand_slot,
                rhs: right_operand_slot,
            } => {
                let (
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
                )
                else {
                    return Ok(None);
                };
                let (left_scalar_type, left_integer, right_scalar_type, right_integer) = (
                    *left_scalar_type,
                    *left_integer,
                    *right_scalar_type,
                    *right_integer,
                );
                let ordering = if left_scalar_type == right_scalar_type {
                    match (left_integer, right_integer) {
                        (
                            IntegerValue::Unsigned(left_value),
                            IntegerValue::Unsigned(right_value),
                        ) => left_value.cmp(&right_value),
                        (IntegerValue::Signed(left_value), IntegerValue::Signed(right_value)) => {
                            left_value.cmp(&right_value)
                        }
                        _ => return Err(malformed()),
                    }
                } else {
                    left_scalar_type
                        .compare_with(left_integer, right_scalar_type, right_integer)
                        .ok_or(malformed())?
                };
                let comparison_result = match comparison {
                    FastIntCmpOp::Eq => ordering.is_eq(),
                    FastIntCmpOp::Lt => ordering.is_lt(),
                    FastIntCmpOp::Le => !ordering.is_gt(),
                };
                self.values.set_dense(
                    *destination_slot,
                    TerminalScalarValue::BooleanBits(comparison_result, *width),
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntBitNot { dst, src, ty } => {
                let Some(TerminalScalarValue::Integer {
                    scalar_type: source_type,
                    value: scalar_value,
                }) = self.values.get_dense(*src)
                else {
                    return Ok(None);
                };
                if *source_type != *ty {
                    return Err(malformed());
                }
                let inverted_value = ty.bitwise_not(*scalar_value).ok_or(malformed())?;
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *ty,
                        value: inverted_value,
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
            CompiledOp::FastRecordFieldRead {
                dst,
                source,
                expected_type,
                field,
                scalar_type,
            } => self.exec_fast_record_field_read(dst, source, expected_type, field, scalar_type),
            CompiledOp::FastRecordFieldStore {
                destination,
                expected_type,
                path,
                field,
                value_slot,
                scalar_type,
            } => self.exec_fast_record_field_store(
                destination,
                expected_type,
                path,
                field,
                value_slot,
                scalar_type,
            ),
            CompiledOp::FastRecordFixedArrayRead {
                dst,
                source,
                expected_type,
                field_identity,
                index_slot,
                array_len,
                scalar_type,
            } => self.exec_fast_record_fixed_array_read(
                fields_and_views::FastRecordFixedArrayReadOp {
                    dst: *dst,
                    source: *source,
                    expected_type: *expected_type,
                    field_identity: *field_identity,
                    index_slot: *index_slot,
                    array_len: *array_len,
                    scalar_type,
                },
            ),
            CompiledOp::FastRecordFixedArrayStore {
                destination,
                expected_type,
                field_identity,
                index_slot,
                value_slot,
                array_len,
                scalar_type,
            } => self.exec_fast_record_fixed_array_store(
                fields_and_views::FastRecordFixedArrayStoreOp {
                    destination: *destination,
                    expected_type: *expected_type,
                    field_identity: *field_identity,
                    index_slot: *index_slot,
                    value_slot: *value_slot,
                    array_len: *array_len,
                    scalar_type,
                },
            ),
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
            CompiledOp::Generic => Ok(None),
        }
    }
}
