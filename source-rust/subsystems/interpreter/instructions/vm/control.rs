// Validates control-flow equivalence of lazily compiled VM machines before publication and formats static `synchronization_vm` manifests.

use super::*;
use terminal_psi::{OperationResult, TerminalMachine, TerminalModule};

#[derive(Debug)]
pub(super) struct CheckedMachine(CompiledMachine);

impl CheckedMachine {
    pub(super) fn get(&self) -> &CompiledMachine {
        &self.0
    }

    pub(super) fn check(
        module: &TerminalModule,
        idx: usize,
        code: CompiledMachine,
    ) -> Option<Self> {
        let source = module.machines.get(idx)?;
        if source.id != code.id
            || source.entry != code.entry_block_id
            || source.blocks.len() != code.blocks.len()
            || !source
                .blocks
                .get(code.entry_block_idx)
                .is_some_and(|b| b.id == source.entry)
            || code.pools.ops.len() != code.pools.op_charge_sites.len()
        {
            return None;
        }
        let mut expected_loan_completions: Vec<semantic_vocabulary::OperationId> = source
            .loan_completions
            .iter()
            .map(|completion| completion.operation)
            .collect();
        if expected_loan_completions.len() > 1 {
            if !expected_loan_completions.is_sorted() {
                expected_loan_completions.sort_unstable();
            }
            expected_loan_completions.dedup();
        }
        if code.loan_completion_ops.as_ref() != expected_loan_completions.as_slice() {
            return None;
        }
        for (block, lowered) in source.blocks.iter().zip(code.blocks.iter()) {
            let lowered_ops = lowered.ops.slice(&code.pools.ops);
            let charge_sites = lowered.ops.slice(&code.pools.op_charge_sites);
            let mut expected_straight_line_units = Some(0u64);
            if block.operations.len() != lowered_ops.len()
                || block.operations.len() != charge_sites.len()
                || !block
                    .operations
                    .iter()
                    .zip(lowered_ops)
                    .zip(charge_sites)
                    .all(|((op, fast), &(op_id, op_units))| {
                        expected_straight_line_units =
                            if fast.is_hot_straight_line() && op_units >= 1 {
                                expected_straight_line_units
                                    .and_then(|total| total.checked_add(op_units))
                            } else {
                                None
                            };
                        op.id == op_id
                            && terminal_work::WorkSchedule::CURRENT.operation_units(&op.kind)
                                == op_units
                            && operation(
                                module,
                                source,
                                &expected_loan_completions,
                                &code.pools,
                                op,
                                fast,
                            )
                    })
                || lowered.straight_line_op_units != expected_straight_line_units
                || !terminator(source, &code.pools, block, &lowered.terminator)
            {
                return None;
            }
        }
        Some(Self(code))
    }
}

fn arguments(ids: &[ValueId], slots: &[usize]) -> bool {
    ids.iter()
        .map(|id| ScalarSlots::dense_index(*id))
        .eq(slots.iter().copied().map(Some))
}

// Consult only the immutable module here. Recursing into a callee's
// OnceLock during initialization would make recursive calls self-wait.
fn operation(
    module: &TerminalModule,
    machine: &TerminalMachine,
    loan_completion_ops: &[semantic_vocabulary::OperationId],
    pools: &CompiledMachinePools,
    op: &Operation,
    fast: &CompiledOp,
) -> bool {
    use CompiledOp as F;
    use OperationKind as K;
    if matches!(fast, F::Generic) {
        return true;
    }
    if op.suspension_crossing.is_some() {
        return false;
    }
    let simple_call = |idx: usize, callee: MachineId| {
        module.machines.get(idx).is_some_and(|target| {
            target.id == callee
                && target.entry_claims.is_empty()
                && target.content_entry_claims.is_empty()
                && target.block_entry_claims.is_empty()
        }) && loan_completion_ops.binary_search(&op.id).is_err()
    };
    match fast {
        F::Generic => true,
        F::FastEstablishPrimitiveLocal {
            place,
            structural_type,
            value_slot,
            scalar_type,
        } => {
            matches!(
                &op.kind,
                K::EstablishPrimitiveLocal { value, .. }
                    if ScalarSlots::dense_index(*value) == Some(*value_slot)
            ) && matches!(
                &op.result,
                OperationResult::Structural(res)
                    if res.place == *place
                        && res.structural_type == *structural_type
                        && res.multiplicity == StructuralMultiplicity::Unrestricted
                        && res.claims.is_empty()
                        && res.qualifications.is_empty()
                        && res.projected_qualifications.is_empty()
                        && res.qualification_establishments.is_empty()
            ) && module
                .types
                .structural_types
                .binary_search_by_key(structural_type, |decl| decl.id)
                .ok()
                .and_then(|pos| module.types.structural_types.get(pos))
                .is_some_and(|decl| {
                    decl.scalar_restriction.is_none()
                        && decl.shape == StructuralTypeShape::PrimitiveScalar(*scalar_type)
                })
        }
        F::FastEstablishScalarArray {
            place,
            structural_type,
            element_slots,
            ..
        } => {
            matches!(
                &op.kind,
                K::EstablishScalarArray { elements }
                    if arguments(elements, element_slots.slice(&pools.slot_indices))
            ) && matches!(
                &op.result,
                OperationResult::Structural(res)
                    if res.place == *place
                        && res.structural_type == *structural_type
                        && res.multiplicity == StructuralMultiplicity::Unrestricted
                        && res.claims.is_empty()
                        && res.qualifications.is_empty()
                        && res.projected_qualifications.is_empty()
                        && res.qualification_establishments.is_empty()
            )
        }
        F::PureScalarCall {
            callee_idx,
            args,
            dst,
        } => {
            let K::Call {
                callee,
                arguments: ids,
                crash_continuations,
                ..
            } = &op.kind
            else {
                return false;
            };
            simple_call(*callee_idx, *callee)
                && crash_continuations.is_empty()
                && arguments(ids, args.slice(&pools.slot_indices))
                && match (&op.result, dst) {
                    (OperationResult::Unit, None) => true,
                    (OperationResult::Scalar(r), Some((slot, id))) => {
                        r.id == *id && ScalarSlots::dense_index(*id) == Some(*slot)
                    }
                    _ => false,
                }
        }
        F::FastBorrowedCall {
            callee_idx,
            scalar_args,
            structural_args,
            dst,
        } => {
            let (callee, ids, structural_arguments, crash_continuations, claim_transfers): (
                &MachineId,
                &[ValueId],
                &[terminal_psi::StructuralArgument],
                &[terminal_psi::CrashRouteBucket],
                &[terminal_psi::ClaimTransfer],
            ) = if let K::CallUnit {
                callee,
                arguments,
                structural_arguments,
                crash_continuations,
                claim_transfers,
                ..
            }
            | K::CallStructuralScalar {
                callee,
                arguments,
                structural_arguments,
                crash_continuations,
                claim_transfers,
                ..
            }
            | K::CallStructuralWithScalarArguments {
                callee,
                arguments,
                structural_arguments,
                crash_continuations,
                claim_transfers,
                ..
            } = &op.kind
            {
                (
                    callee,
                    arguments.as_slice(),
                    structural_arguments.as_slice(),
                    crash_continuations.as_slice(),
                    claim_transfers.as_slice(),
                )
            } else if let K::CallStructural {
                callee,
                structural_arguments,
                crash_continuations,
                claim_transfers,
                ..
            } = &op.kind
            {
                (
                    callee,
                    &[],
                    structural_arguments.as_slice(),
                    crash_continuations.as_slice(),
                    claim_transfers.as_slice(),
                )
            } else {
                return false;
            };
            if !simple_call(*callee_idx, *callee) {
                return false;
            }
            let parameters = &module.machines[*callee_idx].structural_parameters;
            let result_ok = match (&op.result, dst) {
                (OperationResult::Unit, FastCallDestination::Unit) => true,
                (OperationResult::Scalar(res), FastCallDestination::Scalar { slot, id }) => {
                    res.id == *id && ScalarSlots::dense_index(*id) == Some(*slot)
                }
                (
                    OperationResult::Structural(res),
                    FastCallDestination::Structural(result_index),
                ) => {
                    let Some(expected) = pools.structural_results.get(*result_index as usize)
                    else {
                        return false;
                    };
                    res.place == expected.place
                        && res.structural_type == expected.structural_type
                        && res.multiplicity == expected.multiplicity
                }
                _ => false,
            };
            let structural_args = structural_args.slice(&pools.structural_args);
            result_ok
                && crash_continuations.is_empty()
                && claim_transfers.is_empty()
                && arguments(ids, scalar_args.slice(&pools.slot_indices))
                && structural_args.len() == structural_arguments.len()
                && structural_args.len() == parameters.len()
                && structural_arguments
                    .iter()
                    .zip(parameters)
                    .zip(structural_args.iter())
                    .all(|((arg, p), fast_arg)| {
                        arg.path.is_empty()
                            && arg.access == p.access
                            && arg.place == fast_arg.place
                            && p.structural_type == fast_arg.expected_type
                            && p.qualifications.as_slice()
                                == fast_arg.required_qualifications.slice(&pools.domains)
                    })
        }
        F::FastEstablishScalarRecord {
            place,
            structural_type,
            ..
        } => {
            matches!(op.kind, K::EstablishRecord { .. })
                && matches!(
                    &op.result,
                    OperationResult::Structural(res)
                        if res.place == *place && res.structural_type == *structural_type
                )
        }
        F::FastSharedDescriptorCopy {
            source,
            field,
            result_place,
            result_type,
            ..
        } => {
            let path_ok = match (&op.kind, field) {
                (K::StructuralLeafCopy { source: src, path }, None) => {
                    src == source && path.is_empty()
                }
                (K::StructuralLeafCopy { source: src, path }, Some(field_id)) => {
                    src == source
                        && path.as_slice()
                            == [terminal_psi::StructuralPathSegment::Field(*field_id)]
                }
                _ => false,
            };
            path_ok
                && matches!(
                    &op.result,
                    OperationResult::Structural(res)
                        if res.place == *result_place && res.structural_type == *result_type
                )
        }
        F::FastCopyScalarRecord {
            source,
            parent_field,
            result_place,
            result_type,
            ..
        } => {
            let path_ok = match (&op.kind, parent_field) {
                (K::StructuralLeafCopy { source: src, path }, None) => {
                    src == source && path.is_empty()
                }
                (K::StructuralLeafCopy { source: src, path }, Some(field_id)) => {
                    src == source
                        && path.as_slice()
                            == [terminal_psi::StructuralPathSegment::Field(*field_id)]
                }
                _ => false,
            };
            path_ok
                && matches!(
                    &op.result,
                    OperationResult::Structural(res)
                        if res.place == *result_place && res.structural_type == *result_type
                )
        }
        F::FastStoreScalarRecord {
            destination,
            source,
            ..
        }
        | F::FastStorePlainInline {
            destination,
            source,
            ..
        } => {
            matches!(
                &op.kind,
                K::StoreStructuralField { destination: dst, value, .. }
                    if dst == destination && value.place == *source
            ) && matches!(op.result, OperationResult::Unit)
        }
        F::FastEstablishZeroed {
            place,
            structural_type,
            ..
        } => {
            matches!(op.kind, K::EstablishZeroedStructural {})
                && matches!(
                    &op.result,
                    OperationResult::Structural(res)
                        if res.place == *place && res.structural_type == *structural_type
                )
        }
        F::FastEstablishScalarCase {
            place,
            structural_type,
            result_case,
            ..
        } => {
            matches!(
                &op.kind,
                K::EstablishScalarCase { result_case: case, .. } if case == result_case
            ) && matches!(
                &op.result,
                OperationResult::Structural(res)
                    if res.place == *place && res.structural_type == *structural_type
            )
        }
        F::FastEstablishPlainCase {
            place,
            structural_type,
            result_case,
            ..
        } => {
            matches!(
                &op.kind,
                K::EstablishStructuralCase { result_case: case, .. } if case == result_case
            ) && matches!(
                &op.result,
                OperationResult::Structural(res)
                    if res.place == *place && res.structural_type == *structural_type
            )
        }
        F::FastEstablishPlainRecord {
            place,
            structural_type,
            ..
        } => {
            matches!(op.kind, K::EstablishRecord { .. })
                && matches!(
                    &op.result,
                    OperationResult::Structural(res)
                        if res.place == *place && res.structural_type == *structural_type
                )
        }
        F::FastMovePlainValue {
            source,
            target: PlainMoveTarget::VacantLocal(place),
            structural_type,
        } => {
            matches!(&op.kind, K::StoreStructuralField {
                disposition: terminal_psi::StructuralStoreDisposition::Vacant,
                destination, path, field: None, value, ..
            } if destination == place && path.is_empty() && value.place == *source
                && value.path.is_empty() && value.access == StructuralAccess::Owned)
                && matches!(op.result, OperationResult::Unit)
                && machine.structural_place_type(*source) == Some(*structural_type)
                && machine.structural_place_type(*place) == Some(*structural_type)
        }
        F::FastMovePlainValue {
            source,
            target: PlainMoveTarget::Result(result_place),
            structural_type,
        } => {
            matches!(
                &op.kind,
                K::MoveStructuralValue { source: src } if src.place == *source && src.path.is_empty()
            ) && matches!(
                &op.result,
                OperationResult::Structural(res)
                    if res.place == *result_place && res.structural_type == *structural_type
            )
        }
        F::FastCopyPlainInline {
            source,
            parent_field,
            result_place,
            result_type,
            ..
        } => {
            let path_ok = match (&op.kind, parent_field) {
                (K::StructuralLeafCopy { source: src, path }, None) => {
                    src == source && path.is_empty()
                }
                (K::StructuralLeafCopy { source: src, path }, Some(field_id)) => {
                    src == source
                        && path.as_slice()
                            == [terminal_psi::StructuralPathSegment::Field(*field_id)]
                }
                _ => false,
            };
            path_ok
                && matches!(
                    &op.result,
                    OperationResult::Structural(res)
                        if res.place == *result_place && res.structural_type == *result_type
                )
        }
        F::FastByteSequenceSubslice {
            source,
            result_place,
            result_type,
            ..
        } => {
            matches!(
                &op.kind,
                K::ByteSequenceSubslice { source: src, .. } if src.place == *source && src.path.is_empty()
            ) && matches!(
                &op.result,
                OperationResult::Structural(res)
                    if res.place == *result_place && res.structural_type == *result_type
            )
        }
        F::FastEstablishStructuralLocal {
            place,
            structural_type,
            ..
        } => {
            matches!(op.kind, K::EstablishStructuralLocal {})
                && matches!(
                    &op.result,
                    OperationResult::Structural(res)
                        if res.place == *place && res.structural_type == *structural_type
                )
        }
        F::FastReleaseDescriptor { source, .. } => {
            matches!(&op.kind, K::ReleaseReference { source: src, path } if src == source && path.is_empty())
                && matches!(op.result, OperationResult::Unit)
        }
        F::FastByteSequenceLength { .. } => matches!(op.kind, K::ByteSequenceLength { .. }),
        F::FastByteSequenceRead { .. } => matches!(op.kind, K::ByteSequenceRead { .. }),
        F::FastElementViewLength { .. } => matches!(op.kind, K::ElementViewLength { .. }),
        // Positive list. In particular, a neutral synchronization row
        // alone would also permit deleting a direct or structural call.
        F::IntegerConstant { .. } => matches!(op.kind, K::IntegerConstant { .. }),
        F::BooleanConstant { .. } => matches!(op.kind, K::BooleanConstant { .. }),
        F::BoolEq { .. } => matches!(op.kind, K::BooleanEqual { .. }),
        F::BoolNot { .. } => matches!(op.kind, K::BooleanNot { .. }),
        F::IntBitNot { .. } => matches!(op.kind, K::IntegerBitwiseNot { .. }),
        F::IntCast { .. } => matches!(op.kind, K::IntegerWiden { .. } | K::IntegerExactCast { .. }),
        F::IntCmp { .. } => matches!(
            op.kind,
            K::IntegerEqual { .. } | K::IntegerLessThan { .. } | K::IntegerLessOrEqual { .. }
        ),
        F::IntBinOp { .. } => matches!(
            op.kind,
            K::ExactIntegerAdd { .. }
                | K::ExactIntegerSubtract { .. }
                | K::ExactIntegerMultiply { .. }
                | K::ExactIntegerDivide { .. }
                | K::ExactIntegerRemainder { .. }
                | K::WrappingIntegerAdd { .. }
                | K::WrappingIntegerSubtract { .. }
                | K::WrappingIntegerMultiply { .. }
                | K::WrappingIntegerDivide { .. }
                | K::WrappingIntegerRemainder { .. }
                | K::SaturatingIntegerAdd { .. }
                | K::SaturatingIntegerSubtract { .. }
                | K::SaturatingIntegerMultiply { .. }
                | K::SaturatingIntegerDivide { .. }
                | K::SaturatingIntegerRemainder { .. }
                | K::IntegerBitwiseAnd { .. }
                | K::IntegerBitwiseOr { .. }
                | K::IntegerBitwiseXor { .. }
                | K::ExactIntegerShiftLeft { .. }
                | K::ExactIntegerShiftRight { .. }
                | K::WrappingIntegerShiftLeft { .. }
                | K::WrappingIntegerShiftRight { .. }
        ),
        F::FastRecordFieldRead { .. } | F::FastRecordFixedArrayRead { .. } => {
            matches!(op.kind, K::PrimitiveScalarRead { .. })
        }
        F::FastRecordFieldStore { .. } => matches!(op.kind, K::StructuralScalarFieldStore { .. }),
        F::FastRecordFixedArrayStore { .. } => matches!(op.kind, K::WriteOnlyPrimitiveStore { .. }),
    }
}

fn terminator(
    machine: &TerminalMachine,
    pools: &CompiledMachinePools,
    block: &terminal_psi::Block,
    fast: &CompiledTerminator,
) -> bool {
    use CompiledTerminator as F;
    if block.assembly_exit.is_some() {
        return matches!(fast, F::Generic);
    }
    let cleanups_ok = |source: &[terminal_psi::TerminalAffineCleanupAction],
                       lowered: VmPoolRange| {
        let lowered = lowered.slice(&pools.cleanups);
        source.len() == lowered.len()
            && source
                .iter()
                .zip(lowered.iter())
                .all(|(src, fast)| match (src, fast) {
                    (
                        terminal_psi::TerminalAffineCleanupAction::DiscardRoot(a),
                        FastCleanupAction::DiscardRoot(b),
                    )
                    | (
                        terminal_psi::TerminalAffineCleanupAction::RetireHome(a),
                        FastCleanupAction::RetireHome(b),
                    ) => a == b,
                    _ => false,
                })
    };
    let expected_units = terminal_work::WorkSchedule::CURRENT.terminator_units(&block.terminator);
    let edge_ok = |fast: &FastEdge,
                   id: EdgeId,
                   target: BlockId,
                   args: &[ValueId],
                   cleanups: &[terminal_psi::TerminalAffineCleanupAction]| {
        fast.edge == id
            && fast.edge_units == expected_units
            && fast.target_id == target
            && machine.block_entry_claims.is_empty()
            && machine
                .blocks
                .get(fast.target_block_idx)
                .is_some_and(|b| b.id == target)
            && arguments(args, fast.arg_slots.slice(&pools.slot_indices))
            && fast.retire_dense_mask
                == compute_retire_dense_mask(fast.retire_places.slice(&pools.places))
            && cleanups_ok(cleanups, fast.cleanup_actions)
    };
    let arm_ok = |fast: &FastEdge, arm: &terminal_psi::SuccessorEdge| {
        edge_ok(
            fast,
            arm.edge,
            arm.target,
            &arm.arguments,
            &arm.cleanup_actions,
        )
    };
    match fast {
        F::Generic => true,
        F::FastJump(f) => matches!(&block.terminator,
            Terminator::Jump { edge, target, cleanup_actions, arguments, .. }
            if edge_ok(f, *edge, *target, arguments, cleanup_actions)),
        F::FastConditional {
            cond_slot,
            when_true: yes,
            when_false: no,
        } => matches!(&block.terminator,
            Terminator::Conditional { condition, when_true, when_false }
            if ScalarSlots::dense_index(*condition) == Some(*cond_slot)
                && arm_ok(yes, when_true) && arm_ok(no, when_false)),
        F::FastReturnScalar {
            edge: lowered_edge,
            edge_units,
            value_slot,
            expected_type,
            cleanup_actions: lowered_cleanups,
            ..
        } => matches!(
            (&machine.result, &block.terminator),
            (
                TerminalMachineResult::Scalar(expected),
                Terminator::Return {
                    edge,
                    cleanup_actions,
                    value,
                    ..
                }
            ) if edge == lowered_edge
                && *edge_units == expected_units
                && expected.scalar_type == *expected_type
                && cleanups_ok(cleanup_actions, *lowered_cleanups)
                && ScalarSlots::dense_index(*value) == Some(*value_slot)
        ),
        F::FastReturnUnit {
            edge: lowered_edge,
            edge_units,
            cleanup_actions: lowered_cleanups,
            ..
        } => matches!(
            (&machine.result, &block.terminator),
            (
                TerminalMachineResult::Unit,
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions,
                    ..
                }
            ) if edge == lowered_edge
                && *edge_units == expected_units
                && cleanups_ok(cleanup_actions, *lowered_cleanups)
        ),
        F::FastReturnStructural {
            edge: lowered_edge,
            edge_units,
            source,
            expected_type,
            expected_qualifications,
            multiplicity,
            cleanup_actions: lowered_cleanups,
            ..
        } => matches!(
            (&machine.result, &block.terminator),
            (
                TerminalMachineResult::Structural(signature),
                Terminator::ReturnStructural {
                    edge,
                    source: src,
                    returned_claims,
                    cleanup_actions,
                    ..
                }
            ) if edge == lowered_edge
                && *edge_units == expected_units
                && src == source
                && returned_claims.is_empty()
                && signature.structural_type == *expected_type
                && signature.qualifications.as_slice()
                    == expected_qualifications.slice(&pools.domains)
                && signature.multiplicity == *multiplicity
                && cleanups_ok(cleanup_actions, *lowered_cleanups)
        ),
    }
}

impl crate::embedding::program::TerminalProgram<'_> {
    /// Static translation evidence for a retained program. Use the same
    /// lowering and validation as ordinary lazy execution, but discard
    /// each machine after writing it. Neither execution nor its cache
    /// ever consumes a saved manifest.
    pub fn synchronization_vm(&self) -> Result<String, TerminalInterpretError> {
        use std::fmt::Write as _;
        let program = &self.program;
        let compiler = program.compiled().ok_or_else(malformed)?;
        let mut out = String::from("psi vm-v1 ");
        for idx in 0..program.catalogs.machines.len() {
            let checked = compiler.translate(program, idx).ok_or_else(malformed)?;
            let machine = checked.get();
            if idx != 0 {
                out.push(';');
            }
            write!(out, "{}:{}", machine.id.get(), machine.entry_block_id.get()).unwrap();
            for block in machine.blocks.iter() {
                out.push('/');
                for op in block.ops.slice(&machine.pools.ops) {
                    use CompiledOp as F;
                    match op {
                        F::Generic => out.push('g'),
                        F::PureScalarCall { callee_idx, .. }
                        | F::FastBorrowedCall { callee_idx, .. } => {
                            write!(out, "c:{callee_idx}").unwrap()
                        }
                        F::IntegerConstant { .. }
                        | F::BooleanConstant { .. }
                        | F::IntBinOp { .. }
                        | F::IntCmp { .. }
                        | F::IntBitNot { .. }
                        | F::IntCast { .. }
                        | F::BoolEq { .. }
                        | F::BoolNot { .. }
                        | F::FastRecordFieldRead { .. }
                        | F::FastRecordFixedArrayRead { .. }
                        | F::FastRecordFieldStore { .. }
                        | F::FastRecordFixedArrayStore { .. }
                        | F::FastEstablishScalarRecord { .. }
                        | F::FastSharedDescriptorCopy { .. }
                        | F::FastCopyScalarRecord { .. }
                        | F::FastStoreScalarRecord { .. }
                        | F::FastStorePlainInline { .. }
                        | F::FastEstablishZeroed { .. }
                        | F::FastEstablishScalarCase { .. }
                        | F::FastEstablishPlainCase { .. }
                        | F::FastEstablishPlainRecord { .. }
                        | F::FastMovePlainValue { .. }
                        | F::FastCopyPlainInline { .. }
                        | F::FastByteSequenceSubslice { .. }
                        | F::FastEstablishStructuralLocal { .. }
                        | F::FastReleaseDescriptor { .. }
                        | F::FastByteSequenceLength { .. }
                        | F::FastByteSequenceRead { .. }
                        | F::FastEstablishScalarArray { .. }
                        | F::FastEstablishPrimitiveLocal { .. }
                        | F::FastElementViewLength { .. } => out.push('l'),
                    }
                    out.push(',');
                }
                write_terminator(&mut out, &block.terminator);
            }
        }
        Ok(out)
    }
}

fn write_terminator(out: &mut String, term: &CompiledTerminator) {
    use CompiledTerminator as F;
    use std::fmt::Write as _;
    let edge = |out: &mut String, f: &FastEdge| {
        write!(
            out,
            ":{}:{}:{}",
            f.edge.get(),
            f.target_id.get(),
            f.target_block_idx
        )
        .unwrap();
    };
    match term {
        F::Generic => out.push('g'),
        F::FastJump(e) => {
            out.push('j');
            edge(out, e);
        }
        F::FastConditional {
            when_true,
            when_false,
            ..
        } => {
            out.push('q');
            edge(out, when_true);
            edge(out, when_false);
        }
        F::FastReturnScalar { .. } => out.push('r'),
        F::FastReturnUnit { .. } => out.push('u'),
        F::FastReturnStructural { .. } => out.push('s'),
    }
}
