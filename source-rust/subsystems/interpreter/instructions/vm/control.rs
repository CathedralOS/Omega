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
            || !source.blocks.iter().any(|b| b.id == source.entry)
        {
            return None;
        }
        for (block, lowered) in source.blocks.iter().zip(&code.blocks) {
            if block.operations.len() != lowered.ops.len()
                || !block
                    .operations
                    .iter()
                    .zip(&lowered.ops)
                    .all(|(op, fast)| operation(module, source, op, fast))
                || !terminator(source, block, &lowered.terminator)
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
        }) && !machine
            .loan_completions
            .iter()
            .any(|c| c.operation == op.id)
    };
    match fast {
        F::Generic => true,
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
                && arguments(ids, args)
                && match (&op.result, dst) {
                    (OperationResult::Unit, None) => true,
                    (OperationResult::Scalar(r), Some((slot, id))) => {
                        r.id == *id && ScalarSlots::dense_index(*id) == Some(*slot)
                    }
                    _ => false,
                }
        }
        F::FastBorrowedUnitCall {
            callee_idx,
            scalar_args,
            structural_args,
        } => {
            let K::CallUnit {
                callee,
                arguments: ids,
                structural_arguments,
                crash_continuations,
                claim_transfers,
                ..
            } = &op.kind
            else {
                return false;
            };
            if !simple_call(*callee_idx, *callee) {
                return false;
            }
            let params = &module.machines[*callee_idx].structural_parameters;
            matches!(op.result, OperationResult::Unit)
                && crash_continuations.is_empty()
                && claim_transfers.is_empty()
                && arguments(ids, scalar_args)
                && structural_args.len() == structural_arguments.len()
                && structural_args.len() == params.len()
                && structural_arguments
                    .iter()
                    .zip(params)
                    .zip(structural_args.iter())
                    .all(|((arg, p), pair)| {
                        arg.path.is_empty()
                            && arg.access == p.access
                            && (arg.place, p.structural_type) == *pair
                    })
        }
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
    block: &terminal_psi::Block,
    fast: &CompiledTerminator,
) -> bool {
    use CompiledTerminator as F;
    if block.assembly_exit.is_some() {
        return matches!(fast, F::Generic);
    }
    let edge_ok = |fast: &FastEdge, id: EdgeId, target: BlockId, args: &[ValueId]| {
        fast.edge == id
            && fast.target_id == target
            && machine.block_entry_claims.is_empty()
            && machine
                .blocks
                .get(fast.target_block_idx)
                .is_some_and(|b| b.id == target)
            && arguments(args, &fast.arg_slots)
    };
    let arm_ok = |fast: &FastEdge, arm: &terminal_psi::SuccessorEdge| {
        arm.cleanup_actions.is_empty() && edge_ok(fast, arm.edge, arm.target, &arm.arguments)
    };
    match fast {
        F::Generic => true,
        F::FastJump(f) => matches!(&block.terminator,
            Terminator::Jump { edge, target, cleanup_actions, arguments, .. }
            if cleanup_actions.is_empty() && edge_ok(f, *edge, *target, arguments)),
        F::FastConditional {
            cond_slot,
            when_true: yes,
            when_false: no,
        } => matches!(&block.terminator,
            Terminator::Conditional { condition, when_true, when_false }
            if ScalarSlots::dense_index(*condition) == Some(*cond_slot)
                && arm_ok(yes, when_true) && arm_ok(no, when_false)),
        F::FastReturnScalar {
            value_slot,
            expected_type,
            ..
        } => matches!(
            (&machine.result, &block.terminator),
            (
                TerminalMachineResult::Scalar(expected),
                Terminator::Return {
                    cleanup_actions,
                    value,
                    ..
                }
            ) if expected.scalar_type == *expected_type
                && cleanup_actions.is_empty()
                && ScalarSlots::dense_index(*value) == Some(*value_slot)
        ),
        F::FastReturnUnit { .. } => matches!(
            (&machine.result, &block.terminator),
            (
                TerminalMachineResult::Unit,
                Terminator::ReturnUnit {
                    cleanup_actions, ..
                }
            ) if cleanup_actions.is_empty()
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
            for block in &machine.blocks {
                out.push('/');
                for op in &block.ops {
                    use CompiledOp as F;
                    match op {
                        F::Generic => out.push('g'),
                        F::PureScalarCall { callee_idx, .. }
                        | F::FastBorrowedUnitCall { callee_idx, .. } => {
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
                        | F::FastRecordFixedArrayStore { .. } => out.push('l'),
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
    }
}
