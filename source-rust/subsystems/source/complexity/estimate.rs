// Best-effort prose estimator for nested triangular scans that the work algebra
// cannot close; never constructs a `Bound` or participates in budget comparisons.

use super::{Analysis, Failure, Frame};
use semantic_vocabulary::{IntegerValue, ValueId};
use terminal_psi::{Block, OperationKind, Terminator};

fn constant(block: &Block, id: ValueId) -> Option<u64> {
    block
        .operations
        .iter()
        .find_map(|operation| match operation.kind {
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(amount),
            } if operation.result.as_scalar()?.id == id => u64::try_from(amount).ok(),
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StoreStructuralField { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::AtomicFence { .. } => None,
        })
}

impl Analysis<'_> {
    pub(super) fn estimate_nested(&mut self, frame: &Frame<'_>) -> Result<(), Failure> {
        // We scan the cycle for a jump transferring `(index, index + 1)` into a
        // candidate inner loop. If both indices share the same literal `< N`
        // guard anywhere in the component, we can report the `N * (N - 1) / 2`
        // pair scale even when other tests and exits prevent a closed bound.
        for id in &frame.cycle {
            let Some(block) = frame.machine.block(id) else {
                continue;
            };
            let Terminator::Jump {
                arguments,
                target,
                edge,
                ..
            } = &block.terminator
            else {
                continue;
            };
            let Some(destination) = frame.machine.block(target) else {
                continue;
            };
            for operation in &block.operations {
                let OperationKind::ExactIntegerAdd { left, right, .. } = operation.kind else {
                    continue;
                };
                self.fuel.pay(block.operations.len() + arguments.len())?;
                if constant(block, right) != Some(1) || !arguments.contains(&left) {
                    continue;
                }
                let Some(result) = operation.result.as_scalar() else {
                    continue;
                };
                let Some((_, inner)) = arguments
                    .iter()
                    .zip(&destination.parameters)
                    .find(|(argument, _)| **argument == result.id)
                else {
                    continue;
                };
                let mut limits = [None, None];
                for member in &frame.cycle {
                    let Some(guard) = frame.machine.block(member) else {
                        continue;
                    };
                    self.fuel.pay(1 + guard.operations.len())?;
                    let Terminator::Conditional { condition, .. } = guard.terminator else {
                        continue;
                    };
                    for comparison in &guard.operations {
                        let OperationKind::IntegerLessThan {
                            left: counter,
                            right: limit,
                        } = comparison.kind
                        else {
                            continue;
                        };
                        if comparison
                            .result
                            .as_scalar()
                            .is_none_or(|value| value.id != condition)
                        {
                            continue;
                        }
                        if let Some(position) =
                            [left, inner.id].iter().position(|value| *value == counter)
                        {
                            self.fuel.pay(guard.operations.len())?;
                            if let Some(amount) = constant(guard, limit) {
                                limits[position] = Some(amount);
                            }
                        }
                    }
                }
                if let [Some(first), Some(second)] = limits
                    && first == second
                {
                    let pairs = u128::from(first) * u128::from(first.saturating_sub(1)) / 2;
                    self.estimate = Some(format!(
                        "Estimate only · edge {} starts the next index at its predecessor + 1. If both scans advance by one to {first}, a full triangular pass visits {pairs} pairs. Other guards and exits may change this.",
                        edge.get()
                    ));
                    return Ok(());
                }
            }
        }
        Ok(())
    }
}
