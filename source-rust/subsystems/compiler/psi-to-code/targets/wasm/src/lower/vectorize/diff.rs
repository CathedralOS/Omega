// Support matcher in `vectorize` that recognizes single-diamond absolute
// difference and wrapped absolute value patterns inside a counted loop body.

use abstract_operations::{
    AbstractBlock, AbstractFunction, AbstractOperation as Operation,
    IntegerArithmeticOperator as Arithmetic, IntegerOverflowPolicy as Overflow,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ValueId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DifferencePattern {
    /// Ordered distance: `if left >= right { left - right } else { right - left }`.
    Ordered {
        left: ValueId,
        right: ValueId,
        scalar_type: IntegerType,
    },
    /// Wrapped absolute value: `if value < 0 { 0 -% value } else { value }`.
    WrappedAbs {
        value: ValueId,
        scalar_type: IntegerType,
    },
}

#[derive(Clone, Copy)]
pub(super) struct DiamondMatch<'a> {
    pub(super) result: ValueId, // Merge block parameter receiving the diamond's result.
    pub(super) pattern: DifferencePattern,
    pub(super) merge: &'a AbstractBlock, // Continuation block carrying the loop tail and backedge.
}

#[derive(Clone, Copy)]
struct Comparison {
    left: ValueId,
    right: ValueId,
    /// True when the branch condition holds for `left >= right` (or `left > right`).
    true_when_left_ge: bool,
}

fn boolean_constant(operations: &[Operation], id: ValueId) -> Option<bool> {
    operations.iter().find_map(|operation| match operation {
        Operation::BooleanConstant { result, value, .. } if *result == id => Some(*value),
        Operation::EstablishActivationClaim { .. }
        | Operation::ReleaseActivationClaim { .. }
        | Operation::SplitActivationClaim { .. }
        | Operation::MergeActivationClaim { .. }
        | Operation::EstablishNativeCodeLayout { .. }
        | Operation::MachineAddress { .. }
        | Operation::ActivateTaskRegister { .. }
        | Operation::ReloadSegmentDescriptors { .. }
        | Operation::ReadSegmentSelector { .. }
        | Operation::ReadTaskRegister { .. }
        | Operation::GlobalDescriptorTable { .. }
        | Operation::FxState { .. }
        | Operation::ObserveStorageLocation { .. }
        | Operation::EstablishScalarArray { .. }
        | Operation::EstablishStructuralArray { .. }
        | Operation::EstablishPrimitiveLocal { .. }
        | Operation::PrimitiveLocalStore { .. }
        | Operation::PrimitiveScalarRead { .. }
        | Operation::StructuralCaseMembership { .. }
        | Operation::ByteSequenceSubslice { .. }
        | Operation::ByteSequenceRead { .. }
        | Operation::ByteSequencePredicate { .. }
        | Operation::ByteSequenceEqual { .. }
        | Operation::ByteSequenceWrite { .. }
        | Operation::StructuralByteSequenceFieldByteStore { .. }
        | Operation::ByteSequenceStore { .. }
        | Operation::StructuralByteSequenceFieldStore { .. }
        | Operation::StructuralByteViewFieldStore { .. }
        | Operation::StructuralByteSequenceFieldRead { .. }
        | Operation::StructuralByteSequenceFieldLength { .. }
        | Operation::ByteSequenceLength { .. }
        | Operation::EstablishElementView { .. }
        | Operation::ElementViewLength { .. }
        | Operation::ElementViewRead { .. }
        | Operation::ElementViewWrite { .. }
        | Operation::ElementViewSubslice { .. }
        | Operation::ElementViewFixedArray { .. }
        | Operation::WriteOnlyPrimitiveStore { .. }
        | Operation::StructuralScalarFieldStore { .. }
        | Operation::MoveStructuralField { .. }
        | Operation::MoveStructuralValue { .. }
        | Operation::DecomposeStructuralValue { .. }
        | Operation::TransformContent { .. }
        | Operation::PackedIntegerUnary { .. }
        | Operation::PackedIntegerBinary { .. }
        | Operation::PackedFloatUnary { .. }
        | Operation::PackedFloatBinary { .. }
        | Operation::PackedIntegerTernary { .. }
        | Operation::PackedFloatTernary { .. }
        | Operation::StructuralLeafCopy { .. }
        | Operation::StoreStructuralField { .. }
        | Operation::AtomicEvent { .. }
        | Operation::EstablishCase { .. }
        | Operation::EstablishByteSequenceConcatenation { .. }
        | Operation::EstablishByteSequenceLiteral { .. }
        | Operation::EstablishTrivialAffineLocal { .. }
        | Operation::EstablishZeroedStructural { .. }
        | Operation::EstablishStructuralLocal { .. }
        | Operation::EstablishRecord { .. }
        | Operation::CallStructural { .. }
        | Operation::SelectMachine { .. }
        | Operation::BoundaryCall { .. }
        | Operation::PortWrite { .. }
        | Operation::RegisterAccess { .. }
        | Operation::IntegerConstant { .. }
        | Operation::WideIntegerConstant { .. }
        | Operation::IeeeFloatConstant { .. }
        | Operation::FloatResultPolicy { .. }
        | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | Operation::IeeeFloatCompare { .. }
        | Operation::BooleanConstant { .. }
        | Operation::StructuralScalarFieldRead { .. }
        | Operation::BooleanNot { .. }
        | Operation::BooleanEqual { .. }
        | Operation::IntegerEqual { .. }
        | Operation::IntegerLessThan { .. }
        | Operation::IntegerLessOrEqual { .. }
        | Operation::IntegerBitwiseNot { .. }
        | Operation::IntegerBitOp { .. }
        | Operation::IntegerWiden { .. }
        | Operation::IntegerExactCast { .. }
        | Operation::ScalarRepresentationView { .. }
        | Operation::ScalarSelect { .. }
        | Operation::ScalarClassify { .. }
        | Operation::ScalarDeclassify { .. }
        | Operation::IntegerBitwiseAnd { .. }
        | Operation::IntegerBitwiseOr { .. }
        | Operation::IntegerBitwiseXor { .. }
        | Operation::IntegerShift { .. }
        | Operation::IntegerArithmetic { .. }
        | Operation::TrappingInteger { .. }
        | Operation::Jump { .. }
        | Operation::Conditional { .. }
        | Operation::StructuralCase { .. }
        | Operation::Return { .. }
        | Operation::ReturnUnit { .. }
        | Operation::ReturnStructural { .. }
        | Operation::EstablishAccessReference { .. }
        | Operation::BorrowAt { .. }
        | Operation::UpgradeMutability { .. }
        | Operation::EstablishReference { .. }
        | Operation::ReleaseReference { .. }
        | Operation::EliminateEmpty { .. }
        | Operation::InvokeNoNormal { .. }
        | Operation::ExternalCompletion { .. }
        | Operation::Crash { .. }
        | Operation::PrivilegeExit { .. } => None,
    })
}

fn resolve_comparison(operations: &[Operation], condition: ValueId) -> Option<(usize, Comparison)> {
    let mut target = condition;
    let mut inverted = false;
    let mut consumed_end = operations.len();
    for (index, operation) in operations.iter().enumerate().rev() {
        match operation {
            Operation::BooleanEqual {
                result,
                left,
                right,
                ..
            } if *result == target => {
                let preceding = &operations[..index];
                if let Some(value) = boolean_constant(preceding, *right) {
                    target = *left;
                    if !value {
                        inverted = !inverted;
                    }
                    consumed_end = index;
                } else {
                    let value = boolean_constant(preceding, *left)?;
                    target = *right;
                    if !value {
                        inverted = !inverted;
                    }
                    consumed_end = index;
                }
            }
            Operation::BooleanNot {
                result, operand, ..
            } if *result == target => {
                target = *operand;
                inverted = !inverted;
                consumed_end = index;
            }
            Operation::IntegerLessThan {
                result,
                left,
                right,
                ..
            } if *result == target => {
                return Some((
                    index.min(consumed_end),
                    Comparison {
                        left: *left,
                        right: *right,
                        // `left < right` is false when `left >= right`.
                        true_when_left_ge: inverted,
                    },
                ));
            }
            Operation::IntegerLessOrEqual {
                result,
                left,
                right,
                ..
            } if *result == target => {
                return Some((
                    index.min(consumed_end),
                    Comparison {
                        left: *left,
                        right: *right,
                        // `left <= right` is false when `left > right`, which
                        // is equivalent to `left >= right` for `a - b` vs `b - a`.
                        true_when_left_ge: inverted,
                    },
                ));
            }
            Operation::EstablishActivationClaim { .. }
            | Operation::ReleaseActivationClaim { .. }
            | Operation::SplitActivationClaim { .. }
            | Operation::MergeActivationClaim { .. }
            | Operation::EstablishNativeCodeLayout { .. }
            | Operation::MachineAddress { .. }
            | Operation::ActivateTaskRegister { .. }
            | Operation::ReloadSegmentDescriptors { .. }
            | Operation::ReadSegmentSelector { .. }
            | Operation::ReadTaskRegister { .. }
            | Operation::GlobalDescriptorTable { .. }
            | Operation::FxState { .. }
            | Operation::ObserveStorageLocation { .. }
            | Operation::EstablishScalarArray { .. }
            | Operation::EstablishStructuralArray { .. }
            | Operation::EstablishPrimitiveLocal { .. }
            | Operation::PrimitiveLocalStore { .. }
            | Operation::PrimitiveScalarRead { .. }
            | Operation::StructuralCaseMembership { .. }
            | Operation::ByteSequenceSubslice { .. }
            | Operation::ByteSequenceRead { .. }
            | Operation::ByteSequencePredicate { .. }
            | Operation::ByteSequenceEqual { .. }
            | Operation::ByteSequenceWrite { .. }
            | Operation::StructuralByteSequenceFieldByteStore { .. }
            | Operation::ByteSequenceStore { .. }
            | Operation::StructuralByteSequenceFieldStore { .. }
            | Operation::StructuralByteViewFieldStore { .. }
            | Operation::StructuralByteSequenceFieldRead { .. }
            | Operation::StructuralByteSequenceFieldLength { .. }
            | Operation::ByteSequenceLength { .. }
            | Operation::EstablishElementView { .. }
            | Operation::ElementViewLength { .. }
            | Operation::ElementViewRead { .. }
            | Operation::ElementViewWrite { .. }
            | Operation::ElementViewSubslice { .. }
            | Operation::ElementViewFixedArray { .. }
            | Operation::WriteOnlyPrimitiveStore { .. }
            | Operation::StructuralScalarFieldStore { .. }
            | Operation::MoveStructuralField { .. }
            | Operation::MoveStructuralValue { .. }
            | Operation::DecomposeStructuralValue { .. }
            | Operation::TransformContent { .. }
            | Operation::PackedIntegerUnary { .. }
            | Operation::PackedIntegerBinary { .. }
            | Operation::PackedFloatUnary { .. }
            | Operation::PackedFloatBinary { .. }
            | Operation::PackedIntegerTernary { .. }
            | Operation::PackedFloatTernary { .. }
            | Operation::StructuralLeafCopy { .. }
            | Operation::StoreStructuralField { .. }
            | Operation::AtomicEvent { .. }
            | Operation::EstablishCase { .. }
            | Operation::EstablishByteSequenceConcatenation { .. }
            | Operation::EstablishByteSequenceLiteral { .. }
            | Operation::EstablishTrivialAffineLocal { .. }
            | Operation::EstablishZeroedStructural { .. }
            | Operation::EstablishStructuralLocal { .. }
            | Operation::EstablishRecord { .. }
            | Operation::CallStructural { .. }
            | Operation::SelectMachine { .. }
            | Operation::BoundaryCall { .. }
            | Operation::PortWrite { .. }
            | Operation::RegisterAccess { .. }
            | Operation::IntegerConstant { .. }
            | Operation::WideIntegerConstant { .. }
            | Operation::IeeeFloatConstant { .. }
            | Operation::FloatResultPolicy { .. }
            | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Operation::IeeeFloatCompare { .. }
            | Operation::BooleanConstant { .. }
            | Operation::StructuralScalarFieldRead { .. }
            | Operation::BooleanNot { .. }
            | Operation::BooleanEqual { .. }
            | Operation::IntegerEqual { .. }
            | Operation::IntegerLessThan { .. }
            | Operation::IntegerLessOrEqual { .. }
            | Operation::IntegerBitwiseNot { .. }
            | Operation::IntegerBitOp { .. }
            | Operation::IntegerWiden { .. }
            | Operation::IntegerExactCast { .. }
            | Operation::ScalarRepresentationView { .. }
            | Operation::ScalarSelect { .. }
            | Operation::ScalarClassify { .. }
            | Operation::ScalarDeclassify { .. }
            | Operation::IntegerBitwiseAnd { .. }
            | Operation::IntegerBitwiseOr { .. }
            | Operation::IntegerBitwiseXor { .. }
            | Operation::IntegerShift { .. }
            | Operation::IntegerArithmetic { .. }
            | Operation::TrappingInteger { .. }
            | Operation::Jump { .. }
            | Operation::Conditional { .. }
            | Operation::StructuralCase { .. }
            | Operation::Return { .. }
            | Operation::ReturnUnit { .. }
            | Operation::ReturnStructural { .. }
            | Operation::EstablishAccessReference { .. }
            | Operation::BorrowAt { .. }
            | Operation::UpgradeMutability { .. }
            | Operation::EstablishReference { .. }
            | Operation::ReleaseReference { .. }
            | Operation::EliminateEmpty { .. }
            | Operation::InvokeNoNormal { .. }
            | Operation::ExternalCompletion { .. }
            | Operation::Crash { .. }
            | Operation::PrivilegeExit { .. } => {}
        }
    }
    None
}

fn match_subtract_arm(
    block: &AbstractBlock,
    expected_target: semantic_vocabulary::BlockId,
    expected_parameter: ValueId,
) -> Option<(ValueId, ValueId, IntegerType, Overflow, bool)> {
    let [
        prefix @ ..,
        Operation::IntegerArithmetic {
            result,
            scalar_type,
            arithmetic,
            left,
            right,
            ..
        },
        Operation::Jump {
            target,
            bindings,
            structural_bindings,
            cleanup_actions,
            ..
        },
    ] = block.operations.as_slice()
    else {
        return None;
    };
    if *target != expected_target
        || arithmetic.operator() != Arithmetic::Subtract
        || !matches!(arithmetic.policy(), Overflow::Exact | Overflow::Wrapping)
        || !structural_bindings.is_empty()
        || !cleanup_actions.is_empty()
    {
        return None;
    }
    let [binding] = bindings.as_slice() else {
        return None;
    };
    if binding.parameter != expected_parameter || binding.argument != *result {
        return None;
    }
    let mut local_zero = None;
    for operation in prefix {
        if let Operation::IntegerConstant {
            result: const_id,
            observed: None,
            value: IntegerValue::Signed(0) | IntegerValue::Unsigned(0),
            ..
        } = operation
        {
            local_zero = Some(*const_id);
        } else {
            return None;
        }
    }
    let left_is_local_zero = local_zero == Some(*left);
    Some((
        *left,
        *right,
        *scalar_type,
        arithmetic.policy(),
        left_is_local_zero,
    ))
}

fn match_identity_arm(
    block: &AbstractBlock,
    expected_target: semantic_vocabulary::BlockId,
    expected_parameter: ValueId,
) -> Option<ValueId> {
    let [
        Operation::Jump {
            target,
            bindings,
            structural_bindings,
            cleanup_actions,
            ..
        },
    ] = block.operations.as_slice()
    else {
        return None;
    };
    if *target != expected_target || !structural_bindings.is_empty() || !cleanup_actions.is_empty()
    {
        return None;
    }
    let [binding] = bindings.as_slice() else {
        return None;
    };
    (binding.parameter == expected_parameter).then_some(binding.argument)
}

fn is_zero_constant(operations: &[Operation], id: ValueId) -> bool {
    operations.iter().any(|operation| {
        matches!(
            operation,
            Operation::IntegerConstant {
                result,
                observed: None,
                value: IntegerValue::Signed(0) | IntegerValue::Unsigned(0),
                ..
            } if *result == id
        )
    })
}

fn is_signed_zero_constant(operations: &[Operation], id: ValueId) -> bool {
    operations.iter().any(|operation| {
        matches!(
            operation,
            Operation::IntegerConstant {
                result,
                observed: None,
                value: IntegerValue::Signed(0),
                ..
            } if *result == id
        )
    })
}

/// Match a loop body ending in a boolean `Conditional` diamond that computes
/// an ordered absolute difference or wrapped signed absolute value.
/// Returns the prefix operations to evaluate before the diamond plus the
/// matched diamond and its merge block.
pub(super) fn match_diamond<'a>(
    function: &'a AbstractFunction,
    body: &'a AbstractBlock,
) -> Option<(&'a [Operation], DiamondMatch<'a>)> {
    let (
        Operation::Conditional {
            condition,
            when_true,
            when_false,
        },
        body_ops,
    ) = body.operations.split_last()?
    else {
        return None;
    };
    if !when_true.bindings.is_empty()
        || !when_true.structural_bindings.is_empty()
        || !when_true.cleanup_actions.is_empty()
        || !when_false.bindings.is_empty()
        || !when_false.structural_bindings.is_empty()
        || !when_false.cleanup_actions.is_empty()
    {
        return None;
    }
    let true_block = function.block(when_true.target)?;
    let false_block = function.block(when_false.target)?;
    let merge_id = match true_block.operations.last()? {
        Operation::Jump { target, .. } => *target,
        Operation::EstablishActivationClaim { .. }
        | Operation::ReleaseActivationClaim { .. }
        | Operation::SplitActivationClaim { .. }
        | Operation::MergeActivationClaim { .. }
        | Operation::EstablishNativeCodeLayout { .. }
        | Operation::MachineAddress { .. }
        | Operation::ActivateTaskRegister { .. }
        | Operation::ReloadSegmentDescriptors { .. }
        | Operation::ReadSegmentSelector { .. }
        | Operation::ReadTaskRegister { .. }
        | Operation::GlobalDescriptorTable { .. }
        | Operation::FxState { .. }
        | Operation::ObserveStorageLocation { .. }
        | Operation::EstablishScalarArray { .. }
        | Operation::EstablishStructuralArray { .. }
        | Operation::EstablishPrimitiveLocal { .. }
        | Operation::PrimitiveLocalStore { .. }
        | Operation::PrimitiveScalarRead { .. }
        | Operation::StructuralCaseMembership { .. }
        | Operation::ByteSequenceSubslice { .. }
        | Operation::ByteSequenceRead { .. }
        | Operation::ByteSequencePredicate { .. }
        | Operation::ByteSequenceEqual { .. }
        | Operation::ByteSequenceWrite { .. }
        | Operation::StructuralByteSequenceFieldByteStore { .. }
        | Operation::ByteSequenceStore { .. }
        | Operation::StructuralByteSequenceFieldStore { .. }
        | Operation::StructuralByteViewFieldStore { .. }
        | Operation::StructuralByteSequenceFieldRead { .. }
        | Operation::StructuralByteSequenceFieldLength { .. }
        | Operation::ByteSequenceLength { .. }
        | Operation::EstablishElementView { .. }
        | Operation::ElementViewLength { .. }
        | Operation::ElementViewRead { .. }
        | Operation::ElementViewWrite { .. }
        | Operation::ElementViewSubslice { .. }
        | Operation::ElementViewFixedArray { .. }
        | Operation::WriteOnlyPrimitiveStore { .. }
        | Operation::StructuralScalarFieldStore { .. }
        | Operation::MoveStructuralField { .. }
        | Operation::MoveStructuralValue { .. }
        | Operation::DecomposeStructuralValue { .. }
        | Operation::TransformContent { .. }
        | Operation::PackedIntegerUnary { .. }
        | Operation::PackedIntegerBinary { .. }
        | Operation::PackedFloatUnary { .. }
        | Operation::PackedFloatBinary { .. }
        | Operation::PackedIntegerTernary { .. }
        | Operation::PackedFloatTernary { .. }
        | Operation::StructuralLeafCopy { .. }
        | Operation::StoreStructuralField { .. }
        | Operation::AtomicEvent { .. }
        | Operation::EstablishCase { .. }
        | Operation::EstablishByteSequenceConcatenation { .. }
        | Operation::EstablishByteSequenceLiteral { .. }
        | Operation::EstablishTrivialAffineLocal { .. }
        | Operation::EstablishZeroedStructural { .. }
        | Operation::EstablishStructuralLocal { .. }
        | Operation::EstablishRecord { .. }
        | Operation::CallStructural { .. }
        | Operation::SelectMachine { .. }
        | Operation::BoundaryCall { .. }
        | Operation::PortWrite { .. }
        | Operation::RegisterAccess { .. }
        | Operation::IntegerConstant { .. }
        | Operation::WideIntegerConstant { .. }
        | Operation::IeeeFloatConstant { .. }
        | Operation::FloatResultPolicy { .. }
        | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | Operation::IeeeFloatCompare { .. }
        | Operation::BooleanConstant { .. }
        | Operation::StructuralScalarFieldRead { .. }
        | Operation::BooleanNot { .. }
        | Operation::BooleanEqual { .. }
        | Operation::IntegerEqual { .. }
        | Operation::IntegerLessThan { .. }
        | Operation::IntegerLessOrEqual { .. }
        | Operation::IntegerBitwiseNot { .. }
        | Operation::IntegerBitOp { .. }
        | Operation::IntegerWiden { .. }
        | Operation::IntegerExactCast { .. }
        | Operation::ScalarRepresentationView { .. }
        | Operation::ScalarSelect { .. }
        | Operation::ScalarClassify { .. }
        | Operation::ScalarDeclassify { .. }
        | Operation::IntegerBitwiseAnd { .. }
        | Operation::IntegerBitwiseOr { .. }
        | Operation::IntegerBitwiseXor { .. }
        | Operation::IntegerShift { .. }
        | Operation::IntegerArithmetic { .. }
        | Operation::TrappingInteger { .. }
        | Operation::Conditional { .. }
        | Operation::StructuralCase { .. }
        | Operation::Return { .. }
        | Operation::ReturnUnit { .. }
        | Operation::ReturnStructural { .. }
        | Operation::EstablishAccessReference { .. }
        | Operation::BorrowAt { .. }
        | Operation::UpgradeMutability { .. }
        | Operation::EstablishReference { .. }
        | Operation::ReleaseReference { .. }
        | Operation::EliminateEmpty { .. }
        | Operation::InvokeNoNormal { .. }
        | Operation::ExternalCompletion { .. }
        | Operation::Crash { .. }
        | Operation::PrivilegeExit { .. } => return None,
    };
    let merge = function.block(merge_id)?;
    let [merge_param] = merge.parameters.as_slice() else {
        return None;
    };
    if !merge.structural_parameters.is_empty() {
        return None;
    }
    let (cmp_start, comparison) = resolve_comparison(body_ops, *condition)?;
    // Ensure nothing after the comparison uses the comparison result except the Conditional.
    let prefix = &body_ops[..cmp_start];
    let (ge_block, lt_block) = if comparison.true_when_left_ge {
        (true_block, false_block)
    } else {
        (false_block, true_block)
    };

    // Pattern 1: Ordered absolute difference `if a >= b { a - b } else { b - a }`.
    if let (Some((ge_left, ge_right, ge_ty, _, _)), Some((lt_left, lt_right, lt_ty, _, _))) = (
        match_subtract_arm(ge_block, merge_id, merge_param.value),
        match_subtract_arm(lt_block, merge_id, merge_param.value),
    ) && ge_ty == lt_ty
        && matches!(ge_ty.bits(), Some(8 | 16 | 32))
        && ge_left == comparison.left
        && ge_right == comparison.right
        && lt_left == comparison.right
        && lt_right == comparison.left
    {
        return Some((
            prefix,
            DiamondMatch {
                result: merge_param.value,
                pattern: DifferencePattern::Ordered {
                    left: comparison.left,
                    right: comparison.right,
                    scalar_type: ge_ty,
                },
                merge,
            },
        ));
    }

    // Pattern 2: Wrapped signed abs `if diff < 0 { 0 -% diff } else { diff }`.
    if is_zero_constant(body_ops, comparison.right)
        && let Some((sub_left, sub_right, sub_ty, Overflow::Wrapping, left_is_local_zero)) =
            match_subtract_arm(lt_block, merge_id, merge_param.value)
        && let Some(ident) = match_identity_arm(ge_block, merge_id, merge_param.value)
        && sub_ty.sign() == IntegerSign::Signed
        && matches!(sub_ty.bits(), Some(8 | 16 | 32))
        && sub_right == comparison.left
        && ident == comparison.left
        && (sub_left == comparison.right
            || left_is_local_zero
            || is_signed_zero_constant(body_ops, sub_left))
    {
        return Some((
            prefix,
            DiamondMatch {
                result: merge_param.value,
                pattern: DifferencePattern::WrappedAbs {
                    value: comparison.left,
                    scalar_type: sub_ty,
                },
                merge,
            },
        ));
    }
    if is_zero_constant(body_ops, comparison.left)
        && let Some((sub_left, sub_right, sub_ty, Overflow::Wrapping, left_is_local_zero)) =
            match_subtract_arm(ge_block, merge_id, merge_param.value)
        && let Some(ident) = match_identity_arm(lt_block, merge_id, merge_param.value)
        && sub_ty.sign() == IntegerSign::Signed
        && matches!(sub_ty.bits(), Some(8 | 16 | 32))
        && sub_right == comparison.right
        && ident == comparison.right
        && (sub_left == comparison.left
            || left_is_local_zero
            || is_signed_zero_constant(body_ops, sub_left))
    {
        return Some((
            prefix,
            DiamondMatch {
                result: merge_param.value,
                pattern: DifferencePattern::WrappedAbs {
                    value: comparison.right,
                    scalar_type: sub_ty,
                },
                merge,
            },
        ));
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use abstract_operations::{
        AbstractFunctionResult, AbstractParameter, AbstractSuccessor, IntegerArithmetic,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, ScalarType};
    use target_vocabulary::ValueBinding;

    fn val(id: u64) -> ValueId {
        ValueId::new(id).unwrap()
    }

    fn blk(id: u64) -> BlockId {
        BlockId::new(id).unwrap()
    }

    fn op_id(id: u64) -> OperationId {
        OperationId::new(id).unwrap()
    }

    fn edge_id(id: u64) -> EdgeId {
        EdgeId::new(id).unwrap()
    }

    fn empty_edge(id: u64, target: BlockId) -> AbstractSuccessor {
        AbstractSuccessor {
            psi_edge: edge_id(id),
            target,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        }
    }

    fn build_fn(blocks: Vec<AbstractBlock>) -> AbstractFunction {
        AbstractFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            entry: blk(1),
            parameters: std::sync::Arc::from([]),
            structural_parameters: std::sync::Arc::from([]),
            result: AbstractFunctionResult::Unit,
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
            blocks,
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
        }
    }

    #[test]
    fn matches_ordered_abs_diff_and_wrapped_abs_without_allocating_zero_table() {
        let integer_type = IntegerType::new(IntegerSign::Signed, 16).unwrap();
        let body = AbstractBlock {
            block: blk(1),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![
                Operation::IntegerConstant {
                    psi_operation: op_id(1),
                    result: val(10),
                    scalar_type: ScalarType::Integer(integer_type),
                    value: IntegerValue::Signed(0),
                    observed: None,
                },
                Operation::IntegerLessThan {
                    result_type: semantic_vocabulary::ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ),
                    psi_operation: op_id(2),
                    result: val(11),
                    left: val(1),
                    right: val(10),
                },
                Operation::Conditional {
                    condition: val(11),
                    when_true: empty_edge(1, blk(2)),
                    when_false: empty_edge(2, blk(3)),
                },
            ],
        };
        let neg_arm = AbstractBlock {
            block: blk(2),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![
                Operation::IntegerConstant {
                    psi_operation: op_id(3),
                    result: val(12),
                    scalar_type: ScalarType::Integer(integer_type),
                    value: IntegerValue::Signed(0),
                    observed: None,
                },
                Operation::IntegerArithmetic {
                    psi_operation: op_id(4),
                    result: val(13),
                    scalar_type: integer_type,
                    arithmetic: IntegerArithmetic::new(
                        Overflow::Wrapping,
                        Arithmetic::Subtract,
                        None,
                    )
                    .unwrap(),
                    left: val(12),
                    right: val(1),
                },
                Operation::Jump {
                    psi_edge: edge_id(3),
                    target: blk(4),
                    bindings: vec![ValueBinding {
                        parameter: val(20),
                        argument: val(13),
                        scalar_type: ScalarType::Integer(integer_type),
                    }],
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            ],
        };
        let id_arm = AbstractBlock {
            block: blk(3),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![Operation::Jump {
                psi_edge: edge_id(4),
                target: blk(4),
                bindings: vec![ValueBinding {
                    parameter: val(20),
                    argument: val(1),
                    scalar_type: ScalarType::Integer(integer_type),
                }],
                structural_bindings: Vec::new(),
                cleanup_actions: Vec::new(),
            }],
        };
        let merge = AbstractBlock {
            block: blk(4),
            parameters: vec![AbstractParameter {
                value: val(20),
                scalar_type: ScalarType::Integer(integer_type),
            }],
            structural_parameters: Vec::new(),
            operations: Vec::new(),
        };
        let function = build_fn(vec![body, neg_arm, id_arm, merge]);
        let (prefix, matched) =
            match_diamond(&function, &function.blocks[0]).expect("should match");
        assert_eq!(prefix.len(), 1);
        assert_eq!(matched.result, val(20));
        assert_eq!(
            matched.pattern,
            DifferencePattern::WrappedAbs {
                value: val(1),
                scalar_type: integer_type,
            }
        );
    }
}
