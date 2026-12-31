// Redundant proof-obligation check elision.

use super::*;

/// Simplifies tautological self-comparisons, self-cancellations, absorbing
/// constants (`x & 0`, `x *% 0`, `x | ~0`), and negated total-order integer
/// comparisons (`!(a < b) -> b <= a`, `!(a <= b) -> b < a`) on pure,
/// check-free scalar ops while keeping value IDs intact.
#[cfg(test)]
pub(super) fn elide_proof_checks(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let qualification_values = qualification_values_for_machine(machine.id, scalar_qualifications);
    let mut protected = LazyProtectedValues::new(&qualification_values);
    let mut snapshot = LazyMachineSnapshot::default();
    elide_proof_checks_lazy(machine, tables, &mut protected, &mut snapshot);
}

pub(super) fn elide_proof_checks_lazy(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    protected_cache: &mut LazyProtectedValues<'_>,
    snapshot: &mut LazyMachineSnapshot,
) {
    let mut short_circuit_guards = IdSet::default();
    let mut int_consts: IdTable<ValueId, Option<IntegerValue>> =
        runtime_value_table(machine, tables, None);
    let mut bool_consts: IdTable<ValueId, Option<bool>> =
        runtime_value_table(machine, tables, None);
    let mut int_ord_defs: IdTable<ValueId, Option<(bool, ValueId, ValueId)>> =
        runtime_value_table(machine, tables, None);
    for block in &machine.blocks {
        // A short-circuit edge can pass its guard as a join argument.
        // Keep the guard's definition tied to the original comparison so
        // rechecking can transport the same branch fact through the join.
        if let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = &block.terminator
            && (when_true.arguments.contains(condition) || when_false.arguments.contains(condition))
        {
            short_circuit_guards.insert(*condition);
        }
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            match operation.kind {
                OperationKind::IntegerConstant { value } => {
                    if let Some(slot) = int_consts.get_mut(result.id) {
                        *slot = Some(value);
                    }
                }
                OperationKind::BooleanConstant { value } => {
                    if let Some(slot) = bool_consts.get_mut(result.id) {
                        *slot = Some(value);
                    }
                }
                OperationKind::IntegerLessThan { left, right } => {
                    if let Some(slot) = int_ord_defs.get_mut(result.id) {
                        *slot = Some((true, left, right));
                    }
                }
                OperationKind::IntegerLessOrEqual { left, right } => {
                    if let Some(slot) = int_ord_defs.get_mut(result.id) {
                        *slot = Some((false, left, right));
                    }
                }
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
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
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
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. } => {}
            }
        }
    }
    for block_slot in 0..machine.blocks.len() {
        for op_slot in 0..machine.blocks[block_slot].operations.len() {
            let operation = &machine.blocks[block_slot].operations[op_slot];
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO
                || result.secrecy.is_secret()
                || short_circuit_guards.contains(result.id)
            {
                continue;
            }
            let replacement = match operation.kind {
                OperationKind::BooleanEqual { left, right } if left == right => {
                    Some(OperationKind::BooleanConstant { value: true })
                }
                OperationKind::BooleanEqual { left, right } => {
                    let negated_operand =
                        if bool_consts.get(right).copied().flatten() == Some(false) {
                            Some(left)
                        } else if bool_consts.get(left).copied().flatten() == Some(false) {
                            Some(right)
                        } else {
                            None
                        };
                    negated_operand.map(|operand| {
                        match int_ord_defs.get(operand).copied().flatten() {
                            Some((true, left_operand, right_operand)) => {
                                OperationKind::IntegerLessOrEqual {
                                    left: right_operand,
                                    right: left_operand,
                                }
                            }
                            Some((false, left_operand, right_operand)) => {
                                OperationKind::IntegerLessThan {
                                    left: right_operand,
                                    right: left_operand,
                                }
                            }
                            None => OperationKind::BooleanNot { operand },
                        }
                    })
                }
                OperationKind::IntegerEqual { left, right }
                | OperationKind::IntegerLessOrEqual { left, right }
                    if left == right =>
                {
                    Some(OperationKind::BooleanConstant { value: true })
                }
                OperationKind::IntegerLessThan { left, right } if left == right => {
                    Some(OperationKind::BooleanConstant { value: false })
                }
                OperationKind::BooleanNot { operand } => {
                    match int_ord_defs.get(operand).copied().flatten() {
                        Some((true, left, right)) => Some(OperationKind::IntegerLessOrEqual {
                            left: right,
                            right: left,
                        }),
                        Some((false, left, right)) => Some(OperationKind::IntegerLessThan {
                            left: right,
                            right: left,
                        }),
                        None => None,
                    }
                }
                OperationKind::WrappingIntegerSubtract { left, right }
                | OperationKind::SaturatingIntegerSubtract { left, right }
                | OperationKind::IntegerBitwiseXor { left, right }
                    if left == right =>
                {
                    zero_constant(result.scalar_type)
                }
                OperationKind::IntegerBitwiseAnd { left, right }
                | OperationKind::WrappingIntegerMultiply { left, right }
                | OperationKind::SaturatingIntegerMultiply { left, right }
                    if int_consts
                        .get(left)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_zero)
                        || int_consts
                            .get(right)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_zero) =>
                {
                    zero_constant(result.scalar_type)
                }
                OperationKind::WrappingIntegerShiftLeft { value, .. }
                | OperationKind::WrappingIntegerShiftRight { value, .. }
                    if int_consts
                        .get(value)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_zero) =>
                {
                    zero_constant(result.scalar_type)
                }
                OperationKind::IntegerBitwiseOr { left, right } => {
                    all_ones_value(result.scalar_type).and_then(|all_ones| {
                        (int_consts.get(left).copied().flatten() == Some(all_ones)
                            || int_consts.get(right).copied().flatten() == Some(all_ones))
                        .then_some(OperationKind::IntegerConstant { value: all_ones })
                    })
                }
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
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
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
            };
            if let Some(replacement) = replacement
                && replacement != operation.kind
                && !protected_cache.get(machine, tables).contains(result.id)
            {
                snapshot.ensure_machine(machine);
                machine.blocks[block_slot].operations[op_slot].kind = replacement;
            }
        }
    }
}
