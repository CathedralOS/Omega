// Forward sparse conditional constant propagation over lowered scalar operations.

use super::*;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Fact {
    /// Not yet supplied by any reachable predecessor or definition.
    #[default]
    Unseen,
    Boolean(bool),
    Integer(IntegerValue),
    Varying,
}

impl Fact {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unseen, value) | (value, Self::Unseen) => value,
            (left, right) if left == right => left,
            _ => Self::Varying,
        }
    }
}

/// Constant lattice state and dependent blocks for one SSA value. Re-queues
/// readers whenever a new reachable predecessor weakens the fact.
#[derive(Default)]
pub(super) struct ValueState {
    fact: Fact, // Current lattice state (`Unseen` -> constant -> `Varying`); monotone under `join`.
    pub(super) readers: IdSet<BlockId>, // Blocks that read this value; re-queued whenever `fact` weakens.
}

#[derive(Default)]
pub(super) struct Worklist {
    queue: VecDeque<BlockId>, // FIFO propagation order.
    queued: IdSet<BlockId>,   // Membership mirror of `queue` so each block is queued at most once.
}

impl Worklist {
    fn push(&mut self, block: BlockId) {
        if self.queued.insert(block) {
            self.queue.push_back(block);
        }
    }

    fn pop(&mut self) -> Option<BlockId> {
        let block = self.queue.pop_front()?;
        self.queued.remove(block);
        Some(block)
    }
}

pub(super) fn eval_integer_bit_op(
    scalar_type: IntegerType,
    operation: ScalarBitOperation,
    operand: IntegerValue,
) -> Option<IntegerValue> {
    if !scalar_type.is_computational()
        || scalar_type.sign() != IntegerSign::Unsigned
        || !scalar_type.admits(operand)
    {
        return None;
    }
    let IntegerValue::Unsigned(raw) = operand else {
        return None;
    };
    let bits = u64::try_from(raw).ok()?;
    let result = match (scalar_type.bits(), operation) {
        (Some(64), ScalarBitOperation::TrailingZeros) => u64::from(bits.trailing_zeros()),
        (Some(32), ScalarBitOperation::TrailingZeros) => u64::from((bits as u32).trailing_zeros()),
        (Some(64), ScalarBitOperation::LeadingZeros) => u64::from(bits.leading_zeros()),
        (Some(32), ScalarBitOperation::LeadingZeros) => u64::from((bits as u32).leading_zeros()),
        (Some(64), ScalarBitOperation::SwapBytes) => bits.swap_bytes(),
        (Some(32), ScalarBitOperation::SwapBytes) => u64::from((bits as u32).swap_bytes()),
        (Some(64), ScalarBitOperation::CountOnes) => u64::from(bits.count_ones()),
        (Some(32), ScalarBitOperation::CountOnes) => u64::from((bits as u32).count_ones()),
        _ => return None,
    };
    Some(IntegerValue::Unsigned(u128::from(result)))
}

pub(super) struct Propagation<'a> {
    blocks: &'a [Block],
    reached: IdSet<BlockId>,
    pending: Worklist,
    values: IdTable<ValueId, ValueState>,
    integer_types: IdTable<ValueId, Option<IntegerType>>,
}

impl<'a> Propagation<'a> {
    fn block(&self, id: BlockId) -> &'a Block {
        // The first check verified dense 1-based block IDs.
        &self.blocks[usize::try_from(id.get() - 1).expect("checked block ordinal")]
    }

    fn read(&mut self, block: BlockId, value: ValueId) -> Fact {
        let state = self.values.get_mut(value).expect("checked scalar use");
        // Deduplicate reader blocks across repeated loop visits in O(1).
        state.readers.insert(block);
        state.fact
    }

    fn integer_type(&self, value: ValueId) -> Option<IntegerType> {
        self.integer_types.get(value).copied().flatten()
    }

    fn merge(&mut self, value: ValueId, incoming: Fact) {
        let state = self
            .values
            .get_mut(value)
            .expect("checked scalar definition");
        let joined = state.fact.join(incoming);
        if joined != state.fact {
            state.fact = joined;
            for reader in state.readers.iter() {
                self.pending.push(reader);
            }
        }
    }

    fn reach(&mut self, target: BlockId) {
        if self.reached.insert(target) {
            self.pending.push(target);
        }
    }

    fn arrive(&mut self, from: BlockId, target: BlockId, arguments: Option<&[ValueId]>) {
        self.reach(target);
        let destination = self.block(target);
        for (position, formal) in destination.parameters.iter().enumerate() {
            let incoming = arguments
                .and_then(|args| args.get(position))
                .map(|&argument| self.read(from, argument))
                .unwrap_or(Fact::Varying);
            self.merge(formal.id, incoming);
        }
    }

    fn evaluate(
        &mut self,
        block: BlockId,
        result_type: ScalarType,
        operation: &OperationKind,
    ) -> Fact {
        use OperationKind as Op;
        match *operation {
            Op::BooleanConstant { value } => Fact::Boolean(value),
            Op::IntegerConstant { value } => Fact::Integer(value),
            Op::BooleanNot { operand } => match self.read(block, operand) {
                Fact::Boolean(value) => Fact::Boolean(!value),
                Fact::Unseen => Fact::Unseen,
                Fact::Integer(_) | Fact::Varying => Fact::Varying,
            },
            Op::BooleanEqual { left, right }
            | Op::IntegerEqual { left, right }
            | Op::IntegerLessThan { left, right }
            | Op::IntegerLessOrEqual { left, right } => {
                let left_fact = self.read(block, left);
                let right_fact = self.read(block, right);
                if left == right {
                    if matches!(left_fact, Fact::Unseen) {
                        return Fact::Unseen;
                    }
                    return Fact::Boolean(match operation {
                        Op::IntegerLessThan { .. } => false,
                        Op::BooleanEqual { .. }
                        | Op::IntegerEqual { .. }
                        | Op::IntegerLessOrEqual { .. } => true,
                        Op::CpuSupports { .. }
                        | Op::ActivateTaskRegister { .. }
                        | Op::PackedIntegerUnary { .. }
                        | Op::PackedIntegerBinary { .. }
                        | Op::PackedIntegerTernary { .. }
                        | Op::PackedFloatUnary { .. }
                        | Op::PackedFloatBinary { .. }
                        | Op::PackedFloatTernary { .. }
                        | Op::ReadTaskRegister { .. }
                        | Op::ReloadSegmentDescriptors { .. }
                        | Op::ReadSegmentSelector { .. }
                        | Op::ReadScalarApplication { .. }
                        | Op::EstablishNativeCodeLayout { .. }
                        | Op::MachineAddress { .. }
                        | Op::BorrowAt { .. }
                        | Op::UpgradeMutability { .. }
                        | Op::StorageAddress { .. }
                        | Op::StorageAlignment { .. }
                        | Op::FixedArrayLength { .. }
                        | Op::GlobalDescriptorTable { .. }
                        | Op::FxState { .. }
                        | Op::EstablishAccessReference { .. }
                        | Op::EstablishReference { .. }
                        | Op::ReleaseReference { .. }
                        | Op::EstablishScalarArray { .. }
                        | Op::EstablishActivationClaim { .. }
                        | Op::ReleaseActivationClaim { .. }
                        | Op::SplitActivationClaim { .. }
                        | Op::MergeActivationClaim { .. }
                        | Op::EstablishStructuralArray { .. }
                        | Op::EstablishZeroedStructural { .. }
                        | Op::EstablishStructuralLocal { .. }
                        | Op::EstablishPrimitiveLocal { .. }
                        | Op::PrimitiveScalarRead { .. }
                        | Op::StructuralByteSequenceFieldLength { .. }
                        | Op::StructuralByteSequenceFieldByteStore { .. }
                        | Op::WriteOnlyPrimitiveStore { .. }
                        | Op::ByteSequenceStore { .. }
                        | Op::StructuralByteSequenceFieldStore { .. }
                        | Op::StructuralByteViewFieldStore { .. }
                        | Op::StructuralByteSequenceFieldRead { .. }
                        | Op::StructuralScalarFieldStore { .. }
                        | Op::MoveStructuralField { .. }
                        | Op::StoreStructuralField { .. }
                        | Op::EstablishScalarCase { .. }
                        | Op::EstablishStructuralCase { .. }
                        | Op::StructuralCaseMembership { .. }
                        | Op::MoveStructuralValue { .. }
                        | Op::DecomposeStructuralValue { .. }
                        | Op::TransformContent { .. }
                        | Op::StructuralLeafCopy { .. }
                        | Op::StructuralCaseLeafCopy { .. }
                        | Op::EstablishByteSequenceConcatenation { .. }
                        | Op::EstablishByteSequenceLiteral { .. }
                        | Op::ByteSequenceLength { .. }
                        | Op::ByteSequenceRead { .. }
                        | Op::ByteSequenceWrite { .. }
                        | Op::ByteSequenceSubslice { .. }
                        | Op::ByteSequencePredicate { .. }
                        | Op::ByteSequenceEqual { .. }
                        | Op::EstablishElementView { .. }
                        | Op::EstablishMutableElementView { .. }
                        | Op::ElementViewLength { .. }
                        | Op::ElementViewRead { .. }
                        | Op::ElementViewSubslice { .. }
                        | Op::ElementViewFixedArray { .. }
                        | Op::ElementViewWrite { .. }
                        | Op::EstablishTrivialAffineLocal { .. }
                        | Op::EstablishRecord { .. }
                        | Op::SelectMachine { .. }
                        | Op::CallMachine { .. }
                        | Op::Call { .. }
                        | Op::CallUnit { .. }
                        | Op::CallStructuralScalar { .. }
                        | Op::CallStructural { .. }
                        | Op::CallStructuralWithScalarArguments { .. }
                        | Op::BoundaryCall { .. }
                        | Op::PortWrite { .. }
                        | Op::RegisterAccess { .. }
                        | Op::IntegerConstant { .. }
                        | Op::BooleanConstant { .. }
                        | Op::IeeeFloatConstant { .. }
                        | Op::FloatResultPolicy { .. }
                        | Op::IeeeFloatCompare { .. }
                        | Op::ScalarRepresentationView { .. }
                        | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | Op::ScalarStructuralField { .. }
                        | Op::BooleanNot { .. }
                        | Op::IntegerBitwiseNot { .. }
                        | Op::IntegerBitOp { .. }
                        | Op::IntegerWiden { .. }
                        | Op::IntegerExactCast { .. }
                        | Op::IntegerBitwiseAnd { .. }
                        | Op::IntegerBitwiseOr { .. }
                        | Op::IntegerBitwiseXor { .. }
                        | Op::WrappingIntegerShiftLeft { .. }
                        | Op::WrappingIntegerShiftRight { .. }
                        | Op::ExactIntegerShiftLeft { .. }
                        | Op::ExactIntegerShiftRight { .. }
                        | Op::ExactIntegerAdd { .. }
                        | Op::ExactIntegerSubtract { .. }
                        | Op::ExactIntegerMultiply { .. }
                        | Op::ExactIntegerDivide { .. }
                        | Op::ExactIntegerRemainder { .. }
                        | Op::WrappingIntegerDivide { .. }
                        | Op::WrappingIntegerRemainder { .. }
                        | Op::SaturatingIntegerDivide { .. }
                        | Op::SaturatingIntegerRemainder { .. }
                        | Op::WrappingIntegerAdd { .. }
                        | Op::SaturatingIntegerAdd { .. }
                        | Op::WrappingIntegerSubtract { .. }
                        | Op::SaturatingIntegerSubtract { .. }
                        | Op::WrappingIntegerMultiply { .. }
                        | Op::SaturatingIntegerMultiply { .. }
                        | Op::TrappingInteger { .. }
                        | Op::AtomicAccess { .. }
                        | Op::ScalarSelect { .. }
                        | Op::ScalarClassify { .. }
                        | Op::ScalarDeclassify { .. }
                        | Op::ReclassifyStorage { .. }
                        | Op::AtomicFence { .. } => unreachable!(),
                    });
                }
                let ordering = match (left_fact, right_fact) {
                    (Fact::Varying, _) | (_, Fact::Varying) => return Fact::Varying,
                    (Fact::Unseen, _) | (_, Fact::Unseen) => return Fact::Unseen,
                    (Fact::Boolean(left), Fact::Boolean(right)) => left.cmp(&right),
                    (
                        Fact::Integer(IntegerValue::Signed(left)),
                        Fact::Integer(IntegerValue::Signed(right)),
                    ) => left.cmp(&right),
                    (
                        Fact::Integer(IntegerValue::Unsigned(left)),
                        Fact::Integer(IntegerValue::Unsigned(right)),
                    ) => left.cmp(&right),
                    _ => return Fact::Varying,
                };
                Fact::Boolean(match operation {
                    Op::IntegerLessThan { .. } => ordering.is_lt(),
                    Op::IntegerLessOrEqual { .. } => ordering.is_le(),
                    Op::CpuSupports { .. }
                    | Op::ActivateTaskRegister { .. }
                    | Op::PackedIntegerUnary { .. }
                    | Op::PackedIntegerBinary { .. }
                    | Op::PackedIntegerTernary { .. }
                    | Op::PackedFloatUnary { .. }
                    | Op::PackedFloatBinary { .. }
                    | Op::PackedFloatTernary { .. }
                    | Op::ReadTaskRegister { .. }
                    | Op::ReloadSegmentDescriptors { .. }
                    | Op::ReadSegmentSelector { .. }
                    | Op::ReadScalarApplication { .. }
                    | Op::EstablishNativeCodeLayout { .. }
                    | Op::MachineAddress { .. }
                    | Op::BorrowAt { .. }
                    | Op::UpgradeMutability { .. }
                    | Op::StorageAddress { .. }
                    | Op::StorageAlignment { .. }
                    | Op::FixedArrayLength { .. }
                    | Op::GlobalDescriptorTable { .. }
                    | Op::FxState { .. }
                    | Op::EstablishAccessReference { .. }
                    | Op::EstablishReference { .. }
                    | Op::ReleaseReference { .. }
                    | Op::EstablishScalarArray { .. }
                    | Op::EstablishActivationClaim { .. }
                    | Op::ReleaseActivationClaim { .. }
                    | Op::SplitActivationClaim { .. }
                    | Op::MergeActivationClaim { .. }
                    | Op::EstablishStructuralArray { .. }
                    | Op::EstablishZeroedStructural { .. }
                    | Op::EstablishStructuralLocal { .. }
                    | Op::EstablishPrimitiveLocal { .. }
                    | Op::PrimitiveScalarRead { .. }
                    | Op::StructuralByteSequenceFieldLength { .. }
                    | Op::StructuralByteSequenceFieldByteStore { .. }
                    | Op::WriteOnlyPrimitiveStore { .. }
                    | Op::ByteSequenceStore { .. }
                    | Op::StructuralByteSequenceFieldStore { .. }
                    | Op::StructuralByteViewFieldStore { .. }
                    | Op::StructuralByteSequenceFieldRead { .. }
                    | Op::StructuralScalarFieldStore { .. }
                    | Op::MoveStructuralField { .. }
                    | Op::StoreStructuralField { .. }
                    | Op::EstablishScalarCase { .. }
                    | Op::EstablishStructuralCase { .. }
                    | Op::StructuralCaseMembership { .. }
                    | Op::MoveStructuralValue { .. }
                    | Op::DecomposeStructuralValue { .. }
                    | Op::TransformContent { .. }
                    | Op::StructuralLeafCopy { .. }
                    | Op::StructuralCaseLeafCopy { .. }
                    | Op::EstablishByteSequenceConcatenation { .. }
                    | Op::EstablishByteSequenceLiteral { .. }
                    | Op::ByteSequenceLength { .. }
                    | Op::ByteSequenceRead { .. }
                    | Op::ByteSequenceWrite { .. }
                    | Op::ByteSequenceSubslice { .. }
                    | Op::ByteSequencePredicate { .. }
                    | Op::ByteSequenceEqual { .. }
                    | Op::EstablishElementView { .. }
                    | Op::EstablishMutableElementView { .. }
                    | Op::ElementViewLength { .. }
                    | Op::ElementViewRead { .. }
                    | Op::ElementViewSubslice { .. }
                    | Op::ElementViewFixedArray { .. }
                    | Op::ElementViewWrite { .. }
                    | Op::EstablishTrivialAffineLocal { .. }
                    | Op::EstablishRecord { .. }
                    | Op::SelectMachine { .. }
                    | Op::CallMachine { .. }
                    | Op::Call { .. }
                    | Op::CallUnit { .. }
                    | Op::CallStructuralScalar { .. }
                    | Op::CallStructural { .. }
                    | Op::CallStructuralWithScalarArguments { .. }
                    | Op::BoundaryCall { .. }
                    | Op::PortWrite { .. }
                    | Op::RegisterAccess { .. }
                    | Op::IntegerConstant { .. }
                    | Op::BooleanConstant { .. }
                    | Op::IeeeFloatConstant { .. }
                    | Op::FloatResultPolicy { .. }
                    | Op::IeeeFloatCompare { .. }
                    | Op::ScalarRepresentationView { .. }
                    | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | Op::ScalarStructuralField { .. }
                    | Op::BooleanNot { .. }
                    | Op::BooleanEqual { .. }
                    | Op::IntegerEqual { .. }
                    | Op::IntegerBitwiseNot { .. }
                    | Op::IntegerBitOp { .. }
                    | Op::IntegerWiden { .. }
                    | Op::IntegerExactCast { .. }
                    | Op::IntegerBitwiseAnd { .. }
                    | Op::IntegerBitwiseOr { .. }
                    | Op::IntegerBitwiseXor { .. }
                    | Op::WrappingIntegerShiftLeft { .. }
                    | Op::WrappingIntegerShiftRight { .. }
                    | Op::ExactIntegerShiftLeft { .. }
                    | Op::ExactIntegerShiftRight { .. }
                    | Op::ExactIntegerAdd { .. }
                    | Op::ExactIntegerSubtract { .. }
                    | Op::ExactIntegerMultiply { .. }
                    | Op::ExactIntegerDivide { .. }
                    | Op::ExactIntegerRemainder { .. }
                    | Op::WrappingIntegerDivide { .. }
                    | Op::WrappingIntegerRemainder { .. }
                    | Op::SaturatingIntegerDivide { .. }
                    | Op::SaturatingIntegerRemainder { .. }
                    | Op::WrappingIntegerAdd { .. }
                    | Op::SaturatingIntegerAdd { .. }
                    | Op::WrappingIntegerSubtract { .. }
                    | Op::SaturatingIntegerSubtract { .. }
                    | Op::WrappingIntegerMultiply { .. }
                    | Op::SaturatingIntegerMultiply { .. }
                    | Op::TrappingInteger { .. }
                    | Op::AtomicAccess { .. }
                    | Op::ScalarSelect { .. }
                    | Op::ScalarClassify { .. }
                    | Op::ScalarDeclassify { .. }
                    | Op::ReclassifyStorage { .. }
                    | Op::AtomicFence { .. } => ordering.is_eq(),
                })
            }
            Op::ScalarRepresentationView {
                operand,
                landing_obligation: None,
            } => match self.read(block, operand) {
                Fact::Unseen => Fact::Unseen,
                Fact::Boolean(value) if result_type.is_boolean() => Fact::Boolean(value),
                Fact::Integer(value)
                    if result_type.as_integer().is_some()
                        && self.integer_type(operand) == result_type.as_integer() =>
                {
                    Fact::Integer(value)
                }
                Fact::Boolean(_) | Fact::Integer(_) | Fact::Varying => Fact::Varying,
            },
            Op::IntegerWiden { operand } => match self.read(block, operand) {
                Fact::Unseen => Fact::Unseen,
                Fact::Integer(value) => self
                    .integer_type(operand)
                    .zip(result_type.as_integer())
                    .and_then(|(source_type, target_type)| {
                        source_type.widen_value_to(target_type, value)
                    })
                    .map_or(Fact::Varying, Fact::Integer),
                Fact::Boolean(_) | Fact::Varying => Fact::Varying,
            },
            Op::IntegerBitwiseNot { operand } => match self.read(block, operand) {
                Fact::Unseen => Fact::Unseen,
                Fact::Integer(value) => result_type
                    .as_integer()
                    .filter(|&ty| self.integer_type(operand) == Some(ty))
                    .and_then(|ty| ty.bitwise_not(value))
                    .map_or(Fact::Varying, Fact::Integer),
                Fact::Boolean(_) | Fact::Varying => Fact::Varying,
            },
            Op::IntegerBitOp {
                operation: bit_op,
                operand,
            } => match self.read(block, operand) {
                Fact::Unseen => Fact::Unseen,
                Fact::Integer(value) => result_type
                    .as_integer()
                    .filter(|&ty| self.integer_type(operand) == Some(ty))
                    .and_then(|ty| eval_integer_bit_op(ty, bit_op, value))
                    .map_or(Fact::Varying, Fact::Integer),
                Fact::Boolean(_) | Fact::Varying => Fact::Varying,
            },
            Op::IntegerBitwiseAnd { left, right }
            | Op::IntegerBitwiseOr { left, right }
            | Op::IntegerBitwiseXor { left, right }
            | Op::WrappingIntegerAdd { left, right }
            | Op::WrappingIntegerSubtract { left, right }
            | Op::WrappingIntegerMultiply { left, right }
            | Op::SaturatingIntegerAdd { left, right }
            | Op::SaturatingIntegerSubtract { left, right }
            | Op::SaturatingIntegerMultiply { left, right } => {
                let Some(ty) = result_type.as_integer() else {
                    return Fact::Varying;
                };
                if self.integer_type(left) != Some(ty) || self.integer_type(right) != Some(ty) {
                    return Fact::Varying;
                }
                let left_fact = self.read(block, left);
                let right_fact = self.read(block, right);
                let zero = match ty.sign() {
                    IntegerSign::Signed => IntegerValue::Signed(0),
                    IntegerSign::Unsigned => IntegerValue::Unsigned(0),
                };
                if left == right
                    && matches!(
                        operation,
                        Op::IntegerBitwiseXor { .. }
                            | Op::WrappingIntegerSubtract { .. }
                            | Op::SaturatingIntegerSubtract { .. }
                    )
                {
                    return if matches!(left_fact, Fact::Unseen) {
                        Fact::Unseen
                    } else {
                        Fact::Integer(zero)
                    };
                }
                match operation {
                    Op::IntegerBitwiseAnd { .. }
                    | Op::WrappingIntegerMultiply { .. }
                    | Op::SaturatingIntegerMultiply { .. }
                        if matches!(left_fact, Fact::Integer(v) if is_int_zero(v))
                            || matches!(right_fact, Fact::Integer(v) if is_int_zero(v)) =>
                    {
                        return Fact::Integer(zero);
                    }
                    Op::IntegerBitwiseOr { .. }
                        if matches!(left_fact, Fact::Integer(v) if is_int_all_ones(result_type, v))
                            || matches!(
                                right_fact,
                                Fact::Integer(v) if is_int_all_ones(result_type, v)
                            ) =>
                    {
                        return all_ones_value(result_type).map_or(Fact::Varying, Fact::Integer);
                    }
                    Op::SaturatingIntegerAdd { .. }
                        if ty.sign() == IntegerSign::Unsigned
                            && (matches!(
                                left_fact,
                                Fact::Integer(v) if is_int_all_ones(result_type, v)
                            ) || matches!(
                                right_fact,
                                Fact::Integer(v) if is_int_all_ones(result_type, v)
                            )) =>
                    {
                        return all_ones_value(result_type).map_or(Fact::Varying, Fact::Integer);
                    }
                    Op::SaturatingIntegerSubtract { .. }
                        if ty.sign() == IntegerSign::Unsigned
                            && matches!(left_fact, Fact::Integer(v) if is_int_zero(v)) =>
                    {
                        return Fact::Integer(zero);
                    }
                    Op::CpuSupports { .. }
                    | Op::ActivateTaskRegister { .. }
                    | Op::PackedIntegerUnary { .. }
                    | Op::PackedIntegerBinary { .. }
                    | Op::PackedIntegerTernary { .. }
                    | Op::PackedFloatUnary { .. }
                    | Op::PackedFloatBinary { .. }
                    | Op::PackedFloatTernary { .. }
                    | Op::ReadTaskRegister { .. }
                    | Op::ReloadSegmentDescriptors { .. }
                    | Op::ReadSegmentSelector { .. }
                    | Op::ReadScalarApplication { .. }
                    | Op::EstablishNativeCodeLayout { .. }
                    | Op::MachineAddress { .. }
                    | Op::BorrowAt { .. }
                    | Op::UpgradeMutability { .. }
                    | Op::StorageAddress { .. }
                    | Op::StorageAlignment { .. }
                    | Op::FixedArrayLength { .. }
                    | Op::GlobalDescriptorTable { .. }
                    | Op::FxState { .. }
                    | Op::EstablishAccessReference { .. }
                    | Op::EstablishReference { .. }
                    | Op::ReleaseReference { .. }
                    | Op::EstablishScalarArray { .. }
                    | Op::EstablishActivationClaim { .. }
                    | Op::ReleaseActivationClaim { .. }
                    | Op::SplitActivationClaim { .. }
                    | Op::MergeActivationClaim { .. }
                    | Op::EstablishStructuralArray { .. }
                    | Op::EstablishZeroedStructural { .. }
                    | Op::EstablishStructuralLocal { .. }
                    | Op::EstablishPrimitiveLocal { .. }
                    | Op::PrimitiveScalarRead { .. }
                    | Op::StructuralByteSequenceFieldLength { .. }
                    | Op::StructuralByteSequenceFieldByteStore { .. }
                    | Op::WriteOnlyPrimitiveStore { .. }
                    | Op::ByteSequenceStore { .. }
                    | Op::StructuralByteSequenceFieldStore { .. }
                    | Op::StructuralByteViewFieldStore { .. }
                    | Op::StructuralByteSequenceFieldRead { .. }
                    | Op::StructuralScalarFieldStore { .. }
                    | Op::MoveStructuralField { .. }
                    | Op::StoreStructuralField { .. }
                    | Op::EstablishScalarCase { .. }
                    | Op::EstablishStructuralCase { .. }
                    | Op::StructuralCaseMembership { .. }
                    | Op::MoveStructuralValue { .. }
                    | Op::DecomposeStructuralValue { .. }
                    | Op::TransformContent { .. }
                    | Op::StructuralLeafCopy { .. }
                    | Op::StructuralCaseLeafCopy { .. }
                    | Op::EstablishByteSequenceConcatenation { .. }
                    | Op::EstablishByteSequenceLiteral { .. }
                    | Op::ByteSequenceLength { .. }
                    | Op::ByteSequenceRead { .. }
                    | Op::ByteSequenceWrite { .. }
                    | Op::ByteSequenceSubslice { .. }
                    | Op::ByteSequencePredicate { .. }
                    | Op::ByteSequenceEqual { .. }
                    | Op::EstablishElementView { .. }
                    | Op::EstablishMutableElementView { .. }
                    | Op::ElementViewLength { .. }
                    | Op::ElementViewRead { .. }
                    | Op::ElementViewSubslice { .. }
                    | Op::ElementViewFixedArray { .. }
                    | Op::ElementViewWrite { .. }
                    | Op::EstablishTrivialAffineLocal { .. }
                    | Op::EstablishRecord { .. }
                    | Op::SelectMachine { .. }
                    | Op::CallMachine { .. }
                    | Op::Call { .. }
                    | Op::CallUnit { .. }
                    | Op::CallStructuralScalar { .. }
                    | Op::CallStructural { .. }
                    | Op::CallStructuralWithScalarArguments { .. }
                    | Op::BoundaryCall { .. }
                    | Op::PortWrite { .. }
                    | Op::RegisterAccess { .. }
                    | Op::IntegerConstant { .. }
                    | Op::BooleanConstant { .. }
                    | Op::IeeeFloatConstant { .. }
                    | Op::FloatResultPolicy { .. }
                    | Op::IeeeFloatCompare { .. }
                    | Op::ScalarRepresentationView { .. }
                    | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | Op::ScalarStructuralField { .. }
                    | Op::BooleanNot { .. }
                    | Op::BooleanEqual { .. }
                    | Op::IntegerEqual { .. }
                    | Op::IntegerLessThan { .. }
                    | Op::IntegerLessOrEqual { .. }
                    | Op::IntegerBitwiseNot { .. }
                    | Op::IntegerBitOp { .. }
                    | Op::IntegerWiden { .. }
                    | Op::IntegerExactCast { .. }
                    | Op::IntegerBitwiseAnd { .. }
                    | Op::IntegerBitwiseOr { .. }
                    | Op::IntegerBitwiseXor { .. }
                    | Op::WrappingIntegerShiftLeft { .. }
                    | Op::WrappingIntegerShiftRight { .. }
                    | Op::ExactIntegerShiftLeft { .. }
                    | Op::ExactIntegerShiftRight { .. }
                    | Op::ExactIntegerAdd { .. }
                    | Op::ExactIntegerSubtract { .. }
                    | Op::ExactIntegerMultiply { .. }
                    | Op::ExactIntegerDivide { .. }
                    | Op::ExactIntegerRemainder { .. }
                    | Op::WrappingIntegerDivide { .. }
                    | Op::WrappingIntegerRemainder { .. }
                    | Op::SaturatingIntegerDivide { .. }
                    | Op::SaturatingIntegerRemainder { .. }
                    | Op::WrappingIntegerAdd { .. }
                    | Op::SaturatingIntegerAdd { .. }
                    | Op::WrappingIntegerSubtract { .. }
                    | Op::SaturatingIntegerSubtract { .. }
                    | Op::WrappingIntegerMultiply { .. }
                    | Op::SaturatingIntegerMultiply { .. }
                    | Op::TrappingInteger { .. }
                    | Op::AtomicAccess { .. }
                    | Op::ScalarSelect { .. }
                    | Op::ScalarClassify { .. }
                    | Op::ScalarDeclassify { .. }
                    | Op::ReclassifyStorage { .. }
                    | Op::AtomicFence { .. } => {}
                }
                match (left_fact, right_fact) {
                    (Fact::Varying, _) | (_, Fact::Varying) => Fact::Varying,
                    (Fact::Unseen, _) | (_, Fact::Unseen) => Fact::Unseen,
                    (Fact::Integer(lhs), Fact::Integer(rhs)) => {
                        let folded = match operation {
                            Op::IntegerBitwiseAnd { .. } => ty.bitwise_and(lhs, rhs),
                            Op::IntegerBitwiseOr { .. } => ty.bitwise_or(lhs, rhs),
                            Op::IntegerBitwiseXor { .. } => ty.bitwise_xor(lhs, rhs),
                            Op::WrappingIntegerAdd { .. } => ty.wrapping_add(lhs, rhs),
                            Op::WrappingIntegerSubtract { .. } => ty.wrapping_sub(lhs, rhs),
                            Op::WrappingIntegerMultiply { .. } => ty.wrapping_mul(lhs, rhs),
                            Op::SaturatingIntegerAdd { .. } => ty.saturating_add(lhs, rhs),
                            Op::SaturatingIntegerSubtract { .. } => ty.saturating_sub(lhs, rhs),
                            Op::SaturatingIntegerMultiply { .. } => ty.saturating_mul(lhs, rhs),
                            Op::CpuSupports { .. }
                            | Op::ActivateTaskRegister { .. }
                            | Op::PackedIntegerUnary { .. }
                            | Op::PackedIntegerBinary { .. }
                            | Op::PackedIntegerTernary { .. }
                            | Op::PackedFloatUnary { .. }
                            | Op::PackedFloatBinary { .. }
                            | Op::PackedFloatTernary { .. }
                            | Op::ReadTaskRegister { .. }
                            | Op::ReloadSegmentDescriptors { .. }
                            | Op::ReadSegmentSelector { .. }
                            | Op::ReadScalarApplication { .. }
                            | Op::EstablishNativeCodeLayout { .. }
                            | Op::MachineAddress { .. }
                            | Op::BorrowAt { .. }
                            | Op::UpgradeMutability { .. }
                            | Op::StorageAddress { .. }
                            | Op::StorageAlignment { .. }
                            | Op::FixedArrayLength { .. }
                            | Op::GlobalDescriptorTable { .. }
                            | Op::FxState { .. }
                            | Op::EstablishAccessReference { .. }
                            | Op::EstablishReference { .. }
                            | Op::ReleaseReference { .. }
                            | Op::EstablishScalarArray { .. }
                            | Op::EstablishActivationClaim { .. }
                            | Op::ReleaseActivationClaim { .. }
                            | Op::SplitActivationClaim { .. }
                            | Op::MergeActivationClaim { .. }
                            | Op::EstablishStructuralArray { .. }
                            | Op::EstablishZeroedStructural { .. }
                            | Op::EstablishStructuralLocal { .. }
                            | Op::EstablishPrimitiveLocal { .. }
                            | Op::PrimitiveScalarRead { .. }
                            | Op::StructuralByteSequenceFieldLength { .. }
                            | Op::StructuralByteSequenceFieldByteStore { .. }
                            | Op::WriteOnlyPrimitiveStore { .. }
                            | Op::ByteSequenceStore { .. }
                            | Op::StructuralByteSequenceFieldStore { .. }
                            | Op::StructuralByteViewFieldStore { .. }
                            | Op::StructuralByteSequenceFieldRead { .. }
                            | Op::StructuralScalarFieldStore { .. }
                            | Op::MoveStructuralField { .. }
                            | Op::StoreStructuralField { .. }
                            | Op::EstablishScalarCase { .. }
                            | Op::EstablishStructuralCase { .. }
                            | Op::StructuralCaseMembership { .. }
                            | Op::MoveStructuralValue { .. }
                            | Op::DecomposeStructuralValue { .. }
                            | Op::TransformContent { .. }
                            | Op::StructuralLeafCopy { .. }
                            | Op::StructuralCaseLeafCopy { .. }
                            | Op::EstablishByteSequenceConcatenation { .. }
                            | Op::EstablishByteSequenceLiteral { .. }
                            | Op::ByteSequenceLength { .. }
                            | Op::ByteSequenceRead { .. }
                            | Op::ByteSequenceWrite { .. }
                            | Op::ByteSequenceSubslice { .. }
                            | Op::ByteSequencePredicate { .. }
                            | Op::ByteSequenceEqual { .. }
                            | Op::EstablishElementView { .. }
                            | Op::EstablishMutableElementView { .. }
                            | Op::ElementViewLength { .. }
                            | Op::ElementViewRead { .. }
                            | Op::ElementViewSubslice { .. }
                            | Op::ElementViewFixedArray { .. }
                            | Op::ElementViewWrite { .. }
                            | Op::EstablishTrivialAffineLocal { .. }
                            | Op::EstablishRecord { .. }
                            | Op::SelectMachine { .. }
                            | Op::CallMachine { .. }
                            | Op::Call { .. }
                            | Op::CallUnit { .. }
                            | Op::CallStructuralScalar { .. }
                            | Op::CallStructural { .. }
                            | Op::CallStructuralWithScalarArguments { .. }
                            | Op::BoundaryCall { .. }
                            | Op::PortWrite { .. }
                            | Op::RegisterAccess { .. }
                            | Op::IntegerConstant { .. }
                            | Op::BooleanConstant { .. }
                            | Op::IeeeFloatConstant { .. }
                            | Op::FloatResultPolicy { .. }
                            | Op::IeeeFloatCompare { .. }
                            | Op::ScalarRepresentationView { .. }
                            | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                            | Op::ScalarStructuralField { .. }
                            | Op::BooleanNot { .. }
                            | Op::BooleanEqual { .. }
                            | Op::IntegerEqual { .. }
                            | Op::IntegerLessThan { .. }
                            | Op::IntegerLessOrEqual { .. }
                            | Op::IntegerBitwiseNot { .. }
                            | Op::IntegerBitOp { .. }
                            | Op::IntegerWiden { .. }
                            | Op::IntegerExactCast { .. }
                            | Op::WrappingIntegerShiftLeft { .. }
                            | Op::WrappingIntegerShiftRight { .. }
                            | Op::ExactIntegerShiftLeft { .. }
                            | Op::ExactIntegerShiftRight { .. }
                            | Op::ExactIntegerAdd { .. }
                            | Op::ExactIntegerSubtract { .. }
                            | Op::ExactIntegerMultiply { .. }
                            | Op::ExactIntegerDivide { .. }
                            | Op::ExactIntegerRemainder { .. }
                            | Op::WrappingIntegerDivide { .. }
                            | Op::WrappingIntegerRemainder { .. }
                            | Op::SaturatingIntegerDivide { .. }
                            | Op::SaturatingIntegerRemainder { .. }
                            | Op::TrappingInteger { .. }
                            | Op::AtomicAccess { .. }
                            | Op::ScalarSelect { .. }
                            | Op::ScalarClassify { .. }
                            | Op::ScalarDeclassify { .. }
                            | Op::ReclassifyStorage { .. }
                            | Op::AtomicFence { .. } => unreachable!(),
                        };
                        folded.map_or(Fact::Varying, Fact::Integer)
                    }
                    _ => Fact::Varying,
                }
            }
            Op::WrappingIntegerShiftLeft { value, count }
            | Op::WrappingIntegerShiftRight { value, count } => {
                let Some(ty) = result_type.as_integer() else {
                    return Fact::Varying;
                };
                let Some(count_ty) = self.integer_type(count) else {
                    return Fact::Varying;
                };
                if self.integer_type(value) != Some(ty) {
                    return Fact::Varying;
                }
                let left_fact = self.read(block, value);
                let right_fact = self.read(block, count);
                if matches!(left_fact, Fact::Integer(v) if is_int_zero(v)) {
                    return Fact::Integer(match ty.sign() {
                        IntegerSign::Signed => IntegerValue::Signed(0),
                        IntegerSign::Unsigned => IntegerValue::Unsigned(0),
                    });
                }
                match (left_fact, right_fact) {
                    (Fact::Varying, _) | (_, Fact::Varying) => Fact::Varying,
                    (Fact::Unseen, _) | (_, Fact::Unseen) => Fact::Unseen,
                    (Fact::Integer(lhs), Fact::Integer(rhs)) => {
                        let folded = match operation {
                            Op::WrappingIntegerShiftLeft { .. } => {
                                ty.wrapping_shift_left(lhs, count_ty, rhs)
                            }
                            Op::WrappingIntegerShiftRight { .. } => {
                                ty.wrapping_shift_right(lhs, count_ty, rhs)
                            }
                            Op::CpuSupports { .. }
                            | Op::ActivateTaskRegister { .. }
                            | Op::PackedIntegerUnary { .. }
                            | Op::PackedIntegerBinary { .. }
                            | Op::PackedIntegerTernary { .. }
                            | Op::PackedFloatUnary { .. }
                            | Op::PackedFloatBinary { .. }
                            | Op::PackedFloatTernary { .. }
                            | Op::ReadTaskRegister { .. }
                            | Op::ReloadSegmentDescriptors { .. }
                            | Op::ReadSegmentSelector { .. }
                            | Op::ReadScalarApplication { .. }
                            | Op::EstablishNativeCodeLayout { .. }
                            | Op::MachineAddress { .. }
                            | Op::BorrowAt { .. }
                            | Op::UpgradeMutability { .. }
                            | Op::StorageAddress { .. }
                            | Op::StorageAlignment { .. }
                            | Op::FixedArrayLength { .. }
                            | Op::GlobalDescriptorTable { .. }
                            | Op::FxState { .. }
                            | Op::EstablishAccessReference { .. }
                            | Op::EstablishReference { .. }
                            | Op::ReleaseReference { .. }
                            | Op::EstablishScalarArray { .. }
                            | Op::EstablishActivationClaim { .. }
                            | Op::ReleaseActivationClaim { .. }
                            | Op::SplitActivationClaim { .. }
                            | Op::MergeActivationClaim { .. }
                            | Op::EstablishStructuralArray { .. }
                            | Op::EstablishZeroedStructural { .. }
                            | Op::EstablishStructuralLocal { .. }
                            | Op::EstablishPrimitiveLocal { .. }
                            | Op::PrimitiveScalarRead { .. }
                            | Op::StructuralByteSequenceFieldLength { .. }
                            | Op::StructuralByteSequenceFieldByteStore { .. }
                            | Op::WriteOnlyPrimitiveStore { .. }
                            | Op::ByteSequenceStore { .. }
                            | Op::StructuralByteSequenceFieldStore { .. }
                            | Op::StructuralByteViewFieldStore { .. }
                            | Op::StructuralByteSequenceFieldRead { .. }
                            | Op::StructuralScalarFieldStore { .. }
                            | Op::MoveStructuralField { .. }
                            | Op::StoreStructuralField { .. }
                            | Op::EstablishScalarCase { .. }
                            | Op::EstablishStructuralCase { .. }
                            | Op::StructuralCaseMembership { .. }
                            | Op::MoveStructuralValue { .. }
                            | Op::DecomposeStructuralValue { .. }
                            | Op::TransformContent { .. }
                            | Op::StructuralLeafCopy { .. }
                            | Op::StructuralCaseLeafCopy { .. }
                            | Op::EstablishByteSequenceConcatenation { .. }
                            | Op::EstablishByteSequenceLiteral { .. }
                            | Op::ByteSequenceLength { .. }
                            | Op::ByteSequenceRead { .. }
                            | Op::ByteSequenceWrite { .. }
                            | Op::ByteSequenceSubslice { .. }
                            | Op::ByteSequencePredicate { .. }
                            | Op::ByteSequenceEqual { .. }
                            | Op::EstablishElementView { .. }
                            | Op::EstablishMutableElementView { .. }
                            | Op::ElementViewLength { .. }
                            | Op::ElementViewRead { .. }
                            | Op::ElementViewSubslice { .. }
                            | Op::ElementViewFixedArray { .. }
                            | Op::ElementViewWrite { .. }
                            | Op::EstablishTrivialAffineLocal { .. }
                            | Op::EstablishRecord { .. }
                            | Op::SelectMachine { .. }
                            | Op::CallMachine { .. }
                            | Op::Call { .. }
                            | Op::CallUnit { .. }
                            | Op::CallStructuralScalar { .. }
                            | Op::CallStructural { .. }
                            | Op::CallStructuralWithScalarArguments { .. }
                            | Op::BoundaryCall { .. }
                            | Op::PortWrite { .. }
                            | Op::RegisterAccess { .. }
                            | Op::IntegerConstant { .. }
                            | Op::BooleanConstant { .. }
                            | Op::IeeeFloatConstant { .. }
                            | Op::FloatResultPolicy { .. }
                            | Op::IeeeFloatCompare { .. }
                            | Op::ScalarRepresentationView { .. }
                            | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                            | Op::ScalarStructuralField { .. }
                            | Op::BooleanNot { .. }
                            | Op::BooleanEqual { .. }
                            | Op::IntegerEqual { .. }
                            | Op::IntegerLessThan { .. }
                            | Op::IntegerLessOrEqual { .. }
                            | Op::IntegerBitwiseNot { .. }
                            | Op::IntegerBitOp { .. }
                            | Op::IntegerWiden { .. }
                            | Op::IntegerExactCast { .. }
                            | Op::IntegerBitwiseAnd { .. }
                            | Op::IntegerBitwiseOr { .. }
                            | Op::IntegerBitwiseXor { .. }
                            | Op::ExactIntegerShiftLeft { .. }
                            | Op::ExactIntegerShiftRight { .. }
                            | Op::ExactIntegerAdd { .. }
                            | Op::ExactIntegerSubtract { .. }
                            | Op::ExactIntegerMultiply { .. }
                            | Op::ExactIntegerDivide { .. }
                            | Op::ExactIntegerRemainder { .. }
                            | Op::WrappingIntegerDivide { .. }
                            | Op::WrappingIntegerRemainder { .. }
                            | Op::SaturatingIntegerDivide { .. }
                            | Op::SaturatingIntegerRemainder { .. }
                            | Op::WrappingIntegerAdd { .. }
                            | Op::SaturatingIntegerAdd { .. }
                            | Op::WrappingIntegerSubtract { .. }
                            | Op::SaturatingIntegerSubtract { .. }
                            | Op::WrappingIntegerMultiply { .. }
                            | Op::SaturatingIntegerMultiply { .. }
                            | Op::TrappingInteger { .. }
                            | Op::AtomicAccess { .. }
                            | Op::ScalarSelect { .. }
                            | Op::ScalarClassify { .. }
                            | Op::ScalarDeclassify { .. }
                            | Op::ReclassifyStorage { .. }
                            | Op::AtomicFence { .. } => unreachable!(),
                        };
                        folded.map_or(Fact::Varying, Fact::Integer)
                    }
                    _ => Fact::Varying,
                }
            }
            Op::CpuSupports { .. }
            | Op::ActivateTaskRegister { .. }
            | Op::PackedIntegerUnary { .. }
            | Op::PackedIntegerBinary { .. }
            | Op::PackedIntegerTernary { .. }
            | Op::PackedFloatUnary { .. }
            | Op::PackedFloatBinary { .. }
            | Op::PackedFloatTernary { .. }
            | Op::ReadTaskRegister { .. }
            | Op::ReloadSegmentDescriptors { .. }
            | Op::ReadSegmentSelector { .. }
            | Op::ReadScalarApplication { .. }
            | Op::EstablishNativeCodeLayout { .. }
            | Op::MachineAddress { .. }
            | Op::BorrowAt { .. }
            | Op::UpgradeMutability { .. }
            | Op::StorageAddress { .. }
            | Op::StorageAlignment { .. }
            | Op::FixedArrayLength { .. }
            | Op::GlobalDescriptorTable { .. }
            | Op::FxState { .. }
            | Op::EstablishAccessReference { .. }
            | Op::EstablishReference { .. }
            | Op::ReleaseReference { .. }
            | Op::EstablishScalarArray { .. }
            | Op::EstablishActivationClaim { .. }
            | Op::ReleaseActivationClaim { .. }
            | Op::SplitActivationClaim { .. }
            | Op::MergeActivationClaim { .. }
            | Op::EstablishStructuralArray { .. }
            | Op::EstablishZeroedStructural { .. }
            | Op::EstablishStructuralLocal { .. }
            | Op::EstablishPrimitiveLocal { .. }
            | Op::PrimitiveScalarRead { .. }
            | Op::StructuralByteSequenceFieldLength { .. }
            | Op::StructuralByteSequenceFieldByteStore { .. }
            | Op::WriteOnlyPrimitiveStore { .. }
            | Op::ByteSequenceStore { .. }
            | Op::StructuralByteSequenceFieldStore { .. }
            | Op::StructuralByteViewFieldStore { .. }
            | Op::StructuralByteSequenceFieldRead { .. }
            | Op::StructuralScalarFieldStore { .. }
            | Op::MoveStructuralField { .. }
            | Op::StoreStructuralField { .. }
            | Op::EstablishScalarCase { .. }
            | Op::EstablishStructuralCase { .. }
            | Op::StructuralCaseMembership { .. }
            | Op::MoveStructuralValue { .. }
            | Op::DecomposeStructuralValue { .. }
            | Op::TransformContent { .. }
            | Op::StructuralLeafCopy { .. }
            | Op::StructuralCaseLeafCopy { .. }
            | Op::EstablishByteSequenceConcatenation { .. }
            | Op::EstablishByteSequenceLiteral { .. }
            | Op::ByteSequenceLength { .. }
            | Op::ByteSequenceRead { .. }
            | Op::ByteSequenceWrite { .. }
            | Op::ByteSequenceSubslice { .. }
            | Op::ByteSequencePredicate { .. }
            | Op::ByteSequenceEqual { .. }
            | Op::EstablishElementView { .. }
            | Op::EstablishMutableElementView { .. }
            | Op::ElementViewLength { .. }
            | Op::ElementViewRead { .. }
            | Op::ElementViewSubslice { .. }
            | Op::ElementViewFixedArray { .. }
            | Op::ElementViewWrite { .. }
            | Op::EstablishTrivialAffineLocal { .. }
            | Op::EstablishRecord { .. }
            | Op::SelectMachine { .. }
            | Op::CallMachine { .. }
            | Op::Call { .. }
            | Op::CallUnit { .. }
            | Op::CallStructuralScalar { .. }
            | Op::CallStructural { .. }
            | Op::CallStructuralWithScalarArguments { .. }
            | Op::BoundaryCall { .. }
            | Op::PortWrite { .. }
            | Op::RegisterAccess { .. }
            | Op::IeeeFloatConstant { .. }
            | Op::FloatResultPolicy { .. }
            | Op::IeeeFloatCompare { .. }
            | Op::ScalarRepresentationView { .. }
            | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Op::ScalarStructuralField { .. }
            | Op::IntegerExactCast { .. }
            | Op::ExactIntegerShiftLeft { .. }
            | Op::ExactIntegerShiftRight { .. }
            | Op::ExactIntegerAdd { .. }
            | Op::ExactIntegerSubtract { .. }
            | Op::ExactIntegerMultiply { .. }
            | Op::ExactIntegerDivide { .. }
            | Op::ExactIntegerRemainder { .. }
            | Op::WrappingIntegerDivide { .. }
            | Op::WrappingIntegerRemainder { .. }
            | Op::SaturatingIntegerDivide { .. }
            | Op::SaturatingIntegerRemainder { .. }
            | Op::TrappingInteger { .. }
            | Op::AtomicAccess { .. }
            | Op::ScalarSelect { .. }
            | Op::ScalarClassify { .. }
            | Op::ScalarDeclassify { .. }
            | Op::ReclassifyStorage { .. }
            | Op::AtomicFence { .. } => Fact::Varying,
        }
    }

    fn visit(&mut self, id: BlockId) {
        let block = self.block(id);
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar() {
                let value = self.evaluate(id, result.scalar_type, &operation.kind);
                self.merge(result.id, value);
            }
        }
        match &block.terminator {
            Terminator::Jump {
                target, arguments, ..
            } => self.arrive(id, *target, Some(arguments)),
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                let value = self.read(id, *condition);
                for (required, edge) in [(true, when_true), (false, when_false)] {
                    if value == Fact::Varying || value == Fact::Boolean(required) {
                        self.arrive(id, edge.target, Some(&edge.arguments));
                    }
                }
            }
            // Case payloads depend on the tested storage. Every case may run.
            other @ Terminator::EliminateEmpty { .. }
            | other @ Terminator::InvokeNoNormal { .. }
            | other @ Terminator::ExternalCompletion { .. }
            | other @ Terminator::StructuralCase { .. }
            | other @ Terminator::Return { .. }
            | other @ Terminator::ReturnUnit { .. }
            | other @ Terminator::ReturnStructural { .. }
            | other @ Terminator::Crash { .. }
            | other @ Terminator::PrivilegeExit { .. } => {
                for target in other.successor_targets() {
                    self.arrive(id, target, None);
                }
            }
        }
    }
}

/// The checker compares each successor measure with the target expression
/// after substituting the edge arguments. Folding only an inner operation
/// (for example, widening an index reset to zero) can break that comparison
/// even when the two measures still have the same numeric value.
fn protect_rank_operands(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    protected: &mut IdSet<ValueId>,
) {
    let Some(terminal_psi::TerminalRankedScc::Natural(cycles)) = &machine.ranked_scc else {
        return;
    };
    let mut pending: Vec<ValueId> = cycles
        .iter()
        .flat_map(|cycle| cycle.observations.iter().map(|(_, rank)| rank.value))
        .collect();
    // Follow only definitions contributing to a measure. Block parameters
    // end the walk. Taking a definition visits shared subexpressions once.
    let mut definitions: IdTable<ValueId, Option<&mut OperationKind>> =
        runtime_value_table_with(machine, tables, || None);
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            if let Some(result) = operation.result.scalar()
                && let Some(slot) = definitions.get_mut(result.id)
            {
                *slot = Some(&mut operation.kind);
            }
        }
    }
    while let Some(id) = pending.pop() {
        if let Some(kind) = definitions.get_mut(id).and_then(Option::take) {
            kind.map_scalar_uses(&mut |operand| {
                protected.insert(operand);
                pending.push(operand);
                operand
            });
        }
    }
}

pub(super) fn propagate_constants_lazy(
    machine: &mut TerminalMachine,
    tables: &terminal_check_tables::MachineTables,
    protected_cache: &mut LazyProtectedValues<'_>,
    snapshot: &mut LazyMachineSnapshot,
) {
    if machine.blocks.is_empty() {
        return;
    }
    let mut integer_types: IdTable<ValueId, Option<IntegerType>> =
        runtime_value_table(machine, tables, None);
    for parameter in &machine.parameters {
        if let Some(slot) = integer_types.get_mut(parameter.id) {
            *slot = parameter.scalar_type.as_integer();
        }
    }
    for block in &machine.blocks {
        for parameter in &block.parameters {
            if let Some(slot) = integer_types.get_mut(parameter.id) {
                *slot = parameter.scalar_type.as_integer();
            }
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar()
                && let Some(slot) = integer_types.get_mut(result.id)
            {
                *slot = result.scalar_type.as_integer();
            }
        }
    }
    let values = {
        let mut propagation = Propagation {
            blocks: &machine.blocks,
            values: runtime_value_table_with(machine, tables, ValueState::default),
            integer_types,
            reached: IdSet::default(),
            pending: Worklist::default(),
        };
        propagation.reach(machine.entry);
        let entry = propagation.block(machine.entry);
        for value in machine.parameters.iter().chain(&entry.parameters) {
            propagation.merge(value.id, Fact::Varying);
        }
        while let Some(block) = propagation.pending.pop() {
            propagation.visit(block);
        }
        propagation.values
    };
    let mut candidates: Vec<(usize, usize, ValueId, OperationKind)> = Vec::new();
    for (block_slot, block) in machine.blocks.iter().enumerate() {
        for (op_slot, operation) in block.operations.iter().enumerate() {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO
                || result.secrecy.is_secret()
                || !is_dead_eliminable_pure_scalar(&operation.kind)
            {
                continue;
            }
            match values.get(result.id).map(|state| state.fact) {
                Some(Fact::Boolean(value)) => {
                    candidates.push((
                        block_slot,
                        op_slot,
                        result.id,
                        OperationKind::BooleanConstant { value },
                    ));
                }
                Some(Fact::Integer(value))
                    if result
                        .scalar_type
                        .as_integer()
                        .is_some_and(|ty| ty.admits(value)) =>
                {
                    candidates.push((
                        block_slot,
                        op_slot,
                        result.id,
                        OperationKind::IntegerConstant { value },
                    ));
                }
                Some(Fact::Unseen | Fact::Integer(..) | Fact::Varying) | None => {}
            }
        }
    }
    if candidates.is_empty() {
        return;
    }
    // The declared coercion source must retain the operation that computes
    // the installed atomic resident, even when its bits are constant.
    let mut rank_protected = IdSet::default();
    if matches!(
        machine.ranked_scc,
        Some(terminal_psi::TerminalRankedScc::Natural(_))
    ) {
        protect_rank_operands(machine, tables, &mut rank_protected);
    }
    let protected = protected_cache.get(machine, tables);
    let mut edits: Vec<(usize, usize, OperationKind)> = Vec::new();
    for (block_slot, op_slot, result_id, replacement) in candidates {
        if !protected.contains(result_id) && !rank_protected.contains(result_id) {
            edits.push((block_slot, op_slot, replacement));
        }
    }
    if edits.is_empty() {
        return;
    }
    snapshot.ensure_machine(machine);
    for (block_slot, op_slot, replacement) in edits {
        // Keep operation and result IDs intact so uses, source sites,
        // and operation-local proof rows remain valid.
        machine.blocks[block_slot].operations[op_slot].kind = replacement;
    }
}

pub(super) fn zero_constant(scalar_type: ScalarType) -> Option<OperationKind> {
    match scalar_type {
        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => {
            Some(OperationKind::BooleanConstant { value: false })
        }
        ScalarType::Integer(integer) => Some(OperationKind::IntegerConstant {
            value: match integer.sign() {
                IntegerSign::Signed => IntegerValue::Signed(0),
                IntegerSign::Unsigned => IntegerValue::Unsigned(0),
            },
        }),
        ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
    }
}
