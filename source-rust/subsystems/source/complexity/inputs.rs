// Small abstract domain tracking unsigned scalar bounds, single-step header
// transfers, and loop traversal recognition for `paths.rs`.

use super::{
    Failure,
    views::Length,
    work::{Bound, InputOrigin},
};
use semantic_vocabulary::{IntegerSign, IntegerValue, Proposition, ScalarType, ValueId};
use terminal_psi::{
    ArrayExtent, Block, ByteSequenceCarrier, Operation, OperationKind, StructuralTypeShape,
    TerminalMachine, TerminalModule, Terminator, ValueDeclaration,
};

pub(super) fn unsigned(value: &ValueDeclaration) -> bool {
    matches!(value.scalar_type, ScalarType::Integer(integer) if integer.sign() == IntegerSign::Unsigned)
}

// We read only unconditional conjuncts; an implication or one disjunct is
// never sound evidence for a parameter maximum.
pub(super) fn maximum(
    clauses: &[Proposition],
    id: ValueId,
    fuel: &mut super::Fuel,
) -> Result<Option<u64>, Failure> {
    crate::requires::literal_scalar_upper_bound_with(clauses, id, |steps| fuel.pay(steps))
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Number {
    pub bound: Bound,
    literal: Option<u64>, // Exact constant; cleared on header entry and arithmetic steps so loop counters never match `0` or `1`.
    pub transfer: Option<(ValueId, i8)>, // `(header_param, delta)` with `delta` in {-1, 0, +1} after at most one unit step.
    pub successor_of: Option<usize>, // Enclosing countdown `Traversal::serial` when this value is `counter - 1`.
}

impl Number {
    pub fn mark_header(&mut self, id: ValueId) {
        self.transfer = Some((id, 0));
        self.literal = None;
    }
    pub fn new(bound: Bound) -> Self {
        Self {
            bound,
            literal: None,
            transfer: None,
            successor_of: None,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Facts {
    numbers: Vec<Option<Number>>, // Dense table indexed by `ValueId`; resized lazily and paid out of `Fuel`.
    pub lengths: super::views::Lengths, // Sparse sorted view/byte-sequence lengths live on the current path.
}

impl Facts {
    pub fn get(&self, id: ValueId) -> Option<&Number> {
        self.numbers.get(id.get() as usize)?.as_ref()
    }

    pub fn set(
        &mut self,
        id: ValueId,
        value: Option<Number>,
        fuel: &mut super::Fuel,
    ) -> Result<(), Failure> {
        let slot = usize::try_from(id.get()).map_err(|_| Failure::Limit)?;
        if slot >= self.numbers.len() {
            let size = slot.checked_add(1).ok_or(Failure::Limit)?;
            fuel.pay(size - self.numbers.len())?;
            self.numbers.resize(size, None);
        }
        if let Some(number) = &value {
            fuel.pay(number.bound.storage_steps()?)?;
        }
        self.numbers[slot] = value;
        Ok(())
    }

    pub fn fork(&self, fuel: &mut super::Fuel) -> Result<Self, Failure> {
        fuel.pay(self.numbers.len())?;
        fuel.pay(self.lengths.slots())?;
        for number in self.numbers.iter().flatten() {
            fuel.pay(number.bound.storage_steps()?)?;
        }
        Ok(self.clone())
    }

    fn is_literal(&self, id: ValueId, value: u64) -> bool {
        self.get(id)
            .is_some_and(|number| number.transfer.is_none() && number.literal == Some(value))
    }

    pub fn observe(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        operation: &Operation,
        active: Option<&Traversal>,
    ) -> Option<Number> {
        let result = operation.result.as_scalar()?;
        if !unsigned(&result) {
            return None;
        }
        match &operation.kind {
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(value),
            } => {
                let amount = u64::try_from(*value).ok()?;
                Some(Number {
                    literal: Some(amount),
                    ..Number::new(Bound::units(amount))
                })
            }
            OperationKind::ByteSequenceLength { source }
            | OperationKind::ElementViewLength { source }
            | OperationKind::FixedArrayLength { source } => {
                let length = self.lengths.argument(source);
                if let Some(Length::Exact(length)) = length {
                    return Some(Number::new(Bound::units(length)));
                }
                let capacity = if source.path.is_empty() {
                    let declaration =
                        module.structural_type(machine.structural_place_type(source.place)?)?;
                    match declaration.shape {
                        // Bounded sequences give an upper capacity, not an exact runtime length.
                        StructuralTypeShape::ByteSequence(
                            ByteSequenceCarrier::BoundedOwned { capacity }
                            | ByteSequenceCarrier::BoundedView { capacity, .. },
                        ) => Some(capacity),
                        StructuralTypeShape::FixedArray {
                            length: ArrayExtent::Literal(length),
                            ..
                        } => return Some(Number::new(Bound::units(length))),
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => None,
                    }
                } else {
                    None
                };
                Some(Number::new(match length {
                    Some(Length::Input(view_index)) => {
                        Bound::input(InputOrigin::EntryViewLength { view_index }, capacity)
                    }
                    _ => Bound::unresolved(
                        InputOrigin::UnresolvedOperationLength {
                            machine: machine.id,
                            operation: operation.id,
                        },
                        capacity,
                    ),
                }))
            }
            OperationKind::ExactIntegerSubtract { left, right, .. }
            | OperationKind::ExactIntegerAdd { left, right, .. }
                if self.is_literal(*right, 1) =>
            {
                let number = self.get(*left)?;
                let decrement =
                    matches!(operation.kind, OperationKind::ExactIntegerSubtract { .. });
                let transfer = number.transfer.and_then(|(origin, step)| {
                    (step == 0).then_some((origin, if decrement { -1 } else { 1 }))
                });
                let successor_of = active
                    .filter(|cycle| cycle.step == -1 && transfer == Some((cycle.counter, -1)))
                    .map(|cycle| cycle.serial);
                let bound = if decrement {
                    number.bound.reduced()
                } else {
                    number.bound.plus(&Bound::units(1)).ok()?
                };
                Some(Number {
                    bound,
                    transfer,
                    successor_of,
                    literal: None,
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
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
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
        }
    }
}

pub(super) struct Traversal {
    pub serial: usize, // Unique ID from `Analysis::serial`, matched against `Number::successor_of` for triangular loops.
    pub counter: ValueId, // Header block parameter acting as the loop induction variable.
    pub step: i8, // Required per-iteration delta: `-1` for countdown to `0`, `+1` for count-up to `count`.
    pub count: Bound, // Iteration ceiling derived from the guard's extent value.
    pub parent: Option<usize>, // Enclosing countdown serial when `count` came from `outer_counter - 1`.
    pub repeat_on_true: bool, // True when `when_true` is the continuing branch; false when `when_false` continues.
}

impl Traversal {
    pub fn recognize(header: &Block, facts: &Facts, serial: usize) -> Option<Self> {
        let Terminator::Conditional { condition, .. } = &header.terminator else {
            return None;
        };
        let guard = header.operations.iter().find(|operation| {
            operation
                .result
                .as_scalar()
                .is_some_and(|value| value.id == *condition)
        })?;
        let parameter = |id| {
            header
                .parameters
                .iter()
                .any(|value| value.id == id && unsigned(value))
        };
        // Recognize only four guard forms: countdown (`0 < c`, `c == 0`, `0 == c`)
        // and strict count-up (`c < extent` with distinct values).
        let (counter, extent, step, repeat_on_true) = match guard.kind {
            OperationKind::IntegerLessThan { left, right }
                if facts.is_literal(left, 0) && parameter(right) =>
            {
                (right, right, -1, true)
            }
            OperationKind::IntegerEqual { left, right }
                if facts.is_literal(right, 0) && parameter(left) =>
            {
                (left, left, -1, false)
            }
            OperationKind::IntegerEqual { left, right }
                if facts.is_literal(left, 0) && parameter(right) =>
            {
                (right, right, -1, false)
            }
            OperationKind::IntegerLessThan { left, right } if parameter(left) && left != right => {
                (left, right, 1, true)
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
            | OperationKind::AtomicFence { .. } => return None,
        };
        let limit = facts.get(extent)?;
        Some(Self {
            serial,
            counter,
            step,
            count: limit.bound.clone(),
            parent: limit.successor_of,
            repeat_on_true,
        })
    }

    pub fn check_transfer(&self, header: &Block, facts: &Facts) -> Result<(), Failure> {
        for parameter in &header.parameters {
            let expected = if parameter.id == self.counter {
                self.step
            } else {
                0
            };
            if unsigned(parameter)
                && facts.get(parameter.id).and_then(|number| number.transfer)
                    != Some((parameter.id, expected))
            {
                return Err(Failure::Unsupported(
                    "unverified counter step or changing loop input",
                ));
            }
        }
        Ok(())
    }
}
