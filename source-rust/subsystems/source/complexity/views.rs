// Path-sensitive byte-sequence and element-view length tracker ensuring lengths
// survive only whole shared borrows and whole leaf copies.

use super::{Failure, Fuel};
use semantic_vocabulary::PlaceId;
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralArgument, StructuralParameterDeclaration,
    StructuralTypeShape, TerminalModule,
};

/// Only whole shared views keep the identity of a selected entry input.
/// An unknown projection must never inherit the length of its parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Length {
    Exact(u64),   // Known literal byte length (e.g., `EstablishByteSequenceLiteral`).
    Input(usize), // 1-based entry structural parameter index; survives only whole shared borrows.
}

pub(super) enum Bindings<'a> {
    Entry(&'a TerminalModule),
    Transfer(&'a [Option<Length>]),
}

// Sparse sorted table keyed by `PlaceId` rather than a dense array: place IDs
// span mutually exclusive arms, only a few lengths are live on any one path,
// and every branch forks this table and pays fuel per live slot.
#[derive(Clone, Default)]
pub(super) struct Lengths(Vec<(PlaceId, Length)>);

impl Lengths {
    fn get(&self, place: PlaceId) -> Option<Length> {
        let slot = self.0.binary_search_by_key(&place, |fact| fact.0).ok()?;
        Some(self.0[slot].1)
    }

    pub fn argument(&self, source: &StructuralArgument) -> Option<Length> {
        if source.path.is_empty() && source.access == StructuralAccess::SharedBorrow {
            self.get(source.place)
        } else {
            None
        }
    }

    pub fn slots(&self) -> usize {
        self.0.len()
    }

    fn set(&mut self, id: PlaceId, length: Option<Length>, fuel: &mut Fuel) -> Result<(), Failure> {
        match (self.0.binary_search_by_key(&id, |fact| fact.0), length) {
            (Ok(slot), Some(value)) => self.0[slot].1 = value,
            (Ok(slot), None) => {
                fuel.pay(self.0.len() - slot - 1)?;
                self.0.remove(slot);
            }
            (Err(slot), Some(value)) => {
                fuel.pay(1 + self.0.len() - slot)?;
                self.0.insert(slot, (id, value));
            }
            (Err(_), None) => {}
        }
        Ok(())
    }

    pub fn observe(&mut self, operation: &Operation, fuel: &mut Fuel) -> Result<(), Failure> {
        match &operation.kind {
            OperationKind::EstablishByteSequenceLiteral {
                destination, bytes, ..
            } => self.set(*destination, Some(Length::Exact(bytes.len() as u64)), fuel),
            OperationKind::StructuralLeafCopy { source, path } if path.is_empty() => {
                if let Some(result) = operation.result.as_structural() {
                    self.set(result.place, self.get(*source), fuel)?;
                }
                Ok(())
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
            | OperationKind::BooleanStructuralField { .. }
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
            | OperationKind::AtomicFence { .. } => Ok(()),
        }
    }

    pub fn bind(
        &mut self,
        parameters: &[StructuralParameterDeclaration],
        bindings: Bindings<'_>,
        fuel: &mut Fuel,
    ) -> Result<(), Failure> {
        fuel.pay(parameters.len())?;
        for (index, parameter) in parameters.iter().enumerate() {
            let length = if parameter.access == StructuralAccess::SharedBorrow {
                match bindings {
                    Bindings::Entry(module) => module
                        .structural_type(parameter.structural_type)
                        .filter(|declaration| {
                            matches!(
                                declaration.shape,
                                StructuralTypeShape::ByteSequence(_)
                                    | StructuralTypeShape::ElementView { .. }
                            )
                        })
                        .map(|_| Length::Input(index + 1)),
                    Bindings::Transfer(arguments) => arguments.get(index).copied().flatten(),
                }
            } else {
                None
            };
            self.set(parameter.place, length, fuel)?;
        }
        Ok(())
    }

    pub fn header(&self, parameters: &[StructuralParameterDeclaration]) -> Vec<(PlaceId, Length)> {
        parameters
            .iter()
            .filter_map(|parameter| Some((parameter.place, self.get(parameter.place)?)))
            .collect()
    }

    pub fn check(&self, header: &[(PlaceId, Length)]) -> Result<(), Failure> {
        if header
            .iter()
            .any(|&(id, length)| self.get(id) != Some(length))
        {
            return Err(Failure::Unsupported(
                "changing byte length on loop backedge",
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_branch_pays_only_for_lengths_on_its_path() {
        let earlier = PlaceId::new(1).unwrap();
        let later = PlaceId::new(500_000).unwrap();
        let mut fuel = Fuel(4);
        let mut facts = super::super::Facts::default();
        facts
            .lengths
            .set(later, Some(Length::Exact(2)), &mut fuel)
            .unwrap();
        let mut sibling = facts.fork(&mut fuel).unwrap();
        sibling
            .lengths
            .set(earlier, Some(Length::Exact(0)), &mut fuel)
            .unwrap();
        assert_eq!(sibling.lengths.get(earlier), Some(Length::Exact(0)));
        assert_eq!(sibling.lengths.get(later), Some(Length::Exact(2)));
        assert_eq!(facts.lengths.get(earlier), None);
        assert!(matches!(
            sibling.lengths.set(earlier, None, &mut fuel),
            Err(Failure::Limit)
        ));
        sibling.lengths.set(earlier, None, &mut Fuel(1)).unwrap();
        sibling.lengths.set(later, None, &mut fuel).unwrap();
        assert_eq!(sibling.lengths.get(earlier), None);
        assert_eq!(sibling.lengths.get(later), None);
        assert_eq!(facts.lengths.get(later), Some(Length::Exact(2)));
    }
}
