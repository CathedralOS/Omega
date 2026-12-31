// Path-sensitive byte-sequence and element-view length tracker ensuring lengths
// survive only whole shared borrows and whole leaf copies.

use super::{Failure, Fuel};
use semantic_vocabulary::PlaceId;
use terminal_psi::{
    Operation, OperationKind, RecordFieldValue, StructuralAccess, StructuralArgument,
    StructuralParameterDeclaration, StructuralTypeShape, TerminalModule,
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

    pub fn invalidate(&mut self, id: PlaceId, fuel: &mut Fuel) -> Result<(), Failure> {
        self.set(id, None, fuel)
    }

    fn invalidate_non_shared(
        &mut self,
        argument: &StructuralArgument,
        fuel: &mut Fuel,
    ) -> Result<(), Failure> {
        if argument.access != StructuralAccess::SharedBorrow {
            self.set(argument.place, None, fuel)?;
        }
        Ok(())
    }

    pub fn observe(&mut self, operation: &Operation, fuel: &mut Fuel) -> Result<(), Failure> {
        // Handle length-establishing operations first; all other operations
        // invalidate any overwritten structural result or mutated/non-shared place.
        // `ByteSequenceWrite` and `ElementViewWrite` modify elements in place
        // without changing length, so they preserve tracked lengths.
        match &operation.kind {
            OperationKind::EstablishByteSequenceLiteral {
                destination, bytes, ..
            } => {
                if let Some(result) = operation.result.as_structural()
                    && result.place != *destination
                {
                    self.set(result.place, None, fuel)?;
                }
                return self.set(*destination, Some(Length::Exact(bytes.len() as u64)), fuel);
            }
            OperationKind::StructuralLeafCopy { source, path } if path.is_empty() => {
                if let Some(result) = operation.result.as_structural() {
                    self.set(result.place, self.get(*source), fuel)?;
                }
                return Ok(());
            }
            OperationKind::ByteSequenceStore { destination, .. }
            | OperationKind::StructuralByteSequenceFieldStore { destination, .. }
            | OperationKind::StructuralByteViewFieldStore { destination, .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { destination, .. }
            | OperationKind::WriteOnlyPrimitiveStore { destination, .. }
            | OperationKind::StructuralScalarFieldStore { destination, .. }
            | OperationKind::EstablishTrivialAffineLocal { destination } => {
                self.set(*destination, None, fuel)?;
            }
            OperationKind::EstablishElementView {
                destination,
                source,
                ..
            }
            | OperationKind::EstablishMutableElementView {
                destination,
                source,
                ..
            } => {
                self.set(*destination, None, fuel)?;
                self.invalidate_non_shared(source, fuel)?;
            }
            OperationKind::StoreStructuralField {
                destination, value, ..
            } => {
                self.set(*destination, None, fuel)?;
                self.invalidate_non_shared(value, fuel)?;
            }
            OperationKind::AtomicAccess { place, .. } => {
                self.set(*place, None, fuel)?;
            }
            OperationKind::MoveStructuralField { source, .. } => {
                self.set(*source, None, fuel)?;
            }
            OperationKind::UpgradeMutability { source } => {
                self.set(source.place, None, fuel)?;
            }
            OperationKind::EstablishReference { source, .. }
            | OperationKind::EstablishAccessReference { source, .. }
            | OperationKind::MoveStructuralValue { source }
            | OperationKind::DecomposeStructuralValue { subject: source }
            | OperationKind::ReleaseActivationClaim { source, .. }
            | OperationKind::SplitActivationClaim { source, .. }
            | OperationKind::GlobalDescriptorTable { source, .. }
            | OperationKind::FxState { source, .. } => {
                self.invalidate_non_shared(source, fuel)?;
            }
            OperationKind::MergeActivationClaim { lower, upper, .. } => {
                self.invalidate_non_shared(lower, fuel)?;
                self.invalidate_non_shared(upper, fuel)?;
            }
            OperationKind::ActivateTaskRegister {
                gdt,
                task_state,
                scratch,
                ..
            } => {
                self.invalidate_non_shared(gdt, fuel)?;
                self.invalidate_non_shared(task_state, fuel)?;
                self.invalidate_non_shared(scratch, fuel)?;
            }
            OperationKind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                self.invalidate_non_shared(gdt, fuel)?;
                self.invalidate_non_shared(scratch, fuel)?;
            }
            OperationKind::TransformContent {
                source, parents, ..
            } => {
                self.invalidate_non_shared(source, fuel)?;
                for parent in parents {
                    self.invalidate_non_shared(parent, fuel)?;
                }
            }
            OperationKind::EstablishStructuralArray { elements } => {
                for element in elements {
                    self.invalidate_non_shared(element, fuel)?;
                }
            }
            OperationKind::EstablishRecord { fields }
            | OperationKind::EstablishStructuralCase { fields, .. } => {
                for field in fields {
                    if let RecordFieldValue::Structural(value) = &field.value {
                        self.invalidate_non_shared(value, fuel)?;
                    }
                }
            }
            OperationKind::CallUnit {
                structural_arguments,
                ..
            }
            | OperationKind::CallStructuralScalar {
                structural_arguments,
                ..
            }
            | OperationKind::CallStructural {
                structural_arguments,
                ..
            }
            | OperationKind::CallStructuralWithScalarArguments {
                structural_arguments,
                ..
            }
            | OperationKind::CallMachine {
                structural_arguments,
                ..
            }
            | OperationKind::BoundaryCall {
                structural_arguments,
                ..
            } => {
                for argument in structural_arguments {
                    self.invalidate_non_shared(argument, fuel)?;
                }
            }
            OperationKind::CpuSupports { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::Call { .. }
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
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::AtomicFence { .. } => {}
        }
        if let Some(result) = operation.result.as_structural() {
            self.set(result.place, None, fuel)?;
        }
        Ok(())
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

    /// Snapshot every tracked length live on loop-header entry (both header
    /// structural parameters and dominating local/machine places) so backedges
    /// cannot silently mutate a length assumed by the header or loop body.
    pub fn snapshot(&self, fuel: &mut Fuel) -> Result<Vec<(PlaceId, Length)>, Failure> {
        fuel.pay(self.0.len())?;
        Ok(self.0.clone())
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
    use semantic_vocabulary::{MachineId, ObligationId, OperationId, StructuralTypeId, ValueId};
    use terminal_psi::{OperationResult, StructuralOperationResult};

    fn op(id: u64, result: OperationResult, kind: OperationKind) -> Operation {
        Operation::unsuspended(OperationId::new(id).unwrap(), result, kind)
    }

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

    #[test]
    fn place_writes_and_non_shared_uses_invalidate_tracked_lengths_while_in_place_writes_keep_them()
    {
        let seq = PlaceId::new(1).unwrap();
        let other = PlaceId::new(2).unwrap();
        let mut lengths = Lengths::default();
        let mut fuel = Fuel(100);

        let establish = op(
            1,
            OperationResult::Unit,
            OperationKind::EstablishByteSequenceLiteral {
                destination: seq,
                bytes: b"ab".to_vec(),
                qualifications: Vec::new(),
            },
        );
        lengths.observe(&establish, &mut fuel).unwrap();
        assert_eq!(lengths.get(seq), Some(Length::Exact(2)));

        // Writing a single byte in place preserves the sequence length.
        let byte_write = op(
            2,
            OperationResult::Unit,
            OperationKind::ByteSequenceWrite {
                destination: StructuralArgument::whole(seq, StructuralAccess::MutableBorrow),
                index: ValueId::new(1).unwrap(),
                value: ValueId::new(2).unwrap(),
                length: ValueId::new(3).unwrap(),
                obligation: ObligationId::new(1).unwrap(),
            },
        );
        lengths.observe(&byte_write, &mut fuel).unwrap();
        assert_eq!(lengths.get(seq), Some(Length::Exact(2)));

        // Shared-borrow calls preserve the sequence length.
        let shared_call = op(
            3,
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: MachineId::new(2).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument::whole(
                    seq,
                    StructuralAccess::SharedBorrow,
                )]
                .into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        );
        lengths.observe(&shared_call, &mut fuel).unwrap();
        assert_eq!(lengths.get(seq), Some(Length::Exact(2)));

        // ByteSequenceStore replaces the entire sequence and must invalidate its length.
        let store = op(
            4,
            OperationResult::Unit,
            OperationKind::ByteSequenceStore {
                destination: seq,
                source: other,
                length: ValueId::new(3).unwrap(),
                obligation: ObligationId::new(1).unwrap(),
            },
        );
        lengths.observe(&store, &mut fuel).unwrap();
        assert_eq!(lengths.get(seq), None);

        // Re-establish, then verify mutable-borrow call invalidates the length.
        lengths.observe(&establish, &mut fuel).unwrap();
        let mutable_call = op(
            5,
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: MachineId::new(2).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument::whole(
                    seq,
                    StructuralAccess::MutableBorrow,
                )]
                .into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        );
        lengths.observe(&mutable_call, &mut fuel).unwrap();
        assert_eq!(lengths.get(seq), None);

        // Re-establish, then verify UpgradeMutability invalidates the length.
        lengths.observe(&establish, &mut fuel).unwrap();
        let upgrade = op(
            6,
            OperationResult::Unit,
            OperationKind::UpgradeMutability {
                source: StructuralArgument::whole(seq, StructuralAccess::SharedBorrow),
            },
        );
        lengths.observe(&upgrade, &mut fuel).unwrap();
        assert_eq!(lengths.get(seq), None);

        // Re-establish, then verify a structural result overwriting `seq` invalidates it.
        lengths.observe(&establish, &mut fuel).unwrap();
        let overwrite_result = op(
            7,
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: seq,
                structural_type: StructuralTypeId::new(1).unwrap(),
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::EstablishStructuralLocal {},
        );
        lengths.observe(&overwrite_result, &mut fuel).unwrap();
        assert_eq!(lengths.get(seq), None);
    }
}
