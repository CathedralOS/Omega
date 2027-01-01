// We enumerate the direct writes and exclusive storage loans of an
// `AbstractOperation` through a single non-allocating visitor for ownership
// replay and atomic coherence.

use crate::AbstractOperation;
use semantic_vocabulary::{PlaceId, StructuralFieldId};
use terminal_psi::{StructuralPathSegment, exclusive_borrow_pair_pattern};

pub struct StorageMutation<'a> {
    pub place: PlaceId,
    pub path: &'a [StructuralPathSegment],
    pub field: Option<StructuralFieldId>, // Kept separate from `path` until the consumer resolves record geometry so sibling fields are not falsely frozen.
}

impl AbstractOperation {
    /// Visits each direct write or exclusive storage loan of this operation
    /// without allocating, short-circuiting as soon as `predicate` returns `true`.
    pub fn any_storage_mutation<'a>(
        &'a self,
        mut predicate: impl FnMut(StorageMutation<'a>) -> bool,
    ) -> bool {
        fn visit_exclusive<'a>(
            arguments: &'a [terminal_psi::StructuralArgument],
            predicate: &mut impl FnMut(StorageMutation<'a>) -> bool,
        ) -> bool {
            for argument in arguments {
                if matches!(argument.access, exclusive_borrow_pair_pattern!())
                    && predicate(StorageMutation {
                        place: argument.place,
                        path: argument.path.as_slice(),
                        field: None,
                    })
                {
                    return true;
                }
            }
            false
        }
        fn visit_one<'a>(
            place: PlaceId,
            path: &'a [StructuralPathSegment],
            field: Option<StructuralFieldId>,
            predicate: &mut impl FnMut(StorageMutation<'a>) -> bool,
        ) -> bool {
            predicate(StorageMutation { place, path, field })
        }
        match self {
            Self::AtomicEvent { event, .. } if event.joins_modification_order() => {
                event.location().is_some_and(|location| {
                    visit_one(location.root, &location.path, None, &mut predicate)
                })
            }
            Self::UpgradeMutability { source, .. } => {
                visit_one(source.place, &source.path, None, &mut predicate)
            }
            Self::EstablishReference { source, .. }
            | Self::EstablishAccessReference { source, .. }
            | Self::EstablishElementView { source, .. } => {
                visit_exclusive(std::slice::from_ref(source), &mut predicate)
            }
            Self::PrimitiveLocalStore { destination, .. }
            | Self::ByteSequenceStore { destination, .. } => {
                visit_one(*destination, &[], None, &mut predicate)
            }
            Self::ElementViewWrite { destination, .. }
            | Self::ByteSequenceWrite { destination, .. } => {
                visit_one(destination.place, &destination.path, None, &mut predicate)
            }
            Self::StructuralByteSequenceFieldByteStore {
                destination,
                path,
                field,
                ..
            }
            | Self::StructuralByteSequenceFieldStore {
                destination,
                path,
                field,
                ..
            } => visit_one(*destination, path, Some(*field), &mut predicate),
            Self::StructuralByteViewFieldStore {
                destination,
                path,
                field,
                ..
            } => visit_one(*destination, path, *field, &mut predicate),
            Self::WriteOnlyPrimitiveStore {
                destination, path, ..
            } => visit_one(destination.place(), path, None, &mut predicate),
            Self::StructuralScalarFieldStore {
                destination,
                path,
                field,
                ..
            } => visit_one(destination.place(), path, Some(*field), &mut predicate),
            Self::StoreStructuralField {
                destination,
                path,
                field,
                ..
            } => visit_one(destination.place(), path, *field, &mut predicate),
            Self::MoveStructuralField {
                source,
                path,
                field,
                ..
            } => visit_one(source.place(), path, *field, &mut predicate),
            Self::EstablishActivationClaim { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::SplitActivationClaim { .. }
            | Self::MergeActivationClaim { .. }
            | Self::EstablishNativeCodeLayout { .. }
            | Self::MachineAddress { .. }
            | Self::ActivateTaskRegister { .. }
            | Self::ReloadSegmentDescriptors { .. }
            | Self::ReadSegmentSelector { .. }
            | Self::ReadTaskRegister { .. }
            | Self::GlobalDescriptorTable { .. }
            | Self::FxState { .. }
            | Self::ObserveStorageLocation { .. }
            | Self::EstablishScalarArray { .. }
            | Self::EstablishStructuralArray { .. }
            | Self::EstablishPrimitiveLocal { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::ByteSequenceSubslice { .. }
            | Self::ByteSequenceRead { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::ByteSequenceLength { .. }
            | Self::ElementViewLength { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewSubslice { .. }
            | Self::ElementViewFixedArray { .. }
            | Self::MoveStructuralValue { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::TransformContent { .. }
            | Self::PackedIntegerUnary { .. }
            | Self::PackedIntegerBinary { .. }
            | Self::PackedFloatUnary { .. }
            | Self::PackedFloatBinary { .. }
            | Self::PackedIntegerTernary { .. }
            | Self::PackedFloatTernary { .. }
            | Self::StructuralLeafCopy { .. }
            | Self::AtomicEvent { .. }
            | Self::EstablishCase { .. }
            | Self::EstablishByteSequenceConcatenation { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::EstablishZeroedStructural { .. }
            | Self::EstablishStructuralLocal { .. }
            | Self::EstablishRecord { .. }
            | Self::CallStructural { .. }
            | Self::SelectMachine { .. }
            | Self::BoundaryCall { .. }
            | Self::PortWrite { .. }
            | Self::RegisterAccess { .. }
            | Self::IntegerConstant { .. }
            | Self::WideIntegerConstant { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::FloatResultPolicy { .. }
            | Self::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::BooleanConstant { .. }
            | Self::StructuralScalarFieldRead { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | Self::IntegerBitwiseNot { .. }
            | Self::IntegerBitOp { .. }
            | Self::IntegerWiden { .. }
            | Self::IntegerExactCast { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ScalarDeclassify { .. }
            | Self::IntegerBitwiseAnd { .. }
            | Self::IntegerBitwiseOr { .. }
            | Self::IntegerBitwiseXor { .. }
            | Self::IntegerShift { .. }
            | Self::IntegerArithmetic { .. }
            | Self::TrappingInteger { .. }
            | Self::Jump { .. }
            | Self::Conditional { .. }
            | Self::StructuralCase { .. }
            | Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::ReturnStructural { .. }
            | Self::BorrowAt { .. }
            | Self::ReleaseReference { .. }
            | Self::EliminateEmpty { .. }
            | Self::InvokeNoNormal { .. }
            | Self::ExternalCompletion { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. } => {
                visit_exclusive(self.invocation_arguments(), &mut predicate)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{EdgeId, MachineId};
    use terminal_psi::{StructuralAccess, StructuralArgument};

    #[test]
    fn invocation_mutations_stop_at_the_first_matching_exclusive_borrow() {
        let argument = |place, access| StructuralArgument {
            place: PlaceId::new(place).unwrap(),
            path: vec![StructuralPathSegment::FixedIndex(place)].into(),
            access,
        };
        let call = AbstractOperation::InvokeNoNormal {
            psi_edge: EdgeId::new(1).unwrap(),
            callee: MachineId::new(1).unwrap(),
            arguments: Vec::new(),
            structural_arguments: vec![
                argument(1, StructuralAccess::Owned),
                argument(2, StructuralAccess::MutableBorrow),
                argument(3, StructuralAccess::SharedBorrow),
                argument(4, StructuralAccess::WriteOnlyBorrow),
            ],
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        };

        for (target, expected_match, expected_places) in [
            (2, true, &[2][..]),
            (4, true, &[2, 4][..]),
            (3, false, &[2, 4][..]),
        ] {
            let mut places = expected_places.iter();
            let matched = call.any_storage_mutation(|mutation| {
                let place = mutation.place.get();
                assert_eq!(places.next(), Some(&place));
                assert_eq!(mutation.path, [StructuralPathSegment::FixedIndex(place)]);
                assert_eq!(mutation.field, None);
                place == target
            });
            assert_eq!(matched, expected_match);
            assert_eq!(places.next(), None);
        }
    }
}
