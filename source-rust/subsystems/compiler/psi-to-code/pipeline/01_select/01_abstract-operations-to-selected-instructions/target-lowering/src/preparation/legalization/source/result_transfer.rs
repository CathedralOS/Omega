// Moves `StructuralOperationResult`'s five metadata vectors directly from an
// owned `TargetUnitOperation` into its projected `LegalizedScalarInstructionKind`
// during non-audit lowering so large `projected_qualifications` and `claims`
// tables (hundreds of KiB per aggregate op) are pointer-swapped in O(1) instead
// of deep-cloned and double-dropped.
//
// Precondition: `preparation::legalization::source::scalar_graph` and
// `preparation::legalization::instruction::project` never inspect those five
// vectors during projection; only `place`, `structural_type`, and `multiplicity`
// are read. All enum matches are exhaustive so adding a new variant fails to
// compile rather than silently dropping metadata.

use legalized_operations::LegalizedScalarInstructionKind as Legalized;
use semantic_vocabulary::StructuralDomainId;
use target_operations::TargetUnitOperation as Target;
use target_vocabulary::{
    TargetCallResult, TargetStructuralHomeOrigin, TargetStructuralHomeRequirement,
};
use terminal_psi::{
    ResultQualificationEstablishment, StructuralOperationResult, StructuralPathQualification,
    StructuralResultClaimBinding,
};

pub(super) struct StolenResultVectors {
    qualifications: Vec<StructuralDomainId>,
    projected_qualifications: Vec<StructuralPathQualification>,
    additional_input_qualifications: Vec<StructuralPathQualification>,
    qualification_establishments: Vec<ResultQualificationEstablishment>,
    claims: Vec<StructuralResultClaimBinding>,
}

impl StolenResultVectors {
    fn is_empty(&self) -> bool {
        self.qualifications.is_empty()
            && self.projected_qualifications.is_empty()
            && self.additional_input_qualifications.is_empty()
            && self.qualification_establishments.is_empty()
            && self.claims.is_empty()
    }

    fn take_from(result: &mut StructuralOperationResult) -> Option<Self> {
        let stolen = Self {
            qualifications: std::mem::take(&mut result.qualifications),
            projected_qualifications: std::mem::take(&mut result.projected_qualifications),
            additional_input_qualifications: std::mem::take(
                &mut result.additional_input_qualifications,
            ),
            qualification_establishments: std::mem::take(&mut result.qualification_establishments),
            claims: std::mem::take(&mut result.claims),
        };
        (!stolen.is_empty()).then_some(stolen)
    }

    fn restore_into(self, result: &mut StructuralOperationResult) {
        debug_assert!(result.qualifications.is_empty());
        debug_assert!(result.projected_qualifications.is_empty());
        debug_assert!(result.additional_input_qualifications.is_empty());
        debug_assert!(result.qualification_establishments.is_empty());
        debug_assert!(result.claims.is_empty());
        result.qualifications = self.qualifications;
        result.projected_qualifications = self.projected_qualifications;
        result.additional_input_qualifications = self.additional_input_qualifications;
        result.qualification_establishments = self.qualification_establishments;
        result.claims = self.claims;
    }
}

fn target_home_result_mut(
    home: &mut TargetStructuralHomeRequirement,
) -> Option<&mut StructuralOperationResult> {
    match &mut home.origin {
        TargetStructuralHomeOrigin::OperationResult { result, .. } => Some(result),
        TargetStructuralHomeOrigin::BlockParameter { .. } => None,
    }
}

pub(super) fn steal_result_vectors(kind: &mut Target) -> Option<StolenResultVectors> {
    let result: Option<&mut StructuralOperationResult> = match kind {
        Target::EstablishPrimitiveLocal { result, .. }
        | Target::ByteSequenceSubslice { result, .. }
        | Target::EstablishElementView { result, .. }
        | Target::ElementViewSubslice { result, .. }
        | Target::EstablishByteSequenceConcatenation { result, .. } => Some(result),
        Target::Call {
            result: TargetCallResult::Structural { result, .. },
            ..
        } => Some(result),
        Target::Call {
            result: TargetCallResult::Unit | TargetCallResult::Scalar(_),
            ..
        } => None,
        Target::StaticInterrupt { result_home, .. } => {
            result_home.as_mut().and_then(target_home_result_mut)
        }
        Target::AccessorScalarAccess {
            transfer:
                target_operations::storage::AccessorTransfer::Structural {
                    displaced: Some(home),
                    ..
                },
            ..
        }
        | Target::AtomicAccess {
            outcome_home: Some(home),
            ..
        } => target_home_result_mut(home),
        Target::AccessorScalarAccess {
            transfer:
                target_operations::storage::AccessorTransfer::Scalar { .. }
                | target_operations::storage::AccessorTransfer::Structural {
                    displaced: None, ..
                },
            ..
        }
        | Target::AtomicAccess {
            outcome_home: None, ..
        } => None,
        Target::AccessLifecycle { result_home, .. }
        | Target::EstablishActivationClaim { result_home, .. }
        | Target::SplitActivationClaim { result_home, .. }
        | Target::MergeActivationClaim { result_home, .. }
        | Target::CoreResidentStore { result_home, .. }
        | Target::CoreResidentLoad { result_home, .. }
        | Target::CoreResidentProject { result_home, .. }
        | Target::EstablishNativeCodeLayout { result_home, .. }
        | Target::IeeeFloatClassify { result_home, .. }
        | Target::StructuralLeafCopy { result_home, .. }
        | Target::EstablishZeroedStructural { result_home, .. }
        | Target::EstablishStructuralLocal { result_home, .. }
        | Target::EstablishRecord { result_home, .. }
        | Target::EstablishAccessReference { result_home, .. }
        | Target::BorrowAt { result_home, .. }
        | Target::UpgradeMutability { result_home, .. }
        | Target::EstablishReference { result_home, .. }
        | Target::ElementViewFixedArray { result_home, .. }
        | Target::PackedIntegerUnary { result_home, .. }
        | Target::PackedIntegerBinary { result_home, .. }
        | Target::PackedFloatUnary { result_home, .. }
        | Target::PackedFloatBinary { result_home, .. }
        | Target::PackedIntegerTernary { result_home, .. }
        | Target::PackedFloatTernary { result_home, .. }
        | Target::EstablishScalarArray { result_home, .. }
        | Target::EstablishStructuralArray { result_home, .. }
        | Target::EstablishCase { result_home, .. } => target_home_result_mut(result_home),
        Target::InstallStaticInterrupt { .. }
        | Target::ReleaseActivationClaim { .. }
        | Target::AtomicFence { .. }
        | Target::SelectMachine { .. }
        | Target::FloatResultPolicy { .. }
        | Target::IeeeFloatCompare { .. }
        | Target::ScalarRepresentationView { .. }
        | Target::ProgramImageAddress { .. }
        | Target::MachineAddress { .. }
        | Target::NearestIeeeFloatArithmetic { .. }
        | Target::PrimitiveLocalStore { .. }
        | Target::ObserveStorageLocation { .. }
        | Target::PrimitiveScalarRead { .. }
        | Target::StructuralCaseMembership { .. }
        | Target::StructuralScalarFieldRead { .. }
        | Target::StoreStructuralField { .. }
        | Target::StructuralByteSequenceFieldRead { .. }
        | Target::StructuralByteSequenceFieldLength { .. }
        | Target::ScalarDefinition { .. }
        | Target::ByteSequenceStore { .. }
        | Target::StructuralByteSequenceFieldStore { .. }
        | Target::StructuralByteViewFieldStore { .. }
        | Target::StructuralByteSequenceFieldByteStore { .. }
        | Target::ByteSequenceWrite { .. }
        | Target::ElementViewWrite { .. }
        | Target::EstablishByteSequenceLiteral { .. }
        | Target::IntegerConstant { .. }
        | Target::BooleanConstant { .. }
        | Target::WriteOnlyPrimitiveStore { .. }
        | Target::StructuralScalarFieldStore { .. }
        | Target::IeeeFloatConstant { .. }
        | Target::DecomposeStructuralValue { .. }
        | Target::EstablishTrivialAffineLocal { .. }
        | Target::ReleaseReference { .. }
        | Target::CleanupCall { .. }
        | Target::NormalizedForeignCall { .. }
        | Target::PortWrite { .. }
        | Target::ActivateTaskRegister { .. }
        | Target::ReloadSegmentDescriptors { .. }
        | Target::ReadSegmentSelector { .. }
        | Target::ReadTaskRegister { .. }
        | Target::GlobalDescriptorTable { .. }
        | Target::FxState { .. }
        | Target::RegisterAccess { .. }
        | Target::BoundarySettlement { .. }
        | Target::Continue { .. }
        | Target::Return { .. } => None,
    };
    result.and_then(StolenResultVectors::take_from)
}

pub(super) fn restore_result_vectors(kind: &mut Legalized, stolen: StolenResultVectors) {
    let destination: Option<&mut StructuralOperationResult> = match kind {
        Legalized::EstablishByteSequenceConcatenation { result, .. }
        | Legalized::PackedIntegerUnary { result, .. }
        | Legalized::PackedIntegerBinary { result, .. }
        | Legalized::PackedIntegerTernary { result, .. }
        | Legalized::PackedFloatUnary { result, .. }
        | Legalized::PackedFloatBinary { result, .. }
        | Legalized::PackedFloatTernary { result, .. }
        | Legalized::EstablishStructuralArray { result, .. }
        | Legalized::EstablishScalarArray { result, .. }
        | Legalized::EstablishActivationClaim { result, .. }
        | Legalized::SplitActivationClaim { result, .. }
        | Legalized::MergeActivationClaim { result, .. }
        | Legalized::CoreResidentStore { result, .. }
        | Legalized::CoreResidentLoad { result, .. }
        | Legalized::CoreResidentProject { result, .. }
        | Legalized::AccessLifecycle { result, .. }
        | Legalized::EstablishNativeCodeLayout { result, .. }
        | Legalized::EstablishRecord { result, .. }
        | Legalized::EstablishZeroedStructural { result, .. }
        | Legalized::EstablishStructuralLocal { result, .. }
        | Legalized::EstablishCase { result, .. }
        | Legalized::BorrowAt { result, .. }
        | Legalized::UpgradeMutability { result, .. }
        | Legalized::EstablishReference { result, .. }
        | Legalized::EstablishAccessReference { result, .. }
        | Legalized::ElementViewFixedArray { result, .. }
        | Legalized::EstablishPrimitiveLocal { result, .. }
        | Legalized::StructuralLeafCopy { result, .. }
        | Legalized::IeeeFloatClassify { result, .. }
        | Legalized::ByteSequenceSubslice { result, .. }
        | Legalized::EstablishElementView { result, .. }
        | Legalized::ElementViewSubslice { result, .. } => Some(result),
        Legalized::AccessorScalarAccess {
            transfer: target_vocabulary::storage::AccessorTransfer::Structural { displaced, .. },
            ..
        } => displaced.as_mut(),
        Legalized::AccessorScalarAccess {
            transfer: target_vocabulary::storage::AccessorTransfer::Scalar { .. },
            ..
        } => None,
        Legalized::StaticInterrupt { result, .. } => result.as_mut(),
        Legalized::Call(call) => call.structural_result.as_mut(),
        Legalized::AtomicAccess { outcome, .. } => outcome.as_mut().map(|(result, _)| result),
        Legalized::NormalizedForeignCall(_)
        | Legalized::ReleaseActivationClaim { .. }
        | Legalized::InstallStaticInterrupt { .. }
        | Legalized::ProgramImageAddress { .. }
        | Legalized::MachineAddress { .. }
        | Legalized::SelectMachine { .. }
        | Legalized::FloatResultPolicy { .. }
        | Legalized::PortWrite { .. }
        | Legalized::ActivateTaskRegister { .. }
        | Legalized::ReadTaskRegister { .. }
        | Legalized::ReloadSegmentDescriptors { .. }
        | Legalized::ReadSegmentSelector { .. }
        | Legalized::GlobalDescriptorTable { .. }
        | Legalized::FxState { .. }
        | Legalized::RegisterAccess { .. }
        | Legalized::AtomicFence { .. }
        | Legalized::IeeeFloatCompare { .. }
        | Legalized::NearestIeeeFloatArithmetic { .. }
        | Legalized::ReleaseReference { .. }
        | Legalized::PrimitiveLocalStore { .. }
        | Legalized::ObserveStorageLocation { .. }
        | Legalized::PrimitiveScalarRead { .. }
        | Legalized::StructuralScalarFieldRead { .. }
        | Legalized::StructuralByteSequenceFieldRead { .. }
        | Legalized::StructuralByteSequenceFieldLength { .. }
        | Legalized::ByteSequenceStore { .. }
        | Legalized::StructuralByteSequenceFieldStore { .. }
        | Legalized::StructuralByteViewFieldStore { .. }
        | Legalized::StructuralByteSequenceFieldByteStore { .. }
        | Legalized::StructuralCaseMembership { .. }
        | Legalized::StoreStructuralField { .. }
        | Legalized::DecomposeStructuralValue { .. }
        | Legalized::EstablishTrivialAffineLocal { .. }
        | Legalized::WriteOnlyPrimitiveStore { .. }
        | Legalized::HostedWriteByteI32 { .. }
        | Legalized::AlphaConsoleReadByte { .. }
        | Legalized::AlphaConsoleWriteByte { .. }
        | Legalized::StructuralScalarFieldStore { .. }
        | Legalized::EstablishByteSequenceLiteral { .. }
        | Legalized::ByteSequenceWrite { .. }
        | Legalized::ByteSequenceRead { .. }
        | Legalized::ByteSequenceLength { .. }
        | Legalized::ByteSequencePredicate { .. }
        | Legalized::ByteSequenceEqual { .. }
        | Legalized::ElementViewWrite { .. }
        | Legalized::ElementViewRead { .. }
        | Legalized::ElementViewLength { .. }
        | Legalized::Constant(_)
        | Legalized::BooleanNot { .. }
        | Legalized::IntegerWiden { .. }
        | Legalized::ScalarRepresentationView { .. }
        | Legalized::IntegerExactCast { .. }
        | Legalized::BoundarySettlement(_)
        | Legalized::SaturatingBinary { .. }
        | Legalized::TrappingBinary { .. }
        | Legalized::TrappingConvert { .. }
        | Legalized::WrappingRemainder { .. }
        | Legalized::WrappingDivide { .. }
        | Legalized::WrappingAdd { .. }
        | Legalized::WrappingSubtract { .. }
        | Legalized::WrappingMultiply { .. }
        | Legalized::WrappingShiftLeft { .. }
        | Legalized::WrappingShiftRight { .. }
        | Legalized::ExactShiftLeft { .. }
        | Legalized::ExactShiftRight { .. }
        | Legalized::ExactBinary { .. }
        | Legalized::BitwiseAnd { .. }
        | Legalized::BitwiseOr { .. }
        | Legalized::BitwiseXor { .. }
        | Legalized::BitwiseNot { .. }
        | Legalized::BitOp { .. }
        | Legalized::Compare { .. } => None,
    };
    let slot = destination.expect("restored result metadata matches its projected variant");
    stolen.restore_into(slot);
}
