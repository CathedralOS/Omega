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
use target_operations::TargetUnitOperation as Target;
use target_vocabulary::{
    TargetCallResult, TargetStructuralHomeOrigin, TargetStructuralHomeRequirement,
};
use terminal_psi::StructuralOperationResult;

pub(super) struct StolenResultVectors(StructuralOperationResult);

impl StolenResultVectors {
    fn is_empty(&self) -> bool {
        self.0.qualifications.is_empty()
            && self.0.projected_qualifications.is_empty()
            && self.0.additional_input_qualifications.is_empty()
            && self.0.qualification_establishments.is_empty()
            && self.0.claims.is_empty()
    }

    fn take_from(result: &mut StructuralOperationResult) -> Option<Self> {
        let stolen = Self(StructuralOperationResult {
            place: result.place,
            structural_type: result.structural_type,
            multiplicity: result.multiplicity,
            qualifications: std::mem::take(&mut result.qualifications),
            projected_qualifications: std::mem::take(&mut result.projected_qualifications),
            additional_input_qualifications: std::mem::take(
                &mut result.additional_input_qualifications,
            ),
            qualification_establishments: std::mem::take(&mut result.qualification_establishments),
            claims: std::mem::take(&mut result.claims),
        });
        (!stolen.is_empty()).then_some(stolen)
    }

    fn restore_into(self, result: &mut StructuralOperationResult) {
        debug_assert!(result.qualifications.is_empty());
        debug_assert!(result.projected_qualifications.is_empty());
        debug_assert!(result.additional_input_qualifications.is_empty());
        debug_assert!(result.qualification_establishments.is_empty());
        debug_assert!(result.claims.is_empty());
        result.qualifications = self.0.qualifications;
        result.projected_qualifications = self.0.projected_qualifications;
        result.additional_input_qualifications = self.0.additional_input_qualifications;
        result.qualification_establishments = self.0.qualification_establishments;
        result.claims = self.0.claims;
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
            result: TargetCallResult::Structural(contract),
            ..
        } => Some(&mut std::sync::Arc::make_mut(contract).result),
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
        | Target::ScalarSelect { .. }
        | Target::ScalarClassify { .. }
        | Target::ScalarDeclassify { .. }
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
        | Target::WideIntegerConstant { .. }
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
        Legalized::Call(call) => std::sync::Arc::make_mut(call).structural_result.as_mut(),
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
        | Legalized::ScalarSelect { .. }
        | Legalized::ScalarClassify { .. }
        | Legalized::ScalarDeclassify { .. }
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
        | Legalized::WideIntegerConstant { .. }
        | Legalized::Compare { .. } => None,
    };
    let slot = destination.expect("restored result metadata matches its projected variant");
    stolen.restore_into(slot);
}

pub(super) struct StolenParameterVectors(terminal_psi::StructuralParameterDeclaration);

impl StolenParameterVectors {
    fn is_empty(&self) -> bool {
        self.0.qualifications.is_empty() && self.0.projected_qualifications.is_empty()
    }

    fn take_from(declaration: &mut terminal_psi::StructuralParameterDeclaration) -> Option<Self> {
        let stolen = Self(terminal_psi::StructuralParameterDeclaration {
            place: declaration.place,
            position: declaration.position,
            structural_type: declaration.structural_type,
            multiplicity: declaration.multiplicity,
            access: declaration.access,
            qualifications: std::mem::take(&mut declaration.qualifications),
            projected_qualifications: std::mem::take(&mut declaration.projected_qualifications),
            additional_input_qualifications: terminal_psi::ThinList::new(),
        });
        (!stolen.is_empty()).then_some(stolen)
    }

    fn restore_into(self, declaration: &mut terminal_psi::StructuralParameterDeclaration) {
        debug_assert!(declaration.qualifications.is_empty());
        debug_assert!(declaration.projected_qualifications.is_empty());
        declaration.qualifications = self.0.qualifications;
        declaration.projected_qualifications = self.0.projected_qualifications;
    }
}

pub(super) enum StolenTerminatorVectors {
    Result(StolenResultVectors),
    Parameter(StolenParameterVectors),
}

fn steal_home_origin(origin: &mut TargetStructuralHomeOrigin) -> Option<StolenTerminatorVectors> {
    match origin {
        TargetStructuralHomeOrigin::OperationResult { result, .. } => {
            StolenResultVectors::take_from(result).map(StolenTerminatorVectors::Result)
        }
        TargetStructuralHomeOrigin::BlockParameter { declaration, .. } => {
            StolenParameterVectors::take_from(declaration).map(StolenTerminatorVectors::Parameter)
        }
    }
}

fn restore_case_source(
    source: &mut legalized_operations::LegalizedStructuralCaseSource,
    stolen: StolenTerminatorVectors,
) {
    match (source, stolen) {
        (
            legalized_operations::LegalizedStructuralCaseSource::OperationResult { result, .. },
            StolenTerminatorVectors::Result(vectors),
        ) => {
            vectors.restore_into(result);
        }
        (
            legalized_operations::LegalizedStructuralCaseSource::BlockParameter {
                declaration, ..
            }
            | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
                declaration,
                ..
            },
            StolenTerminatorVectors::Parameter(vectors),
        ) => {
            vectors.restore_into(declaration);
        }
        (
            legalized_operations::LegalizedStructuralCaseSource::OperationResult { .. }
            | legalized_operations::LegalizedStructuralCaseSource::BlockParameter { .. }
            | legalized_operations::LegalizedStructuralCaseSource::Parameter { .. }
            | legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter { .. },
            StolenTerminatorVectors::Result(_) | StolenTerminatorVectors::Parameter(_),
        ) => {
            unreachable!("terminator metadata transfer kind must match projected case source");
        }
    }
}

pub(super) fn steal_terminator_vectors(
    terminator: &mut target_operations::TargetControlTerminator,
) -> Option<StolenTerminatorVectors> {
    use target_operations::{
        TargetControlTerminator as Terminator, TargetStructuralCaseSource as CaseSource,
        TargetStructuralReturnSource as ReturnSource,
    };
    match terminator {
        Terminator::ReturnStructural {
            source: ReturnSource::Home(home),
            ..
        } => steal_home_origin(&mut home.origin),
        Terminator::ReturnStructural {
            source: ReturnSource::SharedDescriptor { .. } | ReturnSource::Parameter(_),
            ..
        } => None,
        Terminator::StructuralCase {
            source: CaseSource::Home(home),
            ..
        } => steal_home_origin(&mut home.origin),
        Terminator::StructuralCase {
            source: CaseSource::BorrowedBlockParameter { parameter, .. },
            ..
        } => StolenParameterVectors::take_from(parameter).map(StolenTerminatorVectors::Parameter),
        Terminator::StructuralCase {
            source: CaseSource::Parameter { .. } | CaseSource::BorrowedParameter { .. },
            ..
        } => None,
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. }
        | Terminator::ReturnScalar { .. }
        | Terminator::Return { .. }
        | Terminator::Jump { .. }
        | Terminator::Conditional { .. } => None,
    }
}

pub(super) fn restore_terminator_vectors(
    terminator: &mut legalized_operations::LegalizedScalarTerminator,
    stolen: StolenTerminatorVectors,
) {
    use legalized_operations::{
        LegalizedScalarReturnValue as ReturnValue, LegalizedScalarTerminator as Terminator,
    };
    match terminator {
        Terminator::Return(returned) | Terminator::ReturnCleanup { returned, .. } => {
            match &mut returned.value {
                ReturnValue::Structural { source } => restore_case_source(source, stolen),
                ReturnValue::Unit
                | ReturnValue::Value { .. }
                | ReturnValue::SharedDescriptor { .. }
                | ReturnValue::StructuralParameter { .. } => {
                    unreachable!("stolen terminator vectors require a structural return value");
                }
            }
        }
        Terminator::StructuralCase { source, .. } => restore_case_source(source, stolen),
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. }
        | Terminator::Jump { .. }
        | Terminator::Conditional { .. } => {
            unreachable!("stolen terminator vectors require Return or StructuralCase");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{PlaceId, StructuralDomainId, StructuralTypeId};
    use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

    fn sample_parameter_declaration(place: u64, domain: u64) -> StructuralParameterDeclaration {
        StructuralParameterDeclaration {
            position: 0,
            place: PlaceId::new(place).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Affine,
            access: StructuralAccess::SharedBorrow,
            qualifications: vec![StructuralDomainId::new(domain).unwrap()].into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }
    }

    #[test]
    fn restore_case_source_restores_borrowed_parameter_qualifications() {
        let mut parameter = sample_parameter_declaration(7, 42);
        let stolen = StolenParameterVectors::take_from(&mut parameter)
            .expect("non-empty qualifications must be stolen");
        assert!(parameter.qualifications.is_empty());
        let mut source = legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
            declaration: parameter,
        };
        restore_case_source(&mut source, StolenTerminatorVectors::Parameter(stolen));
        let legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
            declaration,
            ..
        } = source
        else {
            panic!("expected BorrowedParameter");
        };
        assert_eq!(
            declaration.qualifications,
            vec![StructuralDomainId::new(42).unwrap()]
        );
    }

    #[test]
    #[should_panic(expected = "terminator metadata transfer kind must match projected case source")]
    fn restore_case_source_rejects_mismatched_result_vectors_for_borrowed_parameter() {
        let mut source = legalized_operations::LegalizedStructuralCaseSource::BorrowedParameter {
            declaration: sample_parameter_declaration(7, 42),
        };
        let mismatched = StolenResultVectors(StructuralOperationResult {
            place: PlaceId::new(7).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: vec![StructuralDomainId::new(99).unwrap()].into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        });
        restore_case_source(&mut source, StolenTerminatorVectors::Result(mismatched));
    }
}
