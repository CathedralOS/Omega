// Resolve boundary calls and external completions through installed provider evidence.

use crate::target_lowering::dense_id_map::SortedMap;
use crate::target_lowering::{LoweringError, SelectedBoundaryCallErrorKind};
use abstract_operations::{AbstractBoundaryResult, AbstractOperation};
use operation_evidence::provider_calls::InstalledProviderCallEvidence;
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, MachineId};
use target_operations::NativeCallOrigin;

pub(crate) struct SelectedBoundaryCall {
    pub caller: MachineId,
    pub invocation_site: InvocationSite,
    pub boundary: BoundaryMachineId,
    pub callee: MachineId, // Installed provider machine.
    pub result: AbstractBoundaryResult,
    pub origin: NativeCallOrigin, // Provenance carried into `TargetUnitOperation::Call` / `ExternalCompletion`.
}

pub(crate) type SelectedCallsByCall =
    SortedMap<(MachineId, InvocationSite, BoundaryMachineId), SelectedBoundaryCall>;

pub(crate) fn index(
    unit: &optimization_unit::PsiOptimizationUnit,
    installed: SortedMap<
        (MachineId, InvocationSite, BoundaryMachineId),
        InstalledProviderCallEvidence,
    >,
    input: Option<&verified_optimization_input::AdmittedLoweringFacts>,
) -> Result<SelectedCallsByCall, LoweringError> {
    let mut selected = SelectedCallsByCall::new();
    for function in &unit.functions {
        for operation in function.operations() {
            let (invocation_site, boundary, result, completion_claim_sources, completion_receipts) =
                match operation {
                    AbstractOperation::BoundaryCall {
                        psi_operation,
                        boundary,
                        result,
                        completion_claim_sources,
                        completion_receipts,
                        ..
                    } => (
                        (*psi_operation).into(),
                        boundary,
                        result,
                        completion_claim_sources.as_slice(),
                        completion_receipts.as_slice(),
                    ),
                    AbstractOperation::ExternalCompletion {
                        psi_edge, boundary, ..
                    } => (
                        InvocationSite::ExternalCompletion(*psi_edge),
                        boundary,
                        &AbstractBoundaryResult::Unit,
                        &[][..],
                        &[][..],
                    ),
                    AbstractOperation::EstablishActivationClaim { .. }
                    | AbstractOperation::ReleaseActivationClaim { .. }
                    | AbstractOperation::SplitActivationClaim { .. }
                    | AbstractOperation::MergeActivationClaim { .. }
                    | AbstractOperation::EstablishNativeCodeLayout { .. }
                    | AbstractOperation::MachineAddress { .. }
                    | AbstractOperation::ActivateTaskRegister { .. }
                    | AbstractOperation::ReloadSegmentDescriptors { .. }
                    | AbstractOperation::ReadSegmentSelector { .. }
                    | AbstractOperation::ReadTaskRegister { .. }
                    | AbstractOperation::GlobalDescriptorTable { .. }
                    | AbstractOperation::FxState { .. }
                    | AbstractOperation::ObserveStorageLocation { .. }
                    | AbstractOperation::EstablishScalarArray { .. }
                    | AbstractOperation::EstablishStructuralArray { .. }
                    | AbstractOperation::EstablishPrimitiveLocal { .. }
                    | AbstractOperation::PrimitiveLocalStore { .. }
                    | AbstractOperation::PrimitiveScalarRead { .. }
                    | AbstractOperation::StructuralCaseMembership { .. }
                    | AbstractOperation::ByteSequenceSubslice { .. }
                    | AbstractOperation::ByteSequenceRead { .. }
                    | AbstractOperation::ByteSequencePredicate { .. }
                    | AbstractOperation::ByteSequenceEqual { .. }
                    | AbstractOperation::ByteSequenceWrite { .. }
                    | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                    | AbstractOperation::ByteSequenceStore { .. }
                    | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                    | AbstractOperation::StructuralByteViewFieldStore { .. }
                    | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                    | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                    | AbstractOperation::ByteSequenceLength { .. }
                    | AbstractOperation::EstablishElementView { .. }
                    | AbstractOperation::ElementViewLength { .. }
                    | AbstractOperation::ElementViewRead { .. }
                    | AbstractOperation::ElementViewWrite { .. }
                    | AbstractOperation::ElementViewSubslice { .. }
                    | AbstractOperation::ElementViewFixedArray { .. }
                    | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                    | AbstractOperation::StructuralScalarFieldStore { .. }
                    | AbstractOperation::MoveStructuralField { .. }
                    | AbstractOperation::MoveStructuralValue { .. }
                    | AbstractOperation::DecomposeStructuralValue { .. }
                    | AbstractOperation::TransformContent { .. }
                    | AbstractOperation::PackedIntegerUnary { .. }
                    | AbstractOperation::PackedIntegerBinary { .. }
                    | AbstractOperation::PackedFloatUnary { .. }
                    | AbstractOperation::PackedFloatBinary { .. }
                    | AbstractOperation::PackedIntegerTernary { .. }
                    | AbstractOperation::PackedFloatTernary { .. }
                    | AbstractOperation::StructuralLeafCopy { .. }
                    | AbstractOperation::StoreStructuralField { .. }
                    | AbstractOperation::AtomicEvent { .. }
                    | AbstractOperation::EstablishCase { .. }
                    | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                    | AbstractOperation::EstablishByteSequenceLiteral { .. }
                    | AbstractOperation::EstablishTrivialAffineLocal { .. }
                    | AbstractOperation::EstablishZeroedStructural { .. }
                    | AbstractOperation::EstablishStructuralLocal { .. }
                    | AbstractOperation::EstablishRecord { .. }
                    | AbstractOperation::CallStructural { .. }
                    | AbstractOperation::SelectMachine { .. }
                    | AbstractOperation::PortWrite { .. }
                    | AbstractOperation::RegisterAccess { .. }
                    | AbstractOperation::IntegerConstant { .. }
                    | AbstractOperation::WideIntegerConstant { .. }
                    | AbstractOperation::IeeeFloatConstant { .. }
                    | AbstractOperation::FloatResultPolicy { .. }
                    | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | AbstractOperation::IeeeFloatCompare { .. }
                    | AbstractOperation::BooleanConstant { .. }
                    | AbstractOperation::StructuralScalarFieldRead { .. }
                    | AbstractOperation::BooleanNot { .. }
                    | AbstractOperation::BooleanEqual { .. }
                    | AbstractOperation::IntegerEqual { .. }
                    | AbstractOperation::IntegerLessThan { .. }
                    | AbstractOperation::IntegerLessOrEqual { .. }
                    | AbstractOperation::IntegerBitwiseNot { .. }
                    | AbstractOperation::IntegerBitOp { .. }
                    | AbstractOperation::IntegerWiden { .. }
                    | AbstractOperation::IntegerExactCast { .. }
                    | AbstractOperation::ScalarRepresentationView { .. }
                    | AbstractOperation::ScalarSelect { .. }
                    | AbstractOperation::ScalarClassify { .. }
                    | AbstractOperation::ScalarDeclassify { .. }
                    | AbstractOperation::IntegerBitwiseAnd { .. }
                    | AbstractOperation::IntegerBitwiseOr { .. }
                    | AbstractOperation::IntegerBitwiseXor { .. }
                    | AbstractOperation::IntegerShift { .. }
                    | AbstractOperation::IntegerArithmetic { .. }
                    | AbstractOperation::TrappingInteger { .. }
                    | AbstractOperation::Jump { .. }
                    | AbstractOperation::Conditional { .. }
                    | AbstractOperation::StructuralCase { .. }
                    | AbstractOperation::Return { .. }
                    | AbstractOperation::ReturnUnit { .. }
                    | AbstractOperation::ReturnStructural { .. }
                    | AbstractOperation::EstablishAccessReference { .. }
                    | AbstractOperation::BorrowAt { .. }
                    | AbstractOperation::UpgradeMutability { .. }
                    | AbstractOperation::EstablishReference { .. }
                    | AbstractOperation::ReleaseReference { .. }
                    | AbstractOperation::EliminateEmpty { .. }
                    | AbstractOperation::InvokeNoNormal { .. }
                    | AbstractOperation::Crash { .. }
                    | AbstractOperation::PrivilegeExit { .. } => continue,
                };
            let key = (function.machine, invocation_site, *boundary);
            let invalid = || LoweringError::SelectedBoundaryCall {
                machine: key.0,
                operation: key.1,
                boundary: key.2,
                kind: SelectedBoundaryCallErrorKind::EvidenceMismatch,
            };
            let installed_call = installed.get(&key);
            if let (Some(facts), InvocationSite::Operation(operation)) = (input, invocation_site)
                && facts.checked_body(function.machine, operation, *boundary)
                    != installed_call.map(|call| call.provider.candidate)
            {
                return Err(invalid());
            }
            let Some(call) = installed_call else {
                continue;
            };
            let callee = call.provider.candidate;
            let origin = NativeCallOrigin::InstalledProvider {
                boundary: *boundary,
                provider: call.provider.clone(),
                completion_claim_sources: completion_claim_sources.to_vec(),
                completion_receipts: completion_receipts.to_vec(),
            };
            if selected
                .insert(
                    key,
                    SelectedBoundaryCall {
                        caller: key.0,
                        invocation_site: key.1,
                        boundary: key.2,
                        callee,
                        result: result.clone(),
                        origin,
                    },
                )
                .is_some()
            {
                return Err(LoweringError::SelectedBoundaryCall {
                    machine: key.0,
                    operation: key.1,
                    boundary: key.2,
                    kind: SelectedBoundaryCallErrorKind::Duplicate,
                });
            }
        }
    }
    Ok(selected)
}
