// Indexes boundary calls and installed provider call evidence, then checks
// that every installed provider record matches the plan's call arguments,
// result shape, and declared provider candidates.

use crate::target_lowering::dense_id_map::SortedMap;
use crate::target_lowering::{LoweringError, SelectedBoundaryCallErrorKind};
use abstract_operations::{AbstractOperation, AbstractOperationPlan};
use operation_evidence::provider_calls::InstalledProviderCallEvidence;
use provider_admission::AdmittedProviderInstallation;
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, MachineId};
use verified_optimization_input::AdmittedLoweringFacts;

pub(crate) type BoundaryCallKey = (MachineId, InvocationSite, BoundaryMachineId);

pub(crate) type InstalledCallsByCall = SortedMap<BoundaryCallKey, InstalledProviderCallEvidence>;

pub(crate) enum BoundarySite<'a> {
    AdmittedOnly,
    Live(&'a AbstractOperation),
}

pub(crate) type BoundaryCallsByKey<'a> = SortedMap<BoundaryCallKey, BoundarySite<'a>>;

pub(crate) fn index_installed_provider_calls(
    plan: &AbstractOperationPlan,
    installation: Option<&AdmittedProviderInstallation>,
) -> Result<InstalledCallsByCall, LoweringError> {
    let installed_calls = installation
        .map(|installation| {
            if installation.psi() != plan.psi {
                return Err(LoweringError::ProviderInstallationIdentityMismatch);
            }
            Ok(installation.installed_provider_calls())
        })
        .transpose()?
        .unwrap_or_default();
    let mut installed_by_call = InstalledCallsByCall::new();
    for installed in installed_calls {
        let key = (
            installed.caller,
            installed.invocation_site,
            installed.boundary,
        );
        if installed_by_call.insert(key, installed).is_some() {
            return Err(LoweringError::SelectedBoundaryCall {
                machine: key.0,
                operation: key.1,
                boundary: key.2,
                kind: SelectedBoundaryCallErrorKind::Duplicate,
            });
        }
    }
    Ok(installed_by_call)
}

pub(crate) fn scan_fma_and_boundary_calls<
    'a,
    Workers: legalized_operations::function_ranges::FunctionRanges,
>(
    unit: &'a optimization_unit::PsiOptimizationUnit,
    input: Option<&AdmittedLoweringFacts>,
) -> (
    Option<semantic_vocabulary::OperationId>,
    BoundaryCallsByKey<'a>,
) {
    fn scan_function(
        function: &optimization_unit::PsiOptimizationFunction,
    ) -> (
        Option<semantic_vocabulary::OperationId>,
        Vec<(BoundaryCallKey, &AbstractOperation)>,
    ) {
        let mut earliest_fma: Option<semantic_vocabulary::OperationId> = None;
        let mut local_calls = Vec::new();
        for operation in function.operations() {
            match operation {
                AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { psi_operation, .. } => {
                    earliest_fma = Some(match earliest_fma {
                        Some(current) => current.min(*psi_operation),
                        None => *psi_operation,
                    });
                }
                AbstractOperation::BoundaryCall {
                    psi_operation,
                    boundary,
                    ..
                } => local_calls.push((
                    (function.machine, (*psi_operation).into(), *boundary),
                    operation,
                )),
                AbstractOperation::ExternalCompletion {
                    psi_edge, boundary, ..
                } => local_calls.push((
                    (
                        function.machine,
                        InvocationSite::ExternalCompletion(*psi_edge),
                        *boundary,
                    ),
                    operation,
                )),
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
                | AbstractOperation::PrivilegeExit { .. } => {}
            }
        }
        (earliest_fma, local_calls)
    }
    let (earliest_fma, entries) = {
        let mut earliest_fma: Option<semantic_vocabulary::OperationId> = None;
        // Provider admission covers the original scope. SortedMap keeps the
        // last value per key, so every surviving call (including an inlined
        // one) is checked against its actual optimized operation.
        let mut entries: Vec<_> = input
            .into_iter()
            .flat_map(AdmittedLoweringFacts::original_boundary_calls)
            .map(|call| {
                (
                    (call.machine, call.site, call.boundary),
                    BoundarySite::AdmittedOnly,
                )
            })
            .collect();
        let parts = legalized_operations::function_ranges::map_ranges::<Workers, _>(
            unit.functions.len(),
            |range| {
                let mut part_fma: Option<semantic_vocabulary::OperationId> = None;
                let mut part_calls = Vec::new();
                for function in &unit.functions[range] {
                    let (function_fma, local_calls) = scan_function(function);
                    part_fma = match (part_fma, function_fma) {
                        (Some(left), Some(right)) => Some(left.min(right)),
                        (left, right) => left.or(right),
                    };
                    part_calls.extend(
                        local_calls
                            .into_iter()
                            .map(|(key, op)| (key, BoundarySite::Live(op))),
                    );
                }
                (part_fma, part_calls)
            },
        );
        for (part_fma, part_calls) in parts {
            earliest_fma = match (earliest_fma, part_fma) {
                (Some(left), Some(right)) => Some(left.min(right)),
                (left, right) => left.or(right),
            };
            entries.extend(part_calls);
        }
        (earliest_fma, entries)
    };
    (earliest_fma, SortedMap::from_unsorted(entries))
}

pub(crate) fn validate_installed_provider_calls(
    plan: &AbstractOperationPlan,
    installed_by_call: &InstalledCallsByCall,
    boundary_calls: &BoundaryCallsByKey<'_>,
) -> Result<(), LoweringError> {
    for (key, installed) in installed_by_call {
        let operation = match boundary_calls.get(key) {
            // The sealed installation already validated this exact original
            // site. Nothing remains to select or recheck against the unit.
            Some(BoundarySite::AdmittedOnly) => continue,
            Some(BoundarySite::Live(operation)) => Some(*operation),
            None => None,
        };
        if let Some(AbstractOperation::ExternalCompletion {
            arguments,
            structural_arguments,
            kind,
            ..
        }) = operation
        {
            let declaration = plan
                .boundary_machine(key.2)
                .ok_or(LoweringError::UnknownBoundarySettlement(key.2))?;
            crate::target_lowering::control_flow::validate_external_completion_result(
                key.2,
                declaration.completion,
                *kind,
                &declaration.result,
                plan.structural_types.as_slice(),
            )?;
            if installed.result != terminal_psi::OperationResult::Unit
                || installed.scalar_arguments != *arguments
                || installed.structural_arguments != *structural_arguments
                || !installed.completion_claim_sources.is_empty()
                || !installed.completion_receipts.is_empty()
                || installed.provider.boundary != key.2
                || !plan.provider_candidates.contains(&installed.provider)
            {
                return Err(LoweringError::SelectedBoundaryCall {
                    machine: key.0,
                    operation: key.1,
                    boundary: key.2,
                    kind: SelectedBoundaryCallErrorKind::EvidenceMismatch,
                });
            }
            continue;
        }
        let Some(AbstractOperation::BoundaryCall {
            result,
            arguments,
            structural_arguments,
            completion_claim_sources,
            completion_receipts,
            ..
        }) = operation
        else {
            return Err(LoweringError::SelectedBoundaryCall {
                machine: key.0,
                operation: key.1,
                boundary: key.2,
                kind: SelectedBoundaryCallErrorKind::Unknown,
            });
        };
        let exact_result = match (result, &installed.result) {
            (
                abstract_operations::AbstractBoundaryResult::Unit,
                terminal_psi::OperationResult::Unit,
            ) => true,
            (
                abstract_operations::AbstractBoundaryResult::Scalar(actual),
                terminal_psi::OperationResult::Scalar(expected),
            ) => actual.value == expected.id && actual.scalar_type == expected.scalar_type,
            (
                abstract_operations::AbstractBoundaryResult::Structural(actual),
                terminal_psi::OperationResult::Structural(expected),
            ) => actual == expected.as_ref(),
            _ => false,
        };
        let declared_result_matches =
            plan.boundary_machine(key.2).is_some_and(|declaration| {
                match (result, &declaration.result) {
                    (
                        abstract_operations::AbstractBoundaryResult::Unit,
                        terminal_psi::BoundaryMachineResult::Unit,
                    ) => true,
                    (
                        abstract_operations::AbstractBoundaryResult::Scalar(actual),
                        terminal_psi::BoundaryMachineResult::Scalar(expected),
                    ) => actual.scalar_type == expected.scalar_type,
                    (
                        abstract_operations::AbstractBoundaryResult::Structural(actual),
                        terminal_psi::BoundaryMachineResult::Structural(expected),
                    ) => {
                        actual.structural_type == expected.structural_type
                            && actual.multiplicity == expected.multiplicity
                            && actual.qualifications == expected.qualifications
                            && actual.projected_qualifications == expected.projected_qualifications
                    }
                    _ => false,
                }
            });
        if !exact_result
            || !declared_result_matches
            || installed.scalar_arguments != *arguments
            || installed.structural_arguments != *structural_arguments
            || installed.completion_claim_sources != *completion_claim_sources
            || installed.completion_receipts != *completion_receipts
            || installed.provider.boundary != key.2
            || !plan
                .provider_candidates
                .iter()
                .any(|candidate| candidate == &installed.provider)
        {
            return Err(LoweringError::SelectedBoundaryCall {
                machine: key.0,
                operation: key.1,
                boundary: key.2,
                kind: SelectedBoundaryCallErrorKind::EvidenceMismatch,
            });
        }
    }
    Ok(())
}
