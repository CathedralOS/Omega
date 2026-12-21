//! Resolve boundary plans once at provider admission. The retained archive is ordered by report identity.
use build_providers::selections::SelectedProviderPlanFacts;
use semantic_vocabulary::{BoundaryCompletion, InvocationSite};
use target_vocabulary::foreign_calls::{BoundaryCall, BoundaryCalls, BoundarySupply};
use terminal_psi::{OperationKind, Terminator};

impl super::VerifiedPsiOptimizationInput {
    pub fn bind_boundary_calls(
        &mut self,
        selection: &SelectedProviderPlanFacts,
        providers: &provider_admission::AdmittedNativeProviders<'_>,
        coverage: Option<&boundary_applications::TerminalBoundaryApplicationCoverage>,
    ) -> Result<(), &'static str> {
        let module = self.context.module();
        let plans =
            target_vocabulary::provider_plans::NativeSelectedProviderPlan::project_selection(
                selection,
            );
        let mut requirements = Vec::new();
        for (index, plan) in plans.iter().enumerate() {
            plan.validate_external_requirement_applications()?;
            for requirement in plan.requirement_identities() {
                requirements.push((requirement.as_str(), index, *plan.plan_digest().as_bytes()));
            }
        }
        requirements.sort_unstable();
        requirements.dedup();
        let mut settlements = providers.settlements.iter().collect::<Vec<_>>();
        settlements.sort_unstable_by_key(|settlement| settlement.boundary);
        if settlements
            .windows(2)
            .any(|pair| pair[0].boundary == pair[1].boundary)
        {
            return Err("multiple settlements for one boundary");
        }
        let mut supplies = Vec::new();
        for boundary in &module.interfaces.boundary_machines {
            let requirement = module
                .identities
                .text(boundary.identity)
                .ok_or("boundary has no admitted requirement identity")?;
            let start = requirements.partition_point(|row| row.0 < requirement);
            let end = requirements.partition_point(|row| row.0 <= requirement);
            let plan = match &requirements[start..end] {
                [] => None,
                [(_, index, digest)] => Some((*index, *digest)),
                _ => return Err("multiple selected plans for a boundary requirement"),
            };
            let settlement = settlements
                .binary_search_by_key(&boundary.id, |row| row.boundary)
                .ok()
                .map(|index| settlements[index]);
            let foreign = settlement.and_then(|row| match &row.realization {
                target_vocabulary::BoundarySettlementRealization::Builtin(_) => None,
                target_vocabulary::BoundarySettlementRealization::NormalizedForeignCall(
                    binding,
                ) => Some(Box::new(binding.clone())),
            });
            let native = settlement.and_then(|row| match row.execution {
                provider_admission::AdmittedBoundaryExecution::NativeBinding {
                    execution, ..
                } => Some(execution),
                provider_admission::AdmittedBoundaryExecution::CompilerBuiltin(_)
                | provider_admission::AdmittedBoundaryExecution::Provider(_) => None,
            });
            supplies.push(BoundarySupply {
                completion: boundary.completion,
                foreign,
                native,
                declaration: Box::new(boundary.clone()),
                boundary: boundary.id,
                requirement: requirement.into(),
                plan,
                inline_run: inline_run_execution(
                    boundary
                        .declaration
                        .as_ref()
                        .map(|declaration| declaration.execution),
                ),
            });
        }
        let mut sites = Vec::new();
        use target_vocabulary::foreign_calls::{OperatorFact, PhysicalOperations};
        let mut operations = PhysicalOperations {
            candidates: module.interfaces.provider_candidates.clone(),
            coverage: coverage.cloned(),
            ..Default::default()
        };
        let mut demands = coverage
            .into_iter()
            .flat_map(|coverage| coverage.references())
            .map(|reference| reference.terminal_operation())
            .collect::<Vec<_>>();
        demands.sort_unstable();
        for machine in &module.machines {
            let mut ordinal = 0usize;
            for block in &machine.blocks {
                for operation in &block.operations {
                    if demands.binary_search(&operation.id).is_ok() {
                        let fact = if let Some(callee) = direct_call_callee(&operation.kind) {
                            OperatorFact::Direct(callee)
                        } else if matches!(operation.kind, OperationKind::IeeeFloatCompare { .. }) {
                            OperatorFact::FloatComparison
                        } else if matches!(
                            operation.kind,
                            OperationKind::IntegerEqual { .. }
                                | terminal_psi::integer_less_or_equal_pair_pattern!(..)
                        ) {
                            OperatorFact::IntegerComparison
                        } else {
                            OperatorFact::Unsupported
                        };
                        operations
                            .operators
                            .push((machine.id, operation.id, ordinal, fact));
                    }
                    if let OperationKind::PortWrite {
                        service,
                        port,
                        value,
                    } = operation.kind
                    {
                        operations
                            .writes
                            .push((machine.id, operation.id, service, port, value));
                    }
                    if let OperationKind::BoundaryCall {
                        boundary,
                        arguments,
                        structural_arguments,
                        completion_receipts,
                        ..
                    } = &operation.kind
                    {
                        sites.push(BoundaryCall {
                            machine: machine.id,
                            site: InvocationSite::Operation(operation.id),
                            boundary: *boundary,
                            completion: BoundaryCompletion::NormalReturn,
                            arguments: arguments.clone(),
                            structural_arguments: structural_arguments.clone(),
                            result: Some(operation.result.clone()),
                            receipts: completion_receipts.clone(),
                            ordinal,
                        });
                    }
                    ordinal = ordinal.checked_add(1).ok_or("operation ordinal overflow")?;
                }
                if let Terminator::ExternalCompletion {
                    edge,
                    boundary,
                    kind,
                    arguments,
                    structural_arguments,
                    ..
                } = &block.terminator
                {
                    sites.push(BoundaryCall {
                        machine: machine.id,
                        site: InvocationSite::ExternalCompletion(*edge),
                        boundary: *boundary,
                        completion: BoundaryCompletion::External(*kind),
                        arguments: arguments.clone(),
                        structural_arguments: structural_arguments.clone(),
                        result: None,
                        receipts: Vec::new(),
                        ordinal,
                    });
                }
                ordinal = ordinal
                    .checked_add(1)
                    .ok_or("terminator ordinal overflow")?;
            }
        }
        self.boundary_calls = std::sync::Arc::new(BoundaryCalls::new(
            self.plan.structural_types.clone(),
            providers.native_bindings().identity_digest(),
            providers.native_calling().to_vec(),
            operations,
            plans,
            sites,
            supplies,
        )?);
        Ok(())
    }
}

fn inline_run_execution(execution: Option<terminal_psi::CheckedBoundaryExecution>) -> bool {
    use terminal_psi::CheckedBoundaryExecution;
    matches!(
        execution,
        Some(
            CheckedBoundaryExecution::EmptyRunRelease
                | CheckedBoundaryExecution::RunPartition(_)
                | CheckedBoundaryExecution::RunSlice(_)
                | CheckedBoundaryExecution::ByteRun(_)
                | CheckedBoundaryExecution::ZeroedRun { .. }
                | CheckedBoundaryExecution::CoreResident(_)
                | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                | CheckedBoundaryExecution::CoreEach(_)
        )
    )
}

#[test]
fn inline_run_classification_excludes_unresolved_and_provider_boundaries() {
    use language_core::sealed_intrinsics::{ByteRunOperation, RunSliceOperation};
    use terminal_psi::CheckedBoundaryExecution;

    assert!(inline_run_execution(Some(
        CheckedBoundaryExecution::RunSlice(RunSliceOperation::Mutable)
    )));
    assert!(inline_run_execution(Some(
        CheckedBoundaryExecution::ByteRun(ByteRunOperation::InitializeZeroedBytes)
    )));
    assert!(!inline_run_execution(None));
    assert!(!inline_run_execution(Some(
        CheckedBoundaryExecution::Provider
    )));
    assert!(!inline_run_execution(Some(
        CheckedBoundaryExecution::NumericPrimitive
    )));
}

fn direct_call_callee(kind: &OperationKind) -> Option<semantic_vocabulary::MachineId> {
    match kind {
        OperationKind::Call { callee, .. }
        | OperationKind::CallUnit { callee, .. }
        | OperationKind::CallStructural { callee, .. }
        | OperationKind::CallStructuralScalar { callee, .. }
        | OperationKind::CallStructuralWithScalarArguments { callee, .. } => Some(*callee),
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
        | OperationKind::AtomicFence { .. } => None,
    }
}
