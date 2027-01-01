//! Resolve boundary plans once at provider admission. The retained archive is ordered by report identity.
use build_providers::selections::SelectedProviderPlanFacts;
use semantic_vocabulary::{BoundaryCompletion, InvocationSite};
use target_vocabulary::foreign_calls::{BoundaryCall, BoundaryCalls, BoundarySupply};
use terminal_psi::{OperationKind, Terminator};

impl super::AdmittedLoweringFacts {
    /// Original sites covered by this entry's provider selection, even when
    /// target-specific optimization subsequently removes a block or function.
    pub fn original_boundary_calls(&self) -> impl Iterator<Item = &BoundaryCall> {
        let scope = self
            .native_execution_scope
            .as_deref()
            .map(|scope| scope.reach().emitted_reach());
        self.boundary_calls
            .original_sites()
            .filter(move |call| scope.is_none_or(|reach| reach.contains_machine(call.machine)))
    }
}

impl super::VerifiedPsiOptimizationInput {
    pub fn bind_boundary_calls<Workers: optimization_unit::function_ranges::FunctionRanges>(
        &mut self,
        selection: &SelectedProviderPlanFacts,
        providers: &provider_admission::AdmittedNativeProviders<'_>,
        coverage: Option<&boundary_applications::TerminalBoundaryApplicationCoverage>,
    ) -> Result<(), &'static str> {
        let module = self.context.module();
        let native_scope = self.native_execution_scope.as_deref();
        let scope = native_scope.map(|scope| scope.reach().emitted_reach().as_ref());
        let precomputed_demands = native_scope
            .map(|scope| scope.reach().boundary_application_demands())
            .filter(|demands| demands.terminal_psi() == self.plan.psi)
            .map(|demands| demands.rows());
        let (coverage_outcome, fma_and_plans_outcome) = Workers::join(
            || {
                validate_boundary_application_coverage(
                    module,
                    self.plan.psi,
                    coverage,
                    scope,
                    precomputed_demands,
                )
            },
            || validate_ieee_float_fma_occurrences_in::<Workers>(module, scope),
        );
        coverage_outcome?;
        fma_and_plans_outcome?;
        let plans =
            target_vocabulary::provider_plans::NativeSelectedProviderPlan::project_selection(
                selection,
            );
        let mut requirements = Vec::new();
        for (index, plan) in plans.iter().enumerate() {
            plan.validate_external_requirement_applications()?;
            for requirement in plan.requirement_identities() {
                requirements.push((requirement.as_ref(), index, *plan.plan_digest().as_bytes()));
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
                ) => Some(std::sync::Arc::new(binding.clone())),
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
                declaration: std::sync::Arc::new(boundary.clone()),
                boundary: boundary.id,
                requirement: requirement.into(),
                plan,
                inline_run: inline_run_execution(
                    boundary
                        .declaration
                        .as_ref()
                        .map(|declaration| declaration.execution),
                    settlement,
                ),
            });
        }
        use target_vocabulary::foreign_calls::{OperatorFact, PhysicalOperations};
        let mut demands = coverage
            .into_iter()
            .flat_map(|coverage| coverage.references())
            .map(|reference| reference.terminal_operation())
            .collect::<Vec<_>>();
        demands.sort_unstable();
        demands.dedup();
        let has_demands = !demands.is_empty();
        let parts = optimization_unit::function_ranges::map_ranges::<Workers, _>(
            module.machines.len(),
            |range| {
                let mut local_sites = Vec::new();
                let mut local_operators = Vec::new();
                let mut local_writes = Vec::new();
                let mut local_matched_demands = Vec::new();
                for machine_slot in range {
                    let machine = &module.machines[machine_slot];
                    if let Some(reach) = scope
                        && !reach.contains_machine(machine.id)
                    {
                        continue;
                    }
                    let mut ordinal = 0usize;
                    let mut visit_operation = |operation: &terminal_psi::Operation,
                                               ordinal: &mut usize,
                                               local_sites: &mut Vec<BoundaryCall>|
                     -> Result<(), &'static str> {
                        let ordinal_value = *ordinal;

                        if has_demands && let Ok(index) = demands.binary_search(&operation.id) {
                            local_matched_demands.push(index);
                            let fact = if let Some(callee) = direct_call_callee(&operation.kind) {
                                OperatorFact::Direct(callee)
                            } else if matches!(
                                operation.kind,
                                OperationKind::IeeeFloatCompare { .. }
                            ) {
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
                            local_operators.push((machine.id, operation.id, ordinal_value, fact));
                        }
                        if let OperationKind::PortWrite {
                            service,
                            port,
                            value,
                        } = operation.kind
                        {
                            local_writes.push((machine.id, operation.id, service, port, value));
                        }
                        if let OperationKind::BoundaryCall {
                            boundary,
                            arguments,
                            structural_arguments,
                            completion_receipts,
                            ..
                        } = &operation.kind
                        {
                            local_sites.push(BoundaryCall {
                                machine: machine.id,
                                site: InvocationSite::Operation(operation.id),
                                boundary: *boundary,
                                completion: BoundaryCompletion::NormalReturn,
                                arguments: std::sync::Arc::from(arguments.as_slice()),
                                structural_arguments: std::sync::Arc::from(
                                    structural_arguments.as_slice(),
                                ),
                                result: Some(operation.result.clone()),
                                receipts: std::sync::Arc::from(completion_receipts.as_slice()),
                                ordinal: ordinal_value,
                            });
                        }
                        *ordinal = ordinal_value
                            .checked_add(1)
                            .ok_or("operation ordinal overflow")?;

                        Ok(())
                    };
                    if let Some((slab, span)) = module.machine_body(machine_slot) {
                        for block_row in slab.blocks(span) {
                            for op_row in slab.block_ops(block_row) {
                                let needs_decode = matches!(
                                    op_row.op_tag(),
                                    Some(
                                        terminal_psi::machines::body_slab::OpTag::PortWrite
                                            | terminal_psi::machines::body_slab::OpTag::BoundaryCall
                                    )
                                ) || (has_demands
                                    && demands.binary_search(&op_row.header(slab).id).is_ok());
                                if needs_decode {
                                    let operation = op_row.decode_operation(slab);
                                    visit_operation(&operation, &mut ordinal, &mut local_sites)?;
                                } else {
                                    ordinal = ordinal
                                        .checked_add(1)
                                        .ok_or("operation ordinal overflow")?;
                                }
                            }
                            if slab.terminator(block_row).term_tag()
                                == Some(
                                    terminal_psi::machines::body_slab::TermTag::ExternalCompletion,
                                )
                            {
                                let decoded = slab.terminator(block_row).decode_terminator(slab);
                                let terminator = &decoded;
                                if let Terminator::ExternalCompletion {
                                    edge,
                                    boundary,
                                    kind,
                                    arguments,
                                    structural_arguments,
                                    ..
                                } = terminator
                                {
                                    local_sites.push(BoundaryCall {
                                        machine: machine.id,
                                        site: InvocationSite::ExternalCompletion(*edge),
                                        boundary: *boundary,
                                        completion: BoundaryCompletion::External(*kind),
                                        arguments: std::sync::Arc::from(arguments.as_slice()),
                                        structural_arguments: std::sync::Arc::from(
                                            structural_arguments.as_slice(),
                                        ),
                                        result: None,
                                        receipts: std::sync::Arc::from([]),
                                        ordinal,
                                    });
                                }
                                ordinal = ordinal
                                    .checked_add(1)
                                    .ok_or("terminator ordinal overflow")?;
                            } else {
                                ordinal = ordinal
                                    .checked_add(1)
                                    .ok_or("terminator ordinal overflow")?;
                            }
                        }
                    } else {
                        for block in &machine.blocks {
                            for operation in &block.operations {
                                visit_operation(operation, &mut ordinal, &mut local_sites)?;
                            }
                            let terminator = &block.terminator;
                            if let Terminator::ExternalCompletion {
                                edge,
                                boundary,
                                kind,
                                arguments,
                                structural_arguments,
                                ..
                            } = terminator
                            {
                                local_sites.push(BoundaryCall {
                                    machine: machine.id,
                                    site: InvocationSite::ExternalCompletion(*edge),
                                    boundary: *boundary,
                                    completion: BoundaryCompletion::External(*kind),
                                    arguments: std::sync::Arc::from(arguments.as_slice()),
                                    structural_arguments: std::sync::Arc::from(
                                        structural_arguments.as_slice(),
                                    ),
                                    result: None,
                                    receipts: std::sync::Arc::from([]),
                                    ordinal,
                                });
                            }
                            ordinal = ordinal
                                .checked_add(1)
                                .ok_or("terminator ordinal overflow")?;
                        }
                    }
                }
                Ok::<_, &'static str>((
                    local_sites,
                    local_operators,
                    local_writes,
                    local_matched_demands,
                ))
            },
        );
        let mut sites = Vec::new();
        let mut operators = Vec::new();
        let mut writes = Vec::new();
        let mut found = vec![false; demands.len()];
        for part in parts {
            let (local_sites, local_operators, local_writes, local_matched_demands) = part?;
            for index in local_matched_demands {
                if std::mem::replace(&mut found[index], true) {
                    return Err(
                        "native artifact boundary application does not rejoin one Terminal operation",
                    );
                }
            }
            sites.extend(local_sites);
            operators.extend(local_operators);
            writes.extend(local_writes);
        }
        if found.contains(&false) {
            return Err(
                "native artifact boundary application does not rejoin one Terminal operation",
            );
        }
        let operations = PhysicalOperations {
            operators: operators.into(),
            writes: writes.into(),
            candidates: std::sync::Arc::from(module.interfaces.provider_candidates.as_slice()),
            coverage: coverage.cloned(),
        };
        self.boundary_calls = std::sync::Arc::new(BoundaryCalls::new(
            self.plan.structural_types.clone(),
            providers.native_bindings().identity_digest(),
            providers.native_calling_shared(),
            operations,
            plans,
            sites,
            supplies,
        )?);
        Ok(())
    }
}

fn inline_run_realization(
    execution: target_vocabulary::CompilerBuiltinExecution,
    realization: &target_vocabulary::BoundarySettlementRealization,
) -> bool {
    use target_vocabulary::{
        BoundaryRealization, BoundarySettlementRealization, CompilerBuiltinExecution,
    };
    match realization {
        BoundarySettlementRealization::Builtin(realization) => match realization {
            BoundaryRealization::CoreResident(operation) => {
                execution == CompilerBuiltinExecution::CoreResident(*operation)
            }
            BoundaryRealization::CoreResidentPinnedFieldMut { .. } => {
                execution == CompilerBuiltinExecution::CoreResidentPinnedFieldMut
            }
            BoundaryRealization::CoreEach(operation) => {
                execution == CompilerBuiltinExecution::CoreEach(*operation)
            }
            BoundaryRealization::AccessLifecycle { boundary } => {
                execution
                    == CompilerBuiltinExecution::AccessLifecycle {
                        boundary: *boundary,
                        operation: terminal_psi::TerminalAccessLifecycleOperation::View,
                    }
            }
            BoundaryRealization::AccessorScalarAccess(access) => {
                execution
                    == CompilerBuiltinExecution::AccessorScalarAccess {
                        contract: access.contract,
                        placement_commitment: access.demand.placement_commitment,
                        access_slot: access.demand.access_slot,
                        operation: access.demand.operation,
                    }
            }
            BoundaryRealization::StaticInterrupt { .. }
            | BoundaryRealization::ProgramImageRetainedSuffixStart
            | BoundaryRealization::WasmIntrinsic
            | BoundaryRealization::AlphaConsoleReadByte
            | BoundaryRealization::AlphaConsoleWriteByte
            | BoundaryRealization::MetadataOnlyPort(_)
            | BoundaryRealization::DirectPortReadU8(_)
            | BoundaryRealization::LinuxWriteLine(_)
            | BoundaryRealization::HostedExitProcessI32(_)
            | BoundaryRealization::HostedWriteByteI32(_)
            | BoundaryRealization::ClaimCompletionOnly(_)
            | BoundaryRealization::NearestIeeeFloatArithmetic(_) => false,
        },
        BoundarySettlementRealization::NormalizedForeignCall(_) => false,
    }
}

fn inline_run_execution(
    execution: Option<terminal_psi::CheckedBoundaryExecution>,
    settlement: Option<&provider_admission::AdmittedBoundarySettlement>,
) -> bool {
    use terminal_psi::CheckedBoundaryExecution;
    // An admitted settlement takes precedence over the declaration. A provider
    // cannot inherit planless execution from an inline declaration.
    if let Some(row) = settlement {
        return match row.execution {
            provider_admission::AdmittedBoundaryExecution::CompilerBuiltin(builtin) => {
                inline_run_realization(builtin.execution(), &row.realization)
            }
            provider_admission::AdmittedBoundaryExecution::Provider(_)
            | provider_admission::AdmittedBoundaryExecution::NativeBinding { .. } => false,
        };
    }
    match execution {
        Some(
            CheckedBoundaryExecution::CoreResident(_)
            | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
            | CheckedBoundaryExecution::CoreEach(_)
            | CheckedBoundaryExecution::AccessView,
        ) => true,
        None
        | Some(
            CheckedBoundaryExecution::Provider
            | CheckedBoundaryExecution::NumericPrimitive
            | CheckedBoundaryExecution::LayoutTargetFacts
            | CheckedBoundaryExecution::OwnedActivation(_)
            | CheckedBoundaryExecution::HostedPrimitive { .. }
            | CheckedBoundaryExecution::StaticInterruptInstall
            | CheckedBoundaryExecution::StaticInterruptContext
            | CheckedBoundaryExecution::StaticInterruptBeginCompletion
            | CheckedBoundaryExecution::StaticInterruptFinishCompletion
            | CheckedBoundaryExecution::StaticInterruptArrivalFrame
            | CheckedBoundaryExecution::AlphaConsoleReadByte
            | CheckedBoundaryExecution::AlphaConsoleWriteByte,
        ) => false,
    }
}

#[test]
fn inline_run_classification_excludes_unresolved_and_provider_boundaries() {
    use language_core::sealed_intrinsics::{CoreEachOperation, CoreResidentOperation};
    use semantic_vocabulary::{
        BoundaryMachineId, IntegerSign, IntegerType, ScalarType, StructuralTypeId,
    };
    use target_vocabulary::{
        AccessorScalarAccessRealization, BoundaryRealization, BoundarySettlementRealization,
        CompilerBuiltinExecution, HostedWriteByteI32Realization,
    };
    use terminal_psi::{
        AccessorScalarBoundaryDemand, AccessorValue, CheckedBoundaryExecution, StructuralAccess,
        TerminalAccessorKind, TerminalIdentityIndex,
    };

    assert!(inline_run_execution(
        Some(CheckedBoundaryExecution::CoreResident(
            CoreResidentOperation::BorrowSliceMut
        )),
        None,
    ));
    assert!(inline_run_execution(
        Some(CheckedBoundaryExecution::CoreEach(
            CoreEachOperation::BorrowOne
        )),
        None,
    ));
    assert!(inline_run_execution(
        Some(CheckedBoundaryExecution::AccessView),
        None,
    ));
    assert!(!inline_run_execution(None, None));
    assert!(!inline_run_execution(
        Some(CheckedBoundaryExecution::Provider),
        None,
    ));
    assert!(!inline_run_execution(
        Some(CheckedBoundaryExecution::NumericPrimitive),
        None,
    ));

    let boundary = BoundaryMachineId::new(1).expect("boundary id");
    let accessor_realization = BoundarySettlementRealization::Builtin(
        BoundaryRealization::AccessorScalarAccess(AccessorScalarAccessRealization {
            contract: [1; 32],
            demand: AccessorScalarBoundaryDemand {
                boundary,
                carrier: StructuralTypeId::new(1).expect("carrier id"),
                schema: StructuralTypeId::new(2).expect("schema id"),
                accessor: StructuralTypeId::new(3).expect("accessor id"),
                view_field: TerminalIdentityIndex(0),
                access_slot: 0,
                placement_commitment: [2; 32],
                operation: TerminalAccessorKind::Write,
                access: StructuralAccess::MutableBorrow,
                value: AccessorValue::Scalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                )),
                byte_offset: 0,
                transfer_width_bits: 8,
                placement_byte_extent: 1,
                observation: access_vocabulary::ObservationModel::External,
            },
        }),
    );
    let non_builtin = provider_admission::AdmittedBoundarySettlement {
        boundary,
        execution: provider_admission::AdmittedBoundaryExecution::NativeBinding {
            execution: target_vocabulary::NativeBindingExecution::from_commitments(
                [1; 32], [2; 32], [3; 32],
            )
            .expect("nonzero commitments"),
            schema: build_providers::plans::ServiceSchemaDigest::from_digest([1; 32]),
        },
        realization: accessor_realization.clone(),
    };
    assert!(!inline_run_execution(
        Some(CheckedBoundaryExecution::AccessView),
        Some(&non_builtin)
    ));
    let write = CompilerBuiltinExecution::AccessorScalarAccess {
        contract: [1; 32],
        placement_commitment: [2; 32],
        access_slot: 0,
        operation: TerminalAccessorKind::Write,
    };
    assert!(inline_run_realization(write, &accessor_realization));
    assert!(!inline_run_realization(
        CompilerBuiltinExecution::HostedWriteByteI32,
        &accessor_realization
    ));
    assert!(!inline_run_realization(
        CompilerBuiltinExecution::AccessorScalarAccess {
            contract: [1; 32],
            placement_commitment: [2; 32],
            access_slot: 0,
            operation: TerminalAccessorKind::Read,
        },
        &accessor_realization
    ));
    assert!(inline_run_realization(
        CompilerBuiltinExecution::AccessLifecycle {
            boundary,
            operation: terminal_psi::TerminalAccessLifecycleOperation::View
        },
        &BoundarySettlementRealization::Builtin(BoundaryRealization::AccessLifecycle { boundary }),
    ));
    assert!(!inline_run_realization(
        CompilerBuiltinExecution::HostedWriteByteI32,
        &BoundarySettlementRealization::Builtin(BoundaryRealization::HostedWriteByteI32(
            HostedWriteByteI32Realization
        )),
    ));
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

use boundary_applications::TerminalBoundaryApplicationCoverage;
use terminal_psi::TerminalModule;
fn validate_boundary_application_coverage(
    module: &terminal_psi::TerminalModule,
    terminal: terminal_psi::TerminalPsiIdentity,
    coverage: Option<&TerminalBoundaryApplicationCoverage>,
    execution_scope: Option<&target_vocabulary::publication::ExecutionReach>,
    precomputed_demands: Option<&[terminal_psi::TerminalBoundaryApplicationDemand]>,
) -> Result<(), &'static str> {
    // A native execution scope limits which calls need selected rows.
    // Without one, check the full module instead of treating it as empty.
    let expected = if precomputed_demands.is_some() {
        None
    } else {
        execution_scope
            .map(|scope| module.boundary_application_demands_for_machines(scope.machines()))
            .transpose()?
    };
    let demands = precomputed_demands
        .or(expected.as_deref())
        .unwrap_or(&module.interfaces.boundary_application_demands);
    let Some(coverage) = coverage else {
        if !demands.is_empty() {
            return Err(
                "native artifact claims an exact empty D29 scope without retained coverage",
            );
        }
        return Ok(());
    };
    coverage.validate_for_terminal(terminal)?;
    if coverage.demands().rows() != demands {
        return Err("native boundary coverage does not match canonical executable demands");
    }
    Ok(())
}

fn validate_ieee_float_fma_occurrences_in<
    Workers: optimization_unit::function_ranges::FunctionRanges,
>(
    module: &TerminalModule,
    execution_scope: Option<&target_vocabulary::publication::ExecutionReach>,
) -> Result<(), &'static str> {
    let check_range = |machines: &[terminal_psi::TerminalMachine]| {
        machines
            .iter()
            .filter(|machine| {
                execution_scope.is_none_or(|scope| scope.contains_machine(machine.id))
            })
            .any(|machine| {
                machine.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    )
                })
            })
    };
    let has_fma = if Workers::workers() <= 1 || module.machines.len() < 64 {
        check_range(&module.machines)
    } else {
        optimization_unit::function_ranges::map_ranges::<Workers, _>(
            module.machines.len(),
            |range| check_range(&module.machines[range]),
        )
        .into_iter()
        .any(|found| found)
    };
    if has_fma {
        return Err(
            "native target lowering does not support nearest IEEE floating-point fused multiply-add",
        );
    }
    Ok(())
}

#[cfg(test)]
fn validate_ieee_float_fma_occurrences(
    module: &TerminalModule,
    execution_scope: Option<&target_vocabulary::publication::ExecutionReach>,
) -> Result<(), &'static str> {
    validate_ieee_float_fma_occurrences_in::<optimization_unit::function_ranges::SingleRange>(
        module,
        execution_scope,
    )
}

#[cfg(test)]
mod tests {
    use semantic_vocabulary::OperationId;
    #[test]
    fn nearest_fma_is_unsupported_only_in_the_selected_execution_scope() {
        use semantic_vocabulary::{
            BlockId, ContractId, EdgeId, IeeeFloatFormat, MachineId, ScalarQualificationSetId,
            ScalarType, ValueId,
        };
        use target_vocabulary::publication::ExecutionReach;
        use terminal_psi::{
            Block, BoundaryParameterKind, MachineContract, Operation, OperationKind,
            OperationResult, RegisterTargetApplicability, TerminalMachine, TerminalModule,
            Terminator, ValueDeclaration,
        };

        let entry = MachineId::new(1).unwrap();
        let helper = MachineId::new(2).unwrap();
        let block = BlockId::new(1).unwrap();
        let value = |index| ValueDeclaration {
            id: ValueId::new(index).unwrap(),
            scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        };
        let fma = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(value(2)),
            OperationKind::NearestIeeeFloatFusedMultiplyAdd {
                left: value(1).id,
                right: value(1).id,
                addend: value(1).id,
            },
        );
        let machine = |id, operations| {
            let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
            contract.parameters.push(value(1));
            contract.parameter_order.push(BoundaryParameterKind::Scalar);
            let mut body = Block::plain(
                block,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            );
            body.operations = operations;
            TerminalMachine {
                id,
                entry: block,
                contract,
                blocks: vec![body].into(),
                assembly_target_requirement: RegisterTargetApplicability::Any,
                assembly_verbatim: false,
                attachment: None,
                ranked_scc: None,
                structural_places: Default::default(),
                call_formations: Default::default(),
                block_entry_claims: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
            }
        };
        let mut module = TerminalModule::for_entry(entry);
        module.machines = vec![
            machine(entry, Default::default()),
            machine(helper, vec![fma].into()),
        ];
        let reach = |id| ExecutionReach::new(vec![id], Vec::new(), Vec::new());
        let validate = |scope| super::validate_ieee_float_fma_occurrences(&module, scope);
        let entry_scope = reach(entry);
        let helper_scope = reach(helper);
        assert_eq!(validate(Some(&entry_scope)), Ok(()));
        let unsupported = Err(
            "native target lowering does not support nearest IEEE floating-point fused multiply-add",
        );
        assert_eq!(validate(Some(&helper_scope)), unsupported);
        assert_eq!(validate(None), unsupported);
    }
}
