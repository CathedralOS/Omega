// Unit tests for `selected_input::native`: covers suspension-site retention, work-unit identity sensitivity to scalar values and targets, raw full-module lowering, byte-record bit-pattern validity, and optimizer-only facts.

use super::*;
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, OperationId,
    ScalarType, ValueId,
};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{
    Block, MachineContract, Operation, OperationKind, OperationResult, TerminalMachine,
    TerminalMachineResult, TerminalModule, Terminator, ValueDeclaration,
};

fn machine_id(value: u64) -> MachineId {
    MachineId::new(value).unwrap()
}

fn scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

fn machine(identity: u64, kind: OperationKind) -> TerminalMachine {
    let result = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: scalar_type(),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    TerminalMachine {
        id: machine_id(identity),
        attachment: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![Block {
            assembly_exit: None,
            id: BlockId::new(1).unwrap(),
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(result),
                kind,
            )]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: result.id,
                cleanup_actions: Vec::new().into(),
            },
        }]
        .into(),
        ranked_scc: None,
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        contract: terminal_psi::MachineContract {
            selected_application: Default::default(),
            declaration: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            entry_claims: Vec::new(),
            content_entry_claims: Vec::new(),
            result: TerminalMachineResult::Scalar(result),
            declared_service_reach: None,
            closed_reach_application: Default::default(),
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            ..MachineContract::empty(ContractId::new(identity).unwrap())
        },
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
    }
}

fn call(callee: u64) -> OperationKind {
    OperationKind::Call {
        callee: machine_id(callee),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        requirement_obligations: Vec::new().into(),
        crash_continuations: Vec::new().into(),
    }
}

fn graph() -> TerminalModule {
    let mut module = TerminalModule::for_entry(machine_id(1));
    let application = module
        .scalars
        .scalar_applications
        .insert(terminal_psi::ScalarApplication::Evaluate {
            entry: terminal_psi::TargetMachineCallable::Machine(machine_id(1)),
            scalar_type: scalar_type(),
        })
        .unwrap();
    module.machines = vec![
        machine(
            1,
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(7),
            },
        ),
        machine(2, call(3)),
        machine(3, OperationKind::ReadScalarApplication { application }),
    ];
    module
}

fn prepare(module: TerminalModule) -> Result<VerifiedNativeArtifactInput, ArtifactLoweringError> {
    prepare_at(module, target::TargetProfile::MacosArm64)
}

#[test]
fn abstract_call_keeps_the_suspension_site_supplied_by_psi() {
    let entry = machine_id(1);
    let crossing = semantic_vocabulary::SuspensionCrossingId::new(17).unwrap();
    let mut module = TerminalModule::for_entry(entry);
    module.machines = vec![
        machine(1, call(2)),
        machine(
            2,
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(7),
            },
        ),
    ];
    for site in [None, Some(crossing)] {
        module.machines[0].blocks[0].operations[0].suspension_crossing = site;
        let plan = crate::abstract_lowering::operations::lower_selected_module::<
            optimization_core::function_ranges::SingleRange,
        >(
            &terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap(),
            entry,
            Vec::new(),
            None,
            None,
            None,
            false,
            false,
        )
        .unwrap();
        assert!(matches!(
            plan.functions[0].blocks[0].operations[0],
            abstract_operations::AbstractOperation::CallStructural {
                suspension_crossing,
                ..
            } if suspension_crossing == site
        ));
    }
}

fn prepare_at(
    module: TerminalModule,
    profile: target::TargetProfile,
) -> Result<VerifiedNativeArtifactInput, ArtifactLoweringError> {
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None).unwrap();
    let reloaded = CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap();
    VerifiedNativeArtifactInput::prepare(
        &authorize_test_artifact(&reloaded),
        profile,
        reloaded
            .semantic_module()
            .entry
            .expect("fixture declares an entry"),
        &[],
        &NativeExecutionSelection {
            x86_features: target::X86FeatureSet::EMPTY,
            x86_disabled_features: target::X86FeatureSet::EMPTY,
            aarch64_features: target::Aarch64FeatureSet::EMPTY,
            aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
            fuse_loops: false,
            hoist_loop_lengths: false,
            scope: None,
            scalar_applications: None,
            providers: &[],
            plans: &build_providers::selections::SelectedProviderPlanFacts::default(),
            callbacks: &[],
        },
    )
}

#[test]
fn unit_identity_binds_admitted_values_and_target_even_when_the_body_is_identical() {
    let mut module = graph();
    module.machines.truncate(1);
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None).unwrap();
    let plans = build_providers::selections::SelectedProviderPlanFacts::default();
    let application = semantic_vocabulary::ScalarApplicationId::new(1).unwrap();
    let make_unit = |profile: target::TargetProfile, observed: Option<u128>| {
        let name = profile.target_name();
        let targets = psi_target_layouts::terminal_target_context(artifact.view(), name);
        let providers = target_provider_admission::admit_selected_checked_providers(
            artifact.view(),
            name,
            &plans,
        )
        .unwrap();
        let mut observations = psi_scalar_applications::ScalarApplicationObservations::new(
            artifact.view(),
            &targets,
            &providers,
            profile.layout_target_facts().as_ref(),
        )
        .unwrap()
        .with_target_carriers(
            profile
                .native_realization()
                .map(runtime_abi::target_carrier_layout),
        )
        .unwrap();
        if let Some(value) = observed {
            observations
                .record_value(
                    application,
                    terminal_semantics::entry_values::TerminalScalarValue::Integer {
                        scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                        value: IntegerValue::Unsigned(value),
                    },
                )
                .unwrap();
        }
        let conditions = observations.conditions(name, &[]).unwrap();
        let mut closure =
            psi_scalar_applications::ScalarApplicationClosure::new(artifact.view(), name);
        closure
            .close_scope(observations, conditions, Ok(None))
            .unwrap();
        let completed = closure.finish().unwrap();
        let input = VerifiedNativeArtifactInput::prepare(
            &authorize_test_artifact(&artifact),
            profile,
            artifact.semantic_module().entry.unwrap(),
            &[],
            &NativeExecutionSelection {
                x86_features: target::X86FeatureSet::EMPTY,
                x86_disabled_features: target::X86FeatureSet::EMPTY,
                aarch64_features: target::Aarch64FeatureSet::EMPTY,
                aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
                aarch64_features: target::Aarch64FeatureSet::EMPTY,
                aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
                fuse_loops: false,
                hoist_loop_lengths: false,
                scope: None,
                scalar_applications: Some(crate::abstract_lowering::NativeScalarApplications {
                    completed: &completed,
                }),
                providers: &[],
                plans: &plans,
                callbacks: &[],
            },
        )
        .unwrap();
        input
            .optimization_input()
            .reconstruct_unit(semantic_vocabulary::WorkScheduleIdentity::new(1).unwrap())
            .unwrap()
    };
    let mac = target::TargetProfile::MacosArm64;
    let seven = make_unit(mac, Some(7));
    assert_eq!(seven.identity, make_unit(mac, Some(7)).identity);
    for other in [
        make_unit(mac, Some(8)),
        make_unit(mac, None),
        make_unit(target::TargetProfile::LinuxX64, Some(7)),
    ] {
        assert_eq!(seven.functions, other.functions);
        assert_ne!(seven.identity, other.identity);
    }
}

#[test]
fn raw_native_input_keeps_full_module_checking_without_a_selected_scope() {
    assert!(matches!(
        prepare(graph()),
        Err(ArtifactLoweringError::Lowering(
            crate::abstract_lowering::operations::LoweringError::UnclosedScalarApplication(_)
        ))
    ));
    let mut module = graph();
    module.machines.truncate(1);
    let input = prepare(module).unwrap();
    let plan = input.plan().clone();
    let facts = input.into_optimization_input().into_lowering_facts();
    facts
        .require_lowering_context(&plan, target::NativeTarget::macos_arm64())
        .unwrap();
    assert!(
        facts
            .native_execution_scope_for(
                plan.psi,
                target::NativeTarget::macos_arm64(),
                plan.entry,
                *build_providers::selections::SelectedProviderPlanFacts::default()
                    .identity_digest()
                    .as_bytes()
            )
            .unwrap()
            .is_none()
    );
    assert!(
        facts
            .require_lowering_context(&plan, target::NativeTarget::windows_x64())
            .is_err()
    );
    assert!(
        facts
            .borrowed_storage_layouts(target::NativeTarget::macos_arm64())
            .is_ok()
    );
    assert_eq!(
        facts.borrowed_storage_layouts(target::NativeTarget::windows_x64()),
        Err("lowering facts belong to another target selection"),
    );
    let mut other_entry = plan.clone();
    other_entry.entry = machine_id(2);
    assert!(
        facts
            .require_lowering_context(&other_entry, target::NativeTarget::macos_arm64())
            .is_err()
    );
}

// The source compiler lowers authored overlays to byte-region observations.
// A separately produced Psi artifact can still request a record copy directly.
fn byte_record(field: terminal_psi::StructuralFieldType) -> TerminalModule {
    use semantic_vocabulary::{PlaceId, StructuralFieldId, StructuralPlaceKind, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, BoundaryParameterKind, StructuralAccess,
        StructuralFieldDeclaration, StructuralMultiplicity, StructuralOperationResult,
        StructuralParameterDeclaration, StructuralPathSegment, StructuralPlaceDeclaration,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityTableBuilder,
    };

    let mut names = TerminalIdentityTableBuilder::default();
    let byte = StructuralTypeId::new(1).unwrap();
    let array = StructuralTypeId::new(2).unwrap();
    let record = StructuralTypeId::new(3).unwrap();
    let field = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(1).unwrap(),
        identity: names.intern("digit"),
        relevance: BindingRelevance::Relevant,
        field_type: field,
        storage: None,
    };
    let mut module = TerminalModule::for_entry(machine_id(1));
    module.layouts.native_layouts.insert(
        record,
        names.intern("Record"),
        terminal_psi::TerminalIdentityIndex::ABSENT,
        terminal_psi::TerminalIdentityIndex::ABSENT,
        [terminal_psi::NativeLayoutFieldIdentity {
            field: field.id,
            declaration_identity: field.identity,
        }],
        [],
    );
    let mut declaration = |id, name, shape| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id,
        identity: names.intern(name),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    };
    module.types.structural_types = vec![
        declaration(
            byte,
            "u8",
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            )),
        ),
        declaration(
            array,
            "Bytes",
            StructuralTypeShape::FixedArray {
                element: byte,
                length: ArrayExtent::Literal(2),
            },
        ),
        declaration(
            record,
            "Record",
            StructuralTypeShape::Record {
                fields: vec![field],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];
    module.identities = names.build();
    let mut entry = machine(
        1,
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(0),
        },
    );
    let source = PlaceId::new(1).unwrap();
    let copied = PlaceId::new(2).unwrap();
    let producer = OperationId::new(2).unwrap();
    entry
        .parameter_order
        .push(BoundaryParameterKind::Structural);
    entry
        .structural_parameters
        .push(StructuralParameterDeclaration {
            place: source,
            position: 0,
            structural_type: array,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: vec![].into(),
        });
    entry.structural_places = vec![
        StructuralPlaceDeclaration {
            id: source,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        },
        StructuralPlaceDeclaration {
            id: copied,
            kind: StructuralPlaceKind::OperationResult {
                producer,
                structural_type: record,
            },
        },
    ]
    .into();
    entry.blocks[0].operations.push(Operation::unsuspended(
        producer,
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: copied,
            structural_type: record,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: vec![].into(),
            qualification_establishments: vec![].into(),
            claims: vec![].into(),
        })),
        OperationKind::StructuralLeafCopy {
            source,
            path: vec![StructuralPathSegment::FixedIndex(1)],
        },
    ));
    module.machines.push(entry);
    module
}

#[test]
fn byte_record_requires_every_field_to_accept_arbitrary_bytes() {
    use semantic_vocabulary::BoundedIntegerType;
    use terminal_psi::StructuralFieldType;

    let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let plain = byte_record(StructuralFieldType::Scalar(ScalarType::Integer(byte)));
    let input = prepare(plain.clone()).unwrap();
    assert!(
        input.plan().functions[0].blocks[0]
            .operations
            .iter()
            .any(|operation| {
                matches!(
                    operation,
                    abstract_operations::AbstractOperation::StructuralLeafCopy { .. }
                )
            })
    );
    let mut constrained_record = plain;
    constrained_record.types.structural_types[2]
        .requires
        .push(semantic_vocabulary::Proposition::Falsehood);
    let digit = BoundedIntegerType::new(byte, IntegerValue::Unsigned(0), IntegerValue::Unsigned(9))
        .unwrap();
    for module in [
        byte_record(StructuralFieldType::BoundedInteger(std::sync::Arc::new(
            digit,
        ))),
        byte_record(StructuralFieldType::Scalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ))),
        constrained_record,
    ] {
        let result = prepare(module);
        assert!(
            matches!(
                &result,
                Err(ArtifactLoweringError::Lowering(
                    crate::abstract_lowering::operations::LoweringError::InvalidStructuralLeafCopy {
                        reason: "raw bytes do not establish the record's required values",
                        ..
                    }
                ))
            ),
            "expected a byte-record validity refusal, got {:?}",
            result.err()
        );
    }
}

#[test]
fn optimizer_only_facts_do_not_claim_an_empty_native_scope() {
    let mut module = graph();
    module.machines.truncate(1);
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None).unwrap();
    let input = crate::abstract_lowering::test_support::lower_default_entry(
        &authorize_test_artifact(&artifact),
    )
    .unwrap();
    let plan = input.plan().clone();
    let facts = input.into_lowering_facts();
    assert!(
        facts
            .native_execution_scope_for(
                plan.psi,
                target::NativeTarget::macos_arm64(),
                plan.entry,
                [0; 32],
            )
            .unwrap()
            .is_none(),
        "no native admission must remain distinct from an empty selection"
    );
}

struct FourWorkers;
impl optimization_core::function_ranges::FunctionRanges for FourWorkers {
    fn workers() -> usize {
        4
    }
    fn map<Job: Send, Output: Send>(
        jobs: Vec<Job>,
        run: impl Fn(Job) -> Output + Sync + Send,
    ) -> Vec<Output> {
        std::thread::scope(|scope| {
            let handles = jobs
                .into_iter()
                .map(|job| scope.spawn(|| run(job)))
                .collect::<Vec<_>>();
            handles
                .into_iter()
                .map(|handle| handle.join().unwrap())
                .collect()
        })
    }
    fn join<Left: Send, Right: Send>(
        left: impl FnOnce() -> Left + Send,
        right: impl FnOnce() -> Right + Send,
    ) -> (Left, Right) {
        std::thread::scope(|scope| {
            let handle = scope.spawn(right);
            (left(), handle.join().unwrap())
        })
    }
}

#[test]
fn worker_count_preserves_lowering_and_provider_review() {
    use crate::abstract_lowering::admit_providers::admit_prepared_native_realization_with_analyses;
    use optimization_core::function_ranges::SingleRange;
    let mut module = TerminalModule::for_entry(machine_id(1));
    module.machines = (1..=19)
        .map(|id| {
            machine(
                id,
                if id == 19 {
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(7),
                    }
                } else {
                    call(id + 1)
                },
            )
        })
        .collect();
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None).unwrap();
    let authorization = authorize_test_artifact(&artifact);
    let profile = target::TargetProfile::LinuxX64;
    let entry = terminal_psi::TargetMachineCallable::Machine(machine_id(1));
    let plans = build_providers::selections::SelectedProviderPlanFacts::default();
    let selection = NativeExecutionSelection {
        x86_features: target::X86FeatureSet::EMPTY,
        x86_disabled_features: target::X86FeatureSet::EMPTY,
        fuse_loops: false,
        hoist_loop_lengths: false,
        scope: None,
        scalar_applications: None,
        providers: &[],
        plans: &plans,
        callbacks: &[],
    };
    let prepare =
        || NativeScopePreparation::prepare(&authorization, profile, entry, &selection).unwrap();
    let serial = prepare().lower::<SingleRange>(&[], &[], None).unwrap();
    let parallel = prepare().lower::<FourWorkers>(&[], &[], None).unwrap();
    assert_eq!(serial.plan(), parallel.plan());
    assert!(!parallel.plan().proved_value_ranges.is_empty());
    assert_eq!(
        parallel.plan().proved_value_ranges,
        abstract_operations::ProvedValueRanges::from_machines(&artifact.semantic_module().machines)
    );
    let request = crate::abstract_lowering::NativeAdmissionRequest {
        entry,
        private_entry_ram: &[],
        providers: provider_admission::ProviderAdmissionRequest {
            engine: provider_admission::ExecutionEngine::Native,
            native_bindings: &Default::default(),
            profile,
            bootstrap_entry: machine_id(1),
            program_provider_context: None,
            installation_assumptions: &[],
            selected_provider_plans: &plans,
            checked_adapters: &[],
            external_binding_rows: &[],
            settlements: &[],
            compiler_builtins: &[],
            native_callbacks: &[],
            installed_interrupts: &[],
            callback_occurrences: &[],
            installed_calling: &[],
            terminal_authority_policy: &provider_admission::current_terminal_authority_policy(),
            terminal_authority_permission_policy: &None,
            x86_scalar_fma_provider: None,
        },
        boundary_application_coverage: None,
        behavior_exclusions: &Default::default(),
        verified_component_exclusions: &[],
        isolated_execution_grant: None,
    };
    let serial = admit_prepared_native_realization_with_analyses::<SingleRange>(
        serial, &artifact, &request, None,
    )
    .unwrap();
    let parallel = admit_prepared_native_realization_with_analyses::<FourWorkers>(
        parallel, &artifact, &request, None,
    )
    .unwrap();
    assert_eq!(
        serial.providers.terminal_authority_closure_review(),
        parallel.providers.terminal_authority_closure_review()
    );
    assert_eq!(
        serial.behavior_exclusion_receipt,
        parallel.behavior_exclusion_receipt
    );
}
