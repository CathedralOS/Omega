// End-to-end native physical publication tests for `<=4096`-bit `ReadScalarApplication`
// `WideIntegerConstant` lowering, target correspondence replay, fixed-frame verification,
// and `PSINWIT\0` PCC verification across hosted x86-64 and AArch64 targets.

use super::*;
use semantic_vocabulary::{BooleanWidth, ScalarApplicationId};
use terminal_semantics::entry_values::TerminalScalarValue;

enum WideCheckMode {
    AddOneEqualsZero,
    AddSelfEqualsZero,
}

fn wide_scalar_application_artifact(
    integer_type: IntegerType,
    mode: WideCheckMode,
) -> (Arc<CanonicalTerminalArtifact>, ScalarApplicationId) {
    let entry = MachineId::new(1).unwrap();
    let eval_machine = MachineId::new(2).unwrap();
    let block = BlockId::new(1).unwrap();
    let eval_block = BlockId::new(2).unwrap();
    let wide_scalar = ScalarType::Integer(integer_type);
    let bool_scalar = ScalarType::BooleanBits(BooleanWidth::BYTE);

    let mut module = TerminalModule::for_entry(entry);
    let application = module
        .scalars
        .scalar_applications
        .insert(terminal_psi::ScalarApplication::Evaluate {
            entry: terminal_psi::TargetMachineCallable::Machine(eval_machine),
            scalar_type: wide_scalar,
        })
        .expect("register wide scalar application");

    let wide_value = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: wide_scalar,
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let rhs_value = ValueDeclaration {
        id: ValueId::new(2).unwrap(),
        scalar_type: wide_scalar,
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let sum_value = ValueDeclaration {
        id: ValueId::new(3).unwrap(),
        scalar_type: wide_scalar,
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let zero_value = ValueDeclaration {
        id: ValueId::new(4).unwrap(),
        scalar_type: wide_scalar,
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let eq_value = ValueDeclaration {
        id: ValueId::new(5).unwrap(),
        scalar_type: bool_scalar,
        qualifications: Default::default(),
        secrecy: Default::default(),
    };

    let one_literal = match integer_type.sign() {
        IntegerSign::Unsigned => IntegerValue::Unsigned(1),
        IntegerSign::Signed => IntegerValue::Signed(1),
    };
    let zero_literal = integer_type.zero();
    let (add_right, operations) = match mode {
        WideCheckMode::AddOneEqualsZero => (
            rhs_value.id,
            vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(wide_value),
                    OperationKind::ReadScalarApplication { application },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(rhs_value),
                    OperationKind::IntegerConstant { value: one_literal },
                ),
            ],
        ),
        WideCheckMode::AddSelfEqualsZero => (
            wide_value.id,
            vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(wide_value),
                OperationKind::ReadScalarApplication { application },
            )],
        ),
    };

    let mut all_operations = operations;
    all_operations.extend([
        Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Scalar(sum_value),
            OperationKind::WrappingIntegerAdd {
                left: wide_value.id,
                right: add_right,
            },
        ),
        Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Scalar(zero_value),
            OperationKind::IntegerConstant {
                value: zero_literal,
            },
        ),
        Operation::unsuspended(
            OperationId::new(5).unwrap(),
            OperationResult::Scalar(eq_value),
            OperationKind::IntegerEqual {
                left: sum_value.id,
                right: zero_value.id,
            },
        ),
    ]);

    module.machines.push(TerminalMachine {
        id: entry,
        attachment: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        entry: block,
        blocks: vec![Block {
            assembly_exit: None,
            id: block,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: all_operations.into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: eq_value.id,
                cleanup_actions: Vec::new().into(),
            },
        }]
        .into(),
        ranked_scc: None,
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        contract: MachineContract {
            result: TerminalMachineResult::Scalar(eq_value),
            termination: semantic_vocabulary::Termination::Terminates,
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
    });
    let eval_value = ValueDeclaration {
        id: ValueId::new(10).unwrap(),
        scalar_type: wide_scalar,
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    module.machines.push(TerminalMachine {
        id: eval_machine,
        attachment: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        entry: eval_block,
        blocks: vec![Block {
            assembly_exit: None,
            id: eval_block,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(10).unwrap(),
                OperationResult::Scalar(eval_value),
                OperationKind::IntegerConstant {
                    value: zero_literal,
                },
            )]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(10).unwrap(),
                value: eval_value.id,
                cleanup_actions: Vec::new().into(),
            },
        }]
        .into(),
        ranked_scc: None,
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        contract: MachineContract {
            result: TerminalMachineResult::Scalar(eval_value),
            termination: semantic_vocabulary::Termination::Terminates,
            ..MachineContract::empty(ContractId::new(2).unwrap())
        },
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
    });
    let optimization = terminal_codec::build_identity_optimization_execution_record(&module)
        .expect("wide scalar application optimization identity");
    (
        Arc::new(CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap()),
        application,
    )
}

fn close_scalar_application(
    artifact: &CanonicalTerminalArtifact,
    profile: target::TargetProfile,
    application: ScalarApplicationId,
    value: TerminalScalarValue,
) -> psi_scalar_applications::AdmittedScalarApplications {
    let target_name = profile.target_name();
    let targets = psi_target_layouts::terminal_target_context(artifact.view(), target_name);
    let providers = psi_provider_selections::admit_provider_installation(artifact.view(), &[])
        .expect("admit empty checked providers");
    let mut observations = psi_scalar_applications::ScalarApplicationObservations::new(
        artifact.view(),
        &targets,
        &providers,
        profile.layout_target_facts().as_ref(),
    )
    .expect("create scalar observations")
    .with_target_carriers(
        profile
            .native_realization()
            .map(runtime_abi::target_carrier_layout),
    )
    .expect("bind target carrier layout");
    observations
        .record_value(application, value)
        .expect("record wide scalar value");
    let conditions = observations
        .conditions(target_name, &[])
        .expect("derive scalar conditions");
    let mut closure =
        psi_scalar_applications::ScalarApplicationClosure::new(artifact.view(), target_name);
    closure
        .close_scope(observations, conditions, Ok(None))
        .expect("close scalar application scope");
    closure.finish().expect("finish scalar application closure")
}

fn admit_wide_scalar_fixture<'execution>(
    artifact: &CanonicalTerminalArtifact,
    profile: target::TargetProfile,
    completed: &'execution psi_scalar_applications::AdmittedScalarApplications,
) -> Result<provider_realization::abstract_lowering::AdmittedNativeRealization<'execution>, String>
{
    use provider_admission::{ProviderAdmissionRequest, current_terminal_authority_policy};
    let entry = artifact.semantic_module().entry.unwrap();
    let terminal_psi::TargetMachineCallable::Machine(bootstrap_entry) = entry else {
        panic!("fixture has a checked root");
    };
    let demands =
        TerminalBoundaryApplicationDemands::new(artifact.manifest().semantic(), Vec::new())
            .unwrap();
    let realizations = TerminalBoundaryApplicationRealizations::new(&demands, Vec::new()).unwrap();
    let coverage = TerminalBoundaryApplicationCoverage::new(demands, realizations).unwrap();
    let selected = build_providers::selections::SelectedProviderPlanFacts::default();
    let adapters = provider_admission::retain_selected_provider_adapters(&selected).unwrap();
    let policy = current_terminal_authority_policy();
    let exclusions = native_behavior_exclusions::BehaviorExclusions::default();
    let authorized: psi_authorization::AdmittedTerminalArtifact =
        authorize_fixture(artifact).into();
    let input = provider_realization::abstract_lowering::VerifiedNativeArtifactInput::prepare(
        &authorized,
        profile,
        entry,
        &[],
        &provider_realization::abstract_lowering::test_support::NativeExecutionSelection {
            x86_features: target::X86FeatureSet::EMPTY,
            x86_disabled_features: target::X86FeatureSet::EMPTY,
            aarch64_features: target::Aarch64FeatureSet::EMPTY,
            aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
            fuse_loops: false,
            hoist_loop_lengths: false,
            scope: None,
            scalar_applications: Some(
                provider_realization::abstract_lowering::NativeScalarApplications { completed },
            ),
            providers: &adapters,
            plans: &selected,
            callbacks: &[],
        },
    )
    .map_err(|error| format!("{error:?}"))?;
    let request = provider_realization::abstract_lowering::NativeAdmissionRequest {
        entry,
        private_entry_ram: &[],
        providers: ProviderAdmissionRequest {
            engine: provider_admission::ExecutionEngine::Native,
            native_bindings: &Default::default(),
            profile,
            bootstrap_entry,
            program_provider_context: None,
            installation_assumptions: &[],
            selected_provider_plans: &selected,
            checked_adapters: &adapters,
            external_binding_rows: &[],
            settlements: &[],
            compiler_builtins: &[],
            native_callbacks: &[],
            installed_interrupts: &[],
            callback_occurrences: &[],
            installed_calling: &[],
            terminal_authority_policy: &policy,
            terminal_authority_permission_policy: &None,
            x86_scalar_fma_provider: None,
        },
        boundary_application_coverage: Some(&coverage),
        behavior_exclusions: &exclusions,
        verified_component_exclusions: &[],
        isolated_execution_grant: None,
    };
    provider_realization::abstract_lowering::lower(
        provider_realization::abstract_lowering::NativeRealizationAdmission {
            input,
            artifact,
            request: &request,
        },
    )
    .map_err(|diagnostics| format!("{diagnostics:?}"))
}

fn reject_tampered_wide_constant_limb(
    target: &target_lowering::replay::TargetOperationsForReplay,
    entry: MachineId,
    expected_limbs: &[u64],
) {
    let mut tampered = target.working_program_for_validation().clone();
    let function = tampered
        .functions
        .iter_mut()
        .find(|function| function.machine == entry)
        .expect("entry target function");
    let mut blocks = function.graph.blocks.to_vec();
    let mut mutated = false;
    for block in &mut blocks {
        let mut operations = block.operations.to_vec();
        for instruction in &mut operations {
            if let target_operations::TargetUnitOperation::WideIntegerConstant { limbs, .. } =
                &mut instruction.kind
            {
                assert_eq!(limbs.as_ref(), expected_limbs);
                let mut flipped = limbs.to_vec();
                flipped[0] ^= 1;
                *limbs = Arc::from(flipped);
                mutated = true;
                break;
            }
        }
        if mutated {
            block.operations = operations.into();
            break;
        }
    }
    assert!(mutated, "target plan retained WideIntegerConstant");
    function.graph.blocks = blocks.into();

    let optimized = target.optimized();
    let error = target_lowering::test_support::verify_target_operation_plan_with_closed_module(
        &tampered,
        optimized.plan(),
        optimized.unit(),
        target.boundary_origins(),
        target.lowering_facts(),
    )
    .expect_err("tampering one bit of a wide constant limb must be rejected");
    assert!(
        matches!(
            error,
            target_lowering::replay::TargetOperationAuditError::SourceCustodyMismatch {
                machine: Some(rejected_machine),
                ..
            } if rejected_machine == entry
        ),
        "{error:?}"
    );
}

#[test]
fn wide_integer_scalar_applications_publish_and_verify_across_hosted_targets() {
    use target::TargetProfile::*;

    let one = IntegerType::big_from_compact(IntegerValue::Unsigned(1));

    let unsigned_256 = IntegerType::new(IntegerSign::Unsigned, 256).unwrap();
    let signed_256 = IntegerType::new(IntegerSign::Signed, 256).unwrap();
    let signed_129 = IntegerType::new(IntegerSign::Signed, 129).unwrap();
    let unsigned_200 = IntegerType::new(IntegerSign::Unsigned, 200).unwrap();
    let signed_4096 = IntegerType::new(IntegerSign::Signed, 4096).unwrap();

    let mut i4096_min_expected = vec![0u64; 64];
    i4096_min_expected[63] = 1u64 << 63;

    let cases: Vec<(
        &str,
        IntegerType,
        WideCheckMode,
        TerminalScalarValue,
        Option<Vec<u64>>,
    )> = vec![
        (
            "u256::MAX",
            unsigned_256,
            WideCheckMode::AddOneEqualsZero,
            TerminalScalarValue::from_integer_big(unsigned_256, one.shl_bits(256).sub(&one))
                .unwrap(),
            Some(vec![u64::MAX; 4]),
        ),
        (
            "i256::MIN",
            signed_256,
            WideCheckMode::AddSelfEqualsZero,
            TerminalScalarValue::from_integer_big(signed_256, one.shl_bits(255).negate()).unwrap(),
            Some(vec![0, 0, 0, 1u64 << 63]),
        ),
        (
            "-1i256",
            signed_256,
            WideCheckMode::AddOneEqualsZero,
            TerminalScalarValue::from_integer_big(signed_256, one.negate()).unwrap(),
            None,
        ),
        (
            "i129::MIN",
            signed_129,
            WideCheckMode::AddSelfEqualsZero,
            TerminalScalarValue::from_integer_big(signed_129, one.shl_bits(128).negate()).unwrap(),
            Some(vec![0, 0, u64::MAX]),
        ),
        (
            "u200::MAX",
            unsigned_200,
            WideCheckMode::AddOneEqualsZero,
            TerminalScalarValue::from_integer_big(unsigned_200, one.shl_bits(200).sub(&one))
                .unwrap(),
            Some(vec![u64::MAX, u64::MAX, u64::MAX, 0xff]),
        ),
        (
            "i4096::MIN",
            signed_4096,
            WideCheckMode::AddSelfEqualsZero,
            TerminalScalarValue::from_integer_big(signed_4096, one.shl_bits(4095).negate())
                .unwrap(),
            Some(i4096_min_expected),
        ),
    ];

    for (label, integer_type, mode, scalar_value, expected_wide_limbs) in cases {
        let (artifact, application) = wide_scalar_application_artifact(integer_type, mode);
        let entry = MachineId::new(1).unwrap();
        let profiles = if integer_type.bits() == Some(4096) {
            &[WindowsX64, LinuxX64, LinuxArm64][..]
        } else {
            &[LinuxX64, LinuxArm64, MacosArm64, WindowsX64, WindowsArm64][..]
        };
        for &profile in profiles {
            let completed =
                close_scalar_application(&artifact, profile, application, scalar_value.clone());
            let admitted = admit_wide_scalar_fixture(&artifact, profile, &completed)
                .unwrap_or_else(|error| panic!("{label} on {profile:?}: {error:?}"));
            let expected_limbs = expected_wide_limbs.clone();
            let (body, _) = emit_body_with_target(
                admitted,
                profile,
                true,
                &optimization_core::PostTerminalOptimizationSelections::default(),
                200_000,
                |target| {
                    let replay = target.replay.as_ref().unwrap().target_for_correspondence();
                    let execution_plan = replay.execution_plan();
                    if let Some(limbs) = expected_limbs.as_deref() {
                        reject_tampered_wide_constant_limb(replay, entry, limbs);
                        let saw_legalized_wide = execution_plan.plan().scalar_slabs.iter().any(|slab| {
                            slab.cold_structural.iter().any(|kind| {
                                matches!(
                                    kind,
                                    legalized_operations::LegalizedScalarInstructionKind::WideIntegerConstant {
                                        limbs: actual
                                    } if actual.as_ref() == limbs
                                )
                            })
                        });
                        assert!(
                            saw_legalized_wide,
                            "{label} on {profile:?}: legalized slab must retain WideIntegerConstant"
                        );
                    }
                },
                |_| {},
            );
            let object = body.projection.object();
            published_object_verification::verify_body_fixed_frame(
                object,
                body.originals.as_ref().unwrap(),
            )
            .unwrap_or_else(|error| {
                panic!("{label} on {profile:?}: fixed frame verification failed: {error}")
            });
            native_pcc_verifier::verify_native_body(
                &artifact,
                object.text_bytes(),
                &body.pcc_witness,
            )
            .unwrap_or_else(|error| {
                panic!("{label} on {profile:?}: PCC witness verification failed: {error}")
            });
        }
    }
}

#[test]
fn unbounded_wide_integer_scalar_applications_fail_closed_at_admission() {
    let one = IntegerType::big_from_compact(IntegerValue::Unsigned(1));
    let wide_big = one.shl_bits(200);
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let unbounded_type = IntegerType::unbounded(sign);
        let (artifact, application) =
            wide_scalar_application_artifact(unbounded_type, WideCheckMode::AddSelfEqualsZero);
        let value = TerminalScalarValue::WideInteger {
            scalar_type: unbounded_type,
            value: Arc::new(wide_big.clone()),
        };
        let completed = close_scalar_application(
            &artifact,
            target::TargetProfile::WindowsX64,
            application,
            value,
        );
        let error =
            admit_wide_scalar_fixture(&artifact, target::TargetProfile::WindowsX64, &completed)
                .err()
                .expect("unbounded wide integer constant must fail closed");
        assert!(
            error.contains("UnmaterializableScalarApplication"),
            "expected UnmaterializableScalarApplication for {sign:?}, got {error}"
        );
    }
}
