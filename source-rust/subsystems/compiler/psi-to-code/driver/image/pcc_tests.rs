// Reuse the Psi slab's exhaustive operation and terminator roster.
use terminal_psi as psi;
mod fixtures {
    include!("../../../psi/machines/body_slab/fixtures.rs");
}

use native_pcc_verifier::psi_extract::PsiMachineSummary;
use semantic_vocabulary::{ContractId, ObligationId};
use terminal_codec::CanonicalTerminalArtifact;

#[test]
fn extraction_preserves_the_psi_operation_and_terminator_roster() {
    let artifact = checked_calls();
    let mut machine = artifact.semantic_module().machines[0].clone();
    machine.contract = psi::MachineContract::empty(ContractId::new(1).unwrap());
    let mut blocks = fixtures::blocks();
    assert_eq!(blocks.len(), 11);
    let psi::Terminator::EliminateEmpty { path, .. } = &mut blocks[0].terminator else {
        panic!("expected the empty elimination fixture");
    };
    path.push(psi::StructuralPathSegment::RuntimeIndex {
        index: semantic_vocabulary::ValueId::new(1).unwrap(),
        obligation: ObligationId::new(47).unwrap(),
    });
    machine.blocks = blocks.into();
    let summary = PsiMachineSummary::extract(&machine);
    assert_eq!(summary.operations.len(), 121);
    assert_eq!(&*summary.valid_obligations, &[3, 47]);
    assert_eq!(summary.cpu_nop_count, 0);
    let mut offset = 0;
    for operation in machine
        .blocks
        .iter()
        .flat_map(|block| block.operations.iter())
    {
        let row = summary
            .operations
            .iter()
            .find(|row| row.id == operation.id)
            .unwrap();
        assert_eq!(row.direct_callee, operation.kind.direct_callee());
        assert_eq!(row.requires_runtime_trap, matches!(row.id.get(), 83 | 119));
        assert!(!row.is_cpu_nop);
        assert_eq!(row.obligations_start, offset);
        let expected = match row.id.get() {
            36 | 38 | 39 | 41 | 53 | 56..=58 | 64..=67 | 96 | 102..=112 => Some(u64::MAX),
            73 => Some(3),
            2..=121 | u64::MAX => None,
            unexpected => panic!("unexpected operation {unexpected}"),
        };
        let actual = summary.operation_obligations(row);
        assert_eq!(actual.len(), usize::from(expected.is_some()));
        assert_eq!(actual.first().map(|id| id.get()), expected);
        offset += row.obligations_len;
    }
    assert_eq!(summary.operation_obligations.len(), offset as usize);
}

fn checked_calls() -> CanonicalTerminalArtifact {
    CanonicalTerminalArtifact::from_bytes(include_bytes!(
        "../../tests/fixtures/physical_publication/positive/call_paths/checked.psi"
    ))
    .unwrap()
}

#[derive(Debug)]
struct UnknownExecution;

impl provider_admission::ProviderExecutionEvidence for UnknownExecution {
    fn requirement_identity(&self) -> &str {
        "missing"
    }
    fn provider_plan_report_identity(&self) -> u64 {
        17
    }
    fn provider_execution_report_identity(&self) -> u64 {
        1
    }
    fn provider_execution_report_fingerprint(&self) -> u64 {
        1
    }
    fn normalized_root_report_identity(&self) -> u64 {
        1
    }
    fn boundary_contract_report_fingerprint(&self) -> u64 {
        1
    }
}

#[test]
fn unknown_settlement_preserves_the_provider_admission_refusal() {
    use boundary_applications::{
        TerminalBoundaryApplicationCoverage, TerminalBoundaryApplicationRealizations,
    };
    use terminal_psi::TerminalBoundaryApplicationDemands;
    let artifact = checked_calls();
    let producer = psi_authorization::HostProducerTrust::accept("controlled admission fixture");
    let authorized = psi_authorization::authorize_terminal_artifact(
        std::sync::Arc::new(artifact.clone()),
        Some(&producer),
    )
    .unwrap()
    .into();
    let profile = target::TargetProfile::WindowsX64;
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
    let selected =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(Vec::new())
            .unwrap();
    let adapters = provider_admission::retain_selected_provider_adapters(&selected).unwrap();
    let policy = current_terminal_authority_policy();
    let exclusions = native_behavior_exclusions::BehaviorExclusions::default();
    let mut admission = provider_realization::abstract_lowering::NativeAdmissionRequest {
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

    use provider_realization::abstract_lowering::test_support::admit_native_realization;
    admit_native_realization(&authorized, &admission).expect("no settlement is needed");
    let plan = build_providers::plans::ProviderPlan::default();
    let settlements = [provider_admission::NativeProviderSettlement {
        provider_execution: &UnknownExecution,
        provider_plan: &plan,
        realization: provider_admission::NativeBoundaryRealization::SystemCall,
    }];
    admission.providers.settlements = &settlements;
    let errors = admit_native_realization(&authorized, &admission)
        .err()
        .expect("unknown settlement must reach admission");
    assert_eq!(errors, [diagnostics::Diagnostic::error("native provider execution for `missing` does not carry exact evidence for selected plan 0x0000000000000011").with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
}

#[test]
fn overlapped_planning_and_verification_preserve_the_hosted_image() {
    let emit = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers).unwrap().run(|| {
            let bytes = include_bytes!("../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi");
            let artifact = CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
            let identity = artifact.manifest().identity();
            let trust = psi_authorization::HostProducerTrust::accept("PCC planning fixture");
            let authorized = psi_authorization::authorize_terminal_artifact(std::sync::Arc::new(artifact), Some(&trust)).unwrap();
            let profile = target::TargetProfile::LinuxX64;
            let program = crate::prepare_saved_program(authorized, crate::SavedProgramTarget {
                profile,
                installation: crate::TargetProviderInstallation::new(identity, profile, Default::default()),
                requested_boundaries: Vec::new(),
                application: Default::default(),
                optimizations: &Default::default(),
                behavior_exclusions: &[],
                x86_features: target::X86FeatureSet::EMPTY,
                x86_scalar_fma_provider: None,
            }).unwrap();
            let emitted = program.emit(&[], &Default::default()).unwrap();
            let native_artifact::RequestedNativeArtifact::Direct(image) = emitted.image.parts().0 else {
                panic!("expected a direct ELF image");
            };
            image.image().output().bytes.to_vec()
        })
    };
    let serial = emit(1);
    assert!(serial.starts_with(b"\x7fELF"));
    assert_eq!(serial, emit(4));
}
