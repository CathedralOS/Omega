//! Tier 1 (`tier1_*`): Core spec invariants and positive/negative twins across
//! arithmetic & contracts, relational value ranges, ownership/fields/borrows,
//! trust boundaries & `PSIOEVD\0`, and opt-in stage validators.
// Support test module for `fact_transport`: verifies Tier 1 core spec invariants
// and positive/negative twins across checking, value ranges, seals, and validators.

use crate::harness::{
    FactTransportReportRow, compile_fixture_expect_rejected, compile_fixture_to_psi,
    is_strict_mode, machine_has_name, parse_psiart_v4, run_psi_artifact,
    saved_scalar_route_psi_bytes,
};
use compiler::stage_validators::{
    NativeValidationError, StageValidationResult, StageValidator, StageValidatorRequest,
};
use compiler::{
    Artifact, CompileOptions, CompileRequest, NativeTarget, Program, TargetProviderInstallation,
};
use operation_evidence::value_ranges::{ProvedValueRanges, ValueOrder, ValueRange};
use psi_authorization::{
    ArtifactTrustError, HostProducerTrust, admit_contained_interpretation,
    authorize_terminal_artifact,
};
use std::sync::Arc;
use target::TargetProfile;
use terminal_codec::{CanonicalTerminalArtifact, EvidenceSealValidator};

// ---------------------------------------------------------------------------
// 1. Arithmetic & contracts positive/negative twins (6 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier1_arith_ok_compiles_with_bounded_exact_ops() {
    let published = compile_fixture_to_psi("tier1/arith_ok.omg")
        .expect("bounded exact arithmetic fixture must compile");
    let module = published.semantic_module();
    assert!(
        module
            .machines
            .iter()
            .any(|machine| machine_has_name(module, machine, "arith_ok")),
        "expected arith_ok machine in published TerminalModule"
    );
}

#[test]
fn tier1_div_by_zero_bad_is_rejected() {
    let diagnostics = compile_fixture_expect_rejected("tier1/div_by_zero_bad.omg");
    assert!(!diagnostics.is_empty());
}

#[test]
fn tier1_overflow_bad_is_rejected() {
    let diagnostics = compile_fixture_expect_rejected("tier1/overflow_bad.omg");
    assert!(!diagnostics.is_empty());
}

#[test]
fn tier1_exact_sub_and_total_wrapping_ops_compile() {
    let published = compile_fixture_to_psi("tier1/exact_and_wrap.omg")
        .expect("exact subtraction with requires + total wrapping ops must compile");
    let module = published.semantic_module();
    assert!(module.machines.iter().any(|machine| machine_has_name(
        module,
        machine,
        "exact_sub_ok"
    )));
    assert!(module.machines.iter().any(|machine| machine_has_name(
        module,
        machine,
        "wrap_sub_total"
    )));
    assert!(module.machines.iter().any(|machine| machine_has_name(
        module,
        machine,
        "wrap_shift_total"
    )));
}

#[test]
fn tier1_call_contract_forwarding_ok_compiles() {
    let published = compile_fixture_to_psi("tier1/call_contract_ok.omg")
        .expect("call contract forwarding positive twin must compile");
    let module = published.semantic_module();
    assert!(
        module
            .machines
            .iter()
            .any(|machine| machine_has_name(module, machine, "caller_ok"))
    );
}

#[test]
fn tier1_call_contract_forwarding_bad_is_rejected() {
    let diagnostics = compile_fixture_expect_rejected("tier1/call_contract_bad.omg");
    assert!(!diagnostics.is_empty());
}

// ---------------------------------------------------------------------------
// 2. Relational & ProvedValueRanges invariants (5 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier1_relational_requires_populates_machine_value_ranges() {
    let published = compile_fixture_to_psi("tier1/relational_ranges.omg")
        .expect("relational_ranges fixture must compile");
    let module = published.semantic_module();
    let machine = module
        .machines
        .iter()
        .find(|candidate| machine_has_name(module, candidate, "bounded_order"))
        .expect("bounded_order machine must exist");
    let ranges = ProvedValueRanges::from_machines(module.machines.iter());
    let machine_ranges = ranges
        .machine(machine.id)
        .expect("bounded_order must yield MachineValueRanges");
    let index_parameter = machine.parameters[0].id;
    let limit_parameter = machine.parameters[1].id;
    assert_eq!(
        machine_ranges.parameter(index_parameter),
        Some(ValueRange::new(0, 100).unwrap())
    );
    assert_eq!(
        machine_ranges.parameter(limit_parameter),
        Some(ValueRange::new(0, 200).unwrap())
    );
}

#[test]
fn tier1_relational_requires_populates_parameter_order() {
    let published = compile_fixture_to_psi("tier1/relational_ranges.omg")
        .expect("relational_ranges fixture must compile");
    let module = published.semantic_module();
    let machine = module
        .machines
        .iter()
        .find(|candidate| machine_has_name(module, candidate, "bounded_order"))
        .expect("bounded_order machine must exist");
    let ranges = ProvedValueRanges::from_machines(module.machines.iter());
    let index_parameter = machine.parameters[0].id;
    let limit_parameter = machine.parameters[1].id;
    assert_eq!(
        ranges.parameter_order(machine.id, index_parameter, limit_parameter),
        Some(ValueOrder::LESS)
    );
    assert_eq!(
        ranges.parameter_order(machine.id, limit_parameter, index_parameter),
        Some(ValueOrder::LESS.reversed())
    );
}

#[test]
fn tier1_relational_ensures_propagates_return_range() {
    let published = compile_fixture_to_psi("tier1/relational_ranges.omg")
        .expect("relational_ranges fixture must compile");
    let module = published.semantic_module();
    let machine = module
        .machines
        .iter()
        .find(|candidate| machine_has_name(module, candidate, "bounded_order"))
        .expect("bounded_order machine must exist");
    let ranges = ProvedValueRanges::from_machines(module.machines.iter());
    let machine_ranges = ranges
        .machine(machine.id)
        .expect("bounded_order must yield MachineValueRanges");
    assert_eq!(
        machine_ranges.return_range,
        Some(ValueRange::new(0, 100).unwrap())
    );
}

#[test]
fn tier1_impossible_arm_contradictory_premise_compiles() {
    let published = compile_fixture_to_psi("tier1/impossible_arm.omg")
        .expect("contradictory premise fixture must compile cleanly");
    let module = published.semantic_module();
    assert!(module.machines.iter().any(|machine| machine_has_name(
        module,
        machine,
        "impossible_path"
    )));
}

#[test]
fn tier1_relational_ranges_pass_independent_published_objects_audit() {
    let published = crate::harness::compile_single_file_project_to_psi(include_str!(
        "../fixtures/fact_transport/tier1/relational_ranges.omg"
    ))
    .expect("relational_ranges fixture must compile for native emission");
    let module = published.semantic_module();
    let machine = module
        .machines
        .iter()
        .find(|candidate| machine_has_name(module, candidate, "bounded_order"))
        .expect("bounded_order machine must exist");
    let body = crate::harness::emit_retained_native_body_for_audit(
        Arc::clone(&published),
        TargetProfile::LinuxX64,
        &optimization_core::OptimizationSelections::default(),
    );
    let root = body.archive.root().expect("retained body");
    let target = root.target_operations.target_for_correspondence();
    let selected = &root.selection.optimized;
    assert!(
        selected.function(machine.id).is_some(),
        "bounded_order must reach selection"
    );
    published_object_verification::verify_object_fact_transport_accounting(
        body.published.object(),
        root,
    )
    .expect("relational facts must reach the physical encoding");
    let report = published_object_verification::fact_transport::audit_proved_value_ranges_snapshot_with_evidence(
        module,
        &[machine.id],
        &target.optimized().plan().proved_value_ranges,
        &target.execution_plan().plan().proved_value_ranges,
        selected.contracts.proved_value_ranges(),
        published.published_evidence().map(|evidence| evidence.seals.as_slice()),
    );
    assert!(
        report.is_clean(true),
        "unexpected audit violations: {:?}",
        report.violations
    );
    assert_eq!(report.entry_ranges_preserved, 3);
    assert_eq!(report.parameter_orders_preserved, 1);
}

// ---------------------------------------------------------------------------
// 3. Ownership, fields, snapshots & borrows (7 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier1_write_first_preserves_disjoint_second_field() {
    compile_fixture_to_psi("tier1/field_preserve_ok.omg")
        .expect("writing pair.first must preserve disjoint pair.second");
}

#[test]
fn tier1_write_first_invalidates_first_field() {
    compile_fixture_expect_rejected("tier1/field_stale_bad.omg");
}

#[test]
fn tier1_captured_ssa_snapshot_survives_mutable_write() {
    compile_fixture_to_psi("tier1/snapshot_survives_ok.omg")
        .expect("captured SSA snapshot must survive mutable storage write");
}

#[test]
fn tier1_restore_window_ok_compiles() {
    compile_fixture_to_psi("tier1/restore_window_ok.omg")
        .expect("valid move-out and restore window must compile");
}

#[test]
fn tier1_restore_window_wrong_field_is_rejected() {
    compile_fixture_expect_rejected("tier1/restore_window_bad.omg");
}

#[test]
fn tier1_after_clamped_mutating_call_ok_compiles() {
    compile_fixture_to_psi("tier1/mutating_call_ok.omg")
        .expect("callee ensures postcondition must re-establish storage bound");
}

#[test]
fn tier1_after_clobber_mutating_call_bad_is_rejected() {
    compile_fixture_expect_rejected("tier1/mutating_call_bad.omg");
}

// ---------------------------------------------------------------------------
// 4. Trust boundaries & PSIOEVD\0 seals (5 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier1_psiart_v4_seals_roundtrip_and_validate() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let parsed = parse_psiart_v4(raw_bytes);
    assert!(!parsed.semantic_range.is_empty());
    assert!(!parsed.optimization_range.is_empty());
    assert!(
        parsed.evidence_range.is_some(),
        "saved PSIART v4 fixture must include PSIOEVD companion section"
    );

    let artifact = CanonicalTerminalArtifact::from_bytes(raw_bytes)
        .expect("canonical PSIART v4 artifact must decode");
    let evidence = artifact
        .published_evidence()
        .expect("decoded artifact must retain published_evidence");
    assert!(
        !evidence.seals.is_empty(),
        "published_evidence must contain at least one seal"
    );
    EvidenceSealValidator::validate_all_seals(artifact.semantic_module(), &evidence.seals, false)
        .expect("all PSIOEVD seals must validate against semantic module");
    assert_eq!(artifact.to_bytes(), raw_bytes);
}

#[test]
fn tier1_authorized_psi_lowers_to_native_and_passes_validators() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());
    assert!(artifact.requires_host_trust());

    let trust = HostProducerTrust::accept("tier1 authorized native test");
    let authorized = authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust))
        .expect("host trust must authorize decoded artifact");
    assert!(!authorized.artifact().requires_host_trust());
    assert!(artifact.requires_host_trust());

    let profile = TargetProfile::LinuxX64;
    let optimization_settings = Default::default();
    let all_validators = StageValidatorRequest::from_exact_names([], true).unwrap();
    let output = compiler::compile(
        CompileRequest::Native {
            program: Program::Psi {
                program: authorized,
                target: NativeTarget {
                    profile,
                    installation: TargetProviderInstallation::new(
                        artifact.manifest().identity(),
                        profile,
                        Default::default(),
                    ),
                    requested_boundaries: Vec::new(),
                    application: Default::default(),
                    optimizations: &optimization_settings,
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        CompileOptions {
            validators: Some(&all_validators),
            ..Default::default()
        },
    )
    .expect("authorized Psi must compile natively with all stage validators");

    assert!(matches!(output.artifact, Artifact::Native(_)));
    assert_eq!(output.validations.len(), StageValidator::ROSTER.len());
    assert!(output.validations.iter().all(|row| {
        row.result == StageValidationResult::Passed
            && row.target.as_deref() == Some(profile.target_name())
    }));
}

#[test]
fn tier1_contained_psi_interprets_successfully() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());
    let (exit_code, _stdout, _stderr) =
        run_psi_artifact(&artifact, true).expect("contained Psi must interpret cleanly");
    assert_eq!(exit_code, 0);
}

#[test]
fn tier1_contained_psi_refused_by_native_lowering() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());
    let contained = admit_contained_interpretation(Arc::clone(&artifact))
        .expect("contained admission must succeed");
    assert!(contained.artifact().admitted_for_contained_interpretation());
    assert!(contained.artifact().requires_host_trust());

    let profile = TargetProfile::LinuxX64;
    let optimization_settings = Default::default();
    let error = compiler::compile(
        CompileRequest::Native {
            program: Program::ContainedPsi {
                program: contained,
                target: NativeTarget {
                    profile,
                    installation: TargetProviderInstallation::new(
                        artifact.manifest().identity(),
                        profile,
                        Default::default(),
                    ),
                    requested_boundaries: Vec::new(),
                    application: Default::default(),
                    optimizations: &optimization_settings,
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        CompileOptions::default(),
    )
    .err()
    .expect("contained Psi must be refused by native compilation");
    let rendered = format!("{error:?}");
    assert!(
        rendered.contains("producer trust") || rendered.contains("ProducerAuthorizationRequired"),
        "expected producer-trust refusal, got: {rendered}"
    );
}

#[test]
fn tier1_untrusted_authorize_none_refused() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());
    let error = authorize_terminal_artifact(Arc::clone(&artifact), None)
        .expect_err("authorize_terminal_artifact(_, None) must fail closed");
    assert!(
        matches!(error, ArtifactTrustError::ProducerTrustRequired),
        "expected ProducerTrustRequired, got: {error:?}"
    );
}

// ---------------------------------------------------------------------------
// 5. Validators & zero-overhead contracts (5 tests)
// ---------------------------------------------------------------------------

#[test]
fn tier1_every_validator_request_matches_roster_agnostically() {
    let all_validators = StageValidatorRequest::from_exact_names([], true)
        .expect("every-validator request must construct");
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());
    let trust = HostProducerTrust::accept("tier1 roster check");
    let authorized = authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust)).unwrap();
    let profile = TargetProfile::LinuxX64;
    let optimization_settings = Default::default();

    let output = compiler::compile(
        CompileRequest::Runtime {
            program: Program::Psi {
                program: authorized,
                target: NativeTarget {
                    profile,
                    installation: TargetProviderInstallation::new(
                        artifact.manifest().identity(),
                        profile,
                        Default::default(),
                    ),
                    requested_boundaries: Vec::new(),
                    application: Default::default(),
                    optimizations: &optimization_settings,
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        CompileOptions {
            validators: Some(&all_validators),
            ..Default::default()
        },
    )
    .expect("runtime admission with every-validator must return inapplicable rows");

    assert_eq!(output.validations.len(), StageValidator::ROSTER.len());
    assert!(
        output
            .validations
            .iter()
            .all(|row| matches!(row.result, StageValidationResult::Inapplicable(_)))
    );
}

#[test]
fn tier1_explicit_validator_on_runtime_returns_unavailable() {
    let named = StageValidatorRequest::from_exact_names(["FixedFrameCorrespondence"], false)
        .expect("named FixedFrameCorrespondence request must parse");
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());
    let trust = HostProducerTrust::accept("tier1 unavailable check");
    let authorized = authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust)).unwrap();
    let profile = TargetProfile::LinuxX64;
    let optimization_settings = Default::default();

    let error = compiler::compile(
        CompileRequest::Runtime {
            program: Program::Psi {
                program: authorized,
                target: NativeTarget {
                    profile,
                    installation: TargetProviderInstallation::new(
                        artifact.manifest().identity(),
                        profile,
                        Default::default(),
                    ),
                    requested_boundaries: Vec::new(),
                    application: Default::default(),
                    optimizations: &optimization_settings,
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        CompileOptions {
            validators: Some(&named),
            ..Default::default()
        },
    )
    .err()
    .expect("explicit native validator on Runtime must fail with Unavailable");

    assert!(matches!(error, NativeValidationError::Unavailable(_)));
}

#[test]
fn tier1_explicit_validator_on_psi_request_returns_unavailable() {
    let named = StageValidatorRequest::from_exact_names(["TargetOperationCorrespondence"], false)
        .expect("named TargetOperationCorrespondence request must parse");
    let source = "machine main() {}";
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x52; 32]).unwrap();
    let mut files = source_compiler::representations::source_inputs::SourceMap::default();
    let root_id = files
        .add_checked_instance(
            std::path::Path::new("fact_transport").join("psi_unavail.omg"),
            source,
            "fact_transport".into(),
            Some(package),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let parsed =
        source_compiler::ParsedStageSources::parse(Arc::new(files), vec![root_id], vec![]).unwrap();
    let stage_source = source_compiler::StageSource {
        parsed: Arc::new(parsed),
        product: source_compiler::compile_product::ProductSourceInputs {
            reach_policy: Default::default(),
            build_accounting: None,
            declaration_scope: None,
            build_host: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: Some(package),
            root_binding_requests: &[],
            policy: Default::default(),
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms: 64,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
        },
    };
    let error = compiler::compile(
        CompileRequest::Psi(stage_source),
        CompileOptions {
            validators: Some(&named),
            ..Default::default()
        },
    )
    .err()
    .expect("explicit native validator on Psi request must return Unavailable");
    assert!(matches!(error, NativeValidationError::Unavailable(_)));
}

#[test]
fn tier1_default_native_build_emits_zero_validations_and_matches_audited_bytes() {
    let raw_bytes = saved_scalar_route_psi_bytes();
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(raw_bytes).unwrap());
    let trust = HostProducerTrust::accept("tier1 default vs audited");
    let profile = TargetProfile::LinuxX64;
    let optimization_settings = Default::default();

    let build_once = |validators: Option<&StageValidatorRequest>| {
        let authorized = authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust)).unwrap();
        let output = compiler::compile(
            CompileRequest::Native {
                program: Program::Psi {
                    program: authorized,
                    target: NativeTarget {
                        profile,
                        installation: TargetProviderInstallation::new(
                            artifact.manifest().identity(),
                            profile,
                            Default::default(),
                        ),
                        requested_boundaries: Vec::new(),
                        application: Default::default(),
                        optimizations: &optimization_settings,
                        behavior_exclusions: &[],
                        x86_features: target::X86FeatureSet::EMPTY,
                        x86_scalar_fma_provider: None,
                    },
                },
                entry_memory: &[],
            },
            CompileOptions {
                validators,
                ..Default::default()
            },
        )
        .unwrap();
        let Artifact::Native(product) = output.artifact else {
            panic!("expected Artifact::Native");
        };
        let publish_directory =
            platform_custody::temporary_directory::TemporaryDirectory::create("tier1-bytes", false)
                .unwrap();
        let published = product
            .publish(publish_directory.path(), publish_directory.path())
            .unwrap();
        let executable_bytes =
            std::fs::read(published.checked_native_executable_path().unwrap()).unwrap();
        (executable_bytes, output.validations)
    };

    let (default_bytes, default_validations) = build_once(None);
    assert!(
        default_validations.is_empty(),
        "default build must run zero validators"
    );

    let all_validators = StageValidatorRequest::from_exact_names([], true).unwrap();
    let (audited_bytes, audited_validations) = build_once(Some(&all_validators));
    assert_eq!(audited_validations.len(), StageValidator::ROSTER.len());
    assert_eq!(
        default_bytes, audited_bytes,
        "audited build must produce byte-identical native executable"
    );
}

#[test]
fn tier1_fact_transport_accounting_validator_presence_strict_gate() {
    let registration = StageValidatorRequest::from_exact_names(["FactTransportAccounting"], false);
    let registered = registration.is_ok();
    let row = FactTransportReportRow {
        implementation: "rust",
        boundary: "stage_validator_roster",
        workload: "FactTransportAccounting".to_string(),
        supported: usize::from(registered),
        unsupported: usize::from(!registered),
        unresolved: 0,
        inapplicable: 0,
        facts_in: 1,
        preserved: usize::from(registered),
        ..Default::default()
    };
    row.emit();
    if is_strict_mode() {
        assert!(
            registered,
            "OMEGA_FACT_TRANSPORT_STRICT=1 requires StageValidator::FactTransportAccounting (M1) to be registered in ROSTER"
        );
    }
}
