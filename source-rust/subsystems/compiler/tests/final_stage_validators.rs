//! A saved program is validated against the exact target and requested emission.
// Support integration test for `compiler`: checks `CompileRequest` size bounds,
// producer-trust and target-binding custody refusals, and stage-validator applicability.

use compiler::stage_validators::{
    NativeValidationError, StageValidationResult, StageValidatorRequest,
};
use compiler::{
    Artifact, CompileRequest, CompilerRequestOutcome, NativeTarget, Program,
    TargetProviderInstallation,
};
use psi_authorization::{HostProducerTrust, authorize_terminal_artifact};
use std::sync::Arc;
use target::TargetProfile;
use terminal_codec::CanonicalTerminalArtifact;

#[test]
fn saved_psi_requests_do_not_store_the_parser_tables_inline() {
    let syntax_tables = size_of::<syntax_trees::SyntaxTrees>();
    assert!(size_of::<source_compiler::ParsedStageSources>() < syntax_tables);
    assert!(size_of::<Program<'_>>() < syntax_tables);
    assert!(size_of::<CompileRequest<'_>>() < syntax_tables);
}

#[test]
fn final_native_image_passes_checks_and_runtime_admission_obeys_applicability() {
    let bytes = include_bytes!(
        "../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(bytes).unwrap());
    let trust = HostProducerTrust::accept("published scalar contract route fixture");
    let profile = TargetProfile::LinuxX64;
    let settings = Default::default();
    let target = || NativeTarget {
        profile,
        installation: TargetProviderInstallation::new(
            artifact.manifest().identity(),
            profile,
            Default::default(),
        ),
        requested_boundaries: vec![],
        application: Default::default(),
        optimizations: &settings,
        behavior_exclusions: &[],
        x86_features: target::X86FeatureSet::EMPTY,
        x86_scalar_fma_provider: None,
    };
    let program = || Program::Psi {
        program: authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust)).unwrap(),
        target: target(),
    };
    let native = CompileRequest::Native {
        program: program(),
        entry_memory: &[],
    };
    let named =
        StageValidatorRequest::from_exact_names(["FixedFrameCorrespondence"], false).unwrap();
    let compiler::CompileOutput {
        artifact: product,
        validations: rows,
    } = compiler::compile(
        native,
        compiler::CompileOptions {
            validators: Some(&named),
            ..Default::default()
        },
    )
    .unwrap();
    let Artifact::Native(product) = product else {
        panic!("expected the requested native product")
    };
    assert_eq!(
        product
            .retained_native_artifact()
            .unwrap()
            .psi_artifact()
            .manifest()
            .identity(),
        artifact.manifest().identity()
    );
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].result, StageValidationResult::Passed);
    assert_eq!(rows[0].target.as_deref(), Some(profile.target_name()));

    let runtime = || CompileRequest::Runtime {
        program: program(),
        entry_memory: &[],
    };
    let all = StageValidatorRequest::from_exact_names([], true).unwrap();
    let compiler::CompileOutput {
        artifact: admitted,
        validations: rows,
    } = compiler::compile(
        runtime(),
        compiler::CompileOptions {
            validators: Some(&all),
            ..Default::default()
        },
    )
    .unwrap();
    assert!(matches!(admitted, Artifact::Runtime(_)));
    assert_eq!(rows.len(), 3);
    assert!(
        rows.iter()
            .all(|row| row.target.as_deref() == Some(profile.target_name())
                && row.result
                    == StageValidationResult::Inapplicable(
                        "runtime admission stops before target lowering"
                    ))
    );

    let Err(error) = compiler::compile(
        runtime(),
        compiler::CompileOptions {
            validators: Some(&named),
            ..Default::default()
        },
    ) else {
        panic!("runtime admission returned a product for an unavailable named check")
    };
    assert!(matches!(error, NativeValidationError::Unavailable(_)));
    assert_eq!(
        CompilerRequestOutcome::of_stage_validation(&error).halt_value(),
        1
    );
}

#[test]
fn saved_psi_verifies_custody_runs_validators_and_executes_on_linux_x86_64() {
    use compiler::stage_validators::StageValidator;

    let bytes = include_bytes!(
        "../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    );
    let artifact = Arc::new(CanonicalTerminalArtifact::from_bytes(bytes).unwrap());
    let trust = HostProducerTrust::accept("value custody qualification");
    let all = StageValidatorRequest::from_exact_names([], true).unwrap();
    let settings = Default::default();

    // Negative custody control 1: contained (untrusted) Psi cannot enter native emission.
    let contained =
        psi_authorization::admit_contained_interpretation(Arc::clone(&artifact)).unwrap();
    let refused = compiler::compile(
        CompileRequest::Native {
            program: Program::ContainedPsi {
                program: contained,
                target: NativeTarget {
                    profile: TargetProfile::LinuxX64,
                    installation: TargetProviderInstallation::new(
                        artifact.manifest().identity(),
                        TargetProfile::LinuxX64,
                        Default::default(),
                    ),
                    requested_boundaries: vec![],
                    application: Default::default(),
                    optimizations: &settings,
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        compiler::CompileOptions {
            validators: Some(&all),
            ..Default::default()
        },
    )
    .err()
    .expect("contained Psi must be refused for native compilation");
    let refused_text = format!("{refused:?}");
    assert!(
        refused_text.contains("producer trust"),
        "expected producer-trust refusal, got: {refused_text}"
    );

    // Negative custody control 2: a Psi artifact bound only for linux_x86_64
    // cannot be lowered for an unbound target.
    let unbound_refused = compiler::compile(
        CompileRequest::Native {
            program: Program::Psi {
                program: authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust)).unwrap(),
                target: NativeTarget {
                    profile: TargetProfile::LinuxArm64,
                    installation: TargetProviderInstallation::new(
                        artifact.manifest().identity(),
                        TargetProfile::LinuxArm64,
                        Default::default(),
                    ),
                    requested_boundaries: vec![],
                    application: Default::default(),
                    optimizations: &settings,
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        compiler::CompileOptions {
            validators: Some(&all),
            ..Default::default()
        },
    )
    .err()
    .expect("unbound target must be refused for linux_x86_64-only Psi");
    let unbound_text = format!("{unbound_refused:?}");
    assert!(
        unbound_text.contains("checked entry contract"),
        "expected checked-entry-contract refusal, got: {unbound_text}"
    );

    // Positive route: compile the checked Psi artifact through the shipped
    // compiler entry with full stage validation, confirm Psi manifest identity
    // custody, and execute the resulting linux_x86_64 binary.
    let profile = TargetProfile::LinuxX64;
    let compiler::CompileOutput {
        artifact: product,
        validations,
    } = compiler::compile(
        CompileRequest::Native {
            program: Program::Psi {
                program: authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust)).unwrap(),
                target: NativeTarget {
                    profile,
                    installation: TargetProviderInstallation::new(
                        artifact.manifest().identity(),
                        profile,
                        Default::default(),
                    ),
                    requested_boundaries: vec![],
                    application: Default::default(),
                    optimizations: &settings,
                    behavior_exclusions: &[],
                    x86_features: target::X86FeatureSet::EMPTY,
                    x86_scalar_fma_provider: None,
                },
            },
            entry_memory: &[],
        },
        compiler::CompileOptions {
            validators: Some(&all),
            ..Default::default()
        },
    )
    .unwrap_or_else(|error| panic!("native compilation failed on {profile:?}: {error:?}"));

    let Artifact::Native(product) = product else {
        panic!("expected native artifact on {profile:?}");
    };
    assert_eq!(
        product
            .retained_native_artifact()
            .unwrap()
            .psi_artifact()
            .manifest()
            .identity(),
        artifact.manifest().identity(),
        "native artifact lost checked Psi identity on {profile:?}"
    );
    for required in [
        StageValidator::TargetOperationCorrespondence,
        StageValidator::FixedFrameCorrespondence,
    ] {
        assert!(
            validations.iter().any(|row| {
                row.validator == required
                    && row.target.as_deref() == Some(profile.target_name())
                    && row.result == StageValidationResult::Passed
            }),
            "{required:?} did not pass on {profile:?}: {validations:?}"
        );
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let tmp = std::env::temp_dir().join(format!(
            "omega-pipeline-custody-linux-x64-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let published = product.publish(&tmp, &tmp).unwrap();
        let exe = published.checked_native_executable_path().unwrap();
        let status = std::process::Command::new(exe)
            .stdin(std::process::Stdio::null())
            .status()
            .expect("qualified linux_x86_64 executable runs");
        let _ = std::fs::remove_dir_all(&tmp);
        assert_eq!(
            status.code(),
            Some(0),
            "qualified linux_x86_64 executable must exit 0"
        );
    }
}
