// We test saved Linux x86-64 Psi publication, stage-validator dispatch, evidence
// seal rejection, and contained-interpretation refusal against native emission.

use native_artifact::{FinishedNativeImage, RequestedNativeArtifact};
use native_compiler::{SavedProgramTarget, TargetProviderInstallation};
use psi_authorization::{HostProducerTrust, authorize_terminal_artifact};
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use std::sync::Arc;
use target::TargetProfile;
use terminal_codec::CanonicalTerminalArtifact;

const SAVED: &[u8] = include_bytes!(
    "../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
);

fn with_published_target<T>(
    artifact: CanonicalTerminalArtifact,
    compile: impl FnOnce(psi_authorization::AuthorizedTerminalArtifact, SavedProgramTarget<'_>) -> T,
) -> T {
    let profile = TargetProfile::LinuxX64;
    let identity = artifact.manifest().identity();
    let trust = HostProducerTrust::accept("repository scalar contract route fixture");
    let program = authorize_terminal_artifact(Arc::new(artifact), Some(&trust)).unwrap();
    let settings = Default::default();
    let target = SavedProgramTarget {
        profile,
        installation: TargetProviderInstallation::new(identity, profile, Default::default()),
        requested_boundaries: Vec::new(),
        application: Default::default(),
        optimizations: &settings,
        behavior_exclusions: &[],
        x86_features: target::X86FeatureSet::EMPTY,
        x86_scalar_fma_provider: None,
    };
    compile(program, target)
}

fn emit(
    artifact: CanonicalTerminalArtifact,
) -> Result<FinishedNativeImage, Vec<diagnostics::Diagnostic>> {
    with_published_target(artifact, |program, target| {
        native_compiler::prepare_saved_program(program, target)?
            .emit(&[], &Default::default())
            .map(|output| output.image)
            .map_err(native_compiler::stage_validators::NativeValidationError::into_diagnostics)
    })
}

#[test]
fn requested_validators_check_the_emitted_linux_program() {
    use native_compiler::stage_validators::{
        StageValidationResult, StageValidator, StageValidatorRequest,
    };

    let validators = StageValidatorRequest::from_exact_names(
        ["FixedFrameCorrespondence", "FixedFrameCorrespondence"],
        true,
    )
    .unwrap();
    let native_compiler::NativeEmission {
        image,
        validations: rows,
    } = with_published_target(
        CanonicalTerminalArtifact::from_bytes(SAVED).unwrap(),
        |program, target| {
            native_compiler::prepare_saved_program(program, target)?.emit(&[], &validators)
        },
    )
    .unwrap();
    assert!(matches!(
        image.parts().0,
        RequestedNativeArtifact::Direct(_)
    ));
    assert_eq!(
        rows.iter().map(|row| row.validator).collect::<Vec<_>>(),
        StageValidator::ROSTER
    );
    assert!(
        rows.iter()
            .all(|row| row.target.as_deref() == Some("linux_x86_64"))
    );
    assert_eq!(rows[0].result, StageValidationResult::Passed);
    assert_eq!(rows[1].result, StageValidationResult::Passed);
}

#[test]
fn rewrite_checks_are_not_registered_even_with_every_validator() {
    use native_compiler::stage_validators::StageValidatorRequest;
    for name in [
        "RewriteDeterminismCheck",
        "SelectedInstructionRewriteReplay",
    ] {
        let error = StageValidatorRequest::from_exact_names([name], true).unwrap_err();
        assert!(error.contains("unknown stage validator"), "{error}");
    }
}

#[test]
fn published_target_entry_emits_linux_image() {
    let artifact = CanonicalTerminalArtifact::from_bytes(SAVED).unwrap();
    assert_eq!(
        artifact.manifest().identity().to_string(),
        "b4295b8628654a2ae6ba6187c5befa07e02c9a4db9e418899f3666a12ff20e41"
    );
    let entry = artifact
        .semantic_module()
        .program_entry_contract("linux_x86_64")
        .unwrap();
    assert_eq!(
        artifact
            .semantic_module()
            .identities
            .text(entry.schema_declaration),
        Some("toolchain-contract::targets::linux_x86_64::LinuxX86_64Application"),
    );
    assert_eq!(
        artifact
            .publication_metadata()
            .unwrap()
            .entry_schema_custody(entry.schema_declaration)
            .unwrap(),
        DeclarationCustody::ToolchainContract
    );
    let (image, _) = emit(artifact).unwrap().into_parts();
    let RequestedNativeArtifact::Direct(image) = image else {
        panic!("the fixture has no dynamic dependencies");
    };
    let bytes = &image.image().output().bytes;
    assert!(bytes.starts_with(b"\x7fELF"));
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    assert_native_exit(bytes);
}

#[test]
fn host_authorization_and_publication_seals_cannot_replace_section_six() {
    let sections = terminal_codec::EncodedPsiSections::parse(SAVED, Default::default()).unwrap();
    assert!(!sections.ledger().is_empty());
    let minimal = &SAVED[..SAVED.len() - sections.ledger().len()];
    let artifact = CanonicalTerminalArtifact::from_bytes(minimal).unwrap();
    assert!(!artifact.published_evidence().unwrap().seals.is_empty());
    assert!(CanonicalTerminalArtifact::decode_proof_ledger(minimal).is_none());
    let Err(errors) = emit(artifact) else {
        panic!("native emission accepted saved Psi without Section 6");
    };
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("requires Section 6 proof certificates")),
        "{errors:?}"
    );
}

#[test]
fn pre_namespace_publication_does_not_supply_the_current_physical_entry() {
    let old = include_bytes!(
        "../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.pre_namespace.psi"
    );
    // The specimen was saved under semantic format marker 289, which format 290
    // (#5035) retired; older markers are rejected before their payload is read
    // (source-rust/subsystems/compiler/psi/artifact/wire/encoding.md#machine-rows). Its unqualified
    // physical arrival therefore never reaches native admission.
    assert!(matches!(
        CanonicalTerminalArtifact::from_bytes(old),
        Err(terminal_codec::CanonicalTerminalArtifactError::Semantic(
            terminal_codec::CodecError::UnsupportedFormatMarker(289)
        ))
    ));
}

#[test]
fn saved_publication_rejects_evidence_from_another_module_or_obligation() {
    let artifact = CanonicalTerminalArtifact::from_bytes(SAVED).unwrap();
    let evidence = artifact.published_evidence().unwrap().as_ref();
    assert!(!evidence.seals.is_empty());
    let debug = artifact
        .debug_bytes()
        .map(|bytes| terminal_codec::decode_debug_map(artifact.semantic_module(), bytes).unwrap());
    let publish = |evidence| {
        let program = CanonicalTerminalArtifact::from_closed_parts(
            artifact.view().closed_module().clone(),
            artifact.optimization().clone(),
            debug.as_ref(),
        )
        .unwrap();
        program.with_publication(
            Arc::clone(artifact.publication_metadata().unwrap()),
            Some(Arc::new(evidence)),
        )
    };
    let published = publish(evidence.clone()).unwrap();
    let published_with_ledger = match artifact.proof_ledger() {
        Some(ledger) => {
            published
                .clone()
                .with_proof_ledger(terminal_codec::proof_ledger::ProofLedger::new(
                    ledger.index.clone(),
                    ledger.decode_all_seals().unwrap(),
                ))
        }
        None => published.clone(),
    };
    assert_eq!(published_with_ledger.to_bytes(), SAVED);

    let mut foreign = evidence.clone();
    foreign.module.program_fingerprint = terminal_psi::SemanticFingerprint::from_bytes([9; 32]);
    let error = publish(foreign).unwrap_err();
    assert!(matches!(
        error,
        terminal_codec::CanonicalTerminalArtifactError::Envelope(
            terminal_codec::CanonicalTerminalArtifactEnvelopeError::InvalidPublication
        )
    ));

    let missing = semantic_vocabulary::MachineId::new(u64::MAX).unwrap();
    assert!(artifact.semantic_module().machine(missing).is_none());
    let mut unowned = evidence.clone();
    unowned.seals[0].machine = missing;
    unowned.seals[0].fingerprint = unowned.seals[0].recompute().unwrap();
    let encoded = publish(unowned).unwrap().to_bytes();
    let error = CanonicalTerminalArtifact::from_bytes(&encoded).unwrap_err();
    assert!(format!("{error}").contains("UnownedSeal"), "{error}");
    assert!(matches!(
        error,
        terminal_codec::CanonicalTerminalArtifactError::Publication(_)
    ));

    // Format 330 packs the evidence rows. Damage a seal before packing
    // to exercise fingerprint validation independently of page framing.
    let mut damaged_seal = evidence.clone();
    damaged_seal.seals[0].fingerprint[0] ^= 1;
    assert!(matches!(
        publish(damaged_seal),
        Err(terminal_codec::CanonicalTerminalArtifactError::Semantic(
            terminal_codec::CodecError::MalformedMathematicalProofEvidence(
                "operation evidence seal fingerprint mismatch"
            )
        ))
    ));

    let mut damaged = published.to_bytes();
    let encoded_evidence = terminal_codec::encode_operation_evidence(evidence).unwrap();
    assert!(damaged.ends_with(&encoded_evidence));
    *damaged.last_mut().unwrap() ^= 1;
    let error = CanonicalTerminalArtifact::from_bytes(&damaged).unwrap_err();
    assert!(matches!(
        error,
        terminal_codec::CanonicalTerminalArtifactError::Semantic(
            terminal_codec::CodecError::NonCanonicalEncoding
        )
    ));
}

#[test]
fn selected_entry_requires_its_checked_declaration() {
    use provider_realization::test_support::SelectedCompilerProgramEntry;

    let artifact = CanonicalTerminalArtifact::from_bytes(SAVED).unwrap();
    let profile = TargetProfile::LinuxX64;
    let slot = profile.program_entry_slot();
    let mut module = artifact.semantic_module().clone();
    let entry = module
        .program_entry_contract(profile.target_name())
        .unwrap()
        .entry;
    SelectedCompilerProgramEntry::from_terminal(&module, entry, slot).unwrap();

    let machine = module
        .machines
        .iter_mut()
        .find(|machine| machine.id == entry)
        .unwrap();
    assert!(machine.declaration.take().is_some());
    let refusal = SelectedCompilerProgramEntry::from_terminal(&module, entry, slot).unwrap_err();
    assert!(
        refusal.iter().any(|diagnostic| diagnostic.message == "the selected entry has no checked declaration"),
        "{refusal:?}"
    );
}

#[test]
fn same_program_without_publication_refuses_native_emit() {
    let artifact = CanonicalTerminalArtifact::from_bytes(SAVED).unwrap();
    let debug = artifact
        .debug_bytes()
        .map(|bytes| terminal_codec::decode_debug_map(artifact.semantic_module(), bytes).unwrap());
    let optimization = artifact.optimization().clone();
    let unpublished = CanonicalTerminalArtifact::from_closed_parts(
        artifact.into_semantics(),
        optimization,
        debug.as_ref(),
    )
    .unwrap();
    let reopened = CanonicalTerminalArtifact::from_bytes(&unpublished.to_bytes()).unwrap();
    let Err(errors) = emit(reopened) else {
        panic!("the native receiver accepted a program without publication metadata");
    };
    assert!(
        errors.iter().any(|error| error
            .message
            .contains("saved Psi lacks publication metadata")),
        "{errors:?}"
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn assert_native_exit(bytes: &[u8]) {
    use bounded_process::{
        BoundedCaptureBudget, BoundedCaptureLimits, BoundedProcessInput, BoundedProcessLimits,
        BoundedProcessPrepared, run_bounded_process,
    };
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::{fs, os::unix::fs::PermissionsExt, process::Command, time::Duration};

    let scratch = TemporaryDirectory::create("saved-linux-exit", false).unwrap();
    let path = scratch.path().join("scalar_contract_route_exit");
    fs::write(&path, bytes).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    let mut command = Command::new(path);
    command.env_clear().current_dir(scratch.path());
    let memory = 128 << 20;
    let process = BoundedProcessPrepared::new(
        command,
        BoundedProcessLimits {
            cpu_seconds: 3,
            address_space_bytes: memory,
            file_size_bytes: 1024,
            open_files: 64,
            active_processes: 1,
            process_memory_bytes: memory,
            aggregate_memory_bytes: memory,
        },
        "saved Linux fixture",
    )
    .unwrap();
    let capture = BoundedCaptureLimits::new(
        1024,
        1024,
        Duration::from_secs(5),
        Duration::from_millis(500),
        Duration::from_millis(5),
    );
    let output = run_bounded_process(
        process,
        BoundedProcessInput::Null,
        capture,
        BoundedCaptureBudget::new(2048),
    )
    .unwrap();
    let expected = include_str!("../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/expected_native_exit.txt").trim().parse::<i32>().unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected),
        "stderr: {:?}",
        output.stderr
    );
}

/// Contained runtime admission (wiki/drafts/designs/psi_containment_audit.md):
/// a contained admission selects host realizations for the interpreter, but
/// never reaches the optimizer or native code.
#[test]
fn contained_saved_psi_is_admitted_for_the_interpreter_and_refused_native_code() {
    let contained_target = |artifact: CanonicalTerminalArtifact| {
        let profile = TargetProfile::LinuxX64;
        let identity = artifact.manifest().identity();
        let contained =
            psi_authorization::admit_contained_interpretation(Arc::new(artifact)).unwrap();
        (contained, identity, profile)
    };
    let settings = Default::default();
    let target = |identity, profile| SavedProgramTarget {
        profile,
        installation: TargetProviderInstallation::new(identity, profile, Default::default()),
        requested_boundaries: Vec::new(),
        application: Default::default(),
        optimizations: &settings,
        behavior_exclusions: &[],
        x86_features: target::X86FeatureSet::EMPTY,
        x86_scalar_fma_provider: None,
    };

    let (contained, identity, profile) =
        contained_target(CanonicalTerminalArtifact::from_bytes(SAVED).unwrap());
    let admitted =
        native_compiler::prepare_contained_saved_program(contained, target(identity, profile))
            .unwrap()
            .admit_runtime(&[], &mut Vec::new());
    assert!(admitted.is_ok(), "{:?}", admitted.err());

    let (contained, identity, profile) =
        contained_target(CanonicalTerminalArtifact::from_bytes(SAVED).unwrap());
    let emitted =
        native_compiler::prepare_contained_saved_program(contained, target(identity, profile))
            .unwrap()
            .emit(&[], &Default::default());
    let Err(native_compiler::stage_validators::NativeValidationError::Compilation(diagnostics)) =
        emitted
    else {
        panic!("a contained program must not emit a native image");
    };
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("producer")),
        "{diagnostics:?}"
    );
}
