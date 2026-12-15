//! Tier 4 (`tier4_*`): Real-world corpus workloads (`floor`, `generics_heavy`,
//! `codegen_heavy`), `M8` zero-default-overhead & isolated telemetry measurement,
//! native fact-transport closure gate (live `RetainedStageInputs` + `FactTransportAccounting`),
//! and Rust vs Omega self-host differential transport parity.

use crate::harness::{
    FactTransportReportRow, FactTransportTelemetryRow, compile_project_to_psi_and_native,
    compile_project_to_psi_only, emit_retained_native_body_for_audit, fixtures_root,
    flip_bit_in_psioevd, is_strict_mode, read_proc_self_vm_hwm_kib, repo_root, truncate_psioevd,
    try_compile_project_to_psi_and_native,
};
use compiler::stage_validators::{
    NativeValidationError, StageValidationResult, StageValidator, StageValidatorRequest,
};
use optimization_core::OptimizationSelections;
use std::process::{Command, Stdio};
use target::TargetProfile;
use terminal_codec::{
    CanonicalTerminalArtifact, CanonicalTerminalArtifactError, CodecError, EvidenceSealValidator,
};

fn verify_corpus_workload_seals_and_tamper(workload_name: &str) {
    let manifest = repo_root()
        .join("tools/bench/workloads")
        .join(workload_name)
        .join("build.omg");
    let (psi_artifact, psi_bytes) = compile_project_to_psi_only(&manifest);

    let evidence = psi_artifact
        .published_evidence()
        .unwrap_or_else(|| panic!("workload `{workload_name}` must emit PSIOEVD companion seals"));
    let seal_count = evidence.seals.len();
    assert!(
        seal_count > 0,
        "workload `{workload_name}` emitted 0 PSIOEVD seals"
    );

    EvidenceSealValidator::validate_all_seals(
        psi_artifact.semantic_module(),
        &evidence.seals,
        false,
    )
    .unwrap_or_else(|error| {
        panic!("workload `{workload_name}` seals failed independent validation: {error:?}")
    });

    // MUT-6 tamper controls on real corpus artifact bytes with exact error-variant checks:
    let flipped = flip_bit_in_psioevd(&psi_bytes, 0);
    let flipped_error = CanonicalTerminalArtifact::from_bytes(&flipped)
        .expect_err("workload accepted bit-flipped PSIOEVD seal");
    assert_eq!(
        flipped_error,
        CanonicalTerminalArtifactError::Semantic(CodecError::MalformedMathematicalProofEvidence(
            "operation evidence seal fingerprint mismatch"
        )),
        "workload `{workload_name}` unexpected error on bit-flipped seal: {flipped_error:?}"
    );

    let truncated = truncate_psioevd(&psi_bytes, 12);
    let truncated_error = CanonicalTerminalArtifact::from_bytes(&truncated)
        .expect_err("workload accepted truncated PSIOEVD section");
    assert_eq!(
        truncated_error,
        CanonicalTerminalArtifactError::Semantic(CodecError::UnexpectedEnd),
        "workload `{workload_name}` unexpected error on truncated PSIOEVD: {truncated_error:?}"
    );

    FactTransportReportRow {
        implementation: "rust",
        boundary: "stage07_psi_publication_seals",
        workload: workload_name.to_string(),
        supported: seal_count,
        unsupported: 0,
        unresolved: 0,
        inapplicable: 0,
        facts_in: seal_count,
        preserved: seal_count,
        ..Default::default()
    }
    .emit();
}

#[test]
fn tier4_workload_floor_seals_and_tamper() {
    verify_corpus_workload_seals_and_tamper("floor");
}

#[test]
fn tier4_workload_generics_heavy_seals_and_tamper() {
    verify_corpus_workload_seals_and_tamper("generics_heavy");
}

#[test]
fn tier4_workload_codegen_heavy_seals_and_tamper() {
    verify_corpus_workload_seals_and_tamper("codegen_heavy");
}

/// Runs Pass A (default) vs Pass B (audited) inside a fresh single-threaded child process
/// for one workload so process-global `CompileWorkCounters` and `/proc/self/status` `VmHWM`
/// are 100% isolated from sibling parallel Rust test threads.
fn run_isolated_m8_telemetry_workload(workload_name: &str) {
    let manifest = repo_root()
        .join("tools/bench/workloads")
        .join(workload_name)
        .join("build.omg");

    // Pass A: Default build (validators: None, CompileTimings::default())
    let default_bundle = compile_project_to_psi_and_native(&manifest, None, false);
    assert!(
        default_bundle.validations.is_empty(),
        "default build of `{workload_name}` must run zero stage validators"
    );
    assert!(
        default_bundle.timings.phases().is_empty(),
        "default build of `{workload_name}` must record zero CompileTimings phases"
    );
    let default_rss = read_proc_self_vm_hwm_kib();

    // Pass B: Audited build (validators: Some(&all), CompileTimings::enabled())
    let all_validators = StageValidatorRequest::from_exact_names([], true).unwrap();
    let audited_bundle = compile_project_to_psi_and_native(&manifest, Some(&all_validators), true);
    assert_eq!(
        audited_bundle.validations.len(),
        StageValidator::ROSTER.len()
    );
    assert!(
        !audited_bundle.timings.phases().is_empty(),
        "audited build of `{workload_name}` with CompileTimings::enabled() must record phases"
    );
    assert!(
        audited_bundle
            .validations
            .iter()
            .all(|row| row.result == StageValidationResult::Passed)
    );
    let audited_rss = read_proc_self_vm_hwm_kib();

    let psi_identical = default_bundle.psi_bytes == audited_bundle.psi_bytes;
    let native_identical = default_bundle.native_bytes == audited_bundle.native_bytes;
    assert!(
        psi_identical,
        "audited build perturbed .psi bytes on `{workload_name}`"
    );
    assert!(
        native_identical,
        "audited build perturbed native executable bytes on `{workload_name}`"
    );

    // Deterministic M8 work-counter invariance (isolated single-threaded child process):
    assert!(
        default_bundle.counters.kernel_verifications > 0,
        "M8: expected non-zero Stage 06 kernel verifications on `{workload_name}`"
    );
    assert_eq!(
        default_bundle.counters.kernel_verifications, audited_bundle.counters.kernel_verifications,
        "M8: audited build duplicated Stage 06 kernel verifications on `{workload_name}`"
    );
    assert_eq!(
        default_bundle.counters.join_prepares, audited_bundle.counters.join_prepares,
        "M8: audited build duplicated Stage 06 join prepares on `{workload_name}`"
    );
    assert_eq!(
        default_bundle.counters.compile_time_judgments,
        audited_bundle.counters.compile_time_judgments,
        "M8: audited build duplicated compile-time judgments on `{workload_name}`"
    );

    FactTransportTelemetryRow {
        workload: workload_name.to_string(),
        mode: "default",
        wall_ms: default_bundle.wall_ms,
        peak_rss_kib: default_rss,
        psi_bytes: default_bundle.psi_bytes.len(),
        native_bytes: default_bundle.native_bytes.len(),
        seal_count: default_bundle.seal_count,
        kernel_verifications: default_bundle.counters.kernel_verifications,
        join_prepares: default_bundle.counters.join_prepares,
        compile_time_judgments: default_bundle.counters.compile_time_judgments,
        byte_identical: psi_identical && native_identical,
    }
    .emit();

    FactTransportTelemetryRow {
        workload: workload_name.to_string(),
        mode: "audited",
        wall_ms: audited_bundle.wall_ms,
        peak_rss_kib: audited_rss,
        psi_bytes: audited_bundle.psi_bytes.len(),
        native_bytes: audited_bundle.native_bytes.len(),
        seal_count: audited_bundle.seal_count,
        kernel_verifications: audited_bundle.counters.kernel_verifications,
        join_prepares: audited_bundle.counters.join_prepares,
        compile_time_judgments: audited_bundle.counters.compile_time_judgments,
        byte_identical: psi_identical && native_identical,
    }
    .emit();
}

/// Measures `M8` default-build overhead and work counters in per-workload isolated child
/// processes so parallel test execution never contaminates `CompileWorkCounters` or `VmHWM`.
/// Note: `--test-threads=1` on the outer runner is still recommended for wall-clock `wall_ms`.
#[test]
fn tier4_m8_zero_default_overhead_and_telemetry() {
    if let Ok(workload_name) = std::env::var("OMEGA_M8_TELEMETRY_CHILD") {
        run_isolated_m8_telemetry_workload(&workload_name);
        return;
    }

    let test_executable =
        std::env::current_exe().expect("resolve current fact_transport test executable");
    for workload_name in ["floor", "generics_heavy"] {
        let output = Command::new(&test_executable)
            .args([
                "--exact",
                "tier4_corpus_and_telemetry::tier4_m8_zero_default_overhead_and_telemetry",
                "--nocapture",
                "--test-threads=1",
            ])
            .env("OMEGA_M8_TELEMETRY_CHILD", workload_name)
            .stdin(Stdio::null())
            .output()
            .expect("spawn isolated M8 telemetry child process");

        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success(),
            "isolated M8 telemetry child failed for `{workload_name}`:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );

        let mut telemetry_lines = 0usize;
        for line in stdout.lines() {
            if let Some(marker_offset) = line.find("[fact-transport-telemetry]") {
                println!("{}", &line[marker_offset..]);
                telemetry_lines += 1;
            }
        }
        assert_eq!(
            telemetry_lines, 2,
            "expected exactly 2 telemetry rows (default + audited) for `{workload_name}`, got {telemetry_lines}:\n{stdout}"
        );
    }
}

#[test]
fn tier4_native_fact_transport_closure_gate() {
    let probes = repo_root().join(concat!(
        "source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/",
        "02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/"
    ));
    let workloads = [
        (
            "duplicate_exact_defs",
            fixtures_root().join("tier3/duplicate_exact_defs/build.omg"),
        ),
        (
            "generics_heavy",
            repo_root().join("tools/bench/workloads/generics_heavy/build.omg"),
        ),
        ("fact_probes", probes.join("fact_probes/build.omg")),
        ("range_sweep", probes.join("range_sweep/build.omg")),
    ];

    let accounting_request =
        StageValidatorRequest::from_exact_names(["FactTransportAccounting"], false).ok();
    let all_registered =
        StageValidatorRequest::from_exact_names([], true).expect("build --every-validator request");

    for (workload_name, manifest) in workloads {
        // 1. Live non-empty RetainedStageInputs fact-transport audit across Stage 00 -> 02 -> 04 -> 06.
        let (psi_artifact, _) = compile_project_to_psi_only(&manifest);
        let retained_body = emit_retained_native_body_for_audit(
            psi_artifact,
            TargetProfile::LinuxX64,
            &OptimizationSelections::default(),
        );
        let live_report = published_object_verification::verify_retained_fact_transport(
            retained_body.published.object(),
            &retained_body.archive,
            is_strict_mode(),
        )
        .unwrap_or_else(|error| {
            panic!("live retained fact-transport audit failed on `{workload_name}`: {error:?}")
        });
        assert!(
            live_report.denominators_conserved(),
            "live fact-transport denominators not conserved on `{workload_name}`: {live_report:?}"
        );
        assert_eq!(live_report.unexplained_loss_count(), 0);
        assert_eq!(live_report.silent_substitution_count(), 0);
        println!(
            "{}",
            live_report.format_report_line(
                "rust",
                "stage00_to_stage06_live_retained_body",
                workload_name
            )
        );

        // 2. StageValidator::FactTransportAccounting registration & real execution check.
        let (supported, unsupported, unresolved, preserved, unexplained_loss, failure_detail) =
            if let Some(request) = accounting_request.as_ref() {
                match try_compile_project_to_psi_and_native(&manifest, Some(request), false) {
                    Ok(bundle) => {
                        assert!(
                            bundle.seal_count > 0,
                            "workload `{workload_name}` must publish PSIOEVD seals"
                        );
                        let passed = bundle.validations.iter().any(|row| {
                            row.validator.name() == "FactTransportAccounting"
                                && row.result == StageValidationResult::Passed
                        });
                        if passed {
                            (1, 0, 0, 1, 0, None)
                        } else {
                            (
                                0,
                                0,
                                1,
                                0,
                                0,
                                Some(format!(
                                    "FactTransportAccounting returned no Passed row: {:?}",
                                    bundle.validations
                                )),
                            )
                        }
                    }
                    Err(NativeValidationError::Failed(rows)) => {
                        (0, 0, 1, 0, 1, Some(format!("validator failed: {rows:?}")))
                    }
                    Err(NativeValidationError::Unavailable(diagnostic)) => (
                        0,
                        1,
                        0,
                        0,
                        0,
                        Some(format!("validator unavailable: {diagnostic}")),
                    ),
                    Err(NativeValidationError::Compilation(diagnostics)) => {
                        panic!(
                            "workload `{workload_name}` failed ordinary native compilation: {diagnostics:?}"
                        );
                    }
                }
            } else {
                // Pre-M1: genuinely verify full native compilation + all currently registered
                // StageValidator::ROSTER checks pass, and honestly report `unsupported = 1`
                // for the unrun FactTransportAccounting validator.
                let bundle =
                    compile_project_to_psi_and_native(&manifest, Some(&all_registered), false);
                assert!(
                    bundle.seal_count > 0,
                    "workload `{workload_name}` must publish PSIOEVD seals"
                );
                assert_eq!(bundle.validations.len(), StageValidator::ROSTER.len());
                assert!(
                    bundle
                        .validations
                        .iter()
                        .all(|row| row.result == StageValidationResult::Passed),
                    "registered validators failed on `{workload_name}`: {:?}",
                    bundle.validations
                );
                (
                    0,
                    1,
                    0,
                    0,
                    0,
                    Some(
                        "StageValidator::FactTransportAccounting is not registered in ROSTER"
                            .into(),
                    ),
                )
            };

        let validator_row = FactTransportReportRow {
            implementation: "rust",
            boundary: "stage_validator_fact_transport_accounting",
            workload: workload_name.to_string(),
            supported,
            unsupported,
            unresolved,
            inapplicable: 0,
            facts_in: 1,
            preserved,
            unexplained_loss,
            ..Default::default()
        };
        assert_eq!(
            validator_row.supported
                + validator_row.unsupported
                + validator_row.unresolved
                + validator_row.inapplicable,
            validator_row.facts_in,
            "denominator conservation failed for `{workload_name}`"
        );
        validator_row.emit();

        if is_strict_mode() {
            assert!(
                unsupported == 0 && unresolved == 0 && unexplained_loss == 0,
                "OMEGA_FACT_TRANSPORT_STRICT=1 requires FactTransportAccounting to pass on `{workload_name}` (unsupported={unsupported}, unresolved={unresolved}, unexplained_loss={unexplained_loss}): {}",
                failure_detail.as_deref().unwrap_or("unknown failure")
            );
            assert!(
                live_report.is_clean(true),
                "OMEGA_FACT_TRANSPORT_STRICT=1 requires zero absent exact tokens/provenance on live `{workload_name}` body: {live_report:?}"
            );
        }
    }
}

// A seal fingerprint commits to its machine, obligation, proposition, ordered
// assumptions, axioms and proof. Consume each matching occurrence exactly once.
fn matched_seals(mut rust: Vec<[u8; 32]>, mut omega: Vec<[u8; 32]>) -> usize {
    rust.sort_unstable();
    omega.sort_unstable();
    let mut omega = omega.into_iter().peekable();
    let mut matched = 0;
    for seal in rust {
        while omega.next_if(|other| *other < seal).is_some() {}
        matched += usize::from(omega.next_if_eq(&seal).is_some());
    }
    matched
}

#[test]
fn tier4_seal_agreement_requires_matching_fingerprints_and_multiplicity() {
    let (a, b, c) = ([1; 32], [2; 32], [3; 32]);
    assert_eq!(matched_seals(vec![a, b], vec![b, a]), 2);
    assert_eq!(matched_seals(vec![a, b], vec![a, c]), 1);
    assert_eq!(matched_seals(vec![a, a, b], vec![a, b, b]), 2);
    assert_eq!(matched_seals(vec![a], vec![]), 0);
}

#[test]
fn tier4_rust_vs_omega_self_host_differential() {
    let manifest = repo_root().join("tools/bench/workloads/floor/build.omg");
    let (rust_psi, rust_bytes) = compile_project_to_psi_only(&manifest);
    let rust_evidence = rust_psi.published_evidence().expect("floor evidence");
    EvidenceSealValidator::validate_all_seals(
        rust_psi.semantic_module(),
        &rust_evidence.seals,
        false,
    )
    .expect("rust-produced PSIOEVD seals must pass independent validation");
    let rust_seals = rust_evidence.seals.len();
    assert!(rust_seals > 0);

    let self_host_binary = std::env::var("OMEGA_SELF_HOST_BIN")
        .ok()
        .filter(|path| !path.is_empty());

    let Some(omega_binary) = self_host_binary else {
        // Honest seal-level denominator: never hide absent self-host binary as supported!
        let row = FactTransportReportRow {
            implementation: "omega",
            boundary: "rust_vs_omega_self_host_parity",
            workload: "floor".to_string(),
            supported: 0,
            unsupported: 0,
            unresolved: rust_seals,
            inapplicable: 0,
            facts_in: rust_seals,
            preserved: 0,
            ..Default::default()
        };
        assert_eq!(
            row.supported + row.unsupported + row.unresolved + row.inapplicable,
            row.facts_in
        );
        row.emit();

        if is_strict_mode() {
            panic!(
                "OMEGA_FACT_TRANSPORT_STRICT=1 requires OMEGA_SELF_HOST_BIN to verify 100% Rust/Omega transport agreement"
            );
        }
        return;
    };

    // Write valid and tampered Rust-published `.psi` to temp dir and cross-inspect with Omega.
    let temporary_directory =
        platform_custody::temporary_directory::TemporaryDirectory::create("self-host-diff", false)
            .expect("create self-host temp dir");
    let valid_psi_path = temporary_directory.path().join("floor_valid.psi");
    let tampered_psi_path = temporary_directory.path().join("floor_tampered.psi");
    std::fs::write(&valid_psi_path, &rust_bytes).expect("write valid psi");
    std::fs::write(&tampered_psi_path, flip_bit_in_psioevd(&rust_bytes, 0))
        .expect("write tampered psi");

    // 1. Cross-inspection of valid Rust `.psi` MUST succeed.
    let valid_inspect = Command::new(&omega_binary)
        .current_dir(repo_root())
        .args(["psi", "inspect", "--artifact"])
        .arg(&valid_psi_path)
        .stdin(Stdio::null())
        .output()
        .expect("invoke OMEGA_SELF_HOST_BIN psi inspect on valid artifact");
    assert!(
        valid_inspect.status.success(),
        "Omega self-host failed to inspect valid Rust .psi: {}",
        String::from_utf8_lossy(&valid_inspect.stderr)
    );

    // 2. Cross-inspection of tampered `PSIOEVD\0` MUST fail closed (always strict!).
    let tampered_inspect = Command::new(&omega_binary)
        .current_dir(repo_root())
        .args(["psi", "inspect", "--artifact"])
        .arg(&tampered_psi_path)
        .stdin(Stdio::null())
        .output()
        .expect("invoke OMEGA_SELF_HOST_BIN psi inspect on tampered artifact");
    assert!(
        !tampered_inspect.status.success(),
        "Omega self-host MUST reject tampered PSIOEVD seal in Rust .psi"
    );

    // 3. Emit `.psi` using the shared CLI contract (`--emit-psi <path> --target linux_x86_64 <manifest>`).
    let omega_psi_path = temporary_directory.path().join("floor_omega.psi");
    let omega_compile = Command::new(&omega_binary)
        .current_dir(repo_root())
        .args(["--emit-psi"])
        .arg(&omega_psi_path)
        .args(["--target", "linux_x86_64"])
        .arg(&manifest)
        .stdin(Stdio::null())
        .output()
        .expect("invoke OMEGA_SELF_HOST_BIN --emit-psi to produce .psi");

    if !omega_compile.status.success() || !omega_psi_path.exists() {
        let stderr = String::from_utf8_lossy(&omega_compile.stderr);
        let stdout = String::from_utf8_lossy(&omega_compile.stdout);
        let usage_error = stderr.contains("usage:")
            || stderr.contains("unknown option")
            || stderr.contains("missing ");
        assert!(
            !usage_error && !is_strict_mode(),
            "OMEGA_SELF_HOST_BIN `--emit-psi` failed (status={}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
            omega_compile.status
        );
        eprintln!(
            "OMEGA_SELF_HOST_BIN `--emit-psi` did not emit artifact in default mode (status={}):\nstderr:\n{stderr}",
            omega_compile.status
        );
        let row = FactTransportReportRow {
            implementation: "omega",
            boundary: "rust_vs_omega_self_host_parity",
            workload: "floor".to_string(),
            supported: 0,
            unsupported: 0,
            unresolved: rust_seals,
            inapplicable: 0,
            facts_in: rust_seals,
            preserved: 0,
            ..Default::default()
        };
        assert_eq!(
            row.supported + row.unsupported + row.unresolved + row.inapplicable,
            row.facts_in
        );
        row.emit();
        return;
    }

    let omega_bytes = std::fs::read(&omega_psi_path).expect("read omega-produced .psi");
    let omega_artifact =
        CanonicalTerminalArtifact::from_bytes(&omega_bytes).expect("decode omega-produced .psi");
    let omega_fingerprints: Vec<_> = if let Some(evidence) = omega_artifact.published_evidence() {
        EvidenceSealValidator::validate_all_seals(
            omega_artifact.semantic_module(),
            &evidence.seals,
            false,
        )
        .expect("omega-produced PSIOEVD seals must pass independent validation");
        evidence.seals.iter().map(|seal| seal.fingerprint).collect()
    } else {
        Vec::new()
    };

    let omega_seals = omega_fingerprints.len();
    let matched = matched_seals(
        rust_evidence
            .seals
            .iter()
            .map(|seal| seal.fingerprint)
            .collect(),
        omega_fingerprints,
    );
    let missing = rust_seals - matched;
    let extra = omega_seals - matched;
    let total_items = matched + missing + extra;
    let row = FactTransportReportRow {
        implementation: "omega",
        boundary: "rust_vs_omega_self_host_parity",
        workload: "floor".to_string(),
        supported: matched,
        unsupported: 0,
        unresolved: missing + extra,
        inapplicable: 0,
        facts_in: total_items,
        preserved: matched,
        unexplained_loss: missing,
        silent_substitution: extra,
        ..Default::default()
    };
    assert_eq!(
        row.supported + row.unsupported + row.unresolved + row.inapplicable,
        row.facts_in
    );
    row.emit();

    if is_strict_mode() {
        assert_eq!(
            (missing, extra),
            (0, 0),
            "strict Rust/Omega seal agreement failed (rust={rust_seals}, omega={omega_seals}, matched={matched})"
        );
    }
}
