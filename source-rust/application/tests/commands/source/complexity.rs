// We test `omega source complexity` reports, interpreter schedule-1 work-meter
// agreement, `--compare` review gating, v2 external measurement verification, and
// `Optimizations::emit_report` native memory readback.
use platform_custody::temporary_directory::TemporaryDirectory;
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};

const FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/complexity/valid/traversal"
);

fn omega(project: &Path, options: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(project)
        .args(options)
        .arg("build.omg")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{options:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn inspect(machine: &str) -> String {
    omega(
        Path::new(FIXTURE),
        &["source", "complexity", "--machine", machine],
    )
}

fn ceiling(report: &str) -> u64 {
    report
        .split_once("(at maxima: ")
        .unwrap_or_else(|| panic!("{report}"))
        .1
        .split_once(')')
        .unwrap()
        .0
        .parse()
        .unwrap()
}

#[test]
fn reopened_psi_needs_no_source_or_checker_context() {
    let scratch = TemporaryDirectory::create("complexity-psi", false).unwrap();
    let file = scratch.path().join("search.psi");
    omega(
        Path::new(FIXTURE),
        &[
            "psi",
            "inspect",
            "--machine",
            "repeated",
            "--output",
            file.to_str().unwrap(),
        ],
    );
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&fs::read(file).unwrap()).unwrap();
    let module = artifact.semantic_module();
    let expected = inspect("repeated");
    assert_eq!(
        omega_source::complexity::report(module, None, None),
        expected
    );

    // Measure the opt-in consumer separately from publication and decoding.
    let started = std::time::Instant::now();
    for _ in 0..100 {
        std::hint::black_box(omega_source::complexity::report(module, None, None));
    }
    eprintln!(
        "100 reports over one published entry: {:?}",
        started.elapsed()
    );
}

#[test]
fn pair_visits_and_cross_machine_products_are_distinct() {
    let pairs = inspect("pairs");
    assert!(
        pairs.contains("120 unordered distinct index pairs"),
        "{pairs}"
    );
    assert!(ceiling(&pairs) > 120);
    assert!(!pairs.contains("repeated traversal"));
    let repeated = inspect("repeated");
    assert!(
        repeated.contains("arg1 × m1.arg2") && repeated.contains("512 visits"),
        "{repeated}"
    );
    for expected in ["repeated", "lookup", "search", "op "] {
        assert!(repeated.contains(expected), "{repeated}");
    }
    let single = inspect("single");
    assert!(
        !single.contains("repeated traversal") && single.contains("traversal"),
        "{single}"
    );
}

#[test]
fn inspection_and_analysis_share_the_publication_boundary() {
    let path = Path::new(FIXTURE).join("../../invalid/recursion/main.omg");
    let invoke = |arguments: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(arguments)
            .args(["--machine", "recurse"])
            .arg(&path)
            .stdin(Stdio::null())
            .output()
            .unwrap()
    };
    let inspection = invoke(&["psi", "inspect"]);
    let analysis = invoke(&["source", "complexity"]);
    assert_eq!(analysis.status, inspection.status);
    if inspection.status.success() {
        assert!(String::from_utf8_lossy(&analysis.stdout).contains("recursive call"));
    } else {
        assert!(analysis.stdout.is_empty());
        assert_eq!(analysis.stderr, inspection.stderr);
    }
}

#[test]
fn a_source_refusal_never_produces_a_partial_complexity_comparison() {
    let scratch = TemporaryDirectory::create("complexity-refusal", false).unwrap();
    let accepted = scratch.path().join("accepted.omg");
    let refused = scratch.path().join("refused.omg");
    fs::write(&accepted, "machine retained() -> i32 { 42 }").unwrap();
    fs::write(&refused, "machine retained() -> i32 { absent() }").unwrap();
    let invoke = |arguments: &[&str], roots: &[&Path]| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(arguments)
            .args(roots)
            .args(["--machine", "retained"])
            .stdin(Stdio::null())
            .output()
            .unwrap()
    };
    let inspection = invoke(&["psi", "inspect"], &[&refused]);
    assert_eq!(inspection.status.code(), Some(1), "{inspection:?}");
    assert!(!inspection.stderr.is_empty());
    assert!(invoke(&["psi", "inspect"], &[&accepted]).status.success());
    for result in [
        invoke(&["source", "complexity"], &[&refused]),
        invoke(
            &["source", "complexity", "--compare"],
            &[&refused, &accepted],
        ),
        invoke(
            &["source", "complexity", "--compare"],
            &[&accepted, &refused],
        ),
    ] {
        assert_eq!(result.status, inspection.status);
        assert_eq!(result.stderr, inspection.stderr);
        assert!(result.stdout.is_empty(), "{result:?}");
    }
}

#[test]
fn unknowns_stay_unknown_and_budgets_are_opt_in() {
    let wait = inspect("waiting");
    assert!(
        wait.contains("No finite response guarantee") && wait.contains("boundary"),
        "{wait}"
    );
    let foreign = inspect("missing");
    assert!(
        foreign.contains("missing foreign summary") && !foreign.contains("Work ceiling"),
        "{foreign}"
    );
    assert!(inspect("overflow").contains("logical work overflow"));
    let missing = inspect("borrowed");
    assert!(
        missing.contains("Unknown maximum") && !missing.contains("Work ceiling"),
        "{missing}"
    );
    let project = Path::new(FIXTURE);
    let exhausted = omega(project, &["source", "complexity", "--analysis-limit", "1"]);
    assert!(
        exhausted.contains("analysis limit exhausted") && !exhausted.contains("Work ceiling"),
        "{exhausted}"
    );
    let small = omega(project, &["source", "complexity", "--budget", "5"]);
    assert!(small.contains("overrun not established"), "{small}");
    let sufficient = omega(project, &["source", "complexity", "--budget", "100000"]);
    assert!(sufficient.contains("covered by ceiling"), "{sufficient}");
    assert!(!inspect("cleanup").contains("Budget"));
}

#[test]
fn failing_call_keeps_later_helper_without_claiming_a_total() {
    let scratch = TemporaryDirectory::create("partial-work", false).unwrap();
    let root = scratch.path();
    let fixture = Path::new(FIXTURE);
    fs::copy(fixture.join("build.omg"), root.join("build.omg")).unwrap();
    let definitions = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let (helper_definitions, _) = definitions.split_once("machine main()").unwrap();
    fs::write(
        root.join("main.omg"),
        format!("{helper_definitions}machine main() {{ missing(); pairs(16); }}\n"),
    )
    .unwrap();
    let report = omega(root, &["source", "complexity", "--budget", "999999"]);
    assert!(report.contains("missing foreign summary"), "{report}");
    assert!(
        report.contains("Partial evidence") && report.contains("::pairs["),
        "{report}"
    );
    assert!(
        report.contains(&format!("≤ {} units", ceiling(&inspect("pairs")))),
        "{report}"
    );
    assert!(!report.contains("Work ceiling") && !report.contains("covered by ceiling"));
    let helper_output = omega(root, &["source", "complexity", "--helper", "pairs"]);
    assert_eq!(ceiling(&helper_output), ceiling(&inspect("pairs")));
    let limited = omega(root, &["source", "complexity", "--analysis-limit", "1"]);
    assert!(!limited.contains("::pairs["), "{limited}");
}

fn compare(body: &str, exact: bool) -> u64 {
    let scratch = TemporaryDirectory::create("complexity", false).unwrap();
    let root = scratch.path();
    let fixture = Path::new(FIXTURE);
    fs::copy(fixture.join("build.omg"), root.join("build.omg")).unwrap();
    let definitions = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let (helper_definitions, _) = definitions.split_once("machine main()").unwrap();
    fs::write(
        root.join("main.omg"),
        format!("{helper_definitions}machine main() {{ {body} }}\n"),
    )
    .unwrap();
    measure(root, body, exact)
}

fn profile_psi(root: &Path) -> terminal_runtime::TerminalRuntimeObservation {
    omega(
        root,
        &[
            "build",
            "--emit-psi",
            "program.psi",
            "--target",
            "linux_x86_64",
        ],
    );
    let bytes = fs::read(root.join("program.psi")).unwrap();
    let contained = psi_authorization::admit_contained_interpretation(std::sync::Arc::new(
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap(),
    ))
    .unwrap();
    let measurement = build_model::contracts::EvaluationMeasurementIdentity::TerminalPsi {
        work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
        storage_schedule: build_model::contracts::TerminalStorageScheduleIdentity::CURRENT,
    };
    let limits = build_model::contracts::BuildEvaluationSponsorLimits::new(
        u64::MAX,
        1,
        1,
        1,
        1 << 22,
        256 << 20,
        1 << 22,
        256 << 20,
    )
    .unwrap();
    let sponsor =
        build_model::accounting::BuildEvaluationSponsor::new_with_measurement(limits, measurement)
            .unwrap();
    let account = sponsor
        .begin_invocation(sponsor.measurement(), u64::MAX)
        .unwrap();
    let target = "linux_x86_64";
    terminal_runtime::retained_image::execute_profiled(
        terminal_runtime::TerminalRuntimeRequest {
            entry: None,
            filesystem: terminal_runtime::TerminalFilesystemDelegation::StandardStreamsOnly,
            native_services: terminal_runtime::TerminalNativeServiceDelegation::Unprovided,
            native_provider: None,
            x86_flags: None,
            cpu_features: None,
            memory_ordering:
                terminal_runtime::TerminalMemoryOrderingEnvironment::private_sequential(target),
            provider_proposal: None,
            artifact: contained.artifact(),
            target: Some(target),
            provisions: None,
            work_budget: u64::MAX,
            domain_exit: terminal_runtime::TerminalDomainExitDelegation::IsolatedContainingDomain,
            output_limits: Some(terminal_runtime::TerminalOutputLimits {
                stdout_bytes: 16 << 20,
                stderr_bytes: 16 << 20,
                combined_bytes: 32 << 20,
            }),
            standard_input: None,
            clock: Some(terminal_runtime::TerminalClockEnvironment::HostWithin {
                remaining_wait_nanoseconds: 60_000_000_000,
            }),
            program_launch: terminal_runtime::TerminalProgramLaunchDelegation::Unprovided,
            guest_arguments: Vec::new(),
            containment: Some(terminal_runtime::TerminalRuntimeContainment {
                artifact: &contained,
                account: &account,
            }),
        },
        None,
    )
    .unwrap()
}

fn measure(root: &Path, body: &str, exact: bool) -> u64 {
    let report = omega(root, &["source", "complexity"]);
    let ordinary = omega(root, &["run"]);
    assert!(!ordinary.contains("Advisory Psi"));
    let observation = profile_psi(root);
    assert!(
        matches!(
            observation.status,
            terminal_runtime::TerminalExecutionStatus::Complete(
                terminal_runtime::TerminalExecutionResult::Unit
            )
        ),
        "{body}: {:?}",
        observation.status
    );
    if body == "outer(4);" {
        assert!(!observation.branches.is_empty(), "{body}: no branch counts");
    }
    assert!(observation.work_usage.schedule().marker() == 1 && report.contains("schedule 1"));
    let measured = observation.work_usage.total_units();
    let maximum = ceiling(&report);
    eprintln!("{body} observed {measured}, ceiling {maximum}");
    assert!(
        measured <= maximum && (!exact || measured == maximum),
        "{body} observed {measured}, ceiling {maximum}\n{report}"
    );
    measured
}

#[test]
fn branch_cleanup_and_backedge_charges_match_the_meter() {
    let branch = inspect("branch");
    assert!(branch.contains("cleanup call"), "{branch}");
    compare("branch(false);", true);
    compare("clean_each(3);", true);
    compare("forward(0, 8);", true);
}

#[test]
fn scale_traversals_including_early_return() {
    for size in [0, 4, 16] {
        compare(&format!("pairs({size});"), false);
        let repeated = compare(&format!("repeated({size},{size});"), false);
        let single = compare(&format!("single({size},{size});"), false);
        if size == 16 {
            assert!(repeated > single);
        }
    }
}

#[test]
fn mutually_exclusive_calls_share_analysis_but_pay_for_execution() {
    let shared = Path::new(FIXTURE).with_file_name("shared");
    let report = |machine: &str| {
        omega(
            &shared,
            &[
                "source",
                "complexity",
                "--machine",
                machine,
                "--analysis-limit",
                "2000",
            ],
        )
    };
    let shallow = report("layer_8");
    let deep = report("layer_16");
    // Each layer pays for the branch, one call and its return. Both
    // alternative sites must be explored, but only one runs on any path.
    assert_eq!(ceiling(&shallow), 33);
    assert_eq!(ceiling(&deep), 65);

    // The shared leaf can itself contain a loop. Keep distinct attribution
    // until the display limit, then reuse only the context-matched cost.
    let scratch = TemporaryDirectory::create("shared-loop", false).unwrap();
    let root = scratch.path();
    fs::copy(shared.join("build.omg"), root.join("build.omg")).unwrap();
    let source = fs::read_to_string(shared.join("main.omg")).unwrap();
    let source = source.replace("{ flag }", "{ tick(3); flag }");
    fs::write(
        root.join("main.omg"),
        format!(
            "{source}\nmachine tick(count: u64) terminates by count {{
            transition count == 0 {{ true -> {{}}, false -> tick(count - 1) }}
        }}\n"
        ),
    )
    .unwrap();
    let traced = omega(root, &["source", "complexity", "--machine", "layer_16"]);
    assert!(traced.contains("further attribution omitted"), "{traced}");
    assert_eq!(ceiling(&traced), 90);
}

#[test]
fn escape_literals_have_a_fixed_inner_count_while_borrowed_lengths_vary() {
    let fixed = inspect("escape_lines");
    assert!(
        fixed.contains("fixed inner traversal")
            && fixed.contains("inner visit bound 2 per outer iteration"),
        "{fixed}"
    );
    assert!(!fixed.contains("repeated traversal"), "{fixed}");
    let variable = inspect("variable_copy");
    assert!(
        variable.contains("repeated traversal") && variable.contains("maximum unknown"),
        "{variable}"
    );
    assert!(!variable.contains("fixed inner"), "{variable}");
    let mixed = inspect("mixed_copies");
    assert!(
        mixed.contains("inner visit bound 1") && mixed.contains("inner visit bound 4"),
        "{mixed}"
    );
    let changing = inspect("changing_copy");
    assert!(
        changing.contains("Unknown: changing byte length on loop backedge")
            && !changing.contains("Work ceiling"),
        "{changing}"
    );
    compare("mixed_copies(3);", false);
    let small = compare("escape_lines(4);", false);
    let medium = compare("escape_lines(8);", false);
    let large = compare("escape_lines(16);", false);
    assert_eq!(large - medium, 2 * (medium - small));
}

#[test]
fn compare_roots_requires_complete_matching_evidence() {
    let fixture = Path::new(FIXTURE);
    let same = omega(
        fixture,
        &[
            "source",
            "complexity",
            "--compare",
            "build.omg",
            "--machine",
            "repeated",
        ],
    );
    assert!(same.contains("Unchanged advisory evidence"), "{same}");
    let header_lines: Vec<&str> = same.lines().take(6).collect();
    assert_eq!(header_lines[0], "format\tomega-complexity-measurements-v2");
    assert!(header_lines[1].starts_with("target\t"), "{same}");
    assert!(header_lines[2].starts_with("compiler\t"), "{same}");
    assert!(
        header_lines[3].starts_with("selection\tentry\t") && header_lines[3].contains("repeated["),
        "{same}"
    );
    assert!(header_lines[4].starts_with("psi\t"), "{same}");
    assert!(header_lines[5].starts_with("optimizations\t"), "{same}");
    let scratch = TemporaryDirectory::create("compare-roots", false).unwrap();
    let root = scratch.path();
    fs::copy(fixture.join("build.omg"), root.join("build.omg")).unwrap();
    let source = fs::read_to_string(fixture.join("main.omg")).unwrap();
    fs::write(
        root.join("main.omg"),
        source.replace("owners <= 32", "owners <= 64"),
    )
    .unwrap();
    for (machine, reason) in [
        ("repeated", "work ceiling increased"),
        ("missing", "incomplete analysis"),
        ("computed", "incomplete analysis"),
        ("projected", "incomplete analysis"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(root)
            .args(["source", "complexity", "--machine", machine, "--compare"])
            .arg(fixture.join("build.omg"))
            .arg("build.omg")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(1),
            "{text} {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            text.contains(&format!("Review required · {reason}")),
            "{text}"
        );
        assert_eq!(text.matches("Advisory Psi").count(), 2, "{text}");
    }
}

#[test]
fn external_measurements_enforce_v2_identity_and_binary_verification() {
    const COLUMNS: &str = "case\tn\ta1_ns\tb1_ns\tb2_ns\ta2_ns\ta_cycles\tb_cycles\ta_ref_ns\tb_ref_ns\taa1_ns\taa2_ns";
    const STABLE_ROW: &str = "steady\t32\t20000\t20000\t20000\t20000\t90\t90\t50\t50\t20000\t20000";

    let fixture = Path::new(FIXTURE);
    let scratch = TemporaryDirectory::create("complexity-measurements", false).unwrap();
    let baseline_binary = scratch.path().join("baseline.bin");
    let candidate_binary = scratch.path().join("candidate.bin");
    let altered_binary = scratch.path().join("altered.bin");
    // Cross the reader's chunk boundary with a distinct final byte.
    let mut baseline_bytes = [0x51; 64 * 1024 + 1];
    baseline_bytes[64 * 1024] = 0x72;
    fs::write(&baseline_binary, baseline_bytes).unwrap();
    fs::write(&candidate_binary, b"omega-candidate-binary-bytes").unwrap();
    fs::write(&altered_binary, b"omega-altered-binary-bytes").unwrap();
    let baseline_digest = wire::crypto::blake3::hash(&baseline_bytes)
        .to_hex()
        .as_str()
        .to_owned();
    let candidate_digest = wire::crypto::blake3::hash(b"omega-candidate-binary-bytes")
        .to_hex()
        .as_str()
        .to_owned();

    let run_compare = |current_directory: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(current_directory)
            .args(["source", "complexity"])
            .args(args)
            .stdin(Stdio::null())
            .output()
            .unwrap()
    };

    let base_output = omega(
        fixture,
        &[
            "source",
            "complexity",
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
        ],
    );
    let base_header: Vec<&str> = base_output.lines().take(6).collect();
    assert_eq!(base_header[0], "format\tomega-complexity-measurements-v2");
    assert_eq!(base_header[1], "target\tlinux_x86_64");
    assert!(base_header[2].starts_with("compiler\t"), "{base_output}");
    assert!(
        base_header[3].starts_with("selection\tentry\t"),
        "{base_output}"
    );
    assert!(base_header[4].starts_with("psi\t"), "{base_output}");
    assert!(
        base_header[5].starts_with("optimizations\t"),
        "{base_output}"
    );

    let write_tsv = |file_name: &str, header_block: &str, body_lines: &str| {
        let path = scratch.path().join(file_name);
        fs::write(&path, format!("{header_block}\n{body_lines}\n")).unwrap();
        path
    };

    let valid_body = format!(
        "binaries\t{baseline_digest}\t{candidate_digest}\ndeclared_hardware\tx86_64 8-core 32GiB\ndeclared_environment\tlinux 6.8 performance governor\n{COLUMNS}\n{STABLE_ROW}"
    );
    let valid_tsv = write_tsv("valid.tsv", &base_header.join("\n"), &valid_body);

    // Unverified binary mode succeeds and explicitly labels binaries and host metadata unverified.
    let unverified = run_compare(
        fixture,
        &[
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
            "--measurements",
            valid_tsv.to_str().unwrap(),
            "build.omg",
        ],
    );
    let unverified_stdout = String::from_utf8(unverified.stdout).unwrap();
    assert_eq!(
        unverified.status.code(),
        Some(0),
        "{unverified_stdout} {}",
        String::from_utf8_lossy(&unverified.stderr)
    );
    assert!(
        unverified_stdout.contains(
            "Native binaries: producer-declared (unverified; pass --baseline-binary and --candidate-binary to verify)"
        ),
        "{unverified_stdout}"
    );
    assert!(
        unverified_stdout.contains("Producer-declared metadata (unverified by Omega):"),
        "{unverified_stdout}"
    );
    assert!(
        unverified_stdout.contains("hardware: x86_64 8-core 32GiB")
            && unverified_stdout.contains("environment: linux 6.8 performance governor"),
        "{unverified_stdout}"
    );
    assert!(
        unverified_stdout.contains("Unchanged advisory evidence"),
        "{unverified_stdout}"
    );

    // Verified binary mode passes when real files match declared BLAKE3 digests.
    let verified = run_compare(
        fixture,
        &[
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
            "--measurements",
            valid_tsv.to_str().unwrap(),
            "--baseline-binary",
            baseline_binary.to_str().unwrap(),
            "--candidate-binary",
            candidate_binary.to_str().unwrap(),
            "build.omg",
        ],
    );
    let verified_stdout = String::from_utf8(verified.stdout).unwrap();
    assert_eq!(
        verified.status.code(),
        Some(0),
        "{verified_stdout} {}",
        String::from_utf8_lossy(&verified.stderr)
    );
    assert!(
        verified_stdout.contains("Native binaries: verified (BLAKE3 matched supplied files)"),
        "{verified_stdout}"
    );

    let oversized_tsv = scratch.path().join("oversized.tsv");
    fs::File::create(&oversized_tsv)
        .unwrap()
        .set_len(4 * 1024 * 1024 + 1)
        .unwrap();
    let refused = run_compare(
        fixture,
        &[
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
            "--measurements",
            oversized_tsv.to_str().unwrap(),
            "build.omg",
        ],
    );
    let error = String::from_utf8(refused.stderr).unwrap();
    assert_eq!(refused.status.code(), Some(1), "{error}");
    assert!(error.contains("measurement file exceeds 4 MiB"), "{error}");

    let oversized_binary = scratch.path().join("oversized.bin");
    fs::File::create(&oversized_binary)
        .unwrap()
        .set_len(512 * 1024 * 1024 + 1)
        .unwrap();
    for (base_file, cand_file, expected_error) in [
        (
            baseline_binary.as_path(),
            oversized_binary.as_path(),
            "exceeds 512 MiB",
        ),
        (
            altered_binary.as_path(),
            candidate_binary.as_path(),
            "baseline native binary BLAKE3 digest differs",
        ),
        (
            baseline_binary.as_path(),
            altered_binary.as_path(),
            "candidate native binary BLAKE3 digest differs",
        ),
    ] {
        let output = run_compare(
            fixture,
            &[
                "--target",
                "linux_x86_64",
                "--compare",
                "build.omg",
                "--measurements",
                valid_tsv.to_str().unwrap(),
                "--baseline-binary",
                base_file.to_str().unwrap(),
                "--candidate-binary",
                cand_file.to_str().unwrap(),
                "build.omg",
            ],
        );
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(1), "{stderr}");
        assert!(stderr.contains(expected_error), "{stderr}");
    }

    // Legacy v1 `pair\t` header is rejected.
    let psi_fields: Vec<&str> = base_header[4].split('\t').collect();
    let legacy_tsv = write_tsv(
        "legacy.tsv",
        &format!("pair\tlinux_x86_64\t{}\t{}", psi_fields[1], psi_fields[2]),
        &format!("{COLUMNS}\n{STABLE_ROW}"),
    );
    let legacy_result = run_compare(
        fixture,
        &[
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
            "--measurements",
            legacy_tsv.to_str().unwrap(),
            "build.omg",
        ],
    );
    let legacy_stderr = String::from_utf8(legacy_result.stderr).unwrap();
    assert_eq!(legacy_result.status.code(), Some(1), "{legacy_stderr}");
    assert!(
        legacy_stderr.contains("legacy pair header")
            && legacy_stderr.contains("omega-complexity-measurements-v2"),
        "{legacy_stderr}"
    );

    // Target mismatch is rejected.
    let target_mismatch = run_compare(
        fixture,
        &[
            "--target",
            "linux_arm64",
            "--compare",
            "build.omg",
            "--measurements",
            valid_tsv.to_str().unwrap(),
            "build.omg",
        ],
    );
    let target_stderr = String::from_utf8(target_mismatch.stderr).unwrap();
    assert_eq!(target_mismatch.status.code(), Some(1), "{target_stderr}");
    assert!(target_stderr.contains("target"), "{target_stderr}");

    // Compiler identity mismatch and Psi fingerprint mismatch are rejected.
    let mut bad_compiler_header = base_header.clone();
    let fake_compiler_line = format!("compiler\t{}\t0.0.0\tbad", "f".repeat(64));
    bad_compiler_header[2] = &fake_compiler_line;
    let bad_compiler_tsv = write_tsv(
        "bad_compiler.tsv",
        &bad_compiler_header.join("\n"),
        &valid_body,
    );
    let bad_compiler_result = run_compare(
        fixture,
        &[
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
            "--measurements",
            bad_compiler_tsv.to_str().unwrap(),
            "build.omg",
        ],
    );
    let bad_compiler_stderr = String::from_utf8(bad_compiler_result.stderr).unwrap();
    assert_eq!(
        bad_compiler_result.status.code(),
        Some(1),
        "{bad_compiler_stderr}"
    );
    assert!(
        bad_compiler_stderr.contains("compiler"),
        "{bad_compiler_stderr}"
    );

    let mut bad_psi_header = base_header.clone();
    let fake_psi_line = format!("psi\t{}\t{}", "e".repeat(64), "d".repeat(64));
    bad_psi_header[4] = &fake_psi_line;
    let bad_psi_tsv = write_tsv("bad_psi.tsv", &bad_psi_header.join("\n"), &valid_body);
    let bad_psi_result = run_compare(
        fixture,
        &[
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
            "--measurements",
            bad_psi_tsv.to_str().unwrap(),
            "build.omg",
        ],
    );
    let bad_psi_stderr = String::from_utf8(bad_psi_result.stderr).unwrap();
    assert_eq!(bad_psi_result.status.code(), Some(1), "{bad_psi_stderr}");
    assert!(bad_psi_stderr.contains("Psi"), "{bad_psi_stderr}");

    // Helper selection mismatches (entry vs --helper, and --helper pairs vs --helper repeated)
    // are rejected even though before_psi_fp == after_psi_fp on the identical published module.
    let entry_vs_helper = run_compare(
        fixture,
        &[
            "--target",
            "linux_x86_64",
            "--helper",
            "pairs",
            "--compare",
            "build.omg",
            "--measurements",
            valid_tsv.to_str().unwrap(),
            "build.omg",
        ],
    );
    let entry_vs_helper_stderr = String::from_utf8(entry_vs_helper.stderr).unwrap();
    assert_eq!(
        entry_vs_helper.status.code(),
        Some(1),
        "{entry_vs_helper_stderr}"
    );
    assert!(
        entry_vs_helper_stderr.contains("entry or helper"),
        "{entry_vs_helper_stderr}"
    );

    let pairs_output = omega(
        fixture,
        &[
            "source",
            "complexity",
            "--target",
            "linux_x86_64",
            "--helper",
            "pairs",
            "--compare",
            "build.omg",
        ],
    );
    let pairs_header: Vec<&str> = pairs_output.lines().take(6).collect();
    assert!(
        pairs_header[3].starts_with("selection\thelper\t") && pairs_header[3].contains("pairs["),
        "{pairs_output}"
    );
    assert_eq!(
        pairs_header[4], base_header[4],
        "same published module has identical Psi fingerprints"
    );
    let pairs_tsv = write_tsv("pairs.tsv", &pairs_header.join("\n"), &valid_body);
    let helper_a_vs_b = run_compare(
        fixture,
        &[
            "--target",
            "linux_x86_64",
            "--helper",
            "repeated",
            "--compare",
            "build.omg",
            "--measurements",
            pairs_tsv.to_str().unwrap(),
            "build.omg",
        ],
    );
    let helper_a_vs_b_stderr = String::from_utf8(helper_a_vs_b.stderr).unwrap();
    assert_eq!(
        helper_a_vs_b.status.code(),
        Some(1),
        "{helper_a_vs_b_stderr}"
    );
    assert!(
        helper_a_vs_b_stderr.contains("entry or helper"),
        "{helper_a_vs_b_stderr}"
    );

    // Effective optimization configuration mismatch is caught even when Psi fingerprints match!
    let optimization_root = scratch.path().join("opt-candidate");
    fs::create_dir(&optimization_root).unwrap();
    let original_build = fs::read_to_string(fixture.join("build.omg")).unwrap();
    let optimized_build = original_build.replace(
        "builder.product = BuildProduct::Application { name: \"complexity\" };",
        "builder.product = BuildProduct::Application { name: \"complexity\" };\n    Optimizations::enable(@mutable builder.optimizations, Optimization::X86ElideFallthroughJumps);",
    );
    fs::write(optimization_root.join("build.omg"), optimized_build).unwrap();
    fs::copy(fixture.join("main.omg"), optimization_root.join("main.omg")).unwrap();

    let optimization_compare = run_compare(
        &optimization_root,
        &[
            "--target",
            "linux_x86_64",
            "--compare",
            fixture.join("build.omg").to_str().unwrap(),
            "build.omg",
        ],
    );
    let optimization_stdout = String::from_utf8(optimization_compare.stdout).unwrap();
    assert_eq!(
        optimization_compare.status.code(),
        Some(0),
        "{optimization_stdout} {}",
        String::from_utf8_lossy(&optimization_compare.stderr)
    );
    let optimization_header: Vec<&str> = optimization_stdout.lines().take(6).collect();
    assert_ne!(
        optimization_header[5], base_header[5],
        "effective optimization selection identity must reflect optimization configuration changes"
    );

    let mut optimization_mismatch_header = optimization_header.clone();
    optimization_mismatch_header[5] = base_header[5];
    let optimization_mismatch_tsv = write_tsv(
        "opt_mismatch.tsv",
        &optimization_mismatch_header.join("\n"),
        &valid_body,
    );
    let optimization_mismatch = run_compare(
        &optimization_root,
        &[
            "--target",
            "linux_x86_64",
            "--compare",
            fixture.join("build.omg").to_str().unwrap(),
            "--measurements",
            optimization_mismatch_tsv.to_str().unwrap(),
            "build.omg",
        ],
    );
    let optimization_mismatch_stderr = String::from_utf8(optimization_mismatch.stderr).unwrap();
    assert_eq!(
        optimization_mismatch.status.code(),
        Some(1),
        "{optimization_mismatch_stderr}"
    );
    assert!(
        optimization_mismatch_stderr.contains("effective optimization configuration differs"),
        "{optimization_mismatch_stderr}"
    );

    // Malformed / all-zero binary digest and invalid producer-declared metadata are rejected.
    let zero_digest = "0".repeat(64);
    for (file_name, bad_body, expected_error) in [
        (
            "zero_bin.tsv",
            format!(
                "binaries\t{zero_digest}\t{candidate_digest}\ndeclared_hardware\tcpu\ndeclared_environment\tenv\n{COLUMNS}\n{STABLE_ROW}"
            ),
            "non-zero",
        ),
        (
            "empty_hw.tsv",
            format!(
                "binaries\t{baseline_digest}\t{candidate_digest}\ndeclared_hardware\t\ndeclared_environment\tenv\n{COLUMNS}\n{STABLE_ROW}"
            ),
            "declared_hardware",
        ),
        (
            "ctrl_env.tsv",
            format!(
                "binaries\t{baseline_digest}\t{candidate_digest}\ndeclared_hardware\tcpu\ndeclared_environment\tenv\textra\n{COLUMNS}\n{STABLE_ROW}"
            ),
            "control characters",
        ),
    ] {
        let bad_tsv = write_tsv(file_name, &base_header.join("\n"), &bad_body);
        let result = run_compare(
            fixture,
            &[
                "--target",
                "linux_x86_64",
                "--compare",
                "build.omg",
                "--measurements",
                bad_tsv.to_str().unwrap(),
                "build.omg",
            ],
        );
        let stderr = String::from_utf8(result.stderr).unwrap();
        assert_eq!(result.status.code(), Some(1), "{file_name}: {stderr}");
        assert!(
            stderr.contains(expected_error),
            "{file_name}: expected `{expected_error}` in `{stderr}`"
        );
    }

    // Unpaired --baseline-binary exits 64 before compilation.
    let unpaired = run_compare(
        fixture,
        &[
            "--compare",
            "build.omg",
            "--measurements",
            valid_tsv.to_str().unwrap(),
            "--baseline-binary",
            baseline_binary.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert_eq!(unpaired.status.code(), Some(64));
}

#[test]
fn incomplete_self_comparisons_never_clear_review() {
    let assert_incomplete_self_compare =
        |project: &Path, extra_arguments: &[&str], expected_marker: &str| {
            let output = Command::new(env!("CARGO_BIN_EXE_omega"))
                .current_dir(project)
                .args(["source", "complexity"])
                .args(extra_arguments)
                .args(["--compare", "build.omg", "build.omg"])
                .stdin(Stdio::null())
                .output()
                .unwrap();
            let text = String::from_utf8(output.stdout).unwrap();
            assert_eq!(
                output.status.code(),
                Some(1),
                "{extra_arguments:?}: {text} {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(
                text.contains("Review required · incomplete analysis"),
                "{extra_arguments:?}: {text}"
            );
            assert!(
                text.contains(expected_marker),
                "{extra_arguments:?}: expected {expected_marker:?} in {text}"
            );
            assert_eq!(text.matches("Advisory Psi").count(), 2, "{text}");
        };

    let fixture = Path::new(FIXTURE);
    for (machine, expected_marker) in [
        ("waiting", "No finite response guarantee"),
        ("overflow", "logical work overflow"),
        ("changing_copy", "changing byte length on loop backedge"),
    ] {
        assert_incomplete_self_compare(fixture, &["--machine", machine], expected_marker);
    }

    // Exhausted --analysis-limit on a valid entry must never clear review.
    assert_incomplete_self_compare(
        fixture,
        &["--analysis-limit", "1"],
        "analysis limit exhausted",
    );

    // Truncated attribution must never clear review even when both numeric ceilings match.
    let shared = Path::new(FIXTURE).with_file_name("shared");
    let truncated_scratch = TemporaryDirectory::create("compare-truncated", false).unwrap();
    let truncated_root = truncated_scratch.path();
    fs::copy(shared.join("build.omg"), truncated_root.join("build.omg")).unwrap();
    let shared_source = fs::read_to_string(shared.join("main.omg")).unwrap();
    let shared_source = shared_source.replace("{ flag }", "{ tick(3); flag }");
    fs::write(
        truncated_root.join("main.omg"),
        format!(
            "{shared_source}\nmachine tick(count: u64) terminates by count {{
            transition count == 0 {{ true -> {{}}, false -> tick(count - 1) }}
        }}\n"
        ),
    )
    .unwrap();
    assert_incomplete_self_compare(
        truncated_root,
        &["--machine", "layer_16"],
        "further attribution omitted",
    );

    // A library/package root with no executable entry and no --machine must never clear review.
    let library_scratch = TemporaryDirectory::create("compare-library-entry", false).unwrap();
    let library_root = library_scratch.path();
    fs::write(
        library_root.join("build.omg"),
        "use lib.omg as lib;\nmachine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"library_only\" };\n}\n",
    )
    .unwrap();
    fs::write(
        library_root.join("lib.omg"),
        "machine helper(value: u64) -> u64 {\n    value\n}\n",
    )
    .unwrap();
    assert_incomplete_self_compare(
        library_root,
        &[],
        "Unknown: no executable entry. Select --machine.",
    );
}

#[test]
fn comparison_follows_length_inputs_across_calls() {
    let records = inspect("rotate");
    assert!(
        records.contains("Symbolic work") && !records.contains("Comparison incomplete"),
        "{records}"
    );
    let fixture = Path::new(FIXTURE);
    let definitions = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let (helper_definitions, _) = definitions.split_once("machine main()").unwrap();
    let baseline = TemporaryDirectory::create("independent-lengths", false).unwrap();
    let current = TemporaryDirectory::create("repeated-length", false).unwrap();
    let before = baseline.path();
    let after = current.path();
    for (root, second, work) in [(before, "second", 398), (after, "first", 2318)] {
        let body = r#"runner("1234567890123456", "a");"#;
        let helper_definitions = helper_definitions.replace(
            "search_each(first.length, second.length)",
            &format!("search_each(first.length, {second}.length)"),
        );
        fs::copy(fixture.join("build.omg"), root.join("build.omg")).unwrap();
        fs::write(
            root.join("main.omg"),
            format!("{helper_definitions}machine main() {{ {body} }}"),
        )
        .unwrap();
        assert_eq!(measure(root, body, false), work);
    }
    for (base, head, machine, status) in [
        (before, before, "runner", 0),
        (before, after, "runner", 1),
        (after, before, "runner", 1),
        (before, after, "forwarded", 1),
        (before, after, "main", 1),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(head)
            .args(["source", "complexity", "--machine", machine, "--compare"])
            .arg(base.join("build.omg"))
            .arg("build.omg")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(status),
            "{text} {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let expected = match (machine, status) {
            (_, 0) => "Unchanged advisory evidence",
            ("main", _) => "work ceiling increased",
            _ => "entry, attribution or expression changed",
        };
        assert!(text.contains(expected), "{text}");
        if machine == "forwarded" {
            assert!(
                text.contains("length(view2) × length(view1)")
                    && text.contains("length(view2) × length(view2)"),
                "{text}"
            );
        }
    }
}

#[test]
fn innermost_site_counts_all_enclosing_traversals() {
    let report = inspect("nested_driver");
    assert!(
        report.contains("4 × 3 × 2") && report.contains("maximum 24 visits per site"),
        "{report}"
    );
    assert_eq!(compare("outer(4);", true), 552);
    let pairs = inspect("repeated_pairs");
    assert!(
        pairs.contains("arg1 × choose(16, 2)")
            && pairs.contains("maximum 360 visits to unordered distinct index pairs"),
        "{pairs}"
    );
    compare("repeated_pairs(3);", false);
}

#[test]
fn deep_shared_calls_keep_a_single_budget_and_a_hard_nesting_limit() {
    use std::fmt::Write;
    let scratch = TemporaryDirectory::create("bounded-nesting", false).unwrap();
    let root = scratch.path();
    fs::copy(Path::new(FIXTURE).join("build.omg"), root.join("build.omg")).unwrap();
    let mut source = String::from("machine layer_0(flag: bool8) -> bool8 { flag }\n");
    for depth in 1..=192 {
        let previous = depth - 1;
        writeln!(source,"machine layer_{depth}(flag: bool8) -> bool8 {{ transition flag {{ true -> layer_{previous}(!flag), _ -> layer_{previous}(flag) }} }}").unwrap();
    }
    source.push_str("machine main() { _ = layer_192(false); }\n");
    fs::write(root.join("main.omg"), source).unwrap();
    let report = |depth, limit| {
        omega(
            root,
            &[
                "source",
                "complexity",
                "--machine",
                &format!("layer_{depth}"),
                "--analysis-limit",
                limit,
            ],
        )
    };
    for depth in [32, 64, 128] {
        let result = report(depth, "6000");
        assert_eq!(ceiling(&result), 4 * depth + 1);
    }
    let low = report(128, "4600");
    assert!(
        low.contains("analysis limit exhausted") && !low.contains("Work ceiling"),
        "{low}"
    );
    let deep = report(192, "2000000");
    assert!(
        deep.contains("analysis nesting limit exhausted") && !deep.contains("Work ceiling"),
        "{deep}"
    );
}

#[test]
fn native_readback_is_opt_in_and_target_scoped() {
    let scratch = TemporaryDirectory::create("memory-stats", false).unwrap();
    let project = scratch.path().join("project");
    fs::create_dir(&project).unwrap();
    let fixture = Path::new(FIXTURE);
    let base_build = fs::read_to_string(fixture.join("build.omg")).unwrap();
    let report_build = base_build.replace(
        "Build::bind(builder, windows_x86_64::ProgramEntry",
        "Optimizations::emit_report(@mutable builder.optimizations);\n    Build::bind(builder, windows_x86_64::ProgramEntry",
    );
    fs::write(project.join("build.omg"), &base_build).unwrap();
    fs::write(project.join("build_report.omg"), &report_build).unwrap();
    fs::copy(fixture.join("main.omg"), project.join("main.omg")).unwrap();
    let build = |target: &str, manifest: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&project)
            .args(["build", "--target", target, "--build-dir"])
            .arg(scratch.path().join(format!("{target}-{manifest}")))
            .arg(manifest)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let text = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{text}");
        text
    };
    assert!(!build("macos_arm64", "build.omg").contains("native-memory"));
    let text = build("macos_arm64", "build_report.omg");
    for marker in [
        "native-memory artifact=",
        "entry-stack known_bytes=",
        "peak_path=m",
        "largest_slot_bytes=",
        "store_count=",
        "distinct_bytes=",
    ] {
        assert!(text.contains(marker), "{marker} absent in {text}");
    }
    let other = build("linux_x86_64", "build_report.omg");
    assert!(
        other.contains("transfer widths unavailable") && !other.contains("store_count="),
        "{other}"
    );
}

#[test]
fn branch_counts_are_local_to_the_executing_machine() {
    let scratch = TemporaryDirectory::create("branch-visits", false).unwrap();
    let root = scratch.path();
    fs::copy(Path::new(FIXTURE).join("build.omg"), root.join("build.omg")).unwrap();
    let mut source = String::new();
    for name in ["first", "second", "unused"] {
        source.push_str(&format!("machine {name}(n: u64) terminates by n {{ transition n == 0 {{ true -> {{}}, false -> {name}(n - 1) }} }}\n"));
    }
    source.push_str("machine main() { first(2); second(3); }\n");
    fs::write(root.join("main.omg"), source).unwrap();
    let observation = profile_psi(root);
    let mut counts = observation
        .branches
        .iter()
        .filter(|branch| branch.executions > 0)
        .map(|branch| branch.executions)
        .collect::<Vec<_>>();
    counts.sort_unstable();
    assert_eq!(counts, [1, 1, 2, 3], "{:?}", observation.branches);
}
