// We test `omega source complexity` reports, interpreter schedule-1 work-meter agreement,
// `--compare` review gating, v2 external measurement verification, and `Optimizations::emit_report`
// native memory readback.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};

fn traversal_fixture() -> PathBuf {
    project::fixture_directory("complexity/valid/traversal")
}

fn omega_stdout(project_directory: &Path, options: &[&str]) -> String {
    let arguments = [options, &["build.omg"]].concat();
    let output = project::omega(project_directory, &arguments);
    project::assert_output_succeeds(&output, &format!("{options:?}"));
    String::from_utf8(output.stdout).unwrap()
}

fn inspect(machine_name: &str) -> String {
    omega_stdout(
        &traversal_fixture(),
        &["source", "complexity", "--machine", machine_name],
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

fn stage_traversal_with_main(case_name: &str, main_body: &str) -> TemporaryDirectory {
    let fixture = traversal_fixture();
    let build_source = fs::read_to_string(fixture.join("build.omg")).unwrap();
    let definitions = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let (helpers, _) = definitions.split_once("machine main()").unwrap();
    project::stage(
        case_name,
        &[
            ("build.omg", &build_source),
            (
                "main.omg",
                &format!("{helpers}machine main() {{ {main_body} }}\n"),
            ),
        ],
    )
}

fn stage_shared_loop_fixture(case_name: &str) -> TemporaryDirectory {
    let shared_fixture = traversal_fixture().with_file_name("shared");
    let build_source = fs::read_to_string(shared_fixture.join("build.omg")).unwrap();
    let source = fs::read_to_string(shared_fixture.join("main.omg"))
        .unwrap()
        .replace("{ flag }", "{ tick(3); flag }");
    let looped_source = format!(
        "{source}\nmachine tick(count: u64) terminates by count {{\n\
            transition count == 0 {{ true -> {{}}, false -> tick(count - 1) }}\n\
        }}\n"
    );
    project::stage(
        case_name,
        &[("build.omg", &build_source), ("main.omg", &looped_source)],
    )
}

fn assert_v2_header(output: &str, expected_target: Option<&str>) -> Vec<String> {
    let header: Vec<String> = output.lines().take(6).map(str::to_owned).collect();
    assert_eq!(header[0], "format\tomega-complexity-measurements-v2");
    match expected_target {
        Some(target_name) => assert_eq!(header[1], format!("target\t{target_name}")),
        None => assert!(header[1].starts_with("target\t"), "{output}"),
    }
    for (index, prefix) in [
        (2, "compiler\t"),
        (3, "selection\t"),
        (4, "psi\t"),
        (5, "optimizations\t"),
    ] {
        assert!(header[index].starts_with(prefix), "{output}");
    }
    header
}

fn profile_psi(root: &Path) -> terminal_runtime::TerminalRuntimeObservation {
    omega_stdout(
        root,
        &[
            "build",
            "--emit-psi",
            "program.psi",
            "--target",
            "linux_x86_64",
        ],
    );
    let psi_bytes = fs::read(root.join("program.psi")).unwrap();
    let contained = psi_authorization::admit_contained_interpretation(std::sync::Arc::new(
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&psi_bytes).unwrap(),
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
    let target_name = "linux_x86_64";
    terminal_runtime::retained_image::execute_profiled(
        terminal_runtime::TerminalRuntimeRequest {
            entry: None,
            filesystem: terminal_runtime::TerminalFilesystemDelegation::StandardStreamsOnly,
            native_services: terminal_runtime::TerminalNativeServiceDelegation::Unprovided,
            native_provider: None,
            x86_flags: None,
            cpu_features: None,
            memory_ordering:
                terminal_runtime::TerminalMemoryOrderingEnvironment::private_sequential(target_name),
            provider_proposal: None,
            artifact: contained.artifact(),
            target: Some(target_name),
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
    let report = omega_stdout(root, &["source", "complexity"]);
    assert!(!omega_stdout(root, &["run"]).contains("Advisory Psi"));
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

fn compare_body(body: &str, exact: bool) -> u64 {
    let scratch_directory = stage_traversal_with_main("complexity", body);
    measure(scratch_directory.path(), body, exact)
}

#[test]
fn reopened_psi_needs_no_source_or_checker_context() {
    let scratch_directory = project::stage("complexity-psi", &[]);
    let psi_file = scratch_directory.path().join("search.psi");
    omega_stdout(
        &traversal_fixture(),
        &[
            "psi",
            "inspect",
            "--machine",
            "repeated",
            "--output",
            psi_file.to_str().unwrap(),
        ],
    );
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&fs::read(psi_file).unwrap())
            .unwrap();
    let module = artifact.semantic_module();
    assert_eq!(
        omega_source::complexity::report(module, None, None),
        inspect("repeated")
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
        pairs.contains("120 unordered distinct index pairs")
            && !pairs.contains("repeated traversal"),
        "{pairs}"
    );
    assert!(ceiling(&pairs) > 120);

    let repeated = inspect("repeated");
    for expected in [
        "arg1 × m1.arg2",
        "512 visits",
        "repeated",
        "lookup",
        "search",
        "op ",
    ] {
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
    let recursion_fixture = traversal_fixture().join("../../invalid/recursion/main.omg");
    let recursion_text = recursion_fixture.to_str().unwrap();
    let run_with = |subcommand: &[&str]| {
        project::omega(
            project::repository_root(),
            &[subcommand, &["--machine", "recurse", recursion_text]].concat(),
        )
    };
    let inspection = run_with(&["psi", "inspect"]);
    let analysis = run_with(&["source", "complexity"]);
    assert_eq!(analysis.status, inspection.status);
    if inspection.status.success() {
        assert!(String::from_utf8_lossy(&analysis.stdout).contains("recursive call"));
    } else {
        assert!(analysis.stdout.is_empty() && analysis.stderr == inspection.stderr);
    }
}

#[test]
fn a_source_refusal_never_produces_a_partial_complexity_comparison() {
    let scratch_directory = project::stage(
        "complexity-refusal",
        &[
            ("accepted.omg", "machine retained() -> i32 { 42 }"),
            ("refused.omg", "machine retained() -> i32 { absent() }"),
        ],
    );
    let root = scratch_directory.path();
    let invoke = |arguments: &[&str]| {
        project::omega(root, &[arguments, &["--machine", "retained"]].concat())
    };
    let inspection = invoke(&["psi", "inspect", "refused.omg"]);
    assert_eq!(inspection.status.code(), Some(1), "{inspection:?}");
    assert!(!inspection.stderr.is_empty());
    assert!(invoke(&["psi", "inspect", "accepted.omg"]).status.success());

    for arguments in [
        &["source", "complexity", "refused.omg"][..],
        &[
            "source",
            "complexity",
            "--compare",
            "refused.omg",
            "accepted.omg",
        ],
        &[
            "source",
            "complexity",
            "--compare",
            "accepted.omg",
            "refused.omg",
        ],
    ] {
        let output = invoke(arguments);
        assert_eq!(output.status, inspection.status);
        assert_eq!(output.stderr, inspection.stderr);
        assert!(output.stdout.is_empty(), "{output:?}");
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
    let borrowed = inspect("borrowed");
    assert!(
        borrowed.contains("Unknown maximum") && !borrowed.contains("Work ceiling"),
        "{borrowed}"
    );

    let fixture = traversal_fixture();
    let exhausted = omega_stdout(&fixture, &["source", "complexity", "--analysis-limit", "1"]);
    assert!(
        exhausted.contains("analysis limit exhausted") && !exhausted.contains("Work ceiling"),
        "{exhausted}"
    );
    let small = omega_stdout(&fixture, &["source", "complexity", "--budget", "5"]);
    assert!(small.contains("overrun not established"), "{small}");
    let sufficient = omega_stdout(&fixture, &["source", "complexity", "--budget", "100000"]);
    assert!(sufficient.contains("covered by ceiling"), "{sufficient}");
    assert!(!inspect("cleanup").contains("Budget"));
}

#[test]
fn failing_call_keeps_later_helper_without_claiming_a_total() {
    let scratch_directory = stage_traversal_with_main("partial-work", "missing(); pairs(16);");
    let root = scratch_directory.path();
    let report = omega_stdout(root, &["source", "complexity", "--budget", "999999"]);
    let pairs_ceiling = ceiling(&inspect("pairs"));
    assert!(
        report.contains("missing foreign summary")
            && report.contains("Partial evidence")
            && report.contains("::pairs[")
            && report.contains(&format!("≤ {pairs_ceiling} units"))
            && !report.contains("Work ceiling")
            && !report.contains("covered by ceiling"),
        "{report}"
    );
    let helper = omega_stdout(root, &["source", "complexity", "--helper", "pairs"]);
    assert_eq!(ceiling(&helper), pairs_ceiling);
    let limited = omega_stdout(root, &["source", "complexity", "--analysis-limit", "1"]);
    assert!(!limited.contains("::pairs["), "{limited}");
}

#[test]
fn branch_cleanup_and_backedge_charges_match_the_meter() {
    assert!(inspect("branch").contains("cleanup call"));
    for body in ["branch(false);", "clean_each(3);", "forward(0, 8);"] {
        compare_body(body, true);
    }
}

#[test]
fn scale_traversals_including_early_return() {
    for size in [0, 4, 16] {
        compare_body(&format!("pairs({size});"), false);
        let repeated = compare_body(&format!("repeated({size},{size});"), false);
        let single = compare_body(&format!("single({size},{size});"), false);
        if size == 16 {
            assert!(repeated > single);
        }
    }
}

#[test]
fn mutually_exclusive_calls_share_analysis_but_pay_for_execution() {
    let shared_fixture = traversal_fixture().with_file_name("shared");
    for (machine_name, expected_ceiling) in [("layer_8", 33), ("layer_16", 65)] {
        let report = omega_stdout(
            &shared_fixture,
            &[
                "source",
                "complexity",
                "--machine",
                machine_name,
                "--analysis-limit",
                "2000",
            ],
        );
        assert_eq!(ceiling(&report), expected_ceiling);
    }

    // The shared leaf can itself contain a loop. Keep distinct attribution until the display
    // limit, then reuse only the context-matched cost.
    let scratch_directory = stage_shared_loop_fixture("shared-loop");
    let traced = omega_stdout(
        scratch_directory.path(),
        &["source", "complexity", "--machine", "layer_16"],
    );
    assert!(traced.contains("further attribution omitted"), "{traced}");
    assert_eq!(ceiling(&traced), 90);
}

#[test]
fn escape_literals_have_a_fixed_inner_count_while_borrowed_lengths_vary() {
    let fixed = inspect("escape_lines");
    assert!(
        fixed.contains("fixed inner traversal")
            && fixed.contains("inner visit bound 2 per outer iteration")
            && !fixed.contains("repeated traversal"),
        "{fixed}"
    );
    let variable = inspect("variable_copy");
    assert!(
        variable.contains("repeated traversal")
            && variable.contains("maximum unknown")
            && !variable.contains("fixed inner"),
        "{variable}"
    );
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
    compare_body("mixed_copies(3);", false);
    let small = compare_body("escape_lines(4);", false);
    let medium = compare_body("escape_lines(8);", false);
    let large = compare_body("escape_lines(16);", false);
    assert_eq!(large - medium, 2 * (medium - small));
}

#[test]
fn compare_roots_requires_complete_matching_evidence() {
    let fixture = traversal_fixture();
    let same = omega_stdout(
        &fixture,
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
    let header = assert_v2_header(&same, None);
    assert!(
        header[3].starts_with("selection\tentry\t") && header[3].contains("repeated["),
        "{same}"
    );

    let scratch_directory = project::stage(
        "compare-roots",
        &[
            (
                "build.omg",
                &fs::read_to_string(fixture.join("build.omg")).unwrap(),
            ),
            (
                "main.omg",
                &fs::read_to_string(fixture.join("main.omg"))
                    .unwrap()
                    .replace("owners <= 32", "owners <= 64"),
            ),
        ],
    );
    let baseline_build = fixture.join("build.omg");
    for (machine_name, reason) in [
        ("repeated", "work ceiling increased"),
        ("missing", "incomplete analysis"),
        ("computed", "incomplete analysis"),
        ("projected", "incomplete analysis"),
    ] {
        let output = project::omega(
            scratch_directory.path(),
            &[
                "source",
                "complexity",
                "--machine",
                machine_name,
                "--compare",
                baseline_build.to_str().unwrap(),
                "build.omg",
            ],
        );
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

    let fixture = traversal_fixture();
    let scratch_directory = project::stage("complexity-measurements", &[]);
    let baseline_binary = scratch_directory.path().join("baseline.bin");
    let candidate_binary = scratch_directory.path().join("candidate.bin");
    let altered_binary = scratch_directory.path().join("altered.bin");
    // Cross the reader's chunk boundary with a distinct final byte.
    let mut baseline_bytes = [0x51; 64 * 1024 + 1];
    baseline_bytes[64 * 1024] = 0x72;
    fs::write(&baseline_binary, baseline_bytes).unwrap();
    fs::write(&candidate_binary, b"omega-candidate-binary-bytes").unwrap();
    fs::write(&altered_binary, b"omega-altered-binary-bytes").unwrap();
    let baseline_digest = wire::crypto::blake3::hash(&baseline_bytes)
        .to_hex()
        .to_string();
    let candidate_digest = wire::crypto::blake3::hash(b"omega-candidate-binary-bytes")
        .to_hex()
        .to_string();

    let run_compare = |directory: &Path, arguments: &[&str]| {
        project::omega(
            directory,
            &[&["source", "complexity"][..], arguments].concat(),
        )
    };
    let compare_linux_tsv = |directory: &Path,
                             target_name: &str,
                             baseline: &str,
                             tsv_path: &Path,
                             extra_arguments: &[&str],
                             expected_fragments: &[&str]| {
        let mut arguments = vec!["--target", target_name];
        arguments.extend_from_slice(extra_arguments);
        arguments.extend_from_slice(&[
            "--compare",
            baseline,
            "--measurements",
            tsv_path.to_str().unwrap(),
            "build.omg",
        ]);
        let output = run_compare(directory, &arguments);
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(1), "{stderr}");
        for fragment in expected_fragments {
            assert!(
                stderr.contains(fragment),
                "missing `{fragment}` in:\n{stderr}"
            );
        }
    };
    let write_tsv = |file_name: &str, header_lines: &[String], body_lines: &str| {
        let path = scratch_directory.path().join(file_name);
        fs::write(
            &path,
            format!("{}\n{body_lines}\n", header_lines.join("\n")),
        )
        .unwrap();
        path
    };

    let base_output = omega_stdout(
        &fixture,
        &[
            "source",
            "complexity",
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
        ],
    );
    let base_header = assert_v2_header(&base_output, Some("linux_x86_64"));
    assert!(
        base_header[3].starts_with("selection\tentry\t"),
        "{base_output}"
    );

    let valid_body = format!(
        "binaries\t{baseline_digest}\t{candidate_digest}\ndeclared_hardware\tx86_64 8-core 32GiB\ndeclared_environment\tlinux 6.8 performance governor\n{COLUMNS}\n{STABLE_ROW}"
    );
    let valid_tsv = write_tsv("valid.tsv", &base_header, &valid_body);
    let valid_tsv_text = valid_tsv.to_str().unwrap();

    // Unverified binary mode succeeds and explicitly labels binaries and host metadata unverified.
    let unverified_stdout = omega_stdout(
        &fixture,
        &[
            "source",
            "complexity",
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
            "--measurements",
            valid_tsv_text,
        ],
    );
    for expected in [
        "Native binaries: producer-declared (unverified; pass --baseline-binary and --candidate-binary to verify)",
        "Producer-declared metadata (unverified by Omega):",
        "hardware: x86_64 8-core 32GiB",
        "environment: linux 6.8 performance governor",
        "Unchanged advisory evidence",
    ] {
        assert!(unverified_stdout.contains(expected), "{unverified_stdout}");
    }

    // Verified binary mode passes when real files match declared BLAKE3 digests.
    let verified_stdout = omega_stdout(
        &fixture,
        &[
            "source",
            "complexity",
            "--target",
            "linux_x86_64",
            "--compare",
            "build.omg",
            "--measurements",
            valid_tsv_text,
            "--baseline-binary",
            baseline_binary.to_str().unwrap(),
            "--candidate-binary",
            candidate_binary.to_str().unwrap(),
        ],
    );
    assert!(
        verified_stdout.contains("Native binaries: verified (BLAKE3 matched supplied files)"),
        "{verified_stdout}"
    );

    let oversized_tsv = scratch_directory.path().join("oversized.tsv");
    fs::File::create(&oversized_tsv)
        .unwrap()
        .set_len(4 * 1024 * 1024 + 1)
        .unwrap();
    compare_linux_tsv(
        &fixture,
        "linux_x86_64",
        "build.omg",
        &oversized_tsv,
        &[],
        &["measurement file exceeds 4 MiB"],
    );

    let oversized_binary = scratch_directory.path().join("oversized.bin");
    fs::File::create(&oversized_binary)
        .unwrap()
        .set_len(512 * 1024 * 1024 + 1)
        .unwrap();
    for (base_file, candidate_file, expected_error) in [
        (&baseline_binary, &oversized_binary, "exceeds 512 MiB"),
        (
            &altered_binary,
            &candidate_binary,
            "baseline native binary BLAKE3 digest differs",
        ),
        (
            &baseline_binary,
            &altered_binary,
            "candidate native binary BLAKE3 digest differs",
        ),
    ] {
        compare_linux_tsv(
            &fixture,
            "linux_x86_64",
            "build.omg",
            &valid_tsv,
            &[
                "--baseline-binary",
                base_file.to_str().unwrap(),
                "--candidate-binary",
                candidate_file.to_str().unwrap(),
            ],
            &[expected_error],
        );
    }

    // Legacy v1 `pair\t` header, target mismatch, compiler mismatch, and Psi mismatch are rejected.
    let psi_fields: Vec<&str> = base_header[4].split('\t').collect();
    let legacy_tsv = write_tsv(
        "legacy.tsv",
        &[format!(
            "pair\tlinux_x86_64\t{}\t{}",
            psi_fields[1], psi_fields[2]
        )],
        &format!("{COLUMNS}\n{STABLE_ROW}"),
    );
    compare_linux_tsv(
        &fixture,
        "linux_x86_64",
        "build.omg",
        &legacy_tsv,
        &[],
        &["legacy pair header", "omega-complexity-measurements-v2"],
    );
    compare_linux_tsv(
        &fixture,
        "linux_arm64",
        "build.omg",
        &valid_tsv,
        &[],
        &["target"],
    );

    for (file_name, header_index, bad_line, expected_error) in [
        (
            "bad_compiler.tsv",
            2,
            format!("compiler\t{}\t0.0.0\tbad", "f".repeat(64)),
            "compiler",
        ),
        (
            "bad_psi.tsv",
            4,
            format!("psi\t{}\t{}", "e".repeat(64), "d".repeat(64)),
            "Psi",
        ),
    ] {
        let mut altered_header = base_header.clone();
        altered_header[header_index] = bad_line;
        let bad_tsv = write_tsv(file_name, &altered_header, &valid_body);
        compare_linux_tsv(
            &fixture,
            "linux_x86_64",
            "build.omg",
            &bad_tsv,
            &[],
            &[expected_error],
        );
    }

    // Helper selection mismatches are rejected even on the identical published module.
    compare_linux_tsv(
        &fixture,
        "linux_x86_64",
        "build.omg",
        &valid_tsv,
        &["--helper", "pairs"],
        &["entry or helper"],
    );
    let pairs_output = omega_stdout(
        &fixture,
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
    let pairs_header = assert_v2_header(&pairs_output, Some("linux_x86_64"));
    assert!(
        pairs_header[3].starts_with("selection\thelper\t") && pairs_header[3].contains("pairs["),
        "{pairs_output}"
    );
    assert_eq!(
        pairs_header[4], base_header[4],
        "same published module has identical Psi fingerprints"
    );
    let pairs_tsv = write_tsv("pairs.tsv", &pairs_header, &valid_body);
    compare_linux_tsv(
        &fixture,
        "linux_x86_64",
        "build.omg",
        &pairs_tsv,
        &["--helper", "repeated"],
        &["entry or helper"],
    );

    // Effective optimization configuration mismatch is caught even when Psi fingerprints match.
    let optimized_root = scratch_directory.path().join("opt-candidate");
    let optimized_build = build_manifest::insert_before_first_bind(
        &fs::read_to_string(fixture.join("build.omg")).unwrap(),
        "    Optimizations::enable(@mutable builder.optimizations, Optimization::X86ElideFallthroughJumps);",
    );
    project::write(
        &optimized_root,
        &[
            ("build.omg", &optimized_build),
            (
                "main.omg",
                &fs::read_to_string(fixture.join("main.omg")).unwrap(),
            ),
        ],
    );
    let fixture_build = fixture.join("build.omg");
    let fixture_build_text = fixture_build.to_str().unwrap();
    let opt_stdout = omega_stdout(
        &optimized_root,
        &[
            "source",
            "complexity",
            "--target",
            "linux_x86_64",
            "--compare",
            fixture_build_text,
        ],
    );
    let mut opt_mismatch_header = assert_v2_header(&opt_stdout, Some("linux_x86_64"));
    assert_ne!(
        opt_mismatch_header[5], base_header[5],
        "effective optimization identity must change"
    );
    opt_mismatch_header[5] = base_header[5].clone();
    let opt_mismatch_tsv = write_tsv("opt_mismatch.tsv", &opt_mismatch_header, &valid_body);
    compare_linux_tsv(
        &optimized_root,
        "linux_x86_64",
        fixture_build_text,
        &opt_mismatch_tsv,
        &[],
        &["effective optimization configuration differs"],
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
        let bad_tsv = write_tsv(file_name, &base_header, &bad_body);
        compare_linux_tsv(
            &fixture,
            "linux_x86_64",
            "build.omg",
            &bad_tsv,
            &[],
            &[expected_error],
        );
    }

    // Unpaired --baseline-binary exits 64 before compilation.
    let unpaired = run_compare(
        &fixture,
        &[
            "--compare",
            "build.omg",
            "--measurements",
            valid_tsv_text,
            "--baseline-binary",
            baseline_binary.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert_eq!(unpaired.status.code(), Some(64));
}

#[test]
fn incomplete_self_comparisons_never_clear_review() {
    let assert_incomplete = |directory: &Path, extra_arguments: &[&str], expected_marker: &str| {
        let arguments = [
            &["source", "complexity"][..],
            extra_arguments,
            &["--compare", "build.omg", "build.omg"],
        ]
        .concat();
        let output = project::omega(directory, &arguments);
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(1),
            "{extra_arguments:?}: {text} {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            text.contains("Review required · incomplete analysis")
                && text.contains(expected_marker)
                && text.matches("Advisory Psi").count() == 2,
            "{extra_arguments:?}: {text}"
        );
    };

    let fixture = traversal_fixture();
    for (machine_name, expected_marker) in [
        ("waiting", "No finite response guarantee"),
        ("overflow", "logical work overflow"),
        ("changing_copy", "changing byte length on loop backedge"),
    ] {
        assert_incomplete(&fixture, &["--machine", machine_name], expected_marker);
    }
    assert_incomplete(
        &fixture,
        &["--analysis-limit", "1"],
        "analysis limit exhausted",
    );

    let truncated_scratch = stage_shared_loop_fixture("compare-truncated");
    assert_incomplete(
        truncated_scratch.path(),
        &["--machine", "layer_16"],
        "further attribution omitted",
    );

    let library_scratch = project::stage(
        "compare-library-entry",
        &[
            (
                "build.omg",
                &build_manifest::package_manifest("library_only", "use lib.omg as lib;", ""),
            ),
            ("lib.omg", "machine helper(value: u64) -> u64 { value }\n"),
        ],
    );
    assert_incomplete(
        library_scratch.path(),
        &[],
        "Unknown: no executable entry. Select --machine.",
    );
}

#[test]
fn comparison_follows_length_inputs_across_calls() {
    let rotate = inspect("rotate");
    assert!(
        rotate.contains("Symbolic work") && !rotate.contains("Comparison incomplete"),
        "{rotate}"
    );

    let fixture = traversal_fixture();
    let build_source = fs::read_to_string(fixture.join("build.omg")).unwrap();
    let definitions = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let (helpers, _) = definitions.split_once("machine main()").unwrap();
    let body = r#"runner("1234567890123456", "a");"#;
    let stage_variant = |prefix: &str, second_argument: &str, expected_work: u64| {
        let rewritten_helpers = helpers.replace(
            "search_each(first.length, second.length)",
            &format!("search_each(first.length, {second_argument}.length)"),
        );
        let scratch = project::stage(
            prefix,
            &[
                ("build.omg", &build_source),
                (
                    "main.omg",
                    &format!("{rewritten_helpers}machine main() {{ {body} }}"),
                ),
            ],
        );
        assert_eq!(measure(scratch.path(), body, false), expected_work);
        scratch
    };
    let baseline = stage_variant("independent-lengths", "second", 398);
    let current = stage_variant("repeated-length", "first", 2318);
    let (before, after) = (baseline.path(), current.path());

    for (base_directory, head_directory, machine_name, expected_code) in [
        (before, before, "runner", 0),
        (before, after, "runner", 1),
        (after, before, "runner", 1),
        (before, after, "forwarded", 1),
        (before, after, "main", 1),
    ] {
        let output = project::omega(
            head_directory,
            &[
                "source",
                "complexity",
                "--machine",
                machine_name,
                "--compare",
                base_directory.join("build.omg").to_str().unwrap(),
                "build.omg",
            ],
        );
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(expected_code),
            "{text} {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let expected_verdict = match (machine_name, expected_code) {
            (_, 0) => "Unchanged advisory evidence",
            ("main", _) => "work ceiling increased",
            _ => "entry, attribution or expression changed",
        };
        assert!(text.contains(expected_verdict), "{text}");
        if machine_name == "forwarded" {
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
    assert_eq!(compare_body("outer(4);", true), 552);

    let pairs = inspect("repeated_pairs");
    assert!(
        pairs.contains("arg1 × choose(16, 2)")
            && pairs.contains("maximum 360 visits to unordered distinct index pairs"),
        "{pairs}"
    );
    compare_body("repeated_pairs(3);", false);
}

#[test]
fn deep_shared_calls_keep_a_single_budget_and_a_hard_nesting_limit() {
    use std::fmt::Write;
    let fixture = traversal_fixture();
    let mut source = String::from("machine layer_0(flag: bool8) -> bool8 { flag }\n");
    for depth in 1..=192 {
        let previous = depth - 1;
        writeln!(
            source,
            "machine layer_{depth}(flag: bool8) -> bool8 {{ transition flag {{ true -> layer_{previous}(!flag), _ -> layer_{previous}(flag) }} }}"
        )
        .unwrap();
    }
    source.push_str("machine main() { _ = layer_192(false); }\n");
    let scratch_directory = project::stage(
        "bounded-nesting",
        &[
            (
                "build.omg",
                &fs::read_to_string(fixture.join("build.omg")).unwrap(),
            ),
            ("main.omg", &source),
        ],
    );
    let report_for = |depth: u64, limit: &str| {
        omega_stdout(
            scratch_directory.path(),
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
        assert_eq!(ceiling(&report_for(depth, "6000")), 4 * depth + 1);
    }
    let low = report_for(128, "4600");
    assert!(
        low.contains("analysis limit exhausted") && !low.contains("Work ceiling"),
        "{low}"
    );
    let deep = report_for(192, "2000000");
    assert!(
        deep.contains("analysis nesting limit exhausted") && !deep.contains("Work ceiling"),
        "{deep}"
    );
}

#[test]
fn native_readback_is_opt_in_and_target_scoped() {
    let fixture = traversal_fixture();
    let base_build = fs::read_to_string(fixture.join("build.omg")).unwrap();
    let report_build = build_manifest::insert_before_first_bind(
        &base_build,
        "    Optimizations::emit_report(@mutable builder.optimizations);",
    );
    let scratch_directory = project::stage(
        "memory-stats",
        &[
            ("project/build.omg", &base_build),
            ("project/build_report.omg", &report_build),
            (
                "project/main.omg",
                &fs::read_to_string(fixture.join("main.omg")).unwrap(),
            ),
        ],
    );
    let project_directory = scratch_directory.path().join("project");
    let build_stderr = |target_name: &str, manifest_file: &str| {
        let output_directory = scratch_directory
            .path()
            .join(format!("{target_name}-{manifest_file}"));
        let output = project::omega(
            &project_directory,
            &[
                "build",
                "--target",
                target_name,
                "--build-dir",
                output_directory.to_str().unwrap(),
                manifest_file,
            ],
        );
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{stderr}");
        stderr
    };

    assert!(!build_stderr("macos_arm64", "build.omg").contains("native-memory"));
    let arm64_report = build_stderr("macos_arm64", "build_report.omg");
    for marker in [
        "native-memory artifact=",
        "entry-stack known_bytes=",
        "peak_path=m",
        "largest_slot_bytes=",
        "store_count=",
        "distinct_bytes=",
    ] {
        assert!(
            arm64_report.contains(marker),
            "{marker} absent in {arm64_report}"
        );
    }
    let x86_report = build_stderr("linux_x86_64", "build_report.omg");
    assert!(
        x86_report.contains("transfer widths unavailable") && !x86_report.contains("store_count="),
        "{x86_report}"
    );
}

#[test]
fn branch_counts_are_local_to_the_executing_machine() {
    let mut source = String::new();
    for name in ["first", "second", "unused"] {
        source.push_str(&format!(
            "machine {name}(n: u64) terminates by n {{ transition n == 0 {{ true -> {{}}, false -> {name}(n - 1) }} }}\n"
        ));
    }
    source.push_str("machine main() { first(2); second(3); }\n");
    let scratch_directory = project::stage(
        "branch-visits",
        &[
            (
                "build.omg",
                &fs::read_to_string(traversal_fixture().join("build.omg")).unwrap(),
            ),
            ("main.omg", &source),
        ],
    );
    let observation = profile_psi(scratch_directory.path());
    let mut counts: Vec<_> = observation
        .branches
        .iter()
        .filter(|branch| branch.executions > 0)
        .map(|branch| branch.executions)
        .collect();
    counts.sort_unstable();
    assert_eq!(counts, [1, 1, 2, 3], "{:?}", observation.branches);
}
