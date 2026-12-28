// End-to-end tests driving the pure-Omega Psi benchmark runner (`tools/bench/`)
// across `list`, `run`, `diff`, `runtime-list`, `runtime`, and `runtime-diff`.
#![cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

fn canonical_repository_root() -> PathBuf {
    project::repository_root()
        .canonicalize()
        .expect("canonical repository root")
}

fn format_output(output: &Output) -> String {
    format!(
        "status={:?}\n{}",
        output.status.code(),
        project::combined_output(output)
    )
}

fn run_bench_runner(
    repository_root: &Path,
    output_directory: &Path,
    include_runtime_mounts: bool,
    extra_run_arguments: &[&str],
    guest_arguments: &[&str],
) -> Output {
    let omega_binary = PathBuf::from(env!("CARGO_BIN_EXE_omega"));
    let bench_build = repository_root.join("tools/bench/build.omg");
    let mut readonly_mounts = vec![
        format!(
            "{}::/workloads",
            repository_root.join("tools/bench/workloads").display()
        ),
        format!("{}::/tools", omega_binary.parent().unwrap().display()),
    ];
    if include_runtime_mounts {
        readonly_mounts.push(format!(
            "{}::/tools/bench/runtime",
            repository_root.join("tools/bench/runtime").display()
        ));
        readonly_mounts.push(format!(
            "{}::/source/subsystems/source",
            repository_root.join("source/subsystems/source").display()
        ));
    }
    let readwrite_mount = format!("{}::/out", output_directory.display());

    let mut command = project::omega_command(repository_root);
    command
        .env("OMEGA_LIBRARY_ROOT", repository_root.join("source/library"))
        .arg("run")
        .args(extra_run_arguments);
    for mount in &readonly_mounts {
        command.args(["--run-directories-readonly", mount]);
    }
    command
        .args(["--run-directories-readwrite", &readwrite_mount])
        .args(["--run-allow", "ProgramLaunch"])
        .arg(&bench_build)
        .arg("--")
        .args(guest_arguments)
        .output()
        .unwrap()
}

fn build_runtime_kernel(
    repository_root: &Path,
    build_manifest_path: &Path,
    output_directory: &Path,
    target_name: Option<&str>,
) {
    let mut command = project::omega_command(repository_root);
    command
        .env("OMEGA_LIBRARY_ROOT", repository_root.join("source/library"))
        .arg("build");
    if let Some(target_name) = target_name {
        command.args(["--target", target_name]);
    }
    let output = command
        .arg("--build-dir")
        .arg(output_directory)
        .arg(build_manifest_path)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{target_name:?}: {}",
        format_output(&output)
    );
}

#[test]
fn tools_bench_psi_runner_lists_runs_floor_and_diffs() {
    let repository_root = canonical_repository_root();
    let scratch_directory = TemporaryDirectory::create("bench-psi-runner", false).unwrap();
    let output_directory = scratch_directory.path().join("out");
    fs::create_dir(&output_directory).unwrap();

    // 1. `list` prints the frozen suite/v1 roster.
    let list_output = run_bench_runner(&repository_root, &output_directory, false, &[], &["list"]);
    assert!(
        list_output.status.success(),
        "{}",
        format_output(&list_output)
    );
    let list_stdout = String::from_utf8_lossy(&list_output.stdout);
    for expected in [
        "floor",
        "generics_heavy",
        "codegen_heavy",
        "scale_files_1x",
        "scale_files_4x",
        "scale_files_16x",
        "scale_joins_1x",
        "scale_joins_4x",
        "scale_joins_16x",
    ] {
        assert!(
            list_stdout.contains(expected),
            "missing `{expected}`:\n{list_stdout}"
        );
    }

    // 2. `run --only floor --runs 1 --out /out/base.tsv` executes two-pass measurement.
    let run_output = run_bench_runner(
        &repository_root,
        &output_directory,
        false,
        &[],
        &[
            "run",
            "--only",
            "floor",
            "--runs",
            "1",
            "--out",
            "/out/base.tsv",
        ],
    );
    assert!(
        run_output.status.success(),
        "{}",
        format_output(&run_output)
    );
    let run_stdout = String::from_utf8_lossy(&run_output.stdout);
    for expected_fragment in [
        "[suite/v1] floor",
        "status: PASS",
        "- (ms only)",
        "counters: kernel_verifications=",
    ] {
        assert!(
            run_stdout.contains(expected_fragment),
            "{}",
            format_output(&run_output)
        );
    }

    let base_tsv = fs::read_to_string(output_directory.join("base.tsv")).unwrap();
    assert!(
        base_tsv.starts_with("# omega-bench-results/1\n"),
        "{base_tsv}"
    );
    assert!(
        base_tsv.contains("\nW\tfloor\t") && base_tsv.contains("\nS\tfloor\t"),
        "{base_tsv}"
    );

    // 3. Compare stage time, input volume and throughput on matching units.
    let synthetic_base = concat!(
        "# omega-bench-results/1\n",
        "W\tsynth\thost\tcheck\t3\tPASS\t100000000\t90000000\t104857600\t10\t5\t0\t2\t1\t4\n",
        "S\tsynth\tProduct (source)\tPsi 05: PreparedSideTable -> LoweredProgram\t10000\t1\t1000\tprepared_bodies\t5000\tlowered_instructions\n",
        "S\tsynth\tProduct (source)\tPsi 06: LoweredProgram -> CheckedProgram\t20000\t1\t5000\tlowered_instructions\t5000\tchecked_instructions\n",
        "S\tsynth\tProduct (source)\tless volume\t10000\t1\t1000\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\thigher throughput\t10000\t1\t1000\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\tboth gains\t10000\t1\t1000\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\tchanged unit\t10000\t1\t1000\tnodes\t1\toutput\n",
    );
    let synthetic_candidate = concat!(
        "# omega-bench-results/1\n",
        "W\tsynth\thost\tcheck\t3\tPASS\t150000000\t140000000\t125829120\t15\t8\t0\t2\t1\t4\n",
        "S\tsynth\tProduct (source)\tPsi 05: PreparedSideTable -> LoweredProgram\t15000\t1\t1500\tprepared_bodies\t7500\tlowered_instructions\n",
        "S\tsynth\tProduct (source)\tPsi 06: LoweredProgram -> CheckedProgram\t30000\t1\t5000\tlowered_instructions\t5000\tchecked_instructions\n",
        "S\tsynth\tProduct (source)\tless volume\t6000\t1\t600\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\thigher throughput\t6000\t1\t1000\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\tboth gains\t4000\t1\t600\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\tchanged unit\t6000\t1\t60000\tbytes\t1\toutput\n",
    );
    let mut scaling_rows = String::new();
    for (family, middle) in [("scale_files", 5_000), ("scale_joins", 5_001)] {
        for (tier, wall_ns) in [(1, 1_000), (4, middle), (16, 20_000)] {
            writeln!(
                scaling_rows,
                "W\t{family}_{tier}x\thost\tcheck\t3\tPASS\t{wall_ns}\t0\t0\t0\t0\t0\t0\t0\t0"
            )
            .unwrap();
        }
    }
    fs::write(
        output_directory.join("synth_base.tsv"),
        format!("{synthetic_base}{scaling_rows}"),
    )
    .unwrap();
    fs::write(
        output_directory.join("synth_cand.tsv"),
        format!("{synthetic_candidate}{scaling_rows}"),
    )
    .unwrap();

    let diff_output = run_bench_runner(
        &repository_root,
        &output_directory,
        false,
        &[],
        &["diff", "/out/synth_base.tsv", "/out/synth_cand.tsv"],
    );
    assert!(
        diff_output.status.success(),
        "{}",
        format_output(&diff_output)
    );
    let diff_stdout = String::from_utf8_lossy(&diff_output.stdout);
    for expected_fragment in ["[diff] synth", "MORE INPUT", "SLOWER RATE"] {
        assert!(
            diff_stdout.contains(expected_fragment),
            "{}",
            format_output(&diff_output)
        );
    }
    for (family, result) in [("scale_files", "ok"), ("scale_joins", "SCALING REGRESSION")] {
        let prefix = format!("[diff-scaling] {family} |");
        let row = diff_stdout
            .lines()
            .find(|line| line.starts_with(&prefix))
            .unwrap();
        assert_eq!(row.rsplit('|').next().unwrap().trim(), result, "{row}");
    }
    for (stage, cause) in [
        ("less volume", "LESS INPUT"),
        ("higher throughput", "FASTER RATE"),
        ("both gains", "LESS INPUT + FASTER RATE"),
        ("changed unit", "faster"),
    ] {
        let row = diff_stdout
            .lines()
            .find(|line| line.contains(stage))
            .unwrap();
        assert_eq!(row.split('|').next_back().unwrap().trim(), cause, "{row}");
        if stage == "changed unit" {
            let columns: Vec<_> = row.split('|').map(str::trim).collect();
            assert_eq!(&columns[5..7], &["-", "-"], "{row}");
        }
    }
}

#[test]
fn tools_bench_runtime_lists_verifies_runs_and_diffs() {
    let repository_root = canonical_repository_root();
    let scratch_directory = TemporaryDirectory::create("bench-runtime-runner", false).unwrap();
    let output_directory = scratch_directory.path().join("out");
    let binaries_directory = output_directory.join("bins");
    let build_call_heavy = scratch_directory.path().join("build_call_heavy");
    fs::create_dir_all(&binaries_directory).unwrap();

    build_runtime_kernel(
        &repository_root,
        &repository_root.join("tools/bench/runtime/call_heavy/build.omg"),
        &build_call_heavy,
        None,
    );
    let binary_name = format!("bench_runtime_call_heavy{}", std::env::consts::EXE_SUFFIX);
    fs::copy(
        build_call_heavy.join(&binary_name),
        binaries_directory.join(&binary_name),
    )
    .unwrap();

    // 1. `runtime-list` prints all 5 frozen runtime/v1 kernels.
    let list_output = run_bench_runner(
        &repository_root,
        &output_directory,
        true,
        &[],
        &["runtime-list"],
    );
    assert!(
        list_output.status.success(),
        "{}",
        format_output(&list_output)
    );
    let list_stdout = String::from_utf8_lossy(&list_output.stdout);
    for expected in [
        "omega_lexer",
        "numerical",
        "aggregate_memory",
        "call_heavy",
        "simd",
    ] {
        assert!(
            list_stdout.contains(expected),
            "missing `{expected}`:\n{list_stdout}"
        );
    }

    // 2. `runtime --only call_heavy --runs 1 --iters 8 --out /out/rt_base.tsv`
    let run_output = run_bench_runner(
        &repository_root,
        &output_directory,
        true,
        &[],
        &[
            "runtime",
            "--only",
            "call_heavy",
            "--runs",
            "1",
            "--iters",
            "8",
            "--out",
            "/out/rt_base.tsv",
        ],
    );
    assert!(
        run_output.status.success(),
        "{}",
        format_output(&run_output)
    );
    let run_stdout = String::from_utf8_lossy(&run_output.stdout);
    for expected_fragment in [
        "[runtime/v1] call_heavy",
        "verify: AGREE",
        "status: PASS",
        "bin: ",
    ] {
        assert!(
            run_stdout.contains(expected_fragment),
            "{}",
            format_output(&run_output)
        );
    }

    let runtime_tsv = fs::read_to_string(output_directory.join("rt_base.tsv")).unwrap();
    assert!(
        runtime_tsv.starts_with("# omega-runtime-bench-results/1\n"),
        "{runtime_tsv}"
    );
    assert!(
        runtime_tsv.contains("\nR\tcall_heavy\tPASS\tAGREE\t"),
        "{runtime_tsv}"
    );

    // 3. `runtime-diff` reports speedups on matching checksums and rejects checksum mismatches.
    let synthetic_base = concat!(
        "# omega-runtime-bench-results/1\n",
        "R\tcall_heavy\tPASS\tAGREE\t3\t40000\t5120000\tdispatches\t0\t123456789\t200000000\t250000000\t200000000\t3600000\t68096\n",
    );
    let synthetic_fast = concat!(
        "# omega-runtime-bench-results/1\n",
        "R\tcall_heavy\tPASS\tAGREE\t3\t40000\t5120000\tdispatches\t0\t123456789\t150000000\t200000000\t150000000\t3600000\t65536\n",
    );
    let synthetic_bad_checksum = concat!(
        "# omega-runtime-bench-results/1\n",
        "R\tcall_heavy\tPASS\tAGREE\t3\t40000\t5120000\tdispatches\t0\t999999999\t150000000\t200000000\t150000000\t3600000\t65536\n",
    );
    fs::write(output_directory.join("rt_synth_base.tsv"), synthetic_base).unwrap();
    fs::write(output_directory.join("rt_synth_fast.tsv"), synthetic_fast).unwrap();
    fs::write(
        output_directory.join("rt_synth_bad.tsv"),
        synthetic_bad_checksum,
    )
    .unwrap();

    let compare = |candidate_path: &str| {
        run_bench_runner(
            &repository_root,
            &output_directory,
            false,
            &[],
            &["runtime-diff", "/out/rt_synth_base.tsv", candidate_path],
        )
    };
    let diff_ok = compare("/out/rt_synth_fast.tsv");
    assert!(diff_ok.status.success(), "{}", format_output(&diff_ok));
    assert!(String::from_utf8_lossy(&diff_ok.stdout).contains("FASTER (>=5%)"));

    let diff_bad = compare("/out/rt_synth_bad.tsv");
    assert!(!diff_bad.status.success(), "{}", format_output(&diff_bad));
    assert!(String::from_utf8_lossy(&diff_bad.stdout).contains("CHECKSUM/FAIL"));

    for (kernel_name, diagnostic) in [
        (
            "rust_psi00_lexer",
            "candidate-only kernel rust_psi00_lexer (FAIL)",
        ),
        ("call_heavy", "duplicate candidate kernel call_heavy"),
    ] {
        let failed_row =
            format!("R\t{kernel_name}\tFAIL\tSKIP\t3\t1\t1\tbytes\t1\t12345\t0\t0\t0\t0\t0\n");
        fs::write(
            output_directory.join("rt_extra.tsv"),
            format!("{synthetic_fast}{failed_row}"),
        )
        .unwrap();
        let extra = compare("/out/rt_extra.tsv");
        assert_eq!(extra.status.code(), Some(1), "{}", format_output(&extra));
        let stdout = String::from_utf8_lossy(&extra.stdout);
        assert!(
            !stdout.contains("dKernel") && stdout.contains(diagnostic),
            "{}",
            format_output(&extra)
        );
    }
}

#[test]
fn tools_bench_runtime_simd_agrees_between_psi_and_native() {
    let repository_root = canonical_repository_root();
    let simd_build = repository_root.join("tools/bench/runtime/simd/build.omg");
    let scratch_directory = TemporaryDirectory::create("bench-runtime-simd", false).unwrap();
    let output_directory = scratch_directory.path().join("out");
    let binaries_directory = output_directory.join("bins");
    let build_host = scratch_directory.path().join("build_host");
    fs::create_dir_all(&binaries_directory).unwrap();

    build_runtime_kernel(&repository_root, &simd_build, &build_host, None);
    for target_name in ["linux_x86_64", "linux_arm64"] {
        build_runtime_kernel(
            &repository_root,
            &simd_build,
            &scratch_directory
                .path()
                .join(format!("build_{target_name}")),
            Some(target_name),
        );
    }

    let binary_name = format!("bench_runtime_simd{}", std::env::consts::EXE_SUFFIX);
    fs::copy(
        build_host.join(&binary_name),
        binaries_directory.join(&binary_name),
    )
    .unwrap();

    let run_output = run_bench_runner(
        &repository_root,
        &output_directory,
        true,
        &["--psi-work-budget", "100000000"],
        &[
            "runtime",
            "--only",
            "simd",
            "--runs",
            "1",
            "--iters",
            "4",
            "--out",
            "/out/simd_rt.tsv",
        ],
    );
    assert!(
        run_output.status.success(),
        "{}",
        format_output(&run_output)
    );
    let stdout = String::from_utf8_lossy(&run_output.stdout);
    for expected_fragment in ["[runtime/v1] simd", "verify: AGREE", "status: PASS"] {
        assert!(
            stdout.contains(expected_fragment),
            "{}",
            format_output(&run_output)
        );
    }
}
