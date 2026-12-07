//! End-to-end verification of the pure-Omega Psi benchmark runner (`tools/bench/`):
//! - `list` prints the frozen `suite/v1` roster
//! - `run --only floor --runs 1 --out /out/base.tsv` runs two-pass measurement
//!   (uninstrumented + `--timings-tsv`), prints ms-only floor report, and writes
//!   a valid `# omega-bench-results/1` TSV file
//! - `diff` compares baseline vs candidate TSVs and classifies `MORE INPUT` vs
//!   `SLOWER RATE` regressions.
#![cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonical repo root")
}

fn omega_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_omega"))
}

fn show(output: &Output) -> String {
    format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn tools_bench_psi_runner_lists_runs_floor_and_diffs() {
    let root = repo_root();
    let omega = omega_bin();
    let bench_build = root.join("tools/bench/build.omg");
    let workloads = root.join("tools/bench/workloads");
    let scratch = TemporaryDirectory::create("bench-psi-runner", false).unwrap();
    let out_dir = scratch.path().join("out");
    fs::create_dir(&out_dir).unwrap();

    let ro_mount = format!("{}::/workloads", workloads.display());
    let rw_mount = format!("{}::/out", out_dir.display());
    let omega_str = omega.to_str().unwrap();

    // 1. `list` prints the frozen suite/v1 roster.
    let list = Command::new(&omega)
        .current_dir(&root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--run-directories-readonly",
            &ro_mount,
            "--run-directories-readwrite",
            &rw_mount,
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/omega",
            omega_str,
            "--run-program-read",
            "workloads",
            "--run-program-read",
            "out/generated",
            "--run-program-timeout",
            "120000",
        ])
        .arg(&bench_build)
        .args(["--", "list"])
        .output()
        .unwrap();
    assert!(list.status.success(), "{}", show(&list));
    let list_stdout = String::from_utf8_lossy(&list.stdout);
    for expected in [
        "floor",
        "filesystem",
        "compiler_snapshot",
        "numerical",
        "proof_heavy",
        "generics_heavy",
        "codegen_heavy",
        "scale_files_1x",
        "scale_joins_16x",
    ] {
        assert!(
            list_stdout.contains(expected),
            "missing `{expected}` in list output:\n{list_stdout}"
        );
    }

    // 2. `run --only floor --runs 1 --out /out/base.tsv` executes two-pass measurement.
    let run = Command::new(&omega)
        .current_dir(&root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--run-directories-readonly",
            &ro_mount,
            "--run-directories-readwrite",
            &rw_mount,
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/omega",
            omega_str,
            "--run-program-read",
            "workloads",
            "--run-program-read",
            "out/generated",
            "--run-program-timeout",
            "120000",
        ])
        .arg(&bench_build)
        .args([
            "--",
            "run",
            "--only",
            "floor",
            "--runs",
            "1",
            "--out",
            "/out/base.tsv",
        ])
        .output()
        .unwrap();
    assert!(run.status.success(), "{}", show(&run));
    let run_stdout = String::from_utf8_lossy(&run.stdout);
    assert!(run_stdout.contains("[suite/v1] floor"), "{}", show(&run));
    assert!(run_stdout.contains("status: PASS"), "{}", show(&run));
    assert!(run_stdout.contains("- (ms only)"), "{}", show(&run));
    assert!(
        run_stdout.contains("counters: kernel_verifications="),
        "{}",
        show(&run)
    );

    let base_tsv = fs::read_to_string(out_dir.join("base.tsv")).unwrap();
    assert!(
        base_tsv.starts_with("# omega-bench-results/1\n"),
        "unexpected base.tsv:\n{base_tsv}"
    );
    assert!(base_tsv.contains("\nW\tfloor\t"), "{base_tsv}");
    assert!(base_tsv.contains("\nS\tfloor\t"), "{base_tsv}");

    // 3. Compare stage time, input volume and throughput on matching units.
    let synthetic_base = concat!(
        "# omega-bench-results/1\n",
        "W\tsynth\thost\tcheck\t3\tPASS\t100000000\t90000000\t104857600\t10\t5\t0\t2\t1\t4\n",
        "S\tsynth\tProduct (source)\tPsi 05: PreparedTypedTrees -> LoweredProgram\t10000\t1\t1000\tprepared_bodies\t5000\tlowered_instructions\n",
        "S\tsynth\tProduct (source)\tPsi 06: LoweredProgram -> CheckedProgram\t20000\t1\t5000\tlowered_instructions\t5000\tchecked_instructions\n",
        "S\tsynth\tProduct (source)\tless volume\t10000\t1\t1000\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\thigher throughput\t10000\t1\t1000\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\tboth gains\t10000\t1\t1000\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\tchanged unit\t10000\t1\t1000\tnodes\t1\toutput\n",
    );
    let synthetic_cand = concat!(
        "# omega-bench-results/1\n",
        "W\tsynth\thost\tcheck\t3\tPASS\t150000000\t140000000\t125829120\t15\t8\t0\t2\t1\t4\n",
        "S\tsynth\tProduct (source)\tPsi 05: PreparedTypedTrees -> LoweredProgram\t15000\t1\t1500\tprepared_bodies\t7500\tlowered_instructions\n",
        "S\tsynth\tProduct (source)\tPsi 06: LoweredProgram -> CheckedProgram\t30000\t1\t5000\tlowered_instructions\t5000\tchecked_instructions\n",
        "S\tsynth\tProduct (source)\tless volume\t6000\t1\t600\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\thigher throughput\t6000\t1\t1000\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\tboth gains\t4000\t1\t600\tnodes\t1\toutput\n",
        "S\tsynth\tProduct (source)\tchanged unit\t6000\t1\t60000\tbytes\t1\toutput\n",
    );
    // Both ratios display as 5.0x. Only the step one nanosecond over the limit fails.
    let mut scaling_rows = String::new();
    for (family, middle) in [("scale_files", 5_000), ("scale_joins", 5_001)] {
        for (tier, wall) in [(1, 1_000), (4, middle), (16, 20_000)] {
            use std::fmt::Write;
            writeln!(
                scaling_rows,
                "W\t{family}_{tier}x\thost\tcheck\t3\tPASS\t{wall}\t0\t0\t0\t0\t0\t0\t0\t0"
            )
            .unwrap();
        }
    }
    fs::write(
        out_dir.join("synth_base.tsv"),
        synthetic_base.to_owned() + &scaling_rows,
    )
    .unwrap();
    fs::write(
        out_dir.join("synth_cand.tsv"),
        synthetic_cand.to_owned() + &scaling_rows,
    )
    .unwrap();

    let diff = Command::new(&omega)
        .current_dir(&root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--run-directories-readonly",
            &ro_mount,
            "--run-directories-readwrite",
            &rw_mount,
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/omega",
            omega_str,
        ])
        .arg(&bench_build)
        .args(["--", "diff", "/out/synth_base.tsv", "/out/synth_cand.tsv"])
        .output()
        .unwrap();
    assert!(diff.status.success(), "{}", show(&diff));
    let diff_stdout = String::from_utf8_lossy(&diff.stdout);
    assert!(diff_stdout.contains("[diff] synth"), "{}", show(&diff));
    for (family, result) in [("scale_files", "ok"), ("scale_joins", "SCALING REGRESSION")] {
        let prefix = format!("[diff-scaling] {family} |");
        let row = diff_stdout
            .lines()
            .find(|line| line.starts_with(&prefix))
            .unwrap();
        assert_eq!(row.rsplit('|').next().unwrap().trim(), result, "{row}");
    }
    assert!(diff_stdout.contains("MORE INPUT"), "{}", show(&diff));
    assert!(diff_stdout.contains("SLOWER RATE"), "{}", show(&diff));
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
            let columns = row.split('|').map(str::trim).collect::<Vec<_>>();
            assert_eq!(&columns[5..7], &["-", "-"], "{row}");
        }
    }
}

#[test]
fn tools_bench_runtime_lists_verifies_runs_and_diffs() {
    let root = repo_root();
    let omega = omega_bin();
    let bench_build = root.join("tools/bench/build.omg");
    let workloads = root.join("tools/bench/workloads");
    let runtime_dir = root.join("tools/bench/runtime");
    let omega_source_dir = root.join("source/subsystems/source");
    let scratch = TemporaryDirectory::create("bench-runtime-runner", false).unwrap();
    let out_dir = scratch.path().join("out");
    let bins_dir = out_dir.join("bins");
    let build_call_heavy = scratch.path().join("build_call_heavy");
    fs::create_dir_all(&bins_dir).unwrap();

    // Build one lightweight frozen runtime kernel (`call_heavy`) natively so the
    // test verifies native/Psi agreement and real native timing end-to-end.
    let built = Command::new(&omega)
        .current_dir(&root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args(["build", "--build-dir"])
        .arg(&build_call_heavy)
        .arg(runtime_dir.join("call_heavy/build.omg"))
        .output()
        .unwrap();
    assert!(built.status.success(), "{}", show(&built));

    let exe_name = if cfg!(windows) {
        "omega-program.exe"
    } else {
        "omega-program"
    };
    let bin_name = if cfg!(windows) {
        "bench_runtime_call_heavy.exe"
    } else {
        "bench_runtime_call_heavy"
    };
    let built_exe = build_call_heavy.join(exe_name);
    let copied_bin = bins_dir.join(bin_name);
    fs::copy(&built_exe, &copied_bin).unwrap();

    let ro_workloads = format!("{}::/workloads", workloads.display());
    let ro_runtime = format!("{}::/tools/bench/runtime", runtime_dir.display());
    let ro_source = format!("{}::/source/subsystems/source", omega_source_dir.display());
    let rw_out = format!("{}::/out", out_dir.display());
    let omega_str = omega.to_str().unwrap();
    let bin_str = copied_bin.to_str().unwrap();

    // 1. `runtime-list` prints all 5 frozen runtime/v1 kernels.
    let list = Command::new(&omega)
        .current_dir(&root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--run-directories-readonly",
            &ro_workloads,
            "--run-directories-readonly",
            &ro_runtime,
            "--run-directories-readonly",
            &ro_source,
            "--run-directories-readwrite",
            &rw_out,
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/omega",
            omega_str,
        ])
        .arg(&bench_build)
        .args(["--", "runtime-list"])
        .output()
        .unwrap();
    assert!(list.status.success(), "{}", show(&list));
    let list_stdout = String::from_utf8_lossy(&list.stdout);
    for expected in [
        "omega_lexer",
        "numerical",
        "aggregate_memory",
        "call_heavy",
        "simd",
        "prism_dsp",
    ] {
        assert!(
            list_stdout.contains(expected),
            "missing `{expected}` in runtime-list output:\n{list_stdout}"
        );
    }

    // 2. `runtime --only call_heavy --runs 1 --iters 8 --out /out/rt_base.tsv`
    // verifies native/Psi agreement, executes the compiled binary, and writes TSV.
    let run = Command::new(&omega)
        .current_dir(&root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--run-directories-readonly",
            &ro_workloads,
            "--run-directories-readonly",
            &ro_runtime,
            "--run-directories-readonly",
            &ro_source,
            "--run-directories-readwrite",
            &rw_out,
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/omega",
            omega_str,
            "--run-program-read",
            "workloads",
            "--run-program-read",
            "tools/bench/runtime",
            "--run-program-read",
            "source/subsystems/source",
            "--run-program-timeout",
            "120000",
            "--run-program",
            "/kernels/call_heavy",
            bin_str,
            "--run-program-timeout",
            "120000",
        ])
        .arg(&bench_build)
        .args([
            "--",
            "runtime",
            "--only",
            "call_heavy",
            "--runs",
            "1",
            "--iters",
            "8",
            "--out",
            "/out/rt_base.tsv",
        ])
        .output()
        .unwrap();
    assert!(run.status.success(), "{}", show(&run));
    let run_stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        run_stdout.contains("[runtime/v1] call_heavy"),
        "{}",
        show(&run)
    );
    assert!(run_stdout.contains("verify: AGREE"), "{}", show(&run));
    assert!(run_stdout.contains("status: PASS"), "{}", show(&run));
    assert!(run_stdout.contains("bin: "), "{}", show(&run));

    let rt_tsv = fs::read_to_string(out_dir.join("rt_base.tsv")).unwrap();
    assert!(
        rt_tsv.starts_with("# omega-runtime-bench-results/1\n"),
        "unexpected rt_base.tsv:\n{rt_tsv}"
    );
    assert!(
        rt_tsv.contains("\nR\tcall_heavy\tPASS\tAGREE\t"),
        "{rt_tsv}"
    );

    // 3. `runtime-diff` reports speedups on matching checksums and rejects checksum mismatches.
    let synth_base = concat!(
        "# omega-runtime-bench-results/1\n",
        "R\tcall_heavy\tPASS\tAGREE\t3\t40000\t5120000\tdispatches\t0\t123456789\t200000000\t250000000\t200000000\t3600000\t68096\n",
    );
    let synth_fast = concat!(
        "# omega-runtime-bench-results/1\n",
        "R\tcall_heavy\tPASS\tAGREE\t3\t40000\t5120000\tdispatches\t0\t123456789\t150000000\t200000000\t150000000\t3600000\t65536\n",
    );
    let synth_bad_chk = concat!(
        "# omega-runtime-bench-results/1\n",
        "R\tcall_heavy\tPASS\tAGREE\t3\t40000\t5120000\tdispatches\t0\t999999999\t150000000\t200000000\t150000000\t3600000\t65536\n",
    );
    fs::write(out_dir.join("rt_synth_base.tsv"), synth_base).unwrap();
    fs::write(out_dir.join("rt_synth_fast.tsv"), synth_fast).unwrap();
    fs::write(out_dir.join("rt_synth_bad.tsv"), synth_bad_chk).unwrap();

    let compare = |candidate: &str| {
        Command::new(&omega)
            .current_dir(&root)
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args([
                "run",
                "--run-directories-readonly",
                &ro_workloads,
                "--run-directories-readwrite",
                &rw_out,
                "--run-allow",
                "ProgramLaunch",
                "--run-program",
                "/tools/omega",
                omega_str,
            ])
            .arg(&bench_build)
            .args(["--", "runtime-diff", "/out/rt_synth_base.tsv", candidate])
            .output()
            .unwrap()
    };
    let diff_ok = compare("/out/rt_synth_fast.tsv");
    assert!(diff_ok.status.success(), "{}", show(&diff_ok));
    let diff_ok_stdout = String::from_utf8_lossy(&diff_ok.stdout);
    assert!(
        diff_ok_stdout.contains("FASTER (>=5%)"),
        "{}",
        show(&diff_ok)
    );

    let diff_bad = compare("/out/rt_synth_bad.tsv");
    assert!(
        !diff_bad.status.success(),
        "checksum mismatch must fail runtime-diff: {}",
        show(&diff_bad)
    );
    let diff_bad_stdout = String::from_utf8_lossy(&diff_bad.stdout);
    assert!(
        diff_bad_stdout.contains("CHECKSUM/FAIL"),
        "{}",
        show(&diff_bad)
    );

    // A passing matched row used to hide every subsequent candidate-only or duplicate row.
    for (name, diagnostic) in [
        (
            "rust_psi00_lexer",
            "candidate-only kernel rust_psi00_lexer (FAIL)",
        ),
        ("call_heavy", "duplicate candidate kernel call_heavy"),
    ] {
        let failed = format!("R\t{name}\tFAIL\tSKIP\t3\t1\t1\tbytes\t1\t12345\t0\t0\t0\t0\t0\n");
        fs::write(
            out_dir.join("rt_extra.tsv"),
            format!("{synth_fast}{failed}"),
        )
        .unwrap();
        let extra = compare("/out/rt_extra.tsv");
        assert_eq!(extra.status.code(), Some(1), "{}", show(&extra));
        let output = String::from_utf8_lossy(&extra.stdout);
        assert!(!output.contains("dKernel"), "{}", show(&extra));
        assert!(output.contains(diagnostic), "{}", show(&extra));
    }
}

#[test]
fn tools_bench_runtime_prism_dsp_agrees_between_psi_and_native() {
    let root = repo_root();
    let omega = omega_bin();
    let bench_build = root.join("tools/bench/build.omg");
    let prism_build = root.join("tools/bench/runtime/prism_dsp/build.omg");
    let workloads = root.join("tools/bench/workloads");
    let runtime_dir = root.join("tools/bench/runtime");
    let omega_source_dir = root.join("source/subsystems/source");

    let scratch = TemporaryDirectory::create("bench-prism-dsp", false).unwrap();
    let out_dir = scratch.path().join("out");
    let bins_dir = out_dir.join("bins");
    let build_host = scratch.path().join("build_host");
    fs::create_dir_all(&bins_dir).unwrap();

    // 1. Build `prism_dsp` for the host native target.
    let built = Command::new(&omega)
        .current_dir(&root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args(["build", "--build-dir"])
        .arg(&build_host)
        .arg(&prism_build)
        .output()
        .unwrap();
    assert!(built.status.success(), "{}", show(&built));

    // Also verify cross-compilation to linux_x86_64 and linux_arm64.
    for target in ["linux_x86_64", "linux_arm64"] {
        let build_cross = scratch.path().join(format!("build_{target}"));
        let cross = Command::new(&omega)
            .current_dir(&root)
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args(["build", "--target", target, "--build-dir"])
            .arg(&build_cross)
            .arg(&prism_build)
            .output()
            .unwrap();
        assert!(cross.status.success(), "{target}: {}", show(&cross));
    }

    let exe_name = if cfg!(windows) {
        "omega-program.exe"
    } else {
        "omega-program"
    };
    let bin_name = if cfg!(windows) {
        "bench_runtime_prism_dsp.exe"
    } else {
        "bench_runtime_prism_dsp"
    };
    let copied_bin = bins_dir.join(bin_name);
    fs::copy(build_host.join(exe_name), &copied_bin).unwrap();

    // 2. Run through `tools/bench` (`runtime --only prism_dsp`) to verify Psi/native agreement.
    let run = Command::new(&omega)
        .current_dir(&root)
        .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
        .args([
            "run",
            "--psi-work-budget",
            "100000000",
            "--run-directories-readonly",
            &format!("{}::/workloads", workloads.display()),
            "--run-directories-readonly",
            &format!("{}::/tools/bench/runtime", runtime_dir.display()),
            "--run-directories-readonly",
            &format!("{}::/source/subsystems/source", omega_source_dir.display()),
            "--run-directories-readwrite",
            &format!("{}::/out", out_dir.display()),
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/tools/omega",
            omega.to_str().unwrap(),
            "--run-program-read",
            "workloads",
            "--run-program-read",
            "tools/bench/runtime",
            "--run-program-read",
            "source/subsystems/source",
            "--run-program-timeout",
            "120000",
            "--run-program",
            "/kernels/prism_dsp",
            copied_bin.to_str().unwrap(),
            "--run-program-timeout",
            "120000",
        ])
        .arg(&bench_build)
        .args([
            "--",
            "runtime",
            "--only",
            "prism_dsp",
            "--runs",
            "1",
            "--iters",
            "4",
            "--out",
            "/out/prism_rt.tsv",
        ])
        .output()
        .unwrap();
    assert!(run.status.success(), "{}", show(&run));
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(stdout.contains("[runtime/v1] prism_dsp"), "{}", show(&run));
    assert!(stdout.contains("verify: AGREE"), "{}", show(&run));
    assert!(stdout.contains("status: PASS"), "{}", show(&run));
}
