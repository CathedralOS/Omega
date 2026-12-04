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

    // 3. `diff` classifies `MORE INPUT` vs `SLOWER RATE` regressions cleanly.
    let synthetic_base = concat!(
        "# omega-bench-results/1\n",
        "W\tsynth\thost\tcheck\t3\tPASS\t100000000\t90000000\t104857600\t10\t5\t0\t2\t1\t4\n",
        "S\tsynth\tProduct (source)\tPsi 05: PreparedTypedTrees -> LoweredProgram\t10000\t1\t1000\tprepared_bodies\t5000\tlowered_instructions\n",
        "S\tsynth\tProduct (source)\tPsi 06: LoweredProgram -> CheckedProgram\t20000\t1\t5000\tlowered_instructions\t5000\tchecked_instructions\n",
    );
    let synthetic_cand = concat!(
        "# omega-bench-results/1\n",
        "W\tsynth\thost\tcheck\t3\tPASS\t150000000\t140000000\t125829120\t15\t8\t0\t2\t1\t4\n",
        "S\tsynth\tProduct (source)\tPsi 05: PreparedTypedTrees -> LoweredProgram\t15000\t1\t1500\tprepared_bodies\t7500\tlowered_instructions\n",
        "S\tsynth\tProduct (source)\tPsi 06: LoweredProgram -> CheckedProgram\t30000\t1\t5000\tlowered_instructions\t5000\tchecked_instructions\n",
    );
    fs::write(out_dir.join("synth_base.tsv"), synthetic_base).unwrap();
    fs::write(out_dir.join("synth_cand.tsv"), synthetic_cand).unwrap();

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
    assert!(diff_stdout.contains("MORE INPUT"), "{}", show(&diff));
    assert!(diff_stdout.contains("SLOWER RATE"), "{}", show(&diff));
}
