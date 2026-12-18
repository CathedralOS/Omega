/*
Support module for `vm`: unit tests covering label/path validation, POSIX job
script generation, report and log parsing, binary fetch stream unpacking, and
orchestration CLI parsing.
*/

use std::path::PathBuf;

use super::orchestrate::{
    bench_refresh_job_script, classify_complexity_outcome, complexity_job_script,
    default_wasm_samples, parse_bench_refresh_args, parse_complexity_args, parse_qualify_args,
    parse_status_refresh_args, qualify_job_script, remote_workspace_prelude,
    status_refresh_job_script,
};
use super::*;
use crate::execution;

fn report(text: &str) -> Report {
    one_report("vm", text).expect("one record")
}

fn strings(values: &[&str]) -> Vec<String> {
    values.iter().map(|value| (*value).to_owned()).collect()
}

#[test]
fn labels_are_plain_folder_names() {
    for good in ["both-output", "xtask_tests.2", "A1"] {
        assert!(validate_label(good).is_ok(), "{good}");
    }
    for bad in ["", "-x", ".hidden", "a b", "a/b", "a'b", "a;b", "é"] {
        assert!(validate_label(bad).is_err(), "{bad}");
    }
}

#[test]
fn relative_paths_reject_traversal_and_absolute_paths() {
    for good in [
        "artifacts",
        "artifacts/summary.md",
        "wiki/benchmarks/data/macos_arm64--apple-m4-10c-16g.json",
    ] {
        assert!(validate_relative_path(good).is_ok(), "{good}");
    }
    for bad in [
        "",
        "/etc/passwd",
        "../secret",
        "artifacts/../escape",
        "a\\b",
        ".",
        "a/./b",
        "line\nbreak",
    ] {
        assert!(validate_relative_path(bad).is_err(), "{bad}");
    }
}

#[test]
fn a_job_runs_as_written_with_lf_lines_and_an_interpreter() {
    assert_eq!(
        normalize_job("#!/usr/bin/env bash\r\necho hi"),
        "#!/usr/bin/env bash\necho hi\n"
    );
    assert_eq!(normalize_job("echo hi\n"), "#!/bin/sh\necho hi\n");
    assert_eq!(
        command_job(&["sh".into(), "-c".into(), "echo 'it'".into()]),
        "#!/bin/sh\n# Written by `cargo xtask vm start`.\nexec 'sh' '-c' 'echo '\\''it'\\'''\n"
    );
}

#[test]
fn the_heredoc_delimiter_never_ends_the_body_early() {
    assert_eq!(delimiter("echo hi\n"), "OMEGA_VM_JOB_0");
    assert_eq!(
        delimiter("OMEGA_VM_JOB_0\nOMEGA_VM_JOB_1\n"),
        "OMEGA_VM_JOB_2"
    );
    assert_eq!(
        heredoc("\"$f\"", "OMEGA_VM_JOB_0\n"),
        "cat > \"$f\" <<'OMEGA_VM_JOB_1'\nOMEGA_VM_JOB_0\nOMEGA_VM_JOB_1\n"
    );
}

#[test]
fn the_start_script_runs_the_job_under_vm_heavy_and_waits_for_its_verdict() {
    let script = start_script(
        "both-output",
        "#!/bin/sh\necho hi\n",
        Some("1.29.2-omega.2"),
    );
    assert!(script.contains("label='both-output'\n"));
    assert!(script.contains("\"$HOME/omega-agent/bin/vm-heavy\" \"$label\" sh -c"));
    assert!(script.contains("ulimit -n 10240"));
    assert!(script.contains("mbx=\"$HOME/.cache/omega-mbx-bin/\"'1.29.2-omega.2'\n"));
    assert!(script.contains("nice -n 19 sh \"$dir/run.sh\""));
    assert!(script.contains("PriorityClass = [uint32]64"));
    assert!(script.contains("[ $i -lt 60 ]"));
    assert!(script.ends_with("report \"$dir\" full\n"));
    assert!(!script.contains('\r'));
}

#[test]
fn records_parse_with_the_log_kept_byte_for_byte() {
    let text = "label both-output\npath /home/j/omega-agent/jobs/both-output\nnow 1000\n\
                started 100\nrunning 110\nalive\nlog\nfirst\r\nlog\nlabel x\n";
    let report = report(text);
    assert_eq!(report.label, "both-output");
    assert_eq!(report.started, Some(100));
    assert_eq!(report.running, Some(110));
    assert!(report.alive);
    assert_eq!(report.log.as_deref(), Some("first\r\nlog\nlabel x\n"));
    assert_eq!(report.state(), State::Running);
    assert_eq!(report.elapsed(), Some(890));
}

#[test]
fn a_list_reads_the_lock_owner_and_every_record() {
    let text = "lock both-output, since 11-23 07:05\n\
                label a\npath /j/a\nnow 50\nstarted 1\nrunning 2\nexit 0 40\n\
                label b\npath /j/b\nnow 50\nstarted 3\nexit 75 4\n";
    let (lock, reports) = parse_reports(text).unwrap();
    assert_eq!(lock.as_deref(), Some("both-output, since 11-23 07:05"));
    assert_eq!(reports.len(), 2);
    assert_eq!(reports[0].state(), State::Finished(0));
    assert_eq!(reports[0].elapsed(), Some(38));
    assert_eq!(reports[1].state(), State::Refused);
    let (lock, reports) = parse_reports("lock\n").unwrap();
    assert_eq!(lock, None);
    assert!(reports.is_empty());
}

#[test]
fn states_follow_the_runner_and_its_exit_record() {
    let starting = Report {
        now: 10,
        started: Some(1),
        alive: true,
        ..Report::default()
    };
    assert_eq!(starting.state(), State::Starting);
    let lost = Report {
        running: Some(2),
        ..Report::default()
    };
    assert_eq!(lost.state(), State::Lost);
    // A job that ran and itself exited 75 failed; vm-heavy did not refuse it.
    let failed = Report {
        running: Some(2),
        exit: Some((75, 9)),
        ..Report::default()
    };
    assert_eq!(failed.state(), State::Finished(75));
    let legacy = report("label old\npath /j/old\nnow 50\nstarted 1\nrunning 2\nexit 143\n");
    assert_eq!(legacy.state(), State::Finished(143));
    assert!(parse_reports("now 1\n").is_err());
    assert!(parse_reports("label a\nexit zero 1\n").is_err());
    assert!(parse_reports("label a\nexit zero\n").is_err());
    assert!(parse_reports("label a\nsurprise\n").is_err());
}

#[test]
fn empty_metadata_fields_do_not_break_status_parsing() {
    let text = "lock\n\
                label partial-exit\npath /j/partial-exit\nnow 50\nstarted \nexit 143\n\
                label partial-lost\npath /j/partial-lost\nnow 50\nstarted   \nrunning \nexit \n";
    let (lock, reports) = parse_reports(text).unwrap();
    assert_eq!(lock, None);
    assert_eq!(reports.len(), 2);

    assert_eq!(reports[0].started, None);
    assert_eq!(reports[0].state(), State::Finished(143));
    assert_eq!(reports[0].elapsed(), None);
    assert_eq!(
        headline("omega-mac", &reports[0]),
        "omega-mac partial-exit: failed, exit 143, 0s ago"
    );

    assert_eq!(reports[1].started, None);
    assert_eq!(reports[1].running, None);
    assert_eq!(reports[1].exit, None);
    assert_eq!(reports[1].state(), State::Lost);
    assert_eq!(
        headline("omega-mac", &reports[1]),
        "omega-mac partial-lost: lost: its runner is gone without an exit record (VM restart or kill?)"
    );

    // Non-empty invalid values still fail closed.
    assert!(parse_reports("label a\nstarted nope\n").is_err());
    assert!(parse_reports("label a\nrunning nope\n").is_err());

    let script = status_script(None);
    assert!(script.contains("if [ -s \"$d/$f\" ]; then"));
    assert!(script.contains("if [ -n \"$value\" ]; then"));
}

#[test]
fn the_summary_counts_test_lines_and_groups_divergence_and_error_lines() {
    let log = "\
running 3 tests
test a ... ok
test b ... FAILED
test c ... ignored, slow
test d ... ok\r
progress 10%\rtest e ... ok
DIVERGENCE: native 0 vs interp 1
  DIVERGENCE: native 0 vs interp 1
DIVERGENCE: native 2 vs interp crash Trap
error[E0425]: cannot find value `x`
error: test failed, to rerun pass `--test run`
test result: ok. 2 passed; 1 failed; 1 ignored
";
    let summary = summarize(log);
    assert_eq!(summary.passed, 3);
    assert_eq!(summary.failed, vec!["b".to_owned()]);
    assert_eq!(summary.ignored, 1);
    assert_eq!(
        summary.divergences.lines,
        vec![
            ("DIVERGENCE: native 0 vs interp 1".to_owned(), 2),
            ("DIVERGENCE: native 2 vs interp crash Trap".to_owned(), 1),
        ]
    );
    assert_eq!(summary.errors.total(), 2);
}

#[test]
fn status_shows_counts_groups_and_the_last_lines() {
    let report = Report {
        label: "both-output".into(),
        path: "/j/both-output".into(),
        now: 1300,
        started: Some(100),
        running: Some(110),
        alive: true,
        log: Some("test a ... ok\ntest b ... FAILED\nDIVERGENCE: x\nDIVERGENCE: x\nlast\n".into()),
        ..Report::default()
    };
    assert_eq!(
        render("omega-linux", &report, 2),
        "\
omega-linux both-output: running for 19m 50s
  tests: 1 ok, 1 FAILED, 0 ignored
  FAILED:
    b
  DIVERGENCE lines: 2
    2x DIVERGENCE: x
  last 2 of 5 lines of /j/both-output/log:
    DIVERGENCE: x
    last
"
    );
    let done = Report {
        exit: Some((101, 1200)),
        alive: false,
        ..report
    };
    assert_eq!(
        headline("omega-linux", &done),
        "omega-linux both-output: failed, exit 101, after 18m 10s, 1m 40s ago"
    );
    assert_eq!(duration(3725), "1h 02m 05s");
    assert_eq!(duration(7), "7s");
    assert_eq!(exit_code(101), 101);
    assert_eq!(exit_code(300), 1);
    assert_eq!(exit_code(-1), 1);
}

#[test]
fn view_options_sit_beside_the_positional_arguments() {
    let args = strings(&["omega-linux", "job", "--lines", "3"]);
    let (positional, lines) = parse_view(&args, false).unwrap();
    assert_eq!(positional, vec!["omega-linux", "job"]);
    assert_eq!(lines, Some(3));
    let all = strings(&["omega-linux", "job", "--all"]);
    assert_eq!(parse_view(&all, true).unwrap().1, None);
    assert!(parse_view(&all, false).is_err());
}

#[test]
fn fetch_stream_unpacks_binary_file_and_nested_directories_safely() {
    let temp_root = execution::reserve_directory(&std::env::temp_dir()).unwrap();

    // Single binary file with NUL bytes and CRLF preserved byte-for-byte.
    let mut single_stream = b"TYPE file\r\nSIZE 7\r\n".to_vec();
    single_stream.extend_from_slice(b"a\0\r\n\xffxy");
    let single_file = temp_root.join("out/binary.dat");
    let single_summary = unpack_fetch_stream(&single_stream, &single_file).unwrap();
    assert_eq!(
        single_summary,
        FetchSummary {
            file_count: 1,
            byte_count: 7,
        }
    );
    assert_eq!(fs::read(&single_file).unwrap(), b"a\0\r\n\xffxy");

    // Multi-file directory stream including nested subpaths and an empty file.
    let dir_stream = b"TYPE dir\nFILE summary.md\nSIZE 4\n# okFILE nested/a.exit\nSIZE 2\n0\nFILE nested/empty.err\nSIZE 0\n";
    let dir_out = temp_root.join("bundle");
    let dir_summary = unpack_fetch_stream(dir_stream, &dir_out).unwrap();
    assert_eq!(
        dir_summary,
        FetchSummary {
            file_count: 3,
            byte_count: 6,
        }
    );
    assert_eq!(
        fs::read_to_string(dir_out.join("summary.md")).unwrap(),
        "# ok"
    );
    assert_eq!(
        fs::read_to_string(dir_out.join("nested/a.exit")).unwrap(),
        "0\n"
    );
    assert_eq!(fs::read(dir_out.join("nested/empty.err")).unwrap(), b"");

    // Hostile traversal header is rejected without writing outside target.
    let bad_stream = b"TYPE dir\nFILE ../escape.txt\nSIZE 3\nbad";
    let err = unpack_fetch_stream(bad_stream, &temp_root.join("safe")).unwrap_err();
    assert!(err.contains("cannot contain"), "{err}");
    assert!(!temp_root.join("escape.txt").exists());

    // Truncated payload is rejected.
    let truncated = b"TYPE file\nSIZE 10\nshort";
    assert!(unpack_fetch_stream(truncated, &temp_root.join("trunc")).is_err());

    fs::remove_dir_all(temp_root).unwrap();
}

#[test]
fn complexity_outcome_classification_matches_advisory_contract() {
    assert_eq!(
        classify_complexity_outcome(0, "Baseline\nCurrent\nUnchanged advisory evidence\n"),
        "Unchanged"
    );
    assert_eq!(
        classify_complexity_outcome(1, "Review required · work ceiling increased\n"),
        "Increased"
    );
    assert_eq!(
        classify_complexity_outcome(1, "Review required · work ceiling decreased\n"),
        "Decreased"
    );
    assert_eq!(
        classify_complexity_outcome(1, "Review required · incomplete analysis\n"),
        "Incomplete"
    );
    assert_eq!(
        classify_complexity_outcome(1, "Review required · numeric coverage changed\n"),
        "Coverage changed"
    );
    assert_eq!(
        classify_complexity_outcome(
            1,
            "Review required · entry, attribution or expression changed\n"
        ),
        "Evidence changed"
    );
    assert_eq!(classify_complexity_outcome(75, ""), "Runner busy");
    assert_eq!(classify_complexity_outcome(124, ""), "Timed out");
    assert_eq!(classify_complexity_outcome(137, ""), "Timed out");
    assert_eq!(
        classify_complexity_outcome(2, "error: arbitrary diagnostic"),
        "Unavailable"
    );
}

#[test]
fn complexity_script_builds_only_base_analyzer_and_uses_posix_sh() {
    let options = parse_complexity_args(&strings(&["--pr", "14757", "--post-comment"]))
        .unwrap()
        .unwrap();
    assert_eq!(options.host, "omega-linux");
    assert_eq!(options.pr_number, Some(14757));
    assert!(options.post_comment);

    assert!(parse_complexity_args(&strings(&["--post-comment"])).is_err());
    assert!(
        parse_complexity_args(&strings(&["--pr", "1", "--post-comment", "--no-follow"])).is_err()
    );

    let script = complexity_job_script(
        "1111111111111111111111111111111111111111",
        "2222222222222222222222222222222222222222",
        Some("refs/pull/14757/head"),
        "linux_x86_64",
        250_000,
        90,
        None,
    );
    assert!(script.starts_with("#!/bin/sh\n"));
    assert!(!script.contains('\r'));
    assert!(script.contains("cd \"$base_wt\"\n  mbx build --release --locked -p omega"));
    assert!(script.contains("export OMEGA_LIBRARY_ROOT=\"$base_wt/source/library\""));
    assert!(script.contains("complexity/valid/traversal:pairs"));
    assert!(script.contains("complexity/valid/traversal:main"));
    assert!(script.contains("refs/pull/14757/head"));
    assert!(!script.contains("cd \"$head_wt\""));
}

#[test]
fn status_refresh_defaults_to_lan_fleet_and_preserves_exit_1_reports() {
    let defaults = parse_status_refresh_args(&[]).unwrap().unwrap();
    assert_eq!(
        defaults.hosts,
        vec!["omega-linux", "omega-win", "omega-mac"]
    );
    assert_eq!(defaults.out_path, PathBuf::from("wiki/status/status.json"));
    assert_eq!(defaults.jobs, 4);

    let custom = parse_status_refresh_args(&strings(&[
        "--host",
        "omega-linux",
        "--filter",
        "samples/programs/basics/standalone",
        "--profile",
        "release",
        "--repo",
        "omega-linux=/srv/Omega",
    ]))
    .unwrap()
    .unwrap();
    assert_eq!(custom.hosts, vec!["omega-linux"]);
    assert_eq!(custom.profile, "release");
    assert_eq!(
        custom.remote_repos.get("omega-linux").map(String::as_str),
        Some("/srv/Omega")
    );
    assert!(parse_status_refresh_args(&strings(&["--check-only", "--source-only"])).is_err());

    let script = status_refresh_job_script(
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        &custom,
        Some("/srv/Omega"),
    );
    assert!(script.contains("explicit_repo='/srv/Omega'"));
    assert!(script.contains("git -C \"$worktree_dir\" clean -fdx -- samples"));
    assert!(script.contains("mbx xtask sample-gate --filter 'samples/programs/basics/standalone' --jobs 4 --out \"$artifacts/sample-gate.json\""));
    assert!(script.contains("if [ -s \"$artifacts/sample-gate.json\" ] && [ \"$code\" -le 1 ]"));
}

#[test]
fn bench_refresh_requires_host_and_safe_data_file() {
    assert!(parse_bench_refresh_args(&[]).is_err());
    assert!(
        parse_bench_refresh_args(&strings(&[
            "--host",
            "omega-mac",
            "--data-file",
            "../outside.json",
        ]))
        .is_err()
    );
    assert!(
        parse_bench_refresh_args(&strings(&[
            "--host",
            "omega-mac",
            "--data-file",
            "wiki/benchmarks/data/macos_arm64--apple-m4-10c-16g.json",
            "--skip-build",
        ]))
        .is_err()
    );

    let options = parse_bench_refresh_args(&strings(&[
        "--host",
        "omega-mac",
        "--data-file",
        "wiki/benchmarks/data/macos_arm64--apple-m4-10c-16g.json",
        "--runs",
        "3",
        "--skip-pillars",
    ]))
    .unwrap()
    .unwrap();
    let script = bench_refresh_job_script("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", &options);
    assert!(script.contains("mbx build --release --locked -p omega"));
    assert!(script.contains("mbx xtask bench all --out-dir \"$artifacts/bench-out\" --data-file 'wiki/benchmarks/data/macos_arm64--apple-m4-10c-16g.json' --build-wall-s \"$build_wall_s\" --runs 3 --skip-pillars --build-rust-lexer"));
    assert!(script.contains("cp \"$worktree_dir/$data_file\" \"$artifacts/host.json\""));

    let skip_rust = parse_bench_refresh_args(&strings(&[
        "--host",
        "omega-mac",
        "--data-file",
        "wiki/benchmarks/data/macos_arm64--apple-m4-10c-16g.json",
        "--skip-rust-lexer",
    ]))
    .unwrap()
    .unwrap();
    assert!(!skip_rust.build_rust_lexer);
    assert!(skip_rust.skip_rust_lexer);
}

#[test]
fn qualify_defaults_cover_retired_wasm_qualification_workflow() {
    let wasm_wasi = parse_qualify_args(&strings(&["--target", "wasm32_wasi"]))
        .unwrap()
        .unwrap();
    assert_eq!(wasm_wasi.host, "omega-linux");
    assert!(wasm_wasi.run_wasm_suite);
    assert_eq!(wasm_wasi.samples, default_wasm_samples("wasm32_wasi"));
    assert!(
        wasm_wasi
            .samples
            .contains("samples/programs/basics/standalone")
    );
    assert!(
        wasm_wasi
            .samples
            .contains("samples/programs/text/byte_pattern_search")
    );

    let wasm64 = parse_qualify_args(&strings(&["--target", "wasm64_wasi", "--skip-wasm-suite"]))
        .unwrap()
        .unwrap();
    assert_eq!(wasm64.host, "omega-linux");
    assert!(!wasm64.run_wasm_suite);
    assert_eq!(
        wasm64.samples,
        "samples/programs/arithmetic/invalid_fixed_limb_bignum"
    );

    // Non-Wasm requires both --host and --samples.
    assert!(parse_qualify_args(&strings(&["--target", "linux_x86_64"])).is_err());
    assert!(parse_qualify_args(&strings(&["--host", "omega-linux"])).is_err());

    let script = qualify_job_script("cccccccccccccccccccccccccccccccccccccccc", &wasm_wasi);
    assert!(script.contains("wasmtime --version"));
    assert!(script.contains("mbx test -p omega --test wasm_compare_tests"));
    assert!(script.contains("mbx xtask qualify --target 'wasm32_wasi'"));
}

#[test]
fn remote_workspace_prelude_discovers_agent_sibling_repo_for_macos() {
    let prelude = remote_workspace_prelude(None);
    assert!(prelude.contains("agent_parent=$(dirname \"$(cd \"$HOME/omega-agent\" && pwd -P)\")"));
    assert!(
        prelude.contains("\"$HOME/Omega\" \"$agent_parent/Omega\" \"$HOME/Development/Omega\"")
    );
    assert!(prelude.contains("git -C \"$worktree_dir\" clean -fd"));
}
