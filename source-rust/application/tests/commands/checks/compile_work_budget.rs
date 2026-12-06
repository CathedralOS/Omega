//! Deterministic compile-work budgets for cold compilation of `public_values`.
//!
//! Wall-clock timings vary across hosts and background load, so this test pins
//! exact integer work counts emitted by `omega build --timings` with an empty
//! `OMEGA_CACHE_DIR`. Each ceiling guards a specific regression class that has
//! caused multi-second cold-compile blowups on `main`:
//! - `kernel_verifications`: proof-search / cyclic-join fact snowballing
//! - `join_prepares` & `join_plan_discards`: whole-program cache invalidation
//! - `result_summary_evals`: fixpoint oscillation in result summary inference
//! - `compile_time_judgments`: dropped layout-policy or round-caller sharing
//! - `lowered_machines`: uncalled-helper or witness lowering blowups
//!
//! When an optimization lowers a baseline, ratchet its ceiling down in the same PR.

#[path = "../../support/mod.rs"]
mod support;

use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

// Baselines measured on `main` (2026-12-06) on cold
// `public_values/build.omg --target linux_x86_64`:
//   kernel_verifications   = 11_592
//   join_prepares          =  2_231
//   join_plan_discards     =      0
//   result_summary_evals   =      0
//   compile_time_judgments =      2
//   lowered_machines       =  1_363
const BUDGETS: [(&str, u64, bool, &str); 6] = [
    (
        "kernel_verifications",
        15_000,
        true,
        "proof-search or cyclic-join fact blowup in Stage 06",
    ),
    (
        "join_prepares",
        2_700,
        true,
        "join-plan cache misses or repeated join replay in Stage 06",
    ),
    (
        "join_plan_discards",
        0,
        false,
        "over-broad join-plan invalidation in Stage 06 formation",
    ),
    (
        "result_summary_evals",
        0,
        false,
        "excessive re-evaluation in Stage 06 result_summaries::infer",
    ),
    (
        "compile_time_judgments",
        4,
        true,
        "dropped SharedLayoutPolicies or RoundCallers sharing in typed-source preparation",
    ),
    (
        "lowered_machines",
        1_500,
        true,
        "excessive witness or uncalled helper lowering in Stage 05",
    ),
];

fn parse_work_counters(stderr: &str) -> Vec<(&str, u64)> {
    let line = stderr
        .lines()
        .find_map(|line| line.strip_prefix("Work counters:"))
        .unwrap_or_else(|| panic!("missing `Work counters:` line in --timings stderr:\n{stderr}"));
    line.split_whitespace()
        .map(|token| {
            let (name, value) = token
                .split_once('=')
                .unwrap_or_else(|| panic!("malformed work counter `{token}` in `{line}`"));
            let count = value
                .parse::<u64>()
                .unwrap_or_else(|error| panic!("invalid count for `{name}` (`{value}`): {error}"));
            (name, count)
        })
        .collect()
}

#[test]
fn cold_public_values_stays_within_deterministic_work_budgets() {
    let root = support::repository_root();
    let fixture =
        root.join("source-rust/application/tests/fixtures/filesystem/run/public_values/build.omg");
    let unique = format!(
        "omega_work_budget_{}_{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos()
    );
    let scratch = std::env::temp_dir().join(unique);
    let cache_dir = scratch.join("cache");
    let build_dir = scratch.join("build");
    std::fs::create_dir_all(&cache_dir).expect("create temp cache dir");
    std::fs::create_dir_all(&build_dir).expect("create temp build dir");

    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "build",
            "--timings",
            "--target",
            "linux_x86_64",
            "--build-dir",
        ])
        .arg(&build_dir)
        .arg(&fixture)
        .env("OMEGA_CACHE_DIR", &cache_dir)
        .stdin(Stdio::null())
        .output()
        .expect("launch omega build");

    let _ = std::fs::remove_dir_all(&scratch);

    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "cold public_values build failed (exit {:?}):\n{stderr}",
        output.status.code()
    );

    let observed = parse_work_counters(&stderr);
    let mut violations = Vec::new();
    for (name, limit, require_nonzero, cause) in BUDGETS {
        let count = observed
            .iter()
            .find_map(|(key, value)| (*key == name).then_some(*value))
            .unwrap_or_else(|| panic!("missing `{name}` in `Work counters:` output:\n{stderr}"));
        if require_nonzero {
            assert!(
                count > 0,
                "expected `{name}` to be non-zero on cold public_values build (got 0)"
            );
        }
        if count > limit {
            violations.push(format!(
                "  {name}: observed {count} > budget {limit} ({cause})"
            ));
        }
    }

    assert!(
        violations.is_empty(),
        "cold public_values exceeded deterministic compile-work budget(s):\n{}\nfull counters: {:?}\n",
        violations.join("\n"),
        observed
    );
}
