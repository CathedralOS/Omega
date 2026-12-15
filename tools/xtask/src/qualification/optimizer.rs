//! Run independent optimizer checks before qualifying samples. Keep the
//! deliberately incomplete negative fixtures out of the strict positive run.
use crate::execution;
use serde_json::json;
use std::{
    collections::BTreeSet,
    path::Path,
    process::{Command, Stdio},
};

const POSITIVE: &[&str] = &[
    "aegraph::byte_replay::compare_production_traces",
    "aegraph::byte_replay::generated_scalar_matrix",
];
const REQUIRED: &[&str] = &[
    "aegraph::byte_cost::catalog::hosted_catalog",
    "aegraph::byte_cost::catalog::shifted::reject_omissions_same_length_mutations_and_wrong_prices",
    "aegraph::byte_matrix::misdirecting_only_the_duplicate_result_fails_validation",
    "aegraph::byte_oracle::tests::a_partial_incumbent_is_not_a_certificate",
    "aegraph::byte_placement::computed_outputs_still_need_their_producers_when_deferred",
    "aegraph::byte_replay::correspondence::tests::exact_proofs_require_the_same_token_and_subjects",
    "aegraph::byte_replay::correspondence::tests::inventory_rejects_a_wrong_operand_operation_use_or_scratch_destination",
    "aegraph::byte_replay::correspondence::tests::semantically_equal_virtual_copies_can_destroy_a_live_physical_input",
    "aegraph::byte_report::bounded_minima_refuse_missing_and_suboptimal_observations",
    "aegraph::byte_site_replay::image::index::tests::byte_masked_array_excludes_overlapping_writes",
    "aegraph::byte_site_replay::image::index::tests::byte_masked_update_requires_a_fresh_read_after_store",
];

fn passing<'a>(output: &'a str, required: &[&str]) -> Result<BTreeSet<&'a str>, String> {
    let mut names = BTreeSet::new();
    for line in output
        .lines()
        .filter(|line| line.starts_with("test aegraph::"))
    {
        let name = line
            .strip_prefix("test ")
            .and_then(|rest| rest.strip_suffix(" ... ok"))
            .ok_or_else(|| format!("optimizer test did not pass: {line}"))?;
        let name = name.strip_suffix(" - should panic").unwrap_or(name);
        if !names.insert(name) {
            return Err(format!("duplicate optimizer test: {name}"));
        }
    }
    for name in required {
        if !names.contains(name) {
            return Err(format!("missing optimizer test: {name}"));
        }
    }
    let summary = format!(
        "test result: ok. {} passed; 0 failed; 0 ignored; 0 measured; ",
        names.len()
    );
    if names.is_empty() || !output.lines().any(|line| line.starts_with(&summary)) {
        return Err("incomplete optimizer test results".into());
    }
    Ok(names)
}

fn check_reports(log: &str) -> Result<(), String> {
    // These are the lower bounds established by the checked-in dot product
    // and the bounded scalar generator. Reject vacuous success on either ISA.
    for (prefix, min) in [
        ("DAG proof_coverage observed=", 8),
        ("DAG correspondence checked=", 186),
    ] {
        let count = log
            .lines()
            .find_map(|line| line.strip_prefix(prefix))
            .and_then(|rest| rest.split_whitespace().next())
            .and_then(|value| value.parse::<usize>().ok());
        if count.is_none_or(|count| count < min) {
            return Err(format!("incomplete evidence for {prefix}"));
        }
    }
    for (prefix, expected) in [
        (
            "DAG lineage regions=186 indexed_regions=186 legacy_regions=0 checked_transports=2",
            1,
        ),
        (
            "DAG call bindings visits=32 bound=35 bypassed_visits=1 bypassed_calls=0",
            2,
        ),
        ("DAG retained stage=0 calls=37", 2),
        ("DAG final operands functions=32", 2),
    ] {
        if log
            .lines()
            .filter(|line| {
                line.strip_prefix(prefix)
                    .is_some_and(|tail| tail.is_empty() || tail.starts_with(' '))
            })
            .count()
            != expected
        {
            return Err(format!("incomplete optimizer evidence: {prefix}"));
        }
    }
    for isa in ["x86_64", "arm64"] {
        let completed = format!("DAG matrix {isa} replayed=64 ");
        if !log.lines().any(|line| line.starts_with(&completed)) {
            return Err(format!("missing scalar matrix for {isa}"));
        }
        for kind in ["proposal", "region"] {
            let prefix = format!("DAG {kind} {isa} visits captured=");
            let mut counts = log
                .lines()
                .filter_map(|line| line.strip_prefix(&prefix))
                .map(|rest| {
                    rest.split_whitespace()
                        .next()
                        .and_then(|value| value.parse::<usize>().ok())
                })
                .collect::<Vec<_>>();
            counts.sort_unstable();
            if !matches!(counts.as_slice(), [Some(64), Some(93..)]) {
                return Err(format!("missing or duplicate {kind} coverage for {isa}"));
            }
        }
    }
    Ok(())
}

pub(super) fn verify(root: &Path, directory: &Path) -> Result<(), String> {
    for strict in [false, true] {
        let label = if strict {
            "optimizer-minima"
        } else {
            "optimizer-tests"
        };
        let mut command = Command::new("mbx");
        command.current_dir(root).stdin(Stdio::null()).args([
            "test",
            "--locked",
            "-p",
            "selected-instructions-to-selected-instructions",
            "--lib",
            "--features",
            "dag-bytes",
            "--",
        ]);
        // Always use the repository fixture and a fixed generated population.
        for (key, _) in std::env::vars_os() {
            if key
                .to_string_lossy()
                .to_ascii_uppercase()
                .starts_with("OMEGA_DAG_")
            {
                command.env_remove(key);
            }
        }
        command.env("OMEGA_DAG_CASES", "64");
        let required = if strict {
            command
                .env("OMEGA_DAG_REQUIRE_LINEAGE", "1")
                .env("OMEGA_DAG_REQUIRE_CALLS", "1")
                .env("OMEGA_DAG_REQUIRE_EXACT", "1")
                .env("OMEGA_DAG_REQUIRE_MINIMA", "1")
                .arg("--exact")
                .args(POSITIVE)
                .arg("--nocapture");
            POSITIVE
        } else {
            command.arg("aegraph::byte_");
            REQUIRED
        };
        command.args([
            "--format",
            "pretty",
            "--color",
            "never",
            "--test-threads",
            "1",
        ]);
        let status = execution::run(&mut command, directory, label)?;
        if !status.success() {
            return Err(format!("{label} failed: {status}"));
        }
        let read = |extension: &str| {
            let bytes = execution::read_bounded(&directory.join(format!("{label}.{extension}")))?;
            String::from_utf8(bytes).map_err(|error| error.to_string())
        };
        let output = read("stdout")?;
        let tests = passing(&output, required)?;
        if strict {
            check_reports(&read("stderr")?)?;
        }
        execution::write_json(
            &directory.join(format!("{label}-passed.json")),
            &json!({"tests":tests,"strict":strict}),
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn qualification_requires_named_unique_passing_tests() {
        let log = "test aegraph::byte_example - should panic ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 2 filtered out";
        let required = &["aegraph::byte_example"];
        assert!(passing(log, required).is_ok());
        assert!(passing(log, &["aegraph::byte_other"]).is_err());
        for change in [
            String::new(),
            log.replace("... ok", "... ignored"),
            log.replace("0 ignored", "1 ignored"),
            log.replace("1 passed", "2 passed"),
            format!("{log}\n{log}"),
        ] {
            assert!(passing(&change, required).is_err());
        }
    }
    #[test]
    fn qualification_requires_both_populations_on_each_isa() {
        let mut log = String::from(
            "DAG proof_coverage observed=8 checked=8\nDAG correspondence checked=186 scalar=186\n",
        );
        log.push_str(
            "DAG lineage regions=186 indexed_regions=186 legacy_regions=0 checked_transports=2\n",
        );
        for _ in 0..2 {
            log.push_str("DAG call bindings visits=32 bound=35 bypassed_visits=1 bypassed_calls=0\nDAG retained stage=0 calls=37 boundary_resolved=3\nDAG final operands functions=32 scalar_registers=29\n");
        }
        for isa in ["x86_64", "arm64"] {
            log.push_str(&format!("DAG matrix {isa} replayed=64 elapsed=1s\n"));
            for kind in ["proposal", "region"] {
                for count in [93, 64] {
                    log.push_str(&format!("DAG {kind} {isa} visits captured={count} uncaptured=0 solved={count}/{count} optimal={count}/{count} minimum_bytes=32 excess_bytes=0\n"));
                }
            }
        }
        assert!(check_reports(&log).is_ok());
        for change in [
            log.replace("observed=8", "observed=0"),
            log.replace("legacy_regions=0", "legacy_regions=1"),
            log.replace("checked_transports=2", "checked_transports=0"),
            log.replace("checked_transports=2", "checked_transports=20"),
            log.replacen("calls=37", "calls=36", 1),
            log.replacen("functions=32", "functions=31", 1),
            log.replacen("visits=32", "visits=31", 1),
            log.replace("checked=186", "checked=185"),
            log.replace("arm64", "x86_64"),
            log.replace("proposal", "region"),
            log.replace("captured=64", "captured=63"),
            log.replace("captured=93", "captured=92"),
            log.replace("replayed=64", "replayed=0"),
            format!("{log}{log}"),
        ] {
            assert!(check_reports(&change).is_err());
        }
    }
}
