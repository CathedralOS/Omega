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

fn single_report<'log>(log: &'log str, prefix: &str) -> Result<&'log str, String> {
    let mut rows = log.lines().filter_map(|line| line.strip_prefix(prefix));
    let row = rows.next().ok_or_else(|| format!("missing {prefix}"))?;
    if rows.next().is_some() {
        return Err(format!("duplicate {prefix}"));
    }
    Ok(row)
}

fn counter(row: &str, key: &str) -> Result<usize, String> {
    let mut values = row
        .split_whitespace()
        .filter_map(|field| field.strip_prefix(key));
    let value = values.next().and_then(|value| value.parse().ok());
    match (value, values.next()) {
        (Some(number), None) => Ok(number),
        _ => Err(format!("invalid or missing {key} in {row}")),
    }
}

fn complete_visits(row: &str) -> Result<usize, String> {
    let count = counter(row, "captured=")?;
    let minimum = counter(row, "minimum_bytes=")?;
    // A successful process alone can still report partial or suboptimal coverage.
    let expected = format!(
        "captured={count} uncaptured=0 solved={count}/{count} optimal={count}/{count} minimum_bytes={minimum} excess_bytes=0"
    );
    if row != expected {
        return Err(format!("incomplete optimizer visits: {row}"));
    }
    Ok(count)
}

fn check_reports(log: &str) -> Result<(), String> {
    let proofs = single_report(log, "DAG proof_coverage ")?;
    let observed = counter(proofs, "observed=")?;
    if observed < 8
        || counter(proofs, "checked=")? != observed
        || counter(proofs, "unchecked=")? != 0
        || counter(proofs, "unresolved_checked=")? != 0
        || counter(proofs, "retained=")?.checked_add(counter(proofs, "discharged=")?)
            != Some(observed)
    {
        return Err(format!("incomplete optimizer proofs: {proofs}"));
    }
    let regions = single_report(log, "DAG correspondence ")?;
    if counter(regions, "checked=")? != 186
        || counter(regions, "scalar=")?.checked_add(counter(regions, "packed=")?) != Some(186)
        || counter(regions, "unsupported=")? != 0
        || counter(regions, "rejected=")? != 0
        || counter(regions, "missing=")? != 0
    {
        return Err(format!("incomplete optimizer correspondence: {regions}"));
    }
    if single_report(log, "DAG lineage ")?
        != "regions=186 indexed_regions=186 legacy_regions=0 checked_transports=2"
    {
        return Err("incomplete optimizer lineage".into());
    }
    for (prefix, expected) in [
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
        let matrix = single_report(log, &format!("DAG matrix {isa} replayed="))?;
        if !matrix.starts_with("64 ") {
            return Err(format!("missing scalar matrix for {isa}"));
        }
        for kind in ["proposal", "region"] {
            let prefix = format!("DAG {kind} {isa} visits ");
            let mut counts = log
                .lines()
                .filter_map(|line| line.strip_prefix(&prefix))
                .map(complete_visits)
                .collect::<Result<Vec<_>, _>>()?;
            counts.sort_unstable();
            if counts != [64, 93] {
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
            "DAG proof_coverage observed=8 checked=8 unchecked=0 retained=6 discharged=2 unresolved_checked=0\nDAG correspondence checked=186 scalar=186 packed=0 unsupported=0 rejected=0 missing=0\n",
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
            format!(
                "{log}DAG lineage regions=186 indexed_regions=0 legacy_regions=186 checked_transports=0\n"
            ),
            format!("{log}DAG matrix arm64 replayed=0 elapsed=1s\n"),
            format!("{log}DAG proof_coverage observed=1\n"),
            format!("{log}DAG correspondence checked=0\n"),
            log.replace("checked=8 ", "checked=7 "),
            log.replace("unchecked=0", "unchecked=1"),
            log.replace("unresolved_checked=0", "unresolved_checked=1"),
            log.replace("retained=6", "retained=5"),
            log.replace("discharged=2", "discharged=2 discharged=2"),
            log.replace("discharged=2", "discharged=18446744073709551615"),
            log.replace("packed=0", "packed=1"),
            log.replace("unsupported=0", "unsupported=1"),
            log.replace("rejected=0", "rejected=1"),
            log.replace("missing=0", "missing=1"),
            log.replacen("solved=93/93", "solved=93/94", 1),
            log.replacen("optimal=64/64", "optimal=64/63", 1),
            log.replacen("solved=93/93", "solved=92/93", 1),
            log.replacen("optimal=64/64", "optimal=63/64", 1),
            log.replacen("uncaptured=0", "uncaptured=1", 1),
            log.replacen("excess_bytes=0", "excess_bytes=1", 1),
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
