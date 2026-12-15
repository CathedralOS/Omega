//! Exercise the Omega verifier on the producer host, including when the
//! requested sample target is Wasm. Retain the host separately in the evidence.
use crate::execution;
use serde_json::json;
use std::{
    collections::BTreeSet,
    path::Path,
    process::{Command, Stdio},
};

struct Suite {
    label: &'static str,
    build: &'static str,
    group: &'static str,
    required: &'static [&'static str],
    filter_group: bool,
}

const SHIFT_IMAGES: Suite = Suite {
    label: "optimizer-shift-images",
    build: "source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/emit_pipeline/build.omg",
    group: "ShiftImageTests::run",
    required: &["test_aarch64_shifted_alu_image_words"],
    filter_group: true,
};

const BRIDGE: Suite = Suite {
    label: "optimizer-bridge",
    group: "AegraphBridgeTests::run",
    filter_group: false,
    required: REQUIRED,
    build: "source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph-bridge/build.omg",
};
const REQUIRED: &[&str] = &[
    "test_algebra_values_polynomials_bounds_and_rewrites",
    "test_bindings_and_arguments_audit",
    "test_byte_capture_and_dag_profile",
    "test_byte_matrix_and_report",
    "test_byte_sites_and_invocations",
    "test_collect_region_live_units_and_clobber_check",
    "test_copy_transfer_replay_pricing_identities_and_dataflow",
    "test_correspondence_binary_facts_and_single_packed",
    "test_flow_dominates_and_branch_bounds",
    "test_flow_erased_unsigned_sum_and_increment_bounds",
    "test_foreign_pointer_exports_and_masked_array_direct_stores",
    "test_foreign_result_chain_and_known_bits_bounds_fail_closed",
    "test_indexed_masked_arithmetic",
    "test_known_bits_and_entry_ranges",
    "test_live_implicit_units_and_region_partitioning",
    "test_packed_isolated_replay_banks_pricing_and_disjointness",
    "test_packed_regions_and_literal_transfers_replay",
    "test_peak_live_regs_and_acceptance_and_ext_overlap",
    "test_placement_rematerialization_mixed_vector_and_home_upgrade",
    "test_placement_reorders_and_breaks_overwrite_cycles",
    "test_replay_outputs_and_origins_audit",
    "test_sealed_invocations_audit",
    "test_shared_literal_group_witness_and_placement",
    "test_shift_catalog_and_dominating_call_literal",
    "test_sync_vreg_origins_and_entry_fixed_view_reanchor",
    "test_visibility_foldable_tail_accepts_safe_separators_and_rejects_hazards",
    "test_visits_and_arm_inputs_audit",
    "test_vreg_range_csr_worklist_propagation",
];

const PLAN: &str =
    "Psi interpreter scheduled (required); native scheduled (required); bindings: none";
const PASS: &str = "passed on Psi interpreter, native; native/Psi comparison agrees";

fn comparisons<'report>(
    suite: &Suite,
    report: &'report str,
    host: &str,
) -> Result<BTreeSet<&'report str>, String> {
    let mut planned = BTreeSet::new();
    let mut passed = BTreeSet::new();
    let mut target = None;
    let group = format!("` in group `{}` (target `{host}`): ", suite.group);
    for line in report.lines() {
        if let Some(name) = line.strip_prefix("target: ") {
            if target.replace(name).is_some() {
                return Err("duplicate comparison target".into());
            }
            continue;
        }
        let (row, expected, tests) = if let Some(row) = line.strip_prefix("test plan for `") {
            (row, PLAN, &mut planned)
        } else if let Some(row) = line.strip_prefix("test `") {
            (row, PASS, &mut passed)
        } else {
            continue;
        };
        let (name, status) = row
            .split_once(&group)
            .ok_or_else(|| format!("unexpected comparison test: {line}"))?;
        if name.is_empty() || status != expected || !tests.insert(name) {
            return Err(format!("invalid or duplicate comparison evidence: {line}"));
        }
    }
    if target != Some(host) || planned != passed {
        return Err("comparison target or roster mismatch".into());
    }
    for name in suite.required {
        if !passed.contains(name) {
            return Err(format!("missing comparison: {name}"));
        }
    }
    if let Some(name) = passed.iter().find(|name| !suite.required.contains(name)) {
        return Err(format!(
            "register comparison {name} in qualification/bridge.rs"
        ));
    }
    Ok(passed)
}

pub(super) fn verify(root: &Path, directory: &Path, cli: &Path, host: &str) -> Result<(), String> {
    for suite in [&BRIDGE, &SHIFT_IMAGES] {
        let label = suite.label;
        let report = directory.join(format!("{label}.txt"));
        let mut command = Command::new(cli);
        command
            .current_dir(root)
            .stdin(Stdio::null())
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args(["build", "--target", host, "--compare-tests"]);
        // Keep the whole bridge package visible. The emitter also contains
        // unrelated tests, so request only its image verification group.
        if suite.filter_group {
            command.args(["--group", suite.group]);
        }
        let status = execution::run(
            command
                .arg("--report-file")
                .arg(&report)
                .arg("--build-dir")
                .arg(directory.join(format!("{label}-build")))
                .arg(suite.build),
            directory,
            label,
        )?;
        if !status.success() {
            return Err(format!("{label} failed: {status}"));
        }
        let text = String::from_utf8(execution::read_bounded(&report)?)
            .map_err(|error| error.to_string())?;
        let tests = comparisons(suite, &text, host).map_err(|error| format!("{label}: {error}"))?;
        execution::write_json(
            &directory.join(format!("{label}-passed.json")),
            &json!({"host":host,"tests":tests}),
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn requires_published_shift_images_on_both_engines() {
        let host = "linux_x86_64";
        let name = "test_aarch64_shifted_alu_image_words";
        let test = format!("`{name}` in group `ShiftImageTests::run` (target `{host}`): ");
        let report = format!(
            "test plan for {test}{PLAN}\nproduct: package\ntarget: {host}\ntest {test}{PASS}\n"
        );
        assert!(comparisons(&SHIFT_IMAGES, &report, host).is_ok());
        assert!(comparisons(&BRIDGE, &report, host).is_err());
        for changed in [
            format!("target: {host}\n"),
            report.replace(name, "test_unrelated"),
            report.replace("ShiftImageTests", "AegraphBridgeTests"),
            report.replacen(host, "linux_arm64", 1),
            report.replace(PASS, "passed on Psi interpreter"),
            report.replace(PLAN, "native unavailable"),
            format!("{report}test {test}{PASS}\n"),
        ] {
            assert!(comparisons(&SHIFT_IMAGES, &changed, host).is_err());
        }
    }

    #[test]
    fn requires_every_planned_bridge_comparison_on_the_same_host() {
        let host = "linux_x86_64";
        let mut report = format!("target: {host}\n");
        for name in REQUIRED {
            let test = format!("`{name}` in group `AegraphBridgeTests::run` (target `{host}`): ");
            report.push_str(&format!("test plan for {test}{PLAN}\ntest {test}{PASS}\n"));
        }
        assert_eq!(
            comparisons(&BRIDGE, &report, host).unwrap().len(),
            REQUIRED.len()
        );
        for name in REQUIRED {
            let omitted = report
                .lines()
                .filter(|line| !line.contains(name))
                .collect::<Vec<_>>()
                .join("\n");
            assert!(comparisons(&BRIDGE, &omitted, host).is_err());
            assert!(comparisons(&BRIDGE, &report.replace(name, "replacement"), host).is_err());
        }
        let extra = format!("`test_extra` in group `AegraphBridgeTests::run` (target `{host}`): ");
        for changed in [
            format!("{report}test plan for {extra}{PLAN}\ntest {extra}{PASS}\n"),
            report.replacen(PASS, "passed on Psi interpreter", 1),
            report.replacen(PLAN, "native unavailable", 1),
            report.replacen(host, "linux_arm64", 1),
            report.replacen(REQUIRED[0], "unpaired", 1),
            report.replacen("AegraphBridgeTests", "UnrelatedTests", 1),
            format!("{report}{report}"),
        ] {
            assert!(comparisons(&BRIDGE, &changed, host).is_err());
        }
    }
}
