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

const SUITES: &[&Suite] = &[
    &SELECTIONS,
    &BRIDGE,
    &EXTRACTION,
    &SELECTED_INSTRUCTIONS,
    &SELECTOR,
    &SHIFT_IMAGES,
    &PUBLISHED_OBJECTS,
];

const PUBLISHED_OBJECTS: Suite = Suite {
    label: "optimizer-published-object-evidence",
    build: "source/subsystems/compiler/psi-to-code/verification/published-objects/build.omg",
    group: "PublishedObjectsTests::run",
    required: &[
        "test_allocation_and_source_sites",
        "test_backing_geometry_and_cleanup_sites",
        "test_exact_word_operations_preserve_signedness",
        "test_fact_transport_classification_and_exact_tokens",
        "test_fact_transport_entry_lengths_and_widening",
        "test_fact_transport_provenance_and_sealed_index_orders",
        "test_fact_transport_reused_field_reads_and_slice_lengths",
        "test_replay_archive_and_opt_policy",
        "test_verify_published_objects_abis_and_gates",
    ],
    filter_group: false,
};

const SELECTIONS: Suite = Suite {
    label: "optimizer-selections",
    build: "source/subsystems/compiler/foundation/build.omg",
    group: "optimization-selections::OptSelTests::run",
    required: &[
        "optimization-selections::test_authoritative_vocabulary",
        "optimization-selections::test_catalog_order_duplicates_and_identity",
        "optimization-selections::test_every_rule_phase_projection",
        "optimization-selections::test_phase_psi_and_post_terminal_projections",
        "optimization-selections::test_psi_selections_codec_and_errors",
    ],
    filter_group: true,
};

const EXTRACTION: Suite = Suite {
    label: "optimizer-extraction",
    build: "source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/dp-extract/build.omg",
    group: "AegraphDpExtractTests::run",
    required: &[
        "test_bounded_budget_and_shared_literal_extraction",
        "test_byte_cost_baseline_key_and_operand_binding",
        "test_byte_oracle_solve_verify_and_errors",
        "test_byte_placement_minimum_and_replay_verifier",
        "test_cover_forest_koenig_matching_and_certificate",
        "test_dag_oracle_and_cost_calibrator",
        "test_dag_oracle_rejects_invalid_arity_and_non_topological_children",
        "test_dp_3ary_sethi_ullman_exact_fail_closed_and_oracle_guards",
        "test_dp_extract_fail_closed_pricing_stale_costs_and_schedule",
        "test_dp_solve_madd_fusion_and_external_opt",
        "test_exact_preference_beats_equal_cost_wrapping_alternative",
        "test_isa_cost_tables_const_materialize_and_sethi_ullman",
        "test_mul_imm_extract_bits_and_solve_roots_for_bytes",
        "test_noltis_and_bipartite_cover_certificate",
        "test_packed_extraction_byte_minima",
        "test_sethi_ullman_schedule_orders_heavy_child_first",
        "test_three_roots_share_a_single_product",
        "test_trial_copy_chain_matcher_and_eight_site_pairs",
    ],
    filter_group: false,
};

const SELECTED_INSTRUCTIONS: Suite = Suite {
    label: "optimizer-selected-instructions",
    build: "source/subsystems/compiler/psi-to-code/representations/selected-instructions/build.omg",
    group: "SelectedInstructionsTests::run",
    required: &[
        "test_effect_catalog_roster_validation",
        "test_foreign_argument_register_ordering",
        "test_shifted_alu_results",
        "test_vreg_and_local_slot_compaction",
    ],
    filter_group: false,
};

const SELECTOR: Suite = Suite {
    label: "optimizer-selector",
    build: "source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/select_pipeline/build.omg",
    group: "SelectPipelineTests::run",
    required: &[
        "test_branch_keeps_cross_block_boolean",
        "test_fused_inclusive_comparison_keeps_rewritten_operands",
        "test_fuses_shifted_alu_on_aarch64_and_preserves_pair_on_x86_64",
        "test_refuses_unadmitted_and_invalid_operand_or_reg_class",
        "test_select_crash_terminator",
        "test_select_min_max_to_cmp_and_csel",
        "test_select_saturating_arithmetic_and_signed_div",
        "test_select_zext_and_sext_widths",
    ],
    filter_group: false,
};

const SHIFT_IMAGES: Suite = Suite {
    label: "optimizer-shift-images",
    build: "source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/emit_pipeline/build.omg",
    group: "ShiftImageTests::run",
    required: &["test_aarch64_shifted_alu_image_words"],
    filter_group: true,
};

const BRIDGE: Suite = Suite {
    label: "optimizer-bridge",
    group: "AegraphBridgeTests::run",
    filter_group: false,
    required: BRIDGE_TESTS,
    build: "source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/bridge/build.omg",
};
const BRIDGE_TESTS: &[&str] = &[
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
    "test_known_bits_contradictory_masks_fail_closed",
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
    for suite in SUITES {
        let label = suite.label;
        let report = directory.join(format!("{label}.txt"));
        let mut command = Command::new(cli);
        command
            .current_dir(root)
            .stdin(Stdio::null())
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args(["build", "--target", host, "--compare-tests"]);
        // Check entire packages by default. The foundation and emitter packages contain
        // unrelated tests, so request only their verification groups.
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
    fn requires_selection_extraction_and_shift_evidence() {
        let mut labels = BTreeSet::new();
        for suite in SUITES {
            assert!(
                labels.insert(suite.label),
                "duplicate artifact name {}",
                suite.label
            );
        }
        for name in [
            "optimization-selections::test_every_rule_phase_projection",
            "test_exact_word_operations_preserve_signedness",
            "test_packed_extraction_byte_minima",
            "test_byte_placement_minimum_and_replay_verifier",
            "test_byte_oracle_solve_verify_and_errors",
            "test_foreign_result_chain_and_known_bits_bounds_fail_closed",
            "test_known_bits_contradictory_masks_fail_closed",
            "test_shifted_alu_results",
            "test_fuses_shifted_alu_on_aarch64_and_preserves_pair_on_x86_64",
            "test_aarch64_shifted_alu_image_words",
        ] {
            assert!(
                SUITES.iter().any(|suite| suite.required.contains(&name)),
                "missing {name}"
            );
        }
    }

    #[test]
    fn requires_every_planned_comparison_on_the_same_host() {
        for suite in SUITES {
            check_roster(suite);
        }
    }

    fn check_roster(suite: &Suite) {
        let group = suite.group;
        let host = "linux_x86_64";
        let mut report = format!("target: {host}\n");
        for name in suite.required {
            let test = format!("`{name}` in group `{group}` (target `{host}`): ");
            report.push_str(&format!("test plan for {test}{PLAN}\ntest {test}{PASS}\n"));
        }
        assert_eq!(
            comparisons(suite, &report, host).unwrap().len(),
            suite.required.len()
        );
        for name in suite.required {
            let omitted = report
                .lines()
                .filter(|line| !line.contains(name))
                .collect::<Vec<_>>()
                .join("\n");
            assert!(comparisons(suite, &omitted, host).is_err());
            assert!(comparisons(suite, &report.replace(name, "replacement"), host).is_err());
        }
        let extra = format!("`test_extra` in group `{group}` (target `{host}`): ");
        for changed in [
            format!("{report}test plan for {extra}{PLAN}\ntest {extra}{PASS}\n"),
            report.replacen(PASS, "passed on Psi interpreter", 1),
            report.replacen(PLAN, "native unavailable", 1),
            report.replacen(host, "linux_arm64", 1),
            report.replacen(suite.required[0], "unpaired", 1),
            report.replacen(group, "UnrelatedTests", 1),
            format!("{report}{report}"),
        ] {
            assert!(comparisons(suite, &changed, host).is_err());
        }
    }
}
