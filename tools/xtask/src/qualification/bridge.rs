/*
Support module for `qualification`: runs the seeded differential arithmetic
check (`arithmetic::verify`) and the 15 Omega compiler/optimizer
`--compare-tests` suites on the producer host, checking that every planned test
in each pinned roster passes with native/Psi agreement.
*/
use crate::execution;
use serde_json::json;
use std::{
    collections::BTreeSet,
    path::Path,
    process::{Command, Stdio},
};

pub(super) mod arithmetic;

struct Suite {
    label: &'static str, // Unique evidence prefix for `<label>.txt`, `<label>-build/`, and `<label>-passed.json`.
    build: &'static str, // Repo-relative `build.omg` path passed to `omega build --compare-tests`.
    group: &'static str, // Primary Omega test group name expected in the comparison report.
    required: &'static [&'static str], // Exact test names required in `group`; extra or missing names fail.
    filter_group: bool, // When true, pass `--group` for each group; otherwise check the whole package.
    additional_groups: &'static [(&'static str, &'static [&'static str])],
}

impl Suite {
    fn groups(&self) -> impl Iterator<Item = (&str, &[&str])> {
        std::iter::once((self.group, self.required)).chain(self.additional_groups.iter().copied())
    }

    fn tests(&self) -> impl Iterator<Item = (&str, &str)> {
        self.groups()
            .flat_map(|(group, names)| names.iter().map(move |&name| (group, name)))
    }
}
const SUITES: &[&Suite] = &[
    &SCALAR_PROOFS,
    &INTEGER_PUBLICATION,
    &INTEGER_SEALS,
    &SCALAR_WIRE,
    &SELECTIONS,
    &BRIDGE,
    &EXTRACTION,
    &SELECTED_INSTRUCTIONS,
    &SELECTOR,
    &REWRITE_PIPELINE,
    &AEGRAPH_EGRAPH,
    &AEGRAPH_REWRITES,
    &ALLOCATION,
    &SHIFT_IMAGES,
    &PUBLISHED_OBJECTS,
];

const INTEGER_SEALS: Suite = Suite {
    label: "optimizer-integer-seals",
    build: "source/subsystems/compiler/psi/artifact/codec/build.omg",
    group: "CanonicalPublishSealTests::run",
    required: &[
        "test_arithmetic_evidence_matches_rust",
        "test_canonical_publish_psioevd_seals_roundtrip_and_tamper",
        "test_division_goal_matches_rust_and_requires_a_witness",
        "test_exact_cast_evidence",
        "test_mixed_width_shift_seals",
        "test_shift_and_index_goals",
    ],
    filter_group: true,
    additional_groups: &[],
};

const INTEGER_PUBLICATION: Suite = Suite {
    label: "optimizer-integer-publication",
    build: "source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build.omg",
    group: "PublishCanonicalPsiartTests::integer_evidence",
    required: &[
        "test_division_seal_uses_checked_divisor",
        "test_exact_shift_obligations",
        "test_publish_trapping_shift_sites",
    ],
    filter_group: true,
    additional_groups: &[],
};

const SCALAR_PROOFS: Suite = Suite {
    label: "optimizer-scalar-proofs",
    build: "source/subsystems/compiler/psi/semantics/scalars/proof-bearing-scalar/build.omg",
    group: "PsiSemanticsProofBearingScalarTests::run",
    required: &[
        "test_canonical_goal_arith_and_cast_shapes",
        "test_canonical_goal_shift_and_division_shapes",
        "test_proof_bearing_cohort_and_trapping_dispatch",
    ],
    filter_group: false,
    additional_groups: &[(
        "FormationTests::run",
        &["proof_bearing_scalar_cohort_and_policy_test"],
    )],
};

const SCALAR_WIRE: Suite = Suite {
    label: "optimizer-scalar-wire",
    build: "source/subsystems/compiler/psi/artifact/wire/build.omg",
    group: "codecs::machines::ScalarMachineBodyTests::run",
    required: &[
        "codecs::machines::test_checked_rust_machine",
        "codecs::machines::test_dispatch_arrival",
        "codecs::machines::test_guarded_crash_requires_visible_boolean_values",
        "codecs::machines::test_integer_constant_wire_bounds",
        "codecs::machines::test_integer_operations_keep_their_safety_obligations",
        "codecs::machines::test_rust_folded_mutual_call",
        "codecs::machines::test_rust_folded_self_call",
        "codecs::machines::test_rust_termination_opt_out",
        "codecs::machines::test_rust_trapping_shift_preserves_the_primitive",
        "codecs::machines::test_scalar_operand_types",
        "codecs::machines::test_unit_result_matches_the_terminator",
    ],
    filter_group: true,
    additional_groups: &[],
};

const ALLOCATION: Suite = Suite {
    label: "optimizer-allocation",
    build: "source/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/allocate_pipeline/build.omg",
    group: "AllocatePipelineTests::run",
    required: &[
        "test_allocate_aarch64_darwin_registers_calls_and_custody",
        "test_allocate_branch_with_crash_terminator",
        "test_allocate_refuses_unadmitted_abi_mismatch_and_undefined_vreg",
        "test_allocate_x86_64_sysv_and_win64_registers_and_frames",
        "test_alpha_parameters_and_value_live_across_call",
        "test_backedge_call_preserves_the_loop_input",
        "test_copy_chain_exceeds_exact_search_capacity",
        "test_copy_coalescing_respects_live_input",
        "test_disjoint_call_crossings_share_one_saved_register",
        "test_fixed_pair_preserves_only_live_incoming_divisor",
        "test_out_of_order_dominating_definition_and_bypassed_definition",
        "test_parameter_pressure_spills_distinct_incoming_values",
        "test_parameter_survives_a_call",
        "test_preserve_live_value_across_call",
        "test_reverse_layout_keeps_add_operands_distinct",
        "test_second_liveness_word_and_call_result",
        "test_trapping_shift_preserves_psi_site_and_distinct_operand_carriers",
        "test_unpinned_volatile_result_uses_return_register",
    ],
    filter_group: false,
    additional_groups: &[],
};

const AEGRAPH_EGRAPH: Suite = Suite {
    label: "optimizer-aegraph-egraph",
    build: "source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/egraph/build.omg",
    group: "AegraphEgraphTests::run",
    required: &[
        "test_acyclic_union_and_cycle_rejection",
        "test_add_equivalent_fast_path_and_cycle_guard",
        "test_disjoint_add_and_redundant_mask",
        "test_extract_bits_periodic_ranges_and_entry_ranges",
        "test_fnv1a_fast_hash_bit_exact",
        "test_hashcons_and_commutativity",
        "test_inline_class_nodes_push_spill_and_compact",
        "test_known_bits_contradictions_fail_closed",
        "test_parameter_range_remapping_and_block_local_refinements",
        "test_projection_widths_require_valid_known_bits",
        "test_reachability_fails_closed_on_overflow_and_epoch_wrap",
        "test_rebuild_keeps_one_action_per_owner_after_operands_become_equal",
        "test_rebuild_ranges_and_topo",
        "test_topo_shared_input_shifted_known_bits_and_fail_closed",
        "test_truncation_range_wraps_at_byte_boundary",
    ],
    filter_group: false,
    additional_groups: &[],
};

const AEGRAPH_REWRITES: Suite = Suite {
    label: "optimizer-aegraph-rewrites",
    build: "source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/rewrites/build.omg",
    group: "AegraphRewritesTests::run",
    required: &[
        "test_aegraph_rewrites_parity_and_fail_closed",
        "test_bitwise_shifts_ranges_and_select",
        "test_flags_mul_strength_and_add_fusion",
        "test_mul_imm_extract_bits_and_and_mask_zext",
        "test_nested_extension_widths",
        "test_nested_shift_counts",
        "test_scalar_parity_folding_fusion_and_shifts",
        "test_shifted_alu_constant_results",
        "test_vector_fusion_and_range_narrowing",
        "test_vector_parity_identities_and_mla_narrowing",
    ],
    filter_group: false,
    additional_groups: &[],
};

const REWRITE_PIPELINE: Suite = Suite {
    label: "optimizer-rewrite-pipeline",
    build: "source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/rewrite_pipeline/build.omg",
    group: "RewritePipelineTests::run",
    required: &[
        "test_cancels_double_not_cmp_rr_and_folds_eq_branch_imm_arith",
        "test_cancels_rr_arithmetic_xor_and_bitwise_absorption_chains",
        "test_constant_chain_folding_and_self_cancellation_identities",
        "test_copy_propagation_chains_and_source_overwrite_invalidation",
        "test_csel_preserves_right_operand_under_dce_and_skips_flag_dependent_cse",
        "test_eliminates_redundant_extensions_and_masks_via_clean_bits",
        "test_folds_and_reassociates_x86_64_sel_op_mul_ri",
        "test_folds_complement_add_sub_all_ones_and_sub_cancel_neg",
        "test_folds_constant_cmp_mat_bool_and_fused_cmp_branch",
        "test_folds_constant_condition_branch_and_eliminates_dead_pure_ops",
        "test_folds_mat_bool_boolean_not_and_fuses_inverted_branch",
        "test_folds_ri_and_zero_shift_identities_and_mul_ri_neg",
        "test_folds_rr_alu_and_cmp_with_constants_to_ri_and_cmp_zero",
        "test_folds_sel_op_csel_same_operand_const_flags_and_clean_bits",
        "test_folds_sext_constants",
        "test_folds_signed_div_rem_identities_and_constant_shifted_alu",
        "test_folds_twos_complement_neg_not_and_complement_cancellations",
        "test_folds_x86_64_signed32_and_arm64_shifted_negated_imm12_and_not",
        "test_fuses_aarch64_bic_orn_eon_bitwise_not_in_stage02",
        "test_fuses_aarch64_csel_xzr_zero_one_all_ones_and_dces_consts",
        "test_fuses_aarch64_csneg_csinv_csinc_and_keeps_x64_plain",
        "test_fuses_aarch64_extended_reg_add_sub_and_keeps_x64_unfused",
        "test_fuses_aarch64_lsr_and_asr_shifted_alu_in_stage02",
        "test_fuses_aarch64_ror_shifted_logical_and_ubfx_chains",
        "test_fuses_aarch64_shifted_alu_and_folds_base_plus_offset_memory",
        "test_fuses_aarch64_shifted_and_extended_cmp_rr",
        "test_fuses_aarch64_shifted_extended_add_sub",
        "test_fuses_aarch64_shifted_tst_and_bics_in_stage02",
        "test_fuses_and_folds_aarch64_sel_op_mneg",
        "test_fuses_and_folds_aarch64_ubfx_and_sbfx",
        "test_fuses_and_reassociates_ror_ri_and_folds_constant_rotates",
        "test_fuses_dead_trailing_and_branch_to_test_rr_and_test_ri",
        "test_fuses_dead_trailing_sub_xor_add_neg_into_cmp_and_direct_branch",
        "test_fuses_shift_pairs_to_zext_sext_and_cancels_double_not_neg",
        "test_fuses_shifted_bic_orn_eon_and_folds_disjoint_redundant_shift_masks",
        "test_fuses_single_bit_and_branch_to_test_bit_branch",
        "test_fuses_trailing_cmp_mat_bool_cond_branch_and_sweeps_dead_mat_bool",
        "test_fuses_x86_64_scaled_index_lea_shifted_add",
        "test_guards_x86_64_pow2_rem_and_aarch64_non_wrapping_shifted_alu",
        "test_if_converts_aarch64_unary_return_diamonds_to_csneg_csinv_csinc",
        "test_if_converts_aarch64_zero_one_all_ones_return_diamonds_to_xzr_csel",
        "test_if_converts_constant_arm_return_diamonds_with_flag_safe_hoisting",
        "test_if_converts_fused_cmp_return_diamond_to_branchless_csel",
        "test_jump_threading_signed_shr_fold_and_absorbing_identities",
        "test_local_value_numbering_cse_commutative_and_invalidation",
        "test_lowers_and_folds_sel_op_neg_identities",
        "test_lowers_boolean_csel_and_zero_one_diamonds_to_mat_bool",
        "test_preserves_flag_writing_ops_across_fold_and_strength_reduction",
        "test_preserves_saturating_mul_without_strength_reduction",
        "test_prunes_unreachable_blocks_and_threads_multifunc_block_ids",
        "test_reassociates_imm_chains_and_cancels_inverse_pairs",
        "test_reassociates_sext_and_mixed_zext_sext_chains",
        "test_refuses_unadmitted_and_unencodable_direct_memory_offset",
        "test_rewrite_add_self_mul_ri_strength_reduction_and_cmp_ri_zero",
        "test_store_to_load_forward_load_cse_call_invalidation_and_self_cmp",
        "test_strength_reduces_mul_folds_mask_and_removes_self_copy",
        "test_strength_reduces_unsigned_pow2_div_rem_constant_shifts_and_zero_identities",
    ],
    filter_group: false,
    additional_groups: &[],
};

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
    additional_groups: &[(
        "ObjVerifyTests::run",
        &[
            "test_verify_elf64_positive_and_tamper_twins",
            "test_verify_macho64_positive_and_tamper_twins",
            "test_verify_pe64_positive_and_tamper_twins",
        ],
    )],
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
    additional_groups: &[],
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
    additional_groups: &[],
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
    additional_groups: &[],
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
    additional_groups: &[],
};

const SHIFT_IMAGES: Suite = Suite {
    label: "optimizer-shift-images",
    build: "source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/emit_pipeline/build.omg",
    group: "ShiftImageTests::run",
    required: &[
        "test_aarch64_shifted_alu_image_words",
        "test_aarch64_trapping_shift_image_words",
    ],
    filter_group: true,
    additional_groups: &[],
};

const BRIDGE: Suite = Suite {
    label: "optimizer-bridge",
    group: "AegraphBridgeTests::run",
    filter_group: false,
    additional_groups: &[],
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
    compare_roster(&suite.tests().collect::<Vec<_>>(), report, host)
}

fn compare_roster<'report>(
    roster: &[(&str, &str)],
    report: &'report str,
    host: &str,
) -> Result<BTreeSet<&'report str>, String> {
    let mut planned = BTreeSet::new();
    let mut passed = BTreeSet::new();
    let mut target = None;
    let target_suffix = format!("` (target `{host}`): ");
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
        let (test, status) = row
            .split_once(&target_suffix)
            .ok_or_else(|| format!("unexpected comparison test: {line}"))?;
        let (name, group) = test
            .split_once("` in group `")
            .ok_or_else(|| format!("missing comparison group: {line}"))?;
        if !roster.contains(&(group, name)) {
            return Err(format!(
                "unregistered comparison {group} {name} in qualification/bridge.rs"
            ));
        }
        if name.is_empty() || status != expected || !tests.insert(name) {
            return Err(format!("invalid or duplicate comparison evidence: {line}"));
        }
    }
    if target != Some(host) || planned != passed {
        return Err("comparison target or roster mismatch".into());
    }
    for &(_, name) in roster {
        if !passed.contains(name) {
            return Err(format!("missing comparison: {name}"));
        }
    }
    if passed.len() != roster.len() {
        return Err("duplicate required comparison name".into());
    }
    Ok(passed)
}

pub(super) fn verify(root: &Path, directory: &Path, cli: &Path, host: &str) -> Result<(), String> {
    arithmetic::verify(root, directory, cli, host, arithmetic::DEFAULT_SEED)?;
    for suite in SUITES {
        let label = suite.label;
        let report = directory.join(format!("{label}.txt"));
        let mut command = Command::new(cli);
        command
            .current_dir(root)
            .stdin(Stdio::null())
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args(["build", "--target", host, "--compare-tests"]);
        // Check whole packages unless the suite explicitly selects verification groups.
        if suite.filter_group {
            for (group, _) in suite.groups() {
                command.args(["--group", group]);
            }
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
        let mut report = format!("product: package\ntarget: {host}\n");
        for required in SHIFT_IMAGES.required {
            let case = format!("`{required}` in group `ShiftImageTests::run` (target `{host}`): ");
            report.push_str(&format!("test plan for {case}{PLAN}\ntest {case}{PASS}\n"));
        }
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
            "test_division_seal_uses_checked_divisor",
            "test_exact_shift_obligations",
            "test_mixed_width_shift_seals",
            "test_shift_and_index_goals",
            "test_canonical_publish_psioevd_seals_roundtrip_and_tamper",
            "test_publish_trapping_shift_sites",
            "test_canonical_goal_shift_and_division_shapes",
            "test_proof_bearing_cohort_and_trapping_dispatch",
            "codecs::machines::test_rust_trapping_shift_preserves_the_primitive",
            "codecs::machines::test_integer_operations_keep_their_safety_obligations",
            "test_projection_widths_require_valid_known_bits",
            "test_known_bits_contradictions_fail_closed",
            "test_nested_extension_widths",
            "test_nested_shift_counts",
            "test_shifted_alu_constant_results",
            "test_scalar_parity_folding_fusion_and_shifts",
            "test_vector_parity_identities_and_mla_narrowing",
            "test_trapping_shift_preserves_psi_site_and_distinct_operand_carriers",
            "test_fixed_pair_preserves_only_live_incoming_divisor",
            "test_local_value_numbering_cse_commutative_and_invalidation",
            "test_preserves_flag_writing_ops_across_fold_and_strength_reduction",
            "test_copy_propagation_chains_and_source_overwrite_invalidation",
            "optimization-selections::test_every_rule_phase_projection",
            "test_exact_word_operations_preserve_signedness",
            "test_verify_elf64_positive_and_tamper_twins",
            "test_verify_macho64_positive_and_tamper_twins",
            "test_verify_pe64_positive_and_tamper_twins",
            "test_packed_extraction_byte_minima",
            "test_byte_placement_minimum_and_replay_verifier",
            "test_byte_oracle_solve_verify_and_errors",
            "test_foreign_result_chain_and_known_bits_bounds_fail_closed",
            "test_known_bits_contradictory_masks_fail_closed",
            "test_shifted_alu_results",
            "test_fuses_shifted_alu_on_aarch64_and_preserves_pair_on_x86_64",
            "test_aarch64_shifted_alu_image_words",
            "test_aarch64_trapping_shift_image_words",
        ] {
            assert!(
                SUITES
                    .iter()
                    .any(|suite| suite.tests().any(|(_, required)| required == name)),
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
        for (group, name) in suite.tests() {
            let test = format!("`{name}` in group `{group}` (target `{host}`): ");
            report.push_str(&format!("test plan for {test}{PLAN}\ntest {test}{PASS}\n"));
        }
        assert_eq!(
            comparisons(suite, &report, host).unwrap().len(),
            suite.tests().count()
        );
        for (_, name) in suite.tests() {
            let omitted = report
                .lines()
                .filter(|line| !line.contains(name))
                .collect::<Vec<_>>()
                .join("\n");
            assert!(comparisons(suite, &omitted, host).is_err());
            assert!(comparisons(suite, &report.replace(name, "replacement"), host).is_err());
        }
        for (declared, _) in suite.groups() {
            let wrong = if declared == group {
                "UnrelatedTests"
            } else {
                group
            };
            assert!(comparisons(suite, &report.replace(declared, wrong), host).is_err());
        }
        let extra = format!("`test_extra` in group `{group}` (target `{host}`): ");
        for changed in [
            format!("{report}test plan for {extra}{PLAN}\ntest {extra}{PASS}\n"),
            report.replacen(PASS, "passed on Psi interpreter", 1),
            report.replacen(
                PASS,
                "failed on both engines; native/Psi comparison agrees",
                1,
            ),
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
