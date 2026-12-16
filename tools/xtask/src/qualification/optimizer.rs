//! Run independent optimizer checks before qualifying samples. Keep the
//! deliberately incomplete negative fixtures out of the strict positive run.
use crate::execution;
use optimization_selections::{Optimization, OptimizationExecutionPhase};
use serde_json::json;
use std::{
    collections::BTreeSet,
    path::Path,
    process::{Command, Stdio},
};

// Require one named regression for each Build rule routed to Psi, in
// addition to the full module roster. Keep the mapping in the evidence.
const PSI_MODULE: &str = "tests::control_flow::optimization::";
const PSI_TESTS: &str = include_str!("psi-tests.txt");
const WIRE_MODULE: &str = "verification::obligation_evidence::projection_tests::";
const SHIFT_PROOFS: &[&str] = &[
    "bounded_denotation::arithmetic_bounds::tests::shift_bounds_derive_without_rule_axioms",
    "bounded_denotation::equality::tests::shift_left_with_opaque_unit_value_preserves_compositional_transport",
    "bounded_denotation::equality::tests::value_equality_transport_derives_wrapping_shifts_without_decisions",
    "bounded_denotation::equality::tests::wrapping_shift_boolean_match_exhaustiveness_step_budget",
    "bounded_denotation::tests::closed_exact_shift_left_large_counts_pass_kernel_budget",
    "bounded_denotation::tests::mixed_width_shift_transport_checks_the_count_and_representability",
    "bounded_denotation::tests::value_equality_transport_large_pow2_shift_left_with_negative_twin",
    "bounded_denotation::tests::value_equality_transport_shift_left_passes_kernel_budget",
    "integer_affine::tests::bound_mapping::a_wide_signed_shift_rounds_negative_endpoints_down",
    "integer_affine::tests::bound_mapping::direct::direct_shift_bound_replays_count_range_and_sign_oriented_endpoint",
    "integer_affine::tests::bound_mapping::direct_shift_bound_uses_arithmetic_right_shift_for_signed_endpoints",
    "integer_affine::tests::bound_mapping::maps_mixed_exact_shift_endpoints_and_rejects_witness_tamper",
    "integer_rules::integer_shift::seen_value_ids_tests::seen_value_ids_handles_dense_and_sparse_overflow",
    "integer_rules::integer_shift::tests::normalizes_mixed_directions_and_heterogeneous_independently_landed_counts",
    "integer_rules::integer_shift::tests::rejects_missing_late_reversed_negative_and_out_of_range_count_facts",
    "integer_rules::integer_shift::tests::rejects_reordered_discontinuous_nonexact_and_target_drifted_words",
    "integer_rules::integer_shift::tests::rejects_reusing_one_count_axiom_for_a_distinct_shift_count",
    "proof::integer_math_normalization::tests::an_exact_left_shift_means_its_mathematical_shift_and_a_wrapping_one_does_not",
];
const WIRE_TESTS: &[&str] = &[
    "verification::obligation_evidence::projection_tests::a_restricted_primitive_store_owns_its_receiving_range_seal",
    "verification::obligation_evidence::projection_tests::byte_bounds_seals_belong_to_the_exact_operation_endpoints",
    "verification::obligation_evidence::projection_tests::duplicate_and_unowned_dormant_seals_are_refused",
    "verification::obligation_evidence::projection_tests::exact_shift_seals_require_the_shift_site_and_original_count",
    "verification::obligation_evidence::projection_tests::invalid_dormant_fingerprint_and_intact_wrong_goal_are_refused",
    "verification::obligation_evidence::projection_tests::operations_and_terminators_own_each_nested_array_bound",
    "verification::obligation_evidence::projection_tests::projection_preserves_original_identity_coordinates_and_fingerprints",
    "verification::obligation_evidence::projection_tests::receiving_a_seal_for_a_different_actual_operation_is_refused",
    "verification::obligation_evidence::projection_tests::receiving_a_seal_requires_one_unique_operation_owner",
    "verification::obligation_evidence::projection_tests::same_machine_ids_cannot_rebind_a_bundle_to_another_module",
    "verification::obligation_evidence::projection_tests::saved_operation_evidence_does_not_supply_module_or_goal_authority",
    "verification::obligation_evidence::projection_tests::saved_operation_evidence_refuses_noncanonical_proof_evidence_children",
    "verification::obligation_evidence::projection_tests::saved_operation_evidence_refuses_truncation_headers_counts_and_corrupt_fingerprints",
    "verification::obligation_evidence::projection_tests::saved_operation_evidence_reopens_float_and_width_proof_evidence_rules",
    "verification::obligation_evidence::projection_tests::saved_operation_evidence_round_trip_keeps_all_parts_and_order",
    "verification::obligation_evidence::projection_tests::unknown_selected_machine_is_refused_even_without_seals",
];
const PSI_RULES: &[(Optimization, &str)] = &[
    (
        Optimization::ControlFlowCleanup,
        "control_flow_cleanup_swaps_negated_conditional_and_preserves_proofs",
    ),
    (
        Optimization::SparseConditionalConstantPropagation,
        "sccp_folds_absorbing_constants_and_reflexive_ops_without_folding_signed_saturation",
    ),
    (
        Optimization::CopyPropagation,
        "copy_propagation_reads_the_mutated_place_after_an_indirect_call",
    ),
    (
        Optimization::GlobalValueNumbering,
        "global_value_numbering_deduplicates_across_dominated_blocks_without_leaking_to_siblings",
    ),
    (
        Optimization::DeadPureScalarElimination,
        "dead_pure_scalar_elimination_collapses_unused_comparison",
    ),
    (
        Optimization::ProofCheckElision,
        "proof_check_elision_rewrites_negated_integer_ordering_and_preserves_equality",
    ),
    (
        Optimization::StateSpecialization,
        "state_specialization_needs_agreement_on_every_arrival",
    ),
    (
        Optimization::RepresentationSpecialization,
        "representation_specialization_uses_the_original_carrier_for_a_total_widening",
    ),
    (
        Optimization::LoopInvariantScalarMotion,
        "loop_invariant_scalar_motion_leaves_variant_and_obligated_ops_in_loop",
    ),
];

fn psi_regressions(
    rules: &[(Optimization, &str)],
    passed: &BTreeSet<&str>,
) -> Result<serde_json::Value, String> {
    let expected = Optimization::ALL
        .into_iter()
        .filter(|rule| rule.execution_phase() == OptimizationExecutionPhase::Psi);
    if !expected.eq(rules.iter().map(|&(rule, _)| rule)) {
        return Err("Psi regression roster differs from the Build catalog".into());
    }
    let mut evidence = serde_json::Map::new();
    let mut seen = BTreeSet::new();
    for &(rule, name) in rules {
        let test = format!("{PSI_MODULE}{name}");
        if !seen.insert(name) || !passed.contains(test.as_str()) {
            return Err(format!(
                "missing or repeated Psi regression for {rule:?}: {test}"
            ));
        }
        evidence.insert(rule.build_case_name().to_owned(), json!(test));
    }
    Ok(evidence.into())
}

// Require each existing regression by name. Run the full library so added
// tests are included before they are added to this minimum roster.
const SELECTOR_TESTS: &str = include_str!("selector-tests.txt");
const PUBLISHED_OBJECTS: &[&str] = &[
    "backing_geometry::incoming_calls::invocation_index_tests::caller_invocation_index_matches_linear_lookup",
    "backing_geometry::incoming_calls::source_sites::tests::cleanup_sites_keep_action_subjects_and_requirements",
    "backing_geometry::incoming_calls::source_sites::tests::source_operation_index_matches_linear_lookup",
    "backing_geometry::incoming_calls::source_sites::tests::source_operation_positions_reject_missing_and_duplicate_identities",
    "backing_geometry::incoming_calls::source_sites::tests::source_sites_keep_block_local_positions_and_unique_invocations",
    "fact_transport::lengths::eliminated_slice_parameter_requires_matching_original_and_lowered_edges",
    "fact_transport::tests::a_forwarded_cursor_must_use_the_same_argument_and_increment",
    "fact_transport::tests::byte_length_reuse_requires_the_whole_descriptor_and_exact_width",
    "fact_transport::tests::division_and_remainder_require_unambiguous_constant_operands",
    "fact_transport::tests::division_rejects_every_single_bit_change_to_selected_or_retained_facts",
    "fact_transport::tests::exact_provenance_never_justifies_a_wrong_consumer_or_two_occurrences",
    "fact_transport::tests::exact_word_operations_preserve_signedness_when_recovering_results",
    "fact_transport::tests::fact_transport_checks_the_accounting_even_without_a_violation_record",
    "fact_transport::tests::fact_transport_denominators_conserved_across_all_violation_modes",
    "fact_transport::tests::fact_transport_exact_tokens_detect_substitution_commutation_and_strict_loss",
    "fact_transport::tests::fact_transport_mut1_dropped_ranges_and_seals_are_rejected",
    "fact_transport::tests::fact_transport_mut2_backed_non_exact_facts_enforce_operator_and_operands",
    "fact_transport::tests::fact_transport_mut2_coexisting_forged_and_duplicate_sealed_index_orders_rejected",
    "fact_transport::tests::fact_transport_mut2_exact_token_operand_substitutions_and_upstream_zero_rejected",
    "fact_transport::tests::fact_transport_mut2_negative_constant_immediate_flip_verifies_immediate_and_negation",
    "fact_transport::tests::fact_transport_mut2_tampered_seal_digest_or_operands_are_rejected",
    "fact_transport::tests::fact_transport_mut4_order_strengthening_empty_and_fabricated_orders_are_rejected",
    "fact_transport::tests::fact_transport_mut4_over_narrowed_entry_and_return_ranges_are_rejected",
    "fact_transport::tests::fact_transport_mut4_widened_entry_range_is_rejected",
    "fact_transport::tests::fact_transport_positive_ranges_orders_and_seals_pass",
    "fact_transport::tests::fact_transport_provenance_default_mode_preserves_absent_in_unresolved_denominator",
    "fact_transport::tests::fact_transport_provenance_obligations_reject_forged_and_report_all_denominators",
    "fact_transport::tests::fact_transport_stage00_to_stage02_dropped_psioevd_seal_is_rejected",
    "fact_transport::tests::initial_field_snapshot_cannot_justify_a_later_load_or_a_different_field",
    "fact_transport::tests::repeated_field_reads_stop_at_writes_and_do_not_cross_fields",
    "fact_transport::tests::sharing_a_result_requires_the_same_typed_expression_and_two_proof_identities",
    "fact_transport_accounting_tests::cross_stage_accounting_passes_when_ranges_are_preserved_across_all_boundaries",
    "fact_transport_accounting_tests::cross_stage_accounting_rejects_drop_between_native_02_04_and_native_05_07",
    "fact_transport_accounting_tests::cross_stage_accounting_rejects_range_mutation_across_boundaries",
    "fact_transport_accounting_tests::cross_stage_accounting_rejects_transient_losses_even_when_allocation_restores_the_fact",
    "fact_transport_accounting_tests::missing_originals_helper_reports_replay_unavailable",
    "fact_transport_accounting_tests::obligations_cannot_move_between_contract_clauses",
    "fact_transport_accounting_tests::sealed_obligations_keep_distinct_owners_and_reject_injected_copies",
];
// Preserve the 847 pairwise cases and add 143 cases to cover every triple.
const MATRIX_CASES: usize = 990;
const POSITIVE: &[&str] = &[
    "aegraph::byte_replay::compare_production_traces",
    "aegraph::byte_replay::generated_scalar_matrix",
];
const CROSS_CALL_FOLD: &str =
    "tests::selected_lowering_handles_call_crossing_live_register_and_folds_x86_immediate";
const NESTED_SHIFTS: &str =
    "aegraph::rewrites::tests::nested_shift_rewrites_require_two_valid_counts";
const SHIFTED_VALUES: &str =
    "aegraph::rewrites::tests::shifted_alu_constants_preserve_operand_order_and_shift_width";
const LITERAL_CATALOG: &str =
    "selected_rewrites::literal_fold_rewrites::selected_lowering::catalog::tests::";
const REQUIRED: &[&str] = &[
    SHIFTED_VALUES,
    NESTED_SHIFTS,
    "selected_rewrites::literal_fold_rewrites::selected_lowering::catalog::tests::division_and_remainder_require_the_correct_fault_discharge",
    "selected_rewrites::literal_fold_rewrites::selected_lowering::catalog::tests::byte_view_address_preserves_either_nonliteral_operand",
    "selected_rewrites::literal_fold_rewrites::selected_lowering::catalog::tests::indexed_load_preserves_one_byte_read_and_faults",
    "selected_rewrites::literal_fold_rewrites::selected_lowering::catalog::tests::compare_preserves_operand_order_for_live_flag_readers",
    "selected_rewrites::literal_fold_rewrites::selected_lowering::catalog::tests::exact_add_preserves_both_literal_positions_and_proofs",
    "selected_rewrites::literal_fold_rewrites::selected_lowering::catalog::tests::exact_subtract_preserves_right_literal_and_proofs",
    CROSS_CALL_FOLD,
    "aegraph::byte_matrix::qualification_covers_each_pair_of_matrix_settings",
    "aegraph::byte_matrix::supplement_covers_all_triples_without_repeating_cases",
    "aegraph::byte_matrix::misdirecting_only_the_duplicate_result_fails_validation - should panic",
    "aegraph::byte_matrix::dropping_the_duplicate_result_fails_validation - should panic",
    "aegraph::byte_matrix::adding_an_unrequested_result_fails_validation - should panic",
    "aegraph::byte_matrix::aliasing_the_duplicate_result_fails_validation - should panic",
    "aegraph::byte_replay::an_omitted_shared_dependency_is_fatal - should panic",
    "aegraph::byte_replay::correspondence::tests::second_occurrence_of_same_graph_has_wrong_input - should panic",
    "aegraph::byte_replay::missing_cutoffs_separator_is_rejected - should panic",
    "aegraph::byte_replay::unattainable_relaxed_cost_cannot_certify_a_rewrite - should panic",
    "aegraph::byte_site_replay::bindings::arguments::guarded::tests::omitted_callee_needs_a_group_at_every_visit - should panic",
    "aegraph::byte_site_replay::bindings::arguments::tests::rejects_argument_inventory_after_visit - should panic",
    "aegraph::byte_site_replay::bindings::arguments::tests::rejects_changed_receiver_type - should panic",
    "aegraph::byte_site_replay::bindings::arguments::tests::rejects_consistent_same_width_swap - should panic",
    "aegraph::byte_site_replay::bindings::arguments::tests::rejects_duplicate_in_place_of_second_argument - should panic",
    "aegraph::byte_site_replay::bindings::arguments::tests::rejects_omitted_argument - should panic",
    "aegraph::byte_site_replay::bindings::placement_tests::an_excluded_site_cannot_own_another_instruction - should panic",
    "aegraph::byte_site_replay::origins::bodies::tests::losing_a_scalar_reference_is_not_a_structural_gap - should panic",
    "aegraph::byte_site_replay::origins::tests::swapping_same_target_sibling_instructions_changes_order - should panic",
    "aegraph::byte_site_replay::origins::tests::swapping_sibling_contract_indices_changes_occurrence - should panic",
    "aegraph::byte_site_replay::tests::duplicating_one_visit_cannot_hide_another - should panic",
    "aegraph::byte_site_replay::tests::empty_traces_cannot_pass_the_inventory_gate - should panic",
    "aegraph::byte_site_replay::tests::excess_regions_for_one_visit_are_rejected - should panic",
    "aegraph::byte_site_replay::tests::omission_of_a_barrier_is_visible_even_without_any_regions - should panic",
    "aegraph::byte_site_replay::tests::omitting_a_whole_invocation_breaks_the_sequence - should panic",
    "aegraph::byte_site_replay::visits::tests::a_bypass_has_no_operand_credit_and_still_needs_site_operations",
    "aegraph::byte_site_replay::visits::tests::an_absent_contract_cannot_be_inferred_from_a_call - should panic",
    "aegraph::byte_site_replay::visits::tests::binding_counts_follow_the_visit_architecture",
    "aegraph::byte_site_replay::visits::tests::direct_arguments_use_the_recorded_arm64_destinations",
    "aegraph::byte_site_replay::visits::tests::indirect_contract_projects_only_the_selected_target",
    "aegraph::byte_site_replay::visits::tests::mixed_arguments_use_distinct_lanes_in_register_order",
    "aegraph::byte_site_replay::visits::tests::require_visit_summary - should panic",
    "aegraph::byte_site_replay::visits::tests::verify_visit_occurrence_before_binding_arguments",
    "aegraph::byte_site_replay::visits::tests::x86_stack_positions_are_accounted_separately_after_the_six_registers",
    "aegraph::byte_cost::catalog::hosted_catalog",
    "aegraph::byte_cost::catalog::shifted::reject_omissions_same_length_mutations_and_wrong_prices",
    "aegraph::byte_oracle::tests::a_partial_incumbent_is_not_a_certificate",
    "aegraph::byte_placement::computed_outputs_still_need_their_producers_when_deferred",
    "aegraph::byte_replay::correspondence::tests::exact_proofs_require_the_same_token_and_subjects",
    "aegraph::byte_replay::correspondence::tests::inventory_rejects_a_wrong_operand_operation_use_or_scratch_destination",
    "aegraph::byte_replay::correspondence::tests::semantically_equal_virtual_copies_can_destroy_a_live_physical_input",
    "aegraph::byte_report::bounded_minima_refuse_missing_and_suboptimal_observations",
    "aegraph::byte_site_replay::image::index::tests::byte_masked_array_excludes_overlapping_writes",
    "aegraph::byte_site_replay::image::index::tests::byte_masked_update_requires_a_fresh_read_after_store",
];

fn passing<'a>(
    output: &'a str,
    required: &[&str],
    filtered: bool,
) -> Result<BTreeSet<&'a str>, String> {
    let mut names = BTreeSet::new();
    // Match the harness outcome as well as the name. A negative test that
    // stops expecting a panic must not satisfy its prior contract.
    let mut outcomes = BTreeSet::new();
    for line in output
        .lines()
        .filter(|line| line.starts_with("test ") && !line.starts_with("test result:"))
    {
        let name = line
            .strip_prefix("test ")
            .and_then(|rest| rest.strip_suffix(" ... ok"))
            .ok_or_else(|| format!("optimizer test did not pass: {line}"))?;
        outcomes.insert(name);
        let name = name.strip_suffix(" - should panic").unwrap_or(name);
        if !names.insert(name) {
            return Err(format!("duplicate optimizer test: {name}"));
        }
    }
    for name in required {
        if !outcomes.contains(name) {
            return Err(format!("missing optimizer test outcome: {name}"));
        }
    }
    let summary = format!(
        "ok. {} passed; 0 failed; 0 ignored; 0 measured; ",
        names.len()
    );
    let result = single_report(output, "test result: ")?;
    let remainder = result
        .strip_prefix(&summary)
        .ok_or("incomplete optimizer test results")?;
    if names.is_empty() || (!filtered && !remainder.starts_with("0 filtered out")) {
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

// The retained totals measure the compiler output. Only the certified region
// cost includes placement and copies. Proposal minima can be smaller.
fn retained_cost(row: &str) -> Result<(usize, usize), String> {
    let regions = counter(row, "regions=")?;
    let retained = counter(row, "retained_bytes=")?;
    if counter(row, "comparable=")? != regions
        || counter(row, "larger=")? != 0
        || counter(row, "missed_plans=")? != 0
        || counter(row, "rewrites=")? > regions
        || counter(row, "unique_with_choices=")? > regions
        || retained > counter(row, "input_bytes=")?
    {
        return Err(format!("incomplete retained region costs: {row}"));
    }
    Ok((regions, retained))
}

fn complete_visits(row: &str) -> Result<(usize, usize), String> {
    let count = counter(row, "captured=")?;
    let minimum = counter(row, "minimum_bytes=")?;
    // A successful process alone can still report partial or suboptimal coverage.
    let expected = format!(
        "captured={count} uncaptured=0 solved={count}/{count} optimal={count}/{count} minimum_bytes={minimum} excess_bytes=0"
    );
    if row != expected {
        return Err(format!("incomplete optimizer visits: {row}"));
    }
    Ok((count, minimum))
}

// The sealed dot-product captures have different instruction counts. Check the
// complete inventory so duplicate evidence cannot cover a missing architecture.
fn check_inventory(log: &str) -> Result<(), String> {
    // Direct inputs have different counters for stack and vector arguments.
    // Binding totals alone cannot establish which register views were checked.
    for (prefix, expected) in [
        (
            "DAG ARM64 direct inputs ",
            "calls=35 integer_views=44 vector_lanes=0 private_views=0 scalar_registers=29",
        ),
        (
            "DAG x86 direct inputs ",
            "calls=35 integer_views=44 scalar_registers=29 stack_scalars=0 stack_structural=0",
        ),
    ] {
        let observed = single_report(log, prefix)?;
        if observed != expected {
            return Err(format!("unexpected {prefix}evidence: {observed}"));
        }
    }
    macro_rules! both {
        ($row:literal) => {
            [concat!("Aarch64 ", $row), concat!("X86_64 ", $row)]
        };
    }
    for (prefix, mut expected) in [
        (
            "DAG functions ",
            [
                "Aarch64 input=32 unvisited=0 revisited=0",
                "X86_64 input=32 unvisited=0 revisited=0",
            ],
        ),
        (
            "DAG inventory ",
            [
                "Aarch64 input=411 output=363 visits=32 admitted=159 barriers=162 settlements=1 unavailable=0 no_registers=0 terminators=63",
                "X86_64 input=416 output=364 visits=32 admitted=161 barriers=163 settlements=1 unavailable=0 no_registers=0 terminators=63",
            ],
        ),
        (
            "DAG provenance ",
            [
                "Aarch64 unvisited_sites=0 input_operations=130 admitted_operations=57 surviving_operations=130",
                "X86_64 unvisited_sites=0 input_operations=130 admitted_operations=57 surviving_operations=130",
            ],
        ),
        (
            "DAG absent ",
            [
                "Aarch64 unvisited=0 never_seen=0 earlier_visit=0 final_excluded=0 final_mixed=0 final_empty=0 final_other=0",
                "X86_64 unvisited=0 never_seen=0 earlier_visit=0 final_excluded=0 final_mixed=0 final_empty=0 final_other=0",
            ],
        ),
        (
            "DAG call bindings ",
            both!("visits=32 bound=35 bypassed_visits=1 bypassed_calls=0"),
        ),
        (
            "DAG inline arguments ",
            both!(
                "stage=0 scalar=33 forwarded=4 observed_slots=0 copies=0 without_inline_copy=33 unresolved_copies=0 unresolved_differences=0 disagreements=0"
            ),
        ),
        (
            "DAG call origins ",
            both!("stage=0 input=35 visited=35 nested=0 hops=0 output=35"),
        ),
        (
            // Three opaque targets are unresolved in Psi. The retained call
            // check below independently requires their installed boundaries.
            "DAG sealed invocations ",
            both!("serial=0 entries=0 calls=37 slots=33 unresolved=3 opaque_with_boundary=3"),
        ),
        (
            "DAG retained calls ",
            both!(
                "stage=0 calls=37 boundary_resolved=3 foreign=2 foreign_pointers=2 slots=33 forwarded=4 substitutions=3"
            ),
        ),
        (
            "DAG final operands ",
            both!(
                "functions=32 scalar_registers=29 literal_pairs=9 crossing_at_visit=0 local_to_crossing=0 missing_literals=0 changed_origins=0 different_ids=0 transports=0 scratch=0 changed_equal_literals=0 changed_unresolved=0"
            ),
        ),
    ] {
        let mut observed: Vec<_> = log
            .lines()
            .filter_map(|line| line.strip_prefix(prefix))
            .collect();
        observed.sort_unstable();
        expected.sort_unstable();
        if observed != expected {
            return Err(format!("unexpected {prefix}evidence: {observed:?}"));
        }
    }
    Ok(())
}

// Each pinned dot-product capture contains four exact operations. The facts
// missing from the output must all have a discharge, and a commutation
// accounts for one retained fact, never an extra occurrence.
fn check_proofs(log: &str) -> Result<(), String> {
    const EXACT_INPUTS: usize = 8;
    let proofs = single_report(log, "DAG proof_coverage ")?;
    let retained = counter(proofs, "retained=")?;
    let discharged = counter(proofs, "discharged=")?;
    if retained.checked_add(discharged) != Some(EXACT_INPUTS)
        || proofs
            != format!(
                "observed={EXACT_INPUTS} checked={EXACT_INPUTS} unchecked=0 retained={retained} discharged={discharged} unresolved_checked=0"
            )
    {
        return Err(format!("incomplete optimizer proofs: {proofs}"));
    }
    let disposition = single_report(log, "DAG exact_disposition ")?;
    if disposition != format!("discharged={discharged} unresolved=0") {
        return Err(format!("inconsistent proof disposition: {disposition}"));
    }
    let facts = single_report(log, "DAG checked_exact_facts ")?;
    let commuted = counter(facts, "commuted=")?;
    if commuted > retained
        || facts
            != format!(
                "input={EXACT_INPUTS} retained={retained} commuted={commuted} absent={discharged}"
            )
    {
        return Err(format!("inconsistent exact facts: {facts}"));
    }
    Ok(())
}

fn check_reports(log: &str) -> Result<(), String> {
    check_proofs(log)?;
    let regions = single_report(log, "DAG correspondence ")?;
    let scalar = counter(regions, "scalar=")?;
    let packed = counter(regions, "packed=")?;
    let transfers = counter(regions, "of_checked_authorized_transfers=")?;
    // The report includes authorized transfers in the non-packed count.
    if scalar.checked_add(packed) != Some(186)
        || transfers > scalar
        || regions
            != format!(
                "checked=186 scalar={scalar} packed={packed} unsupported=0 rejected=0 missing=0 of_unsupported_need_entry_range=0 of_checked_authorized_transfers={transfers}"
            )
    {
        return Err(format!("incomplete optimizer correspondence: {regions}"));
    }
    if single_report(log, "DAG lineage ")?
        != "regions=186 indexed_regions=186 legacy_regions=0 checked_transports=2"
    {
        return Err("incomplete optimizer lineage".into());
    }
    check_inventory(log)?;
    for isa in ["x86_64", "arm64"] {
        let checked = single_report(log, &format!("DAG matrix {isa} checked="))?;
        if !checked.starts_with(&format!(
            "{MATRIX_CASES}/1492992 pairs=932 triples=10904 elapsed="
        )) {
            return Err(format!("unexpected scalar matrix for {isa}: {checked}"));
        }
        let matrix = single_report(log, &format!("DAG matrix {isa} replayed="))?;
        if !matrix.starts_with(&format!("{MATRIX_CASES} elapsed=")) {
            return Err(format!("missing scalar matrix for {isa}"));
        }
        for kind in ["proposal", "region"] {
            let prefix = format!("DAG {kind} {isa} visits ");
            let mut costs = log
                .lines()
                .filter_map(|line| line.strip_prefix(&prefix))
                .map(complete_visits)
                .collect::<Result<Vec<_>, _>>()?;
            costs.sort_unstable();
            if costs.iter().map(|&(count, _)| count).ne([93, MATRIX_CASES]) {
                return Err(format!("missing or duplicate {kind} coverage for {isa}"));
            }
            if kind == "region" {
                let prefix = format!("DAG retained {isa} ");
                let mut retained = log
                    .lines()
                    .filter_map(|line| line.strip_prefix(&prefix))
                    .map(retained_cost)
                    .collect::<Result<Vec<_>, _>>()?;
                retained.sort_unstable();
                if retained != costs {
                    return Err(format!(
                        "retained costs for {isa} {retained:?} disagree with certified minima {costs:?}"
                    ));
                }
            }
        }
    }
    Ok(())
}

pub(super) fn verify(root: &Path, directory: &Path) -> Result<(), String> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Suite {
        Psi,
        Wire,
        ShiftProofs,
        Published,
        Selector,
        Optimizer,
        Minima,
    }
    let selector_tests: Vec<_> = SELECTOR_TESTS.lines().collect();
    let psi_tests: Vec<_> = PSI_TESTS.lines().collect();
    for suite in [
        Suite::Psi,
        Suite::Wire,
        Suite::ShiftProofs,
        Suite::Published,
        Suite::Selector,
        Suite::Optimizer,
        Suite::Minima,
    ] {
        let (label, required) = match suite {
            Suite::Psi => ("optimizer-rust-psi", psi_tests.as_slice()),
            Suite::Wire => ("optimizer-rust-wire", WIRE_TESTS),
            Suite::ShiftProofs => ("optimizer-shift-proofs", SHIFT_PROOFS),
            Suite::Published => ("optimizer-published-objects", PUBLISHED_OBJECTS),
            Suite::Selector => ("optimizer-rust-selector", selector_tests.as_slice()),
            Suite::Optimizer => ("optimizer-tests", REQUIRED),
            Suite::Minima => ("optimizer-minima", POSITIVE),
        };
        let strict = suite == Suite::Minima;
        let filtered = matches!(
            suite,
            Suite::Psi | Suite::Wire | Suite::ShiftProofs | Suite::Optimizer | Suite::Minima
        );
        let mut command = Command::new("mbx");
        command
            .current_dir(root)
            .stdin(Stdio::null())
            .args(["test", "--locked", "-p"]);
        if suite == Suite::Psi {
            command.args([
                "lowered-program-to-checked-program",
                "--lib",
                "--",
                PSI_MODULE,
            ]);
        } else if suite == Suite::Wire {
            command.args(["terminal-wire", "--lib", "--", WIRE_MODULE]);
        } else if suite == Suite::ShiftProofs {
            command.args(["proof-admission", "--lib", "--", "shift"]);
        } else if suite == Suite::Selector {
            command.args(["target-operations-to-selected-instructions", "--lib", "--"]);
        } else if suite == Suite::Published {
            command.args(["published-object-verification", "--lib", "--"]);
        } else {
            command.args([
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
            command.env("OMEGA_DAG_CASES", MATRIX_CASES.to_string());
            if strict {
                command
                    .env("OMEGA_DAG_REQUIRE_LINEAGE", "1")
                    .env("OMEGA_DAG_REQUIRE_CALLS", "1")
                    .env("OMEGA_DAG_REQUIRE_EXACT", "1")
                    .env("OMEGA_DAG_REQUIRE_MINIMA", "1")
                    .arg("--exact")
                    .args(POSITIVE)
                    .arg("--nocapture");
            } else {
                command.args([
                    "aegraph::byte_",
                    LITERAL_CATALOG,
                    CROSS_CALL_FOLD,
                    SHIFTED_VALUES,
                    NESTED_SHIFTS,
                ]);
            }
        }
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
        let tests = passing(&output, required, filtered)?;
        let mut evidence = json!({"tests":tests,"strict":strict});
        if suite == Suite::Psi {
            evidence["regressions_by_rule"] = psi_regressions(PSI_RULES, &tests)?;
        }
        if strict {
            check_reports(&read("stderr")?)?;
        }
        execution::write_json(&directory.join(format!("{label}-passed.json")), &evidence)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qualification_requires_optimizer_outcomes() {
        assert!(REQUIRED.contains(&SHIFTED_VALUES));
        assert!(REQUIRED.contains(&NESTED_SHIFTS));
        check_roster(REQUIRED, true);
        check_roster(POSITIVE, true);
    }

    #[test]
    fn qualification_requires_shift_proof_admission() {
        assert!(SHIFT_PROOFS.iter().all(|name| name.contains("shift")));
        assert!(SHIFT_PROOFS.contains(&"bounded_denotation::tests::mixed_width_shift_transport_checks_the_count_and_representability"));
        check_roster(SHIFT_PROOFS, true);
    }

    #[test]
    fn qualification_requires_wire_projection_and_shift_evidence() {
        assert!(WIRE_TESTS.iter().all(|name| name.starts_with(WIRE_MODULE)));
        assert!(WIRE_TESTS.contains(&"verification::obligation_evidence::projection_tests::exact_shift_seals_require_the_shift_site_and_original_count"));
        check_roster(WIRE_TESTS, true);
    }

    #[test]
    fn qualification_requires_the_published_object_regressions_by_name() {
        check_roster(PUBLISHED_OBJECTS, false);
    }

    #[test]
    fn qualification_requires_all_selector_regressions_by_name() {
        let required: Vec<_> = SELECTOR_TESTS.lines().collect();
        assert!(required.windows(2).all(|pair| pair[0] < pair[1]));
        assert!(
            required
                .iter()
                .any(|name| name.contains("::shifted_alu_fusion::"))
        );
        check_roster(&required, false);
    }

    #[test]
    fn psi_qualification_requires_distinct_passing_tests_for_every_rule() {
        let required: Vec<_> = PSI_TESTS.lines().collect();
        assert!(required.windows(2).all(|pair| pair[0] < pair[1]));
        assert!(required.iter().all(|name| name.starts_with(PSI_MODULE)));
        check_roster(&required, true);
        let passed = required.into_iter().collect::<BTreeSet<_>>();
        assert!(psi_regressions(PSI_RULES, &passed).is_ok());
        assert!(psi_regressions(&PSI_RULES[1..], &passed).is_err());
        let mut duplicate = PSI_RULES.to_vec();
        duplicate[0].1 = duplicate[1].1;
        assert!(psi_regressions(&duplicate, &passed).is_err());
        for &(_, name) in PSI_RULES {
            let mut missing = passed.clone();
            missing.remove(format!("{PSI_MODULE}{name}").as_str());
            assert!(psi_regressions(PSI_RULES, &missing).is_err());
        }
    }

    fn check_roster(required: &[&str], filtered: bool) {
        let mut log = String::new();
        for name in required {
            log.push_str(&format!("test {name} ... ok\n"));
        }
        log.push_str(&format!(
            "test result: ok. {} passed; 0 failed; 0 ignored; 0 measured; 0 filtered out",
            required.len()
        ));
        assert!(passing(&log, required, filtered).is_ok());
        assert_eq!(
            passing(&log.replace("0 filtered", "1 filtered"), required, filtered).is_ok(),
            filtered
        );
        for name in required {
            let replaced = log.replace(name, "unrelated::replacement");
            let changed = match name.strip_suffix(" - should panic") {
                Some(ordinary) => log.replace(name, ordinary),
                None => log.replace(name, &format!("{name} - should panic")),
            };
            assert!(passing(&changed, required, filtered).is_err());
            assert!(passing(&replaced, required, filtered).is_err());
        }
    }
    #[test]
    fn qualification_requires_named_unique_passing_tests() {
        let log = "test aegraph::byte_example - should panic ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 2 filtered out";
        let required = &["aegraph::byte_example - should panic"];
        assert!(passing(log, required, true).is_ok());
        assert!(passing(log, &["aegraph::byte_example"], true).is_err());
        assert!(passing(&log.replace(" - should panic", ""), required, true).is_err());
        assert!(passing(log, &["aegraph::byte_other"], true).is_err());
        for change in [
            String::new(),
            log.replace("... ok", "... ignored"),
            log.replace("0 ignored", "1 ignored"),
            log.replace("1 passed", "2 passed"),
            format!("{log}\n{log}"),
        ] {
            assert!(passing(&change, required, true).is_err());
        }
    }
    #[test]
    fn qualification_requires_both_populations_on_each_isa() {
        let mut log = String::from(
            "DAG proof_coverage observed=8 checked=8 unchecked=0 retained=6 discharged=2 unresolved_checked=0\nDAG exact_disposition discharged=2 unresolved=0\nDAG checked_exact_facts input=8 retained=6 commuted=2 absent=2\nDAG correspondence checked=186 scalar=186 packed=0 unsupported=0 rejected=0 missing=0 of_unsupported_need_entry_range=0 of_checked_authorized_transfers=0\n",
        );
        log.push_str(
            "DAG lineage regions=186 indexed_regions=186 legacy_regions=0 checked_transports=2\n",
        );
        log.push_str(
            "DAG call bindings Aarch64 visits=32 bound=35 bypassed_visits=1 bypassed_calls=0\n",
        );
        log.push_str("DAG retained calls Aarch64 stage=0 calls=37 boundary_resolved=3 foreign=2 foreign_pointers=2 slots=33 forwarded=4 substitutions=3\n");
        log.push_str("DAG final operands Aarch64 functions=32 scalar_registers=29 literal_pairs=9 crossing_at_visit=0 local_to_crossing=0 missing_literals=0 changed_origins=0 different_ids=0 transports=0 scratch=0 changed_equal_literals=0 changed_unresolved=0\n");
        log.push_str("DAG absent Aarch64 unvisited=0 never_seen=0 earlier_visit=0 final_excluded=0 final_mixed=0 final_empty=0 final_other=0\n");
        log.push_str("DAG functions Aarch64 input=32 unvisited=0 revisited=0\n");
        log.push_str("DAG provenance Aarch64 unvisited_sites=0 input_operations=130 admitted_operations=57 surviving_operations=130\n");
        log.push_str("DAG inventory Aarch64 input=411 output=363 visits=32 admitted=159 barriers=162 settlements=1 unavailable=0 no_registers=0 terminators=63\n");
        log.push_str(
            "DAG call bindings X86_64 visits=32 bound=35 bypassed_visits=1 bypassed_calls=0\n",
        );
        log.push_str("DAG retained calls X86_64 stage=0 calls=37 boundary_resolved=3 foreign=2 foreign_pointers=2 slots=33 forwarded=4 substitutions=3\n");
        log.push_str("DAG final operands X86_64 functions=32 scalar_registers=29 literal_pairs=9 crossing_at_visit=0 local_to_crossing=0 missing_literals=0 changed_origins=0 different_ids=0 transports=0 scratch=0 changed_equal_literals=0 changed_unresolved=0\n");
        log.push_str("DAG absent X86_64 unvisited=0 never_seen=0 earlier_visit=0 final_excluded=0 final_mixed=0 final_empty=0 final_other=0\n");
        log.push_str("DAG functions X86_64 input=32 unvisited=0 revisited=0\n");
        log.push_str("DAG provenance X86_64 unvisited_sites=0 input_operations=130 admitted_operations=57 surviving_operations=130\n");
        log.push_str("DAG inventory X86_64 input=416 output=364 visits=32 admitted=161 barriers=163 settlements=1 unavailable=0 no_registers=0 terminators=63\n");
        log.push_str("DAG ARM64 direct inputs calls=35 integer_views=44 vector_lanes=0 private_views=0 scalar_registers=29\n");
        log.push_str("DAG x86 direct inputs calls=35 integer_views=44 scalar_registers=29 stack_scalars=0 stack_structural=0\n");
        for target in ["Aarch64", "X86_64"] {
            log.push_str(&format!("DAG inline arguments {target} stage=0 scalar=33 forwarded=4 observed_slots=0 copies=0 without_inline_copy=33 unresolved_copies=0 unresolved_differences=0 disagreements=0\n"));
            log.push_str(&format!(
                "DAG call origins {target} stage=0 input=35 visited=35 nested=0 hops=0 output=35\n"
            ));
            log.push_str(&format!("DAG sealed invocations {target} serial=0 entries=0 calls=37 slots=33 unresolved=3 opaque_with_boundary=3\n"));
        }
        for isa in ["x86_64", "arm64"] {
            log.push_str(&format!(
                "DAG matrix {isa} checked=990/1492992 pairs=932 triples=10904 elapsed=1s\n"
            ));
            log.push_str(&format!("DAG matrix {isa} replayed=990 elapsed=1s\n"));
            for (count, retained) in [(93, 32), (MATRIX_CASES, 44)] {
                log.push_str(&format!("DAG retained {isa} regions={count} rewrites=8 comparable={count} input_bytes=48 retained_bytes={retained} larger=0 unique_with_choices=7 missed_plans=0\n"));
                for (kind, minimum) in [("proposal", retained - 8), ("region", retained)] {
                    log.push_str(&format!("DAG {kind} {isa} visits captured={count} uncaptured=0 solved={count}/{count} optimal={count}/{count} minimum_bytes={minimum} excess_bytes=0\n"));
                }
            }
        }
        assert!(check_reports(&log).is_ok());
        assert!(
            check_reports(&log.replace("commuted=2", "commuted=6").replace(
                "of_checked_authorized_transfers=0",
                "of_checked_authorized_transfers=1"
            ))
            .is_ok()
        );
        for change in [
            log.replace("observed=8", "observed=0"),
            log.replace("discharged=2 unresolved=0", "discharged=1 unresolved=1"),
            log.replace("exact_disposition", "missing_disposition"),
            log.replace("checked_exact_facts", "missing_facts"),
            log.replace("commuted=2", "commuted=7"),
            log.replace("absent=2", "absent=1"),
            log.replace("input=8 retained=6", "input=7 retained=5"),
            log.replace("observed=8 checked=8", "observed=9 checked=9")
                .replace("retained=6", "retained=7")
                .replace("input=8 retained", "input=9 retained"),
            log.replace(
                "of_unsupported_need_entry_range=0",
                "of_unsupported_need_entry_range=1",
            ),
            log.replace(
                "of_checked_authorized_transfers=0",
                "of_checked_authorized_transfers=187",
            ),
            log.replace("scalar=186 packed=0", "scalar=1 packed=185")
                .replace(
                    "of_checked_authorized_transfers=0",
                    "of_checked_authorized_transfers=2",
                ),
            format!("{log}DAG exact_disposition discharged=2 unresolved=0\n"),
            format!("{log}DAG checked_exact_facts input=8 retained=6 commuted=2 absent=2\n"),
            log.replacen("Aarch64", "X86_64", 1),
            log.replace("Aarch64", "X86_64"),
            log.replace("bindings Aarch64", "bindings X86_64"),
            log.replace("DAG x86 direct inputs ", "missing "),
            log.replace("DAG ARM64 direct inputs ", "missing "),
            log.replace("x86 direct inputs", "ARM64 direct inputs"),
            log.replacen("integer_views=44", "integer_views=43", 1),
            log.replace("stack_scalars=0", "stack_scalars=1"),
            log.replace("stack_structural=0", "stack_structural=1"),
            log.replace("vector_lanes=0", "vector_lanes=1"),
            log.replace("private_views=0", "private_views=1"),
            log.replace("direct inputs calls=35", "direct inputs calls=34"),
            log.replace(
                "private_views=0 scalar_registers=29",
                "private_views=0 scalar_registers=28",
            ),
            format!(
                "{log}DAG x86 direct inputs calls=35 integer_views=44 scalar_registers=29 stack_scalars=0 stack_structural=0\n"
            ),
            log.replace("call origins X86_64", "call origins Aarch64"),
            log.replace("inline arguments Aarch64", "inline arguments X86_64"),
            log.replace("sealed invocations X86_64", "sealed invocations Aarch64"),
            log.replace("sealed invocations Aarch64 ", "sealed invocations "),
            log.replacen("opaque_with_boundary=3", "opaque_with_boundary=2", 1),
            log.replacen("unresolved=3", "unresolved=4", 1),
            log.replacen("unresolved_copies=0", "unresolved_copies=1", 1),
            log.replacen("unresolved_differences=0", "unresolved_differences=1", 1),
            log.replacen("visited=35", "visited=34", 1),
            log.replacen("output=35", "output=34", 1),
            log.replace("retained calls X86_64", "retained calls Aarch64"),
            log.replace("operands X86_64", "operands Aarch64"),
            log.replace("bindings Aarch64 ", "bindings "),
            log.replacen("unvisited_sites=0", "unvisited_sites=1", 1),
            log.replacen("surviving_operations=130", "surviving_operations=129", 1),
            log.replacen("unavailable=0", "unavailable=1", 1),
            log.replacen("final_excluded=0", "final_excluded=1", 1),
            log.replacen("input=411", "input=416", 1),
            log.replacen("no_registers=0", "no_registers=1", 1),
            log.replacen("changed_unresolved=0", "changed_unresolved=1", 1),
            log.replacen("missing_literals=0", "missing_literals=1", 1),
            log.replacen("pairs=932", "pairs=931", 1),
            log.replacen("triples=10904", "triples=10903", 1),
            log.replacen("triples=10904 ", "", 1),
            log.replacen("pairs=932 ", "", 1),
            log.replacen("checked=990/1492992", "checked=989/1492992", 1),
            log.replacen("checked=990/1492992", "checked=990/990", 1),
            format!("{log}DAG inventory X86_64 input=0\n"),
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
            log.replacen("retained_bytes=32", "retained_bytes=33", 1),
            log.replacen("input_bytes=48", "input_bytes=31", 1),
            log.replacen("rewrites=8", "rewrites=94", 1),
            log.replacen("unique_with_choices=7", "unique_with_choices=94", 1),
            log.replacen(
                "retained_bytes=32",
                "retained_bytes=32 retained_bytes=32",
                1,
            ),
            log.replacen("comparable=93", "comparable=92", 1),
            log.replacen("regions=990 rewrites", "regions=93 rewrites", 1),
            log.replacen("missed_plans=0", "missed_plans=1", 1),
            log.replacen("larger=0", "larger=1", 1),
            log.replacen(
                "DAG retained arm64 regions=93",
                "DAG retained x86_64 regions=93",
                1,
            ),
            log.replacen("minimum_bytes=32", "minimum_bytes=31", 1),
            log.replace("retained_bytes=32", "retained_bytes=swap")
                .replace("retained_bytes=44", "retained_bytes=32")
                .replace("retained_bytes=swap", "retained_bytes=44"),
            log.replace("DAG retained x86_64 ", "missing "),
            log.replace("DAG retained arm64 ", "missing "),
            log.replacen("solved=93/93", "solved=93/94", 1),
            log.replacen("optimal=990/990", "optimal=990/989", 1),
            log.replacen("solved=93/93", "solved=92/93", 1),
            log.replacen("optimal=990/990", "optimal=989/990", 1),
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
            log.replace("captured=990", "captured=989"),
            log.replace("captured=93", "captured=92"),
            log.replace("replayed=990", "replayed=0"),
            format!("{log}{log}"),
        ] {
            assert!(check_reports(&change).is_err());
        }
    }
}
